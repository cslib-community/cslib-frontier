/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.FrontProgram
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Magnitude
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Exec
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Execution of routed box products using one shared box geometry

Proves execution of per-tile argument setup, one-time shared geometry construction, front and
snapshot-based routing/band preparation, original-input/threshold restoration, single-tile and
all-tile retained-value/sparse-batch loops, and complete box-product execution.

## Main definitions

* `BoxProduct.snapshotTimeBound`: remaining source allowance after layout and snapshot copy.

## Main results

* `BoxProduct.exec_tileArguments`, `BoxProduct.exec_prepareGeometry`: tile ABI and shared geometry
  construction.
* `BoxProduct.exec_loadThreshold`, `BoxProduct.exec_snapshot`,
  `BoxProduct.exec_frontFromSnapshot`, `BoxProduct.exec_front`: front-end execution.
* `BoxProduct.exec_restoreInput`: restoration of original matrix, coordinate and threshold words.
* `BoxProduct.exec_tileStep`, `BoxProduct.exec_evaluateTiles`: single-tile and all-tile execution.
* `BoxProduct.exec_fromSnapshot`, `BoxProduct.exec`: complete post-snapshot and full execution.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### Span capture and box-ABI restoration -/

/-- Actual checked span arithmetic and complete box argument restoration, including the
saved query cursors and real temporary-to-grouped copy arguments. -/
theorem exec_tileArguments {w L m t N Q j a b : ℕ} (x : Data 160)
    (hp : QueriedProduct.Parameters L m N Q x) (hb : Parameters L m t N Q x)
    (hx : x.regs QueriedProduct.Reg.index = j) (hj : j < numBands L m N ^ 2)
    (ha : x.mem (QueriedProduct.offsetBase L m N Q + j) = a)
    (hstop : x.mem (QueriedProduct.offsetBase L m N Q + j + 1) = b)
    (hab : a ≤ b) (hbQ : b ≤ Q) (hfit : Fits w (wordBudget L m t N Q)) :
    ∃ y, ExecWithin w tileArguments x y 44 ∧
      QueriedProduct.Parameters L m N Q y ∧ Parameters L m t N Q y ∧ y.mem = x.mem ∧
      y.regs QueriedProduct.Reg.index = j ∧
      BoxTable.CatalogueParameters L (m - t) (directoryBase L m N Q)
        (recordBase L m t N Q) (y.comap boxBank) ∧
      (y.comap boxBank).regs BoxTable.Reg.inner = m ∧
      (y.comap boxBank).regs BoxTable.Reg.threshold = t ∧
      (y.comap boxBank).regs BoxTable.Reg.values = valueBase L m t N Q ∧
      (y.comap boxBank).regs BoxTable.Reg.count = (boxes L m t).card ∧
      (y.comap boxBank).regs BoxTable.Reg.arrayA =
        BandPreparation.catalogueBase L m N + j / numBands L m N * 10 ^ L ∧
      (y.comap boxBank).regs BoxTable.Reg.arrayB =
        BandPreparation.catalogueBase L m N +
          (numBands L m N + j % numBands L m N) * 10 ^ L ∧
      (y.comap boxBank).regs BoxBatch.Reg.next = QueriedProduct.codeBase L m N Q + a ∧
      (y.comap boxBank).regs BoxBatch.Reg.stop = QueriedProduct.codeBase L m N Q + b ∧
      (y.comap boxBank).regs BoxBatch.Reg.output = resultBase L m t N Q ∧
      y.regs QueriedProduct.Reg.destination = QueriedProduct.groupedBase L m N Q + a ∧
      y.regs QueriedProduct.Reg.length = b - a := by
  have fq : Fits w (QueriedProduct.codeBase L m N Q + a + (b - a)) := by
    apply allocated_fits hfit
    have h10 := Nat.zero_le (10 ^ L)
    unfold memoryEnd resultBase stackBase valueBase recordBase directoryBase
      QueriedProduct.memoryEnd QueriedProduct.stampBase QueriedProduct.scratchBase
      QueriedProduct.outputBase QueriedProduct.groupedBase QueriedProduct.originalBase
    omega
  have fH : Fits w (m - t) := hfit.of_le (by unfold wordBudget; omega)
  have fS : Fits w (m - t + 1) := hfit.of_le (by unfold wordBudget; omega)
  have fST : Fits w ((m - t + 1) * 10 ^ L) := hfit.of_le (by unfold wordBudget; omega)
  refine WP.exists_execWithin ?_
  unfold tileArguments batchArguments restoreBoxArguments
  dsimp only
  wram_call (QueriedProduct.exec_tileArguments x hp hx hj ha hstop hab hbQ (old_fits hfit))
    with u ⟨up, um, ui, _, uL, uA, uB, uq, un, uo, _⟩
  have f10 : Fits w 10 := hfit.of_le (by unfold wordBudget; omega)
  wram_exec * [uL, uA, uB, uq, un, uo]
  wram_call (BoxTable.exec_constants (w := w)) canonical
    with c ⟨c0, c1, c10, c9, c3, cm, _⟩
  wram_exec * [c0, c1, c10, c9, c3]
  refine ⟨by regs_frame, by regs_frame, by wram_simp; exact cm.trans um, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, ?_, by regs_frame,
    by regs_frame, by regs_frame⟩
  have cstop : c.regs BoxBatch.Reg.stop = QueriedProduct.codeBase L m N Q + a + (b - a) := by
    regs_frame
  wram_simp [cstop]
  omega

/-! ### One shared box-geometry construction for all tiles -/

section

attribute [local wram_arith] wordBudget memoryEnd resultBase stackBase BoxQuery.stackCapacity
  BoxTable.geometryTime valueBase recordBase

/-- Construct shared geometry exactly once, save its actual addresses/count and initialize
the reusable sparse-result allocation and tile index. -/
theorem exec_prepareGeometry {w L m t N Q : ℕ} (x : Data 160)
    (hp : QueriedProduct.Parameters L m N Q x) (ht : x.regs Reg.threshold = t)
    (hfit : Fits w (wordBudget L m t N Q)) :
    ∃ y, ExecWithin w prepareGeometry x y (BoxTable.geometryTime L m t + 17) ∧
      QueriedProduct.Parameters L m N Q y ∧ Parameters L m t N Q y ∧
      y.regs QueriedProduct.Reg.index = 0 ∧ Geometry L m t N Q y.mem ∧
      (∀ p, ¬(directoryBase L m N Q ≤ p ∧ p < valueBase L m t N Q) →
        y.mem p = x.mem p) := by
  let D := directoryBase L m N Q
  let R := recordBase L m t N Q
  let V := valueBase L m t N Q
  let K := (boxes L m t).card
  have hT : 10 ^ L ≤ (L + 1) * 10 ^ L := Nat.le_mul_of_pos_left _ (by omega)
  have fBudget : Fits w (wordBudget L m t N Q) := hfit
  unfold wordBudget at fBudget
  have fK : Fits w (((L + 1) * 10 ^ L + 10) * 5 + V + K) := allocated_fits hfit (by wram_omega)
  have htime : 12 + (4 * L + 20 + (11 * L + 28) * ((m - t + 1) * 10 ^ L)) + 5 ≤
      BoxTable.geometryTime L m t + 17 := by wram_omega
  unfold prepareGeometry geometryHead geometryFinish
  dsimp only
  have fGeom : Fits w (D + (D + (m - t + 1) * 10 ^ L) +
      6 * ((m - t + 1) * 10 ^ L) + 10 ^ L + L + m + 12) := hfit.of_le (by wram_omega)
  wram_exec * [ht]
  wram_call (BoxTable.exec_geometry (w := w) (L := L) (m := m) (t := t) (D := D)) canonical
    with z ⟨zp, zK, zV, zcat⟩
  rw [show D + (m - t + 1) * 10 ^ L = R from rfl] at zp
  rw [show D + (m - t + 1) * 10 ^ L + 3 * K = V from rfl] at zV
  wram_exec * [zK, zV, zp.records]
  refine ⟨by regs_frame, ?_, by wram_simp, ⟨zcat.directory, zcat.code, zcat.stars, zcat.stride⟩, ?_⟩
  · refine ⟨by regs_frame, by regs_frame, by wram_simp; rfl, by wram_simp; rfl, by wram_simp, ?_⟩
    wram_simp; wram_omega
  · intro p hp'
    wram_simp
    exact zcat.frame p (by wram_omega) (by rw [BoxTable.count_eligible_eq_card_boxes]; wram_omega)

end

/-! ### Correctness of routing and shared band production -/

section

attribute [local wram_arith] wordBudget QueriedProduct.wordBudget QueriedProduct.inputEnd
  QueriedProduct.queryInputBase QueriedProduct.groupedBase QueriedProduct.originalBase
  QueriedProduct.codeBase QueriedProduct.offsetBase snapshotFrontTime BandPreparation.inputEnd
  frontTime QueriedProduct.snapshotTime QueriedProduct.routingFromSnapshotTime
  QueriedProduct.routingTimeBound

/-- The actual readonly pass locates and retains the original threshold without changing memory. -/
theorem exec_loadThreshold {W L m t N Q : ℕ} (hm : m ≤ L) (x : Data 160)
    (hL : x.mem 1 = L) (hmemory : x.mem 2 = m) (hN : x.mem 3 = N)
    (hQ : x.mem 4 = Q) (ht : x.mem (QueriedProduct.inputEnd m N Q) = t)
    (hfit : Fits W (wordBudget L m t N Q)) :
    ∃ y, ExecWithin W loadThreshold x y (thresholdTime L) ∧
      y.regs Reg.threshold = t ∧ y.mem = x.mem := by
  have hI : Fits W (5 + 2 * (N * D m) + 2 * Q) := hfit.of_le (by wram_omega)
  have haddr : (N * D m + N * D m) + (Q + Q) + 5 = QueriedProduct.inputEnd m N Q := by wram_omega
  refine WP.exists_execWithin ?_
  unfold loadThreshold thresholdLoad thresholdTime
  dsimp only
  wram_call (QueriedProduct.exec_parameters hm x hL hmemory hN (old_fits hfit))
    with u ⟨up, um, _⟩
  wram_exec * [hQ, haddr, ht]
  exact ⟨by wram_simp, um⟩

private theorem header_words {L m N : ℕ} {bits : Bool} {X : Matrix (Fin N) (Fin (D m)) ℤ}
    {Y : Matrix (Fin (D m)) (Fin N) ℤ} {qs : List (Fin N × Fin N)} {mem : ℕ → ℕ}
    (h : ∀ a, 0 < a → a < 5 →
      mem a = (State.init (QueriedProduct.input bits L X Y qs) : State 160).data.mem a) :
    mem 1 = L ∧ mem 2 = m ∧ mem 3 = N ∧ mem 4 = qs.length := by
  refine ⟨(h 1 ?_ ?_).trans ?_, (h 2 ?_ ?_).trans ?_, (h 3 ?_ ?_).trans ?_,
    (h 4 ?_ ?_).trans ?_⟩ <;> simp [State.init, Data.init, QueriedProduct.input]

/-- Execute the original threshold and snapshot prefix from ordinary input words. -/
theorem exec_snapshot {w L m t N : ℕ} (hm : m ≤ L) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 160)
    (hinput : ∀ a, 0 < a → a < QueriedProduct.inputEnd m N qs.length → x.mem a =
      (State.init (QueriedProduct.input bits L X Y qs) : State 160).data.mem a)
    (hthreshold : x.mem (QueriedProduct.inputEnd m N qs.length) = t)
    (hfit : Fits w (wordBudget L m t N qs.length)) :
    ∃ y, ExecWithin w (.seq loadThreshold QueriedProduct.prepareSnapshot) x y
        (thresholdTime L + QueriedProduct.snapshotTime L m N qs.length) ∧
      QueriedProduct.Parameters L m N qs.length y ∧ y.regs Reg.threshold = t ∧
      (∀ j < QueriedProduct.inputEnd m N qs.length,
        y.mem (QueriedProduct.snapshotBase L m N qs.length + j) = x.mem j) ∧
      (∀ a, a < QueriedProduct.snapshotBase L m N qs.length ∨
        QueriedProduct.snapshotBase L m N qs.length + QueriedProduct.inputEnd m N qs.length ≤ a →
        y.mem a = x.mem a) := by
  obtain ⟨hL, hm', hN, hQ⟩ := header_words fun a ha hb => hinput a ha (by wram_omega)
  obtain ⟨u, hu, ut, um⟩ := exec_loadThreshold hm x hL hm' hN hQ hthreshold hfit
  obtain ⟨y, hy, yp, ys, yf⟩ := QueriedProduct.exec_prepareSnapshot hm u
    (by rw [um]; exact hL) (by rw [um]; exact hm') (by rw [um]; exact hN)
    (by rw [um]; exact hQ) (old_fits hfit)
  exact ⟨y, hu.seq hy, yp, by regs_frame,
    by simpa only [um] using ys, by simpa only [um] using yf⟩

/-- Continue routing and raw-matrix encoding from an actually populated snapshot. -/
theorem exec_frontFromSnapshot {w L m t N A : ℕ} (hw : 0 < w)
    (hm : m ≤ L) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (original : ℕ → ℕ) (x : Data 160)
    (hsource : ∀ a, 0 < a → a < QueriedProduct.inputEnd m N qs.length → original a =
      (State.init (QueriedProduct.input bits L X Y qs) : State 160).data.mem a)
    (xp : QueriedProduct.Parameters L m N qs.length x)
    (xt : x.regs BoxProduct.Reg.threshold = t)
    (hheader : ∀ a, 0 < a → a < 5 → x.mem a =
      (State.init (QueriedProduct.input bits L X Y qs) : State 160).data.mem a)
    (hsnapshot : ∀ a < QueriedProduct.inputEnd m N qs.length,
      x.mem (QueriedProduct.snapshotBase L m N qs.length + a) = original a)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m t N qs.length)) :
    ∃ (y : Data 160) (old : ℕ → ℕ),
      ExecWithin (w + 2) (frontFromSnapshot bits) x y (snapshotFrontTime L m N qs.length) ∧
      QueriedProduct.Parameters L m N qs.length y ∧ y.regs BoxProduct.Reg.threshold = t ∧
      QueriedProduct.SavedGroups L m N qs.length old y.mem ∧
      QueriedProduct.EncodedBands hm X Y y.mem ∧
      (∀ i : Fin qs.length,
        old (Wanted.codeAddress L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
          (PrunedQuery.queryIndex
            (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val ∧
        old (Wanted.originalAddress L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs)
              qs.length i) = i.val) ∧
      (∀ j ≤ numBands L m N ^ 2,
        old (Wanted.offsetAddress L m N qs.length + j) =
          Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < j) qs.length) ∧
      (∀ j < QueriedProduct.inputEnd m N qs.length,
        y.mem (QueriedProduct.snapshotBase L m N qs.length + j) = original j) ∧
      (∀ p, p < 4 ∨ QueriedProduct.groupedBase L m N qs.length ≤ p → y.mem p = x.mem p) := by
  obtain ⟨hL, hm', hN, hQ⟩ := header_words hheader
  have hqueries (i : ℕ) (hi : i < qs.length) :
      original (QueriedProduct.queryInputBase m N + 2 * i) = (Wanted.inputPairs qs i).1 ∧
      original (QueriedProduct.queryInputBase m N + 2 * i + 1) = (Wanted.inputPairs qs i).2 := by
    have hr := QueriedProduct.input_query_word bits L X Y qs ⟨i, hi⟩ 0
    have hc := QueriedProduct.input_query_word bits L X Y qs ⟨i, hi⟩ 1
    rw [hsource _ (by wram_omega)
        (by simpa only [Nat.add_zero] using QueriedProduct.query_address_lt hi (by decide : 0 < 2)),
      hsource _ (by wram_omega)
        (QueriedProduct.query_address_lt hi (by decide : 1 < 2)),
      Wanted.inputPairs_get qs ⟨i, hi⟩]
    simpa only [Fin.val_zero, Fin.val_one, Nat.add_zero, ↓reduceIte, Fin.reduceEq] using
      And.intro hr hc
  obtain ⟨r, old, hr, rp, rg, rv, ro, rs, rf⟩ :=
    QueriedProduct.exec_routingFromSnapshot hm qs x xp original
      hsnapshot hL hm' hN hQ hqueries (BoxProduct.old_fits hfit)
  have rt : r.regs BoxProduct.Reg.threshold = t := by regs_frame
  have hs := QueriedProduct.producers_le_snapshot L m N qs.length
  have hsnapshot : QueriedProduct.snapshotBase L m N qs.length +
      QueriedProduct.inputEnd m N qs.length ≤ QueriedProduct.groupedBase L m N qs.length := by
    wram_omega
  have rsource (j : ℕ) (hj : j < 2 * (N * D m)) :
      r.mem (QueriedProduct.snapshotBase L m N qs.length + 5 + j) =
        (State.init (QueriedProduct.input bits L X Y qs) : State 160).data.mem (5 + j) := by
    rw [show QueriedProduct.snapshotBase L m N qs.length + 5 + j =
      QueriedProduct.snapshotBase L m N qs.length + (5 + j) by omega, rs _ (by wram_omega)]
    exact hsource _ (by omega) (by wram_omega)
  obtain ⟨c, hc, cp, cm, cf⟩ := QueriedProduct.exec_prepareInputMatrices hw bits X Y qs r rp
    rsource hX hY hbits (old_magnitude hmag) (old_fits hfit)
  have ct : c.regs BoxProduct.Reg.threshold = t := (hc.regs_eq (by cases bits <;> decide)).trans rt
  have cs (j : ℕ) (hj : j < QueriedProduct.inputEnd m N qs.length) :
      c.mem (QueriedProduct.snapshotBase L m N qs.length + j) = original j := by
    rw [cf _ (Or.inr (by wram_omega)), rs j hj]
  have cg : QueriedProduct.SavedGroups L m N qs.length old c.mem :=
    rg.reframe fun a ha _ => cf a (Or.inr (by wram_omega))
  obtain ⟨y, hy, yp, yl, yr, yf⟩ := QueriedProduct.exec_bands hw hm X Y c cp
    (by rw [cf 1 (Or.inl (by decide)), rf 1 (Or.inl (by decide))]; exact hL)
    (by rw [cf 2 (Or.inl (by decide)), rf 2 (Or.inl (by decide))]; exact hm')
    (by rw [cf 3 (Or.inl (by decide)), rf 3 (Or.inl (by decide))]; exact hN)
    cm hX hY (old_magnitude hmag) (old_fits hfit)
  have yt : y.regs BoxProduct.Reg.threshold = t := by regs_frame
  have yg : QueriedProduct.SavedGroups L m N qs.length old y.mem :=
    cg.reframe (fun a ha _ => yf a (Or.inr (by wram_omega)))
  refine ⟨y, old, ?_, yp, yt, yg, ⟨yl, yr⟩, rv, ro, ?_, ?_⟩
  · exact (hr.seq (hc.seq hy)).mono (by wram_omega)
  · exact fun j hj => (yf _ (Or.inr (by omega))).trans (cs j hj)
  · intro p hp
    rw [yf p (hp.imp (fun _ => by wram_omega) fun _ => by omega),
      cf p (hp.imp_right fun _ => by wram_omega)]
    exact rf p (by rcases hp with hp | hp <;> omega)

/-- Actual routing and shared encoding production from ordinary original matrix words.
The returned router memory is an executed proof witness, not an input certificate. -/
theorem exec_front {w L m t N A : ℕ} (hw : 0 < w) (hm : m ≤ L) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 160)
    (hinput : ∀ a, 0 < a → a < QueriedProduct.inputEnd m N qs.length → x.mem a =
      (State.init (QueriedProduct.input bits L X Y qs) : State 160).data.mem a)
    (hthreshold : x.mem (QueriedProduct.inputEnd m N qs.length) = t)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m t N qs.length)) :
    ∃ (y : Data 160) (old : ℕ → ℕ),
      ExecWithin (w + 2) (front bits) x y (frontTime L m N qs.length) ∧
      QueriedProduct.Parameters L m N qs.length y ∧ y.regs Reg.threshold = t ∧
      QueriedProduct.SavedGroups L m N qs.length old y.mem ∧
      QueriedProduct.EncodedBands hm X Y y.mem ∧
      (∀ i : Fin qs.length,
        old (Wanted.codeAddress L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
          (PrunedQuery.queryIndex
            (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val ∧
        old (Wanted.originalAddress L m N qs.length +
            CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs)
              qs.length i) = i.val) ∧
      (∀ j ≤ numBands L m N ^ 2,
        old (Wanted.offsetAddress L m N qs.length + j) =
          Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < j) qs.length) ∧
      (∀ j < QueriedProduct.inputEnd m N qs.length,
        y.mem (QueriedProduct.snapshotBase L m N qs.length + j) = x.mem j) ∧
      (∀ p, p < 4 ∨ QueriedProduct.groupedBase L m N qs.length ≤ p → y.mem p = x.mem p) := by
  obtain ⟨s, hs, sp, st, ss, sf⟩ := exec_snapshot hm bits X Y qs x hinput hthreshold hfit
  have horder := QueriedProduct.producers_le_snapshot L m N qs.length
  obtain ⟨y, old, hy, yp, yt, yg, ye, yv, yo, ys, yf⟩ :=
    exec_frontFromSnapshot hw hm bits X Y qs x.mem s hinput sp st
      (fun a ha hb => (sf a (Or.inl (by wram_omega))).trans (hinput a ha (by wram_omega)))
      ss hX hY hbits hmag hfit
  refine ⟨y, old, ?_, yp, yt, yg, ye, yv, yo, ys, ?_⟩
  · obtain ⟨u, A, B, hu, hs, hAB⟩ := ExecWithin.seq_iff.mp hs
    obtain ⟨p, C, E, hp, hs, hCE⟩ := ExecWithin.seq_iff.mp hs
    obtain ⟨l, F, G, hl, hs, hFG⟩ := ExecWithin.seq_iff.mp hs
    obtain ⟨r, H, I, hr, hy, hHI⟩ := ExecWithin.seq_iff.mp hy
    exact (hu.seq ((hp.seq (hl.seq (hs.seq hr))).seq hy)).mono (by wram_omega)
  · intro a ha
    rw [yf a ha]
    exact sf a (ha.imp (fun _ => by wram_omega) fun ha => by wram_omega)

end

/-! ### Restoration of original input and threshold words -/

/-- Actual restoration copy and threshold store, with their complete memory readback. -/
theorem exec_restoreInput {W L m t N Q : ℕ} (x : Data 160)
    (hp : QueriedProduct.Parameters L m N Q x) (ht : x.regs Reg.threshold = t)
    (hfit : Fits W (wordBudget L m t N Q)) :
    ∃ y, ExecWithin W restoreInput x y (7 * QueriedProduct.inputEnd m N Q + 12) ∧
      QueriedProduct.Parameters L m N Q y ∧
      y.mem = Function.update
        (ArrayCopy.copyPrefix x.mem (QueriedProduct.snapshotBase L m N Q) 0
          (QueriedProduct.inputEnd m N Q)) (QueriedProduct.inputEnd m N Q) t := by
  have hfI : Fits W (QueriedProduct.inputEnd m N Q) :=
    hfit.of_le (by unfold wordBudget QueriedProduct.wordBudget; omega)
  refine WP.exists_execWithin ?_
  unfold restoreInput restoreThreshold
  wram_call (QueriedProduct.exec_restoreInput x hp (old_fits hfit)) with u ⟨up, um⟩
  have ut : u.regs Reg.threshold = t := by regs_frame
  wram_exec * [ut]
  refine ⟨by regs_frame, ?_⟩
  wram_simp [um]

/-! ### One routed tile against shared box geometry -/

section

attribute [local wram_arith] valueBase recordBase resultBase memoryEnd wordBudget

/-- One actual tile builds retained values, answers its real grouped span and delivers all
signed matrix-product answers, retaining the one shared geometry and producer arrays. -/
theorem exec_tileStep {w L m t N A j : ℕ} (hw : 0 < w) (hm : m ≤ L) (ht : t ≤ m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (old : ℕ → ℕ) (x : Data 160)
    (hp : QueriedProduct.Parameters L m N qs.length x) (hb : Parameters L m t N qs.length x)
    (hx : x.regs QueriedProduct.Reg.index = j) (hj : j < numBands L m N ^ 2)
    (hg : QueriedProduct.SavedGroups L m N qs.length old x.mem)
    (he : QueriedProduct.EncodedBands hm X Y x.mem) (hgeom : Geometry L m t N qs.length x.mem)
    (hvalues : ∀ i : Fin qs.length,
      old (Wanted.codeAddress L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        (PrunedQuery.queryIndex
          (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val)
    (hoffsets : ∀ s ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N qs.length + s) =
        Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < s) qs.length)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k i, |Y k i| ≤ (A : ℤ))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m t N qs.length)) :
    let a := x.mem (QueriedProduct.offsetBase L m N qs.length + j)
    let b := x.mem (QueriedProduct.offsetBase L m N qs.length + j + 1)
    ∃ y, ExecWithin (w + 2) tileStep x y
        (328 * (boxes L m t).card + (b - a) * (batchUnit L m t + 7) + 63) ∧
      QueriedProduct.Parameters L m N qs.length y ∧ Parameters L m t N qs.length y ∧
      y.regs QueriedProduct.Reg.index = j + 1 ∧
      QueriedProduct.SavedGroups L m N qs.length old y.mem ∧
      QueriedProduct.EncodedBands hm X Y y.mem ∧ Geometry L m t N qs.length y.mem ∧
      (∀ i : Fin qs.length, (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) i.val = j →
        y.mem (QueriedProduct.groupedBase L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
            Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ p, ¬(QueriedProduct.groupedBase L m N qs.length + a ≤ p ∧
          p < QueriedProduct.groupedBase L m N qs.length + b) →
        ¬(directoryBase L m N qs.length ≤ p ∧ p < memoryEnd L m t N qs.length) →
          y.mem p = x.mem p) := by
  dsimp only
  let B := numBands L m N
  let a := x.mem (QueriedProduct.offsetBase L m N qs.length + j)
  let b := x.mem (QueriedProduct.offsetBase L m N qs.length + j + 1)
  let β := j / B
  let γ := j % B
  let pa := BandPreparation.catalogueBase L m N + β * 10 ^ L
  let pb := BandPreparation.catalogueBase L m N + (B + γ) * 10 ^ L
  let encA := encodingL (bandArrayL (MaskTable.layout hm) X β)
  let encB := encodingR (bandArrayR (MaskTable.layout hm) Y γ)
  let G := QueriedProduct.groupedBase L m N qs.length
  let D0 := directoryBase L m N qs.length
  let V := valueBase L m t N qs.length
  let K := (boxes L m t).card
  let O := resultBase L m t N qs.length
  obtain ⟨hT, -, habQ, queries, hinput, hset, hmember⟩ := hg.decode_span hm qs hvalues hoffsets hj
  change (Fin (b - a) → OutStr L) at queries
  have ⟨hβ, hγ⟩ : β < B ∧ γ < B := by
    simpa only [tiles, Finset.mem_product, Finset.mem_range] using hT
  let wanted := List.ofFn queries
  have hlen : wanted.length = b - a := List.length_ofFn
  have hinner : ∀ η ∈ wanted, (innerSetO η).card = m := by
    intro η hη
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hη
    apply card_innerSetO_of_mem_wantedStrings (MaskTable.layout hm) qs.toFinset β γ
    rw [← hset]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨hpa, hpb⟩ : pa + 10 ^ L ≤ BandPreparation.memoryEnd L m N ∧
      pb + 10 ^ L ≤ BandPreparation.memoryEnd L m N := BandPreparation.tile_blocks_le hβ hγ
  obtain ⟨hbefore, hgroup, hqueries, hDR, hRV, hVO⟩ := allocation_order L m t N qs.length
  have hpaD : pa ≤ D0 := (Nat.le_add_right pa _).trans (hpa.trans hbefore)
  have hpbD : pb ≤ D0 := (Nat.le_add_right pb _).trans (hpb.trans hbefore)
  have hqD : QueriedProduct.codeBase L m N qs.length + a ≤ D0 := by omega
  have hDV : D0 + (m - t + 1) * 10 ^ L ≤ V := by wram_omega
  have haB (τ : Leaf L) : (encA τ).natAbs ≤ encodedBound L A := by
    exact_mod_cast (Int.natCast_natAbs _).trans_le
      (abs_encodingL_le (abs_bandArrayL_le (MaskTable.layout hm) (by positivity) hX β) τ)
  have hbB (τ : Leaf L) : (encB τ).natAbs ≤ encodedBound L A := by
    exact_mod_cast (Int.natCast_natAbs _).trans_le
      (abs_encodingR_le (abs_bandArrayR_le (MaskTable.layout hm) (by positivity) hY γ) τ)
  have htablemag : GenericRAM.Signed.Fits w
      (encodedBound L A + encodedBound L A + 10 ^ L * (encodedBound L A * encodedBound L A) : ℕ) :=
    (box_magnitude hw hmag).of_natAbs_le (by
      simpa only [Int.natAbs_natCast] using BoxQuery.table_magnitudeBound_le L
        (encodedBound L A) (encodedBound L A))
  have hqtime : BoxBatch.queryTime m t wanted = (b - a) * batchUnit L m t + 2 := by
    simpa only [hlen, batchUnit] using BoxBatch.queryTime_eq_alpha wanted hinner
  refine WP.exists_execWithin ?_
  unfold tileStep copyResults
  wram_call (exec_tileArguments x hp hb hx hj rfl rfl habQ.1 habQ.2 hfit)
    with arg ⟨arp, arb, arm, ari, arc, arinner, arth, arV, arK, arA, arB, arq, ars, aro, ard, arlen⟩
  have hleft (c : Fin (10 ^ L)) :
      arg.mem (pa + c.val) = Signed.encode (encA (BoxTable.leafAt c)) := by
    simpa only [arm, BoxTable.leafIndex_leafAt] using he.read_left hβ (BoxTable.leafAt c)
  have hright (c : Fin (10 ^ L)) :
      arg.mem (pb + c.val) = Signed.encode (encB (BoxTable.leafAt c)) := by
    simpa only [arm, BoxTable.leafIndex_leafAt] using he.read_right hγ (BoxTable.leafAt c)
  wram_call (BoxTable.exec_tile (μ := x.mem) (arg.comap boxBank) encA encB haB hbB arc arV arA arB
    (arK.trans (BoxTable.count_eligible_eq_card_boxes ..).symm)
    (arm ▸ hgeom.catalogue) le_rfl (BoxTable.count_eligible_eq_card_boxes .. ▸ le_rfl)
    _ _ hleft hright (tile_fits hfit hpaD hpbD) htablemag)
    canonical with z ⟨zv, zf, -⟩
  rw [BoxTable.count_eligible_eq_card_boxes] at zf
  have zread : BoxQuery.Readback m t D0 V pa pb encA encB z.mem :=
    ⟨fun c => (zf _ (by have := c.isLt; omega)).trans (hleft c),
      fun c => (zf _ (by have := c.isLt; omega)).trans (hright c),
      fun s hs => (zf _ (by omega)).trans (by rw [arm]; exact hgeom.directory s hs),
      zv⟩
  have zwanted (i : Fin wanted.length) :
      z.mem (QueriedProduct.codeBase L m N qs.length + a + i.val) =
        (PrunedQuery.queryIndex (wanted.get i)).val := by
    rw [zf _ (by have := i.isLt; omega), arm]
    simpa only [wanted, List.get_eq_getElem, List.getElem_ofFn, Nat.add_assoc] using
      hinput ⟨i, hlen ▸ i.isLt⟩
  have ustop : ((z.extend boxBank arg).comap boxBank).regs BoxBatch.Reg.stop =
      QueriedProduct.codeBase L m N qs.length + a + wanted.length := by
    rw [hlen, Nat.add_assoc, Nat.add_sub_cancel' habQ.1]; regs_frame
  wram_call (BoxBatch.exec_queryProgram (O := O) wanted _ _ _ ustop _ encA encB haB hbB hinner
    zwanted rfl _ _ _ _ le_rfl zread
    (batch_fits hfit hpaD hpbD hqD _) (box_magnitude hw hmag))
    canonical with q ⟨-, -, -, -, qv, -, qf⟩
  rw [hqtime]
  wram_exec [arb.results]
  have f1 : Fits (w + 2) 1 := by fits
  have fO : Fits (w + 2) (O + (b - a)) := allocated_fits hfit (by wram_omega)
  have fG : Fits (w + 2) (G + a + (b - a)) := allocated_fits hfit (by wram_omega)
  wram_call (QueriedProduct.exec_copyCall _ ..) framed [ard, arlen] with v μ ⟨dm, -⟩
  have fnext : Fits (w + 2) (j + 1) := index_fits hfit hj
  wram_exec [ari, arp.one, fnext]
  have hO : V + K + 5 * BoxQuery.stackCapacity L = O := rfl
  have frame (p : ℕ) (ho : ¬(G + a ≤ p ∧ p < G + b))
      (hf : ¬(V ≤ p ∧ p < memoryEnd L m t N qs.length)) : μ p = x.mem p := by
    rw [dm, ArrayCopy.copyPrefix_outside (by omega), qf p (by wram_omega), Data.extend_mem,
      zf p (by wram_omega), arm]
  simp only [Data.set_mem, Data.havoc_mem]
  refine ⟨?_, by regs_frame, by regs_frame, by wram_simp, ?_, ?_, ?_, ?_,
    fun p ho hf => frame p ho (by omega)⟩
  · rw [BoxTable.count_eligible_eq_card_boxes]
    simp only [a, b, Nat.mul_add]
    omega
  · exact hg.reframe (fun p hp hbefore => frame p (by omega) (by omega))
  · exact he.reframe (fun p hp => frame p
      (by have h := band_before_grouped L m N qs.length; omega) (by omega))
  · exact hgeom.reframe (fun p hD hV => frame p (by omega) (by omega))
  · intro i hkey
    obtain ⟨k, hak, hquery, hrow, hcol⟩ := hmember i hkey
    have hr := qv (k.cast hlen.symm)
    simp only [wanted, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast, Fin.eta] at hr
    rw [dm, ← hak, ← Nat.add_assoc, ArrayCopy.copyPrefix_read k.isLt, hr, hquery,
      BoxQuery.queryValue_encoding ht _ (hinner _ (List.mem_ofFn.mpr ⟨k, hquery⟩)),
      show β = _ from hrow.symm, show γ = _ from hcol.symm,
      bilinearProduct_bandArray_eq_mul]

end

/-! ### All routed tiles with one shared box geometry -/

/-- The fixed native loop evaluates every original wanted occurrence and preserves both
actual routing and shared encoding/geometry readback, with no tile/time oracle. -/
theorem exec_evaluateTiles {w L m t N A : ℕ} (hw : 0 < w) (hm : m ≤ L) (ht : t ≤ m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (old : ℕ → ℕ) (x : Data 160)
    (hp : QueriedProduct.Parameters L m N qs.length x) (hb : Parameters L m t N qs.length x)
    (hi : x.regs QueriedProduct.Reg.index = 0)
    (hg : QueriedProduct.SavedGroups L m N qs.length old x.mem)
    (he : QueriedProduct.EncodedBands hm X Y x.mem) (hgeom : Geometry L m t N qs.length x.mem)
    (hvalues : ∀ i : Fin qs.length,
      old (Wanted.codeAddress L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
        (PrunedQuery.queryIndex
          (outStrOfPos (MaskTable.layout hm) (qs.get i).1 (qs.get i).2)).val)
    (hoffsets : ∀ s ≤ numBands L m N ^ 2,
      old (Wanted.offsetAddress L m N qs.length + s) =
        Nat.count (fun k => (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) k < s) qs.length)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k i, |Y k i| ≤ (A : ℤ))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m t N qs.length)) :
    ∃ y, ExecWithin (w + 2) evaluateTiles x y
        ((∑ j ∈ Finset.range (numBands L m N ^ 2), tileCharge L m t qs j) + 2) ∧
      QueriedProduct.Parameters L m N qs.length y ∧ Parameters L m t N qs.length y ∧
      QueriedProduct.SavedGroups L m N qs.length old y.mem ∧
      QueriedProduct.EncodedBands hm X Y y.mem ∧ Geometry L m t N qs.length y.mem ∧
      (∀ i : Fin qs.length,
        y.mem (QueriedProduct.groupedBase L m N qs.length +
          CountingSort.position (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) qs.length i) =
            Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ p, ¬(QueriedProduct.groupedBase L m N qs.length ≤ p ∧
        p < QueriedProduct.outputBase L m N qs.length) →
        ¬(directoryBase L m N qs.length ≤ p ∧ p < memoryEnd L m t N qs.length) →
          y.mem p = x.mem p) := by
  obtain ⟨y, hr, yp, yg, ye, ⟨yb, ygeom⟩, yans, yfr⟩ := QueriedProduct.exec_evaluateTiles_of_step
    hm X Y qs old x tileStep (tileCharge L m t qs)
    (fun z => Parameters L m t N qs.length z ∧ Geometry L m t N qs.length z.mem)
    (directoryBase L m N qs.length) (memoryEnd L m t N qs.length)
    (allocation_order L m t N qs.length).2.1 hp hi hg he ⟨hb, hgeom⟩ hoffsets
    fun z zp hj zg ze ⟨zb, zgeom⟩ => by
      obtain ⟨y, hr, yp, yb, yi, yg, ye, ygeom, yvalues, yf⟩ :=
        exec_tileStep hw hm ht X Y qs old z zp zb rfl hj zg ze zgeom hvalues hoffsets hX hY hmag
          hfit
      rw [zg.span_length (Wanted.tileKey L m N ∘ Wanted.inputPairs qs) hoffsets hj] at hr
      exact ⟨y, _, hr, by dsimp only [tileCharge]; omega, yp, yi, yg, ye, ⟨yb, ygeom⟩, yvalues, yf⟩
  exact ⟨y, hr, yp, yb, yg, ye, ygeom, yans, yfr⟩

/-! ### Complete routed box-product execution -/

section

attribute [local wram_arith] memoryEnd resultBase stackBase valueBase recordBase directoryBase
  QueriedProduct.memoryEnd QueriedProduct.stampBase QueriedProduct.scratchBase
  QueriedProduct.outputBase QueriedProduct.groupedBase QueriedProduct.originalBase
  QueriedProduct.codeBase QueriedProduct.offsetBase QueriedProduct.inputEnd timeBound
  frontTime snapshotFrontTime QueriedProduct.routingTimeBound
  QueriedProduct.snapshotTime QueriedProduct.routingFromSnapshotTime

private theorem buffer_order (L m t N Q : ℕ) :
    BandPreparation.memoryEnd L m N ≤ directoryBase L m N Q ∧
    QueriedProduct.snapshotBase L m N Q + QueriedProduct.inputEnd m N Q ≤
      QueriedProduct.groupedBase L m N Q ∧
    QueriedProduct.inputEnd m N Q < QueriedProduct.groupedBase L m N Q ∧
    QueriedProduct.groupedBase L m N Q + Q = QueriedProduct.outputBase L m N Q ∧
    QueriedProduct.outputBase L m N Q + Q ≤ directoryBase L m N Q ∧
    directoryBase L m N Q ≤ valueBase L m t N Q ∧
    valueBase L m t N Q ≤ memoryEnd L m t N Q := by
  wram_omega [QueriedProduct.producers_le_snapshot L m N Q, Nat.zero_le (10 ^ L)]

/-- Remaining source allowance after layout and the original snapshot copy. -/
@[expose] def snapshotTimeBound (L m t : ℕ) {N : ℕ} (qs : List (Fin N × Fin N)) : ℕ :=
  snapshotFrontTime L m N qs.length + BoxTable.geometryTime L m t + 17 +
    ((∑ j ∈ Finset.range (Cslib.Algorithms.MatrixMultiplication.Schonhage.numBands L m N ^ 2),
      BoxProduct.tileCharge L m t qs j) + 2) + (9 * qs.length + 3) +
    (7 * QueriedProduct.inputEnd m N qs.length + 12)

attribute [local wram_arith] snapshotTimeBound

/-- Execute the unchanged product back end from an actually gathered snapshot. -/
theorem exec_fromSnapshot {w L m t N A : ℕ} (hw : 0 < w) (hm : m ≤ L) (ht : t ≤ m) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (original : ℕ → ℕ) (x : Data 160)
    (hsource : ∀ a, 0 < a → a < QueriedProduct.inputEnd m N qs.length → original a =
      (State.init (QueriedProduct.input bits L X Y qs) : State 160).data.mem a)
    (xp : QueriedProduct.Parameters L m N qs.length x)
    (xt : x.regs BoxProduct.Reg.threshold = t)
    (hheader : ∀ a, 0 < a → a < 5 → x.mem a =
      (State.init (QueriedProduct.input bits L X Y qs) : State 160).data.mem a)
    (hsnapshot : ∀ a < QueriedProduct.inputEnd m N qs.length,
      x.mem (QueriedProduct.snapshotBase L m N qs.length + a) = original a)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m t N qs.length)) :
    ∃ y, ExecWithin (w + 2) (programFromSnapshot bits) x y (snapshotTimeBound L m t qs) ∧
      QueriedProduct.Parameters L m N qs.length y ∧ y.regs BoxProduct.Reg.threshold = t ∧
      (∀ i : Fin qs.length, y.mem (QueriedProduct.outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length →
        y.mem a = original a) ∧
      y.mem (QueriedProduct.inputEnd m N qs.length) = t ∧
      (∀ a, BoxProduct.memoryEnd L m t N qs.length ≤ a →
        y.mem a = x.mem a) := by
  obtain ⟨hBand, hSnap, hInput, hGroup, hOut, hDV, hEnd⟩ :=
    BoxProduct.buffer_order L m t N qs.length
  obtain ⟨r, old, hr, rp, rt, rg, re, rv, ro, rs, rf⟩ :=
    exec_frontFromSnapshot hw hm bits X Y qs original x hsource xp xt hheader hsnapshot
      hX hY hbits hmag hfit
  refine WP.exists_execWithin ?_
  unfold programFromSnapshot
  wram_call hr
  wram_call (exec_prepareGeometry r rp rt hfit) with g ⟨gp, gb, gi, gg, gf⟩
  wram_call (exec_evaluateTiles hw hm ht X Y qs old g gp gb gi
      (rg.reframe fun p hp hb => gf p (by omega)) (re.reframe fun p hp => gf p (by omega)) gg
      (fun i => (rv i).1) ro hX hY hmag hfit) with v ⟨vp, vb, vg, _, _, va, vf⟩
  wram_call (QueriedProduct.exec_reconstruct X Y qs old v vp vg (fun i => (rv i).2) va
      (old_fits hfit)) with o ⟨op, oa, oframe⟩
  wram_call (exec_restoreInput o op (by regs_frame) hfit) with y ⟨yp, ym⟩
  refine ⟨by wram_omega, yp, by regs_frame,
    fun i => by
      rw [ym, Function.update_of_ne (by omega), ArrayCopy.copyPrefix_outside (by omega)]
      exact oa i,
    fun a ha => by
      rw [ym, Function.update_of_ne (by omega)]
      have hread := ArrayCopy.copyPrefix_read (mem := o.mem)
        (src := QueriedProduct.snapshotBase L m N qs.length) (dst := 0) ha
      simpa only [Nat.zero_add] using hread.trans
        ((oframe _ (Or.inl (by omega))).trans ((vf _ (by omega) (by omega)).trans
          ((gf _ (by omega)).trans (rs a ha)))),
    by rw [ym, Function.update_self],
    fun a ha => by
      rw [ym, Function.update_of_ne (by omega), ArrayCopy.copyPrefix_outside (by omega),
        oframe _ (Or.inr (by wram_omega)),
        vf _ (by omega) (by omega), gf _ (by omega), rf _ (Or.inr (by omega))]⟩

/-- One fixed native program computes exact original-order signed matrix products from
only original words. Neither routing, encoding, box geometry, execution nor time is supplied. -/
theorem exec {w L m t N A : ℕ} (hw : 0 < w) (hm : m ≤ L) (ht : t ≤ m) (bits : Bool)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 160)
    (hinput : ∀ a, 0 < a → a < QueriedProduct.inputEnd m N qs.length → x.mem a =
      (State.init (QueriedProduct.input bits L X Y qs) : State 160).data.mem a)
    (hthreshold : x.mem (QueriedProduct.inputEnd m N qs.length) = t)
    (hX : ∀ i k, |X i k| ≤ (A : ℤ)) (hY : ∀ k j, |Y k j| ≤ (A : ℤ))
    (hbits : bits = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j))
    (hmag : magnitudeBound L A < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (wordBudget L m t N qs.length)) :
    ∃ y, ExecWithin (w + 2) (program bits) x y (timeBound L m t qs) ∧
      QueriedProduct.Parameters L m N qs.length y ∧ y.regs Reg.threshold = t ∧
      (∀ i : Fin qs.length, y.mem (QueriedProduct.outputBase L m N qs.length + i.val) =
        Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, ¬(QueriedProduct.inputEnd m N qs.length + 1 ≤ a ∧
        a < memoryEnd L m t N qs.length) → y.mem a = x.mem a) := by
  obtain ⟨s, hs, sp, st, ss, sf⟩ := exec_snapshot hm bits X Y qs x hinput hthreshold hfit
  have horder := QueriedProduct.producers_le_snapshot L m N qs.length
  obtain ⟨y, hy, yp, yt, ya, yi, ythreshold, yf⟩ :=
    exec_fromSnapshot hw hm ht bits X Y qs x.mem s hinput sp st
      (fun a ha hb => (sf a (Or.inl (by wram_omega))).trans (hinput a ha (by wram_omega)))
      ss hX hY hbits hmag hfit
  refine ⟨y, ?_, yp, yt, ya, fun a ha => ?_⟩
  · exact match hs, hy with
      | ⟨_, hhs, Cslib.Program.Exec.seq hu (.seq hp (.seq hl hs))⟩,
        ⟨_, hhy, Cslib.Program.Exec.seq (.seq hr hf) ht⟩ =>
        ⟨_, by wram_omega,
          .seq (.seq hu (.seq (.seq hp (.seq hl (.seq hs hr))) hf)) ht⟩
  · rcases lt_trichotomy a (QueriedProduct.inputEnd m N qs.length) with hi | rfl | hi
    · exact yi a hi
    · exact ythreshold.trans hthreshold.symm
    · rw [yf a (by omega)]
      exact sf a (Or.inr (by have := buffer_order L m t N qs.length; omega))

end

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct
