/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Arguments
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct.Charges
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Magnitude
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# One actual routed tile against shared box geometry

The real saved offsets determine the query span. Its typed codes, inner-coordinate count,
source encodings and original matrix coordinates are recovered from the existing native
producer contracts. One retained table, sparse batch and actual answer copy are charged.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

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
  have hDV : D0 + (m - t + 1) * 10 ^ L ≤ V := by
    dsimp only [D0, V]; unfold valueBase recordBase; omega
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
  have f1 : Fits (w + 2) 1 := hfit.of_le (by unfold wordBudget; omega)
  have fO : Fits (w + 2) (O + (b - a)) := allocated_fits hfit (by unfold memoryEnd; omega)
  have fG : Fits (w + 2) (G + a + (b - a)) := allocated_fits hfit (by unfold memoryEnd; omega)
  wram_call (QueriedProduct.exec_copyCall _ ..) framed [ard, arlen] with v μ ⟨dm, -⟩
  have fnext : Fits (w + 2) (j + 1) := index_fits hfit hj
  wram_exec [ari, arp.one, fnext]
  have hO : V + K + 5 * BoxQuery.stackCapacity L = O := rfl
  have frame (p : ℕ) (ho : ¬(G + a ≤ p ∧ p < G + b))
      (hf : ¬(V ≤ p ∧ p < memoryEnd L m t N qs.length)) : μ p = x.mem p := by
    unfold memoryEnd at hf
    rw [dm, ArrayCopy.copyPrefix_outside (by omega), qf p (by omega), Data.extend_mem,
      zf p (by omega), arm]
  simp only [Data.set_mem, Data.havoc_mem]
  refine ⟨?_, by regs_frame, by regs_frame, by wram_simp, ?_, ?_, ?_, ?_,
    fun p ho hf => frame p ho (by omega)⟩
  · rw [BoxTable.count_eligible_eq_card_boxes]
    dsimp only [a, b]
    simp only [Nat.mul_add]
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

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxProduct
