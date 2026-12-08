/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.TrimmedYates
public import CslibFrontier.Algorithms.WordRAM.TrimmedYates.Basic
public import CslibFrontier.Algorithms.WordRAM.TrimmedYates.Regs
public import CslibFrontier.Algorithms.WordRAM.TrimmedYates.Triple
import CslibFrontier.Algorithms.WordRAM.TrimmedYates.Enumeration
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Low-cardinality preprocessing for trimmed Yates on the word RAM

Enumerates `{X ⊆ Fin d | #X ≤ s}` (`genLowSubsets` on `List.finRange d`), computes the three
stage-table families `preFs`, `preGs`, `preHs` via `runTransformTriple` at `cutoff = 0`, allocates
the length-prefixed answer array header, and establishes `QueryInv ... 0` (`preprocessCode`,
`exec_preprocessCode`).

## Main definitions

* `Cslib.Algorithms.WordRAM.TrimmedYates.preprocessCode`: preprocessing code block preceding the
  query loop in `solveFromTries`.

## Main results

* `Cslib.Algorithms.WordRAM.TrimmedYates.solve_total_time_le`: overall instruction budget combining
  `preprocessCode` and `nQ` iterations of `queryStep`.
* `Cslib.Algorithms.WordRAM.TrimmedYates.exec_preprocessCode`: `ExecWithin` specification producing
  the stage tables and initial `QueryInv` state.
-/

public section

namespace Cslib.Algorithms.WordRAM.TrimmedYates

open Finset Cslib.BitString Cslib.WordRAM Cslib.Algorithms.Lean.TrimmedYates

private theorem solveSpace_split {baseFree d s nQ L_low H_pk : ℕ} (hL : lowCount d s = L_low) :
    baseFree + (d + 2 * L_low + tripleSpace d L_low) + 1 + nQ +
      (d + 2 * max 1 H_pk + tripleSpace d (max 1 H_pk)) ≤
      solveSpace baseFree d s nQ H_pk := by
  have ht1 := tripleSpace_le d L_low
  have ht2 := tripleSpace_le d (max 1 H_pk)
  have hhp : max 1 H_pk ≤ H_pk + 1 := by omega
  have hsq : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
  dsimp only [solveSpace]
  rw [hL]
  generalize (d + 1) ^ 2 = sqVal at ht1 ht2 hsq ⊢
  nlinarith

theorem solve_total_time_le {d nQ L_low H_pos : ℕ} (hL : 1 ≤ L_low) (hH : 1 ≤ H_pos) :
    4 + (5 * d + 3 + (3 + (d * (20 * L_low + 12) + 8 +
      (5 + (tripleTime d L_low + (8 + (nQ * (180 * (d + 1) ^ 2 * H_pos + 2) + 2))))))) ≤
      200 * (d + 1) ^ 2 * (L_low + nQ * H_pos) := by
  have hpre := phaseTime_le (d := d) hL
  have hsq_pos : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
  have hq_step : nQ * (180 * (d + 1) ^ 2 * H_pos + 2) ≤
      nQ * (200 * (d + 1) ^ 2 * H_pos) :=
    Nat.mul_le_mul_left nQ (by nlinarith)
  nlinarith

private def preSaveCode : Code .standard numRegs := ram[
  rPreFsBase ← rQFsBase;
  rPreGsBase ← rQGsBase;
  rPreHsBase ← rRootsOut;
  Reg.outPtr ← Reg.free;
  *Reg.outPtr ← Reg.queryCount;
  rPreFree ← Reg.free + rOne;
  rPreFree ← rPreFree + Reg.queryCount;
  rQueryIdx ← #0 ]

private def solvePreStageCode : Code .standard numRegs := ram[
  Reg.entryPtr ← rDomPtr;
  Reg.entryCount ← rDomLen;
  rGenTmp ← rDomLen + rDomLen;
  Reg.free ← rDomPtr + rGenTmp;
  rStageCutoff ← #0 ]

/-- Preprocessing phase of `solveFromTries`: enumerate all subsets of `Fin d` of size at most `s`,
run `runTransformTriple` at `cutoff = 0`, and initialize the output array header and query index. -/
def preprocessCode : Code .standard numRegs :=
  .seq (ram[
    rZero ← #0;
    rOne ← #1;
    rCoordsPtr ← Reg.free;
    Reg.free ← Reg.free + Reg.dim ])
  (.seq initIdentityCoords
    (.seq (ram[
        rCoordsLen ← Reg.dim;
        rMaxCard ← Reg.thresh;
        rDomPtr ← Reg.free ])
      (.seq genLowSubsets
        (.seq solvePreStageCode
          (.seq runTransformTriple preSaveCode)))))

theorem exec_preprocessCode {w d s baseFree rootF rootG qPtr W : ℕ}
    {fnF fnG : ℕ → ℕ} {f g : Finset (Fin d) → ℤ} {Cs : List (Finset (Fin d))}
    (x : Data numRegs)
    (hd : x.regs Reg.dim = d) (hs : x.regs Reg.thresh = s)
    (hfree : x.regs Reg.free = baseFree)
    (htF_reg : x.regs Reg.trieF = rootF) (htG_reg : x.regs Reg.trieG = rootG)
    (hqptr : x.regs Reg.queryPtr = qPtr) (hqcnt : x.regs Reg.queryCount = Cs.length)
    (htrieF : HoldsTrie x.mem baseFree d rootF fnF)
    (htrieG : HoldsTrie x.mem baseFree d rootG fnG)
    (hf_eq : ∀ S : Finset (Fin d), fnF (setMask S) = Signed.encode (f S))
    (hg_eq : ∀ S : Finset (Fin d), fnG (setMask S) = Signed.encode (g S))
    (hf_le : ∀ S, (f S).natAbs ≤ W) (hg_le : ∀ S, (g S).natAbs ≤ W)
    (hfit_space : Fits w (solveSpace baseFree d s Cs.length (highPeak s Cs)))
    (hfit_val : Fits w (valueEnvelope d W)) :
    ∃ s₆ preMem outBase preFs preGs preHs preOutFn,
      ExecWithin w preprocessCode x s₆
        (4 + (5 * d + 3 + (3 + (d * (20 * lowCount d s + 12) + 8 +
          (5 + (tripleTime d (lowCount d s) + 8)))))) ∧
      baseFree < outBase ∧
      outBase + 1 + Cs.length +
        (d + 2 * max 1 (highPeak s Cs) + tripleSpace d (max 1 (highPeak s Cs))) ≤
        solveSpace baseFree d s Cs.length (highPeak s Cs) ∧
      Fits w (outBase + 1 + Cs.length) ∧
      (∀ a < baseFree, preMem a = x.mem a) ∧
      (preFs + d < outBase ∧ preGs + d < outBase ∧ preHs + d < outBase) ∧
      (∀ k ≤ d, ∃ stFn, HoldsTrie preMem outBase d (preMem (preFs + k)) stFn ∧
        ∀ Y : Finset (Fin d), #Y ≤ s →
          stFn (setMask Y) =
            Signed.encode (yatesTransform (1 : ℤ) ((List.finRange d).take k) f Y)) ∧
      (∀ k ≤ d, ∃ stFn, HoldsTrie preMem outBase d (preMem (preGs + k)) stFn ∧
        ∀ Y : Finset (Fin d), #Y ≤ s →
          stFn (setMask Y) =
            Signed.encode (yatesTransform (1 : ℤ) ((List.finRange d).take k) g Y)) ∧
      (∀ k ≤ d, ∃ stFn, HoldsTrie preMem outBase d (preMem (preHs + k)) stFn ∧
        ∀ Y : Finset (Fin d), #Y ≤ s →
          stFn (setMask Y) = Signed.encode (yatesTransform (-1 : ℤ) ((List.finRange d).take k)
            (fun S => subsetZeta f S * subsetZeta g S) Y)) ∧
      HoldsTrie preMem outBase d (preMem (preHs + d)) preOutFn ∧
      (∀ Y : Finset (Fin d), #Y ≤ s →
        preOutFn (setMask Y) = Signed.encode (coveringProduct f g Y)) ∧
      s₆.regs rQueryIdx = 0 ∧
      QueryInv s outBase rootF rootG qPtr preFs preGs preHs f g Cs preMem
        (s₆.regs rQueryIdx) s₆ := by
  have hfit_mask : Fits w (2 ^ d) := mask_fits_of_valueEnvelope hfit_val
  have hfit_d : Fits w d := hfit_mask.of_le Nat.lt_two_pow_self.le
  obtain ⟨L_low, hL_low_def⟩ : ∃ L_low, lowCount d s = L_low := ⟨_, rfl⟩
  have hL_pos : 1 ≤ L_low := hL_low_def ▸ lowCount_pos d s
  have hsp_bound := solveSpace_split (baseFree := baseFree) (nQ := Cs.length)
    (H_pk := highPeak s Cs) hL_low_def
  simp only [exists_and_left]
  refine WP.exists_execWithin ?_
  -- Step 1-2: allocate the coordinate buffer `[baseFree, baseFree + d)` and fill `[0 .. d - 1]`
  wram_exec * [preprocessCode]
  wram_call (exec_initIdentityCoords (coordsPtr := baseFree))
    with s₁ ⟨hs₁_coords, hs₁_fr, hs₁_regs⟩
  -- Step 3: `genLowSubsets` on `List.finRange d` at `baseFree + d`
  wram_exec *
  have hfr_len : (List.finRange d).length = d := List.length_finRange
  have hnd_fr : (List.finRange d).Nodup := List.nodup_finRange d
  have hfit_dom :
      Fits w (baseFree + d + 2 * ∑ j ∈ range (s + 1), (List.finRange d).length.choose j) := by
    rw [hfr_len, ← lowCount, hL_low_def]
    fits
  wram_call (exec_genLowSubsets (domPtr := baseFree + d) (k := s) (List.finRange d))
    [hfr_len] with s₃ ⟨hs₃_dlen, hs₃_dom, hs₃_fr, hs₃_regs⟩
  have hlow_spec := prefixesUpTo_spec s hnd_fr
  have hlow_len : (prefixesUpTo s (List.finRange d)).length = L_low := by
    rw [length_prefixesUpTo s hnd_fr, hfr_len, ← lowCount, hL_low_def]
  generalize prefixesUpTo s (List.finRange d) = lowDom at hs₃_dlen hs₃_dom hlow_spec hlow_len
  have hlow_mem_iff (X : Finset (Fin d)) : X ∈ lowDom ↔ #X ≤ s := by simp [hlow_spec.2]
  -- Step 4: `runTransformTriple` on `lowDom` with cutoff `0`
  have h2L : lowDom.length + lowDom.length = 2 * L_low := by omega
  wram_exec * [solvePreStageCode, h2L]
  have hbelow₄ : ∀ a < baseFree, s₃.mem a = x.mem a := fun a ha =>
    (hs₃_fr a (Or.inl (by omega))).trans (hs₁_fr a (Or.inl ha))
  refine WP.of_spec' (by
    simpa only [exists_and_left] using
      exec_runTransformTriple (free := baseFree + d + 2 * L_low) (cutoff := 0)
        (preFs := s₃.regs rPreFsBase) (preGs := s₃.regs rPreGsBase) (preHs := s₃.regs rPreHsBase)
        (P_low := fun _ => False) (W := W)
        (((((s₃.set Reg.entryPtr (baseFree + d)).set Reg.entryCount lowDom.length).set rGenTmp
          (2 * L_low)).set Reg.free (baseFree + d + 2 * L_low)).set rStageCutoff 0)
        (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
        (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp) (by wram_simp) (by wram_simp)
        (by wram_simp) (by omega) hlow_spec.1 hs₃_dom (by omega)
        (fun X hX _ _ => ⟨fun _ => (hlow_mem_iff _).2 (card_erase_le.trans ((hlow_mem_iff X).1 hX)),
          fun h => (Nat.not_lt_zero _ h).elim⟩)
        ((htrieF.congr_below hbelow₄).mono_bound (by omega))
        ((htrieG.congr_below hbelow₄).mono_bound (by omega)) hf_eq hg_eq hf_le hg_le
        (fun hpos => by omega) hfit_val (by rw [hlow_len]; fits)) ?_
  rintro s₅ he_pre ⟨preFs, hs₅_qFs, preGs, hs₅_qGs, preHs, hs₅_ro, outBase, hs₅_fr,
    hpf_lo, hpf_hi, hpFs_lt, hpGs_lt, hpHs_lt, hpreF_st, hpreG_st, hpreH_st,
    ⟨preOutFn, hpreOut_tr, hpreOut_eq⟩, hs₅_frame, hs₅_regs⟩
  rw [hlow_len] at hpf_hi
  -- Step 5: the answer header at `outBase` and the query-loop state
  wram_exec * [preSaveCode]
  refine ⟨?_,
    s₅.mem, outBase, by omega, by omega, by fits,
    fun a ha => (hs₅_frame a (Or.inl (by omega))).trans (hbelow₄ a ha),
    preFs, preGs, preHs, ⟨hpFs_lt, hpGs_lt, hpHs_lt⟩,
    fun k hk => (hpreF_st k hk).imp fun _ h => ⟨h.1, fun Y hY => h.2 Y ((hlow_mem_iff Y).2 hY)⟩,
    fun k hk => (hpreG_st k hk).imp fun _ h => ⟨h.1, fun Y hY => h.2 Y ((hlow_mem_iff Y).2 hY)⟩,
    fun k hk => (hpreH_st k hk).imp fun _ h => ⟨h.1, fun Y hY => h.2 Y ((hlow_mem_iff Y).2 hY)⟩,
    preOutFn, hpreOut_tr, fun Y hY => hpreOut_eq Y ((hlow_mem_iff Y).2 hY), by wram_simp, ?_⟩
  · rw [hfr_len, ← lowCount, hlow_len, hL_low_def]
    omega
  · dsimp only [QueryInv]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, by simp⟩
    all_goals first | regs_frame | wram_simp

end Cslib.Algorithms.WordRAM.TrimmedYates
