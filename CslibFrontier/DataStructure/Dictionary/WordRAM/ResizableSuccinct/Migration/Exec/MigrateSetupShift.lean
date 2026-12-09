/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec.Witness
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.WramOmega

/-!
# Active-Epoch Migration Arena Growth and Rightward Item Shift (`migrateSetupShiftCode`)

Internal second half of `migrateSetupCode`: grows `[x.frontier, peakF)` with zeroed words, shifts
the compacted old item region rightward to `mOldItemDst` (`copyRightwardProg`), writes the new
epoch header/parameters at `mNewMeta`, and prepares `mHashBase = mNewMeta + 225`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise
open Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
open Cslib.Probability
open scoped BigOperators ENNReal

attribute [local wram_arith] offScratch

/-- Second half of `migrateSetupCode`: grows `[x.frontier, peakF)` with zeroed words, shifts old
items rightward to `mOldItemDst`, writes new header/params at `mNewMeta`, and sets `mHashBase`. -/
noncomputable def migrateSetupShiftCode : RCode .exact rResize :=
  .seq (growZeroCode mK mRes mCur mIdx mZero mOne) <|
  .seq (.op (.copy mFr mPeakFront)) <|
  .seq (RCode.ofCode (wCopyRight.code mFr srcCopyRight tmpCopyRight)) <|
  .seq (.op (.copy mTmpA mNewMeta)) <|
  .seq (RCode.ofCode (wWriteParams.code mFr srcWriteParams tmpWriteParams)) <|
  .seq (.op (.const mCur 225))
       (.op (.exactBin .add mHashBase mNewMeta mCur))

theorem not_readsWidth_migrateSetupShiftCode : ¬migrateSetupShiftCode.ReadsWidth := by
  simp [migrateSetupShiftCode, RCode.ReadsWidth, Op.ReadsWidth, Op.exactBin,
    growZeroCode_not_readsWidth]

theorem migrateSetupShiftCode_exec {U V w N_old n n_init base : ℕ}
    {θ_old : QuotHashSeed U N_old} {s_abs : Dictionary.State U} {x s₈ : RData rResize}
    (hn : 1 ≤ n) (hev : EpochValid U n N_old)
    (hfr : x.frontier = base + compactedEpochWords U V w N_old n)
    (hfit_peak : Fits w (base + migratePeakWords U V w N_old n))
    (hs₈ : MigrateParamsState U V w N_old n n_init base θ_old s_abs x s₈) :
    ∃ (y : RData rResize) (steps_s : ℕ),
      RDemonicExec w (base + migratePeakWords U V w N_old n) migrateSetupShiftCode s₈ steps_s
        (· = y) ∧
      steps_s ≤ (132 * migFactor + 12050) * n ∧
      MigrateSetupState U V w N_old n base θ_old s_abs x y := by
  let N_new := targetCap U n
  let newMeta := base + offCompItems U w N_old
  let offNew := offCompItems U w N_new
  let iwOld := compactedItemWords U V w N_old n
  let iwNew := compactedItemWords U V w N_new n
  let arenaW := migrateArenaWords U V w N_old N_new n
  let arenaB := newMeta + offNew
  let peakF := base + migratePeakWords U V w N_old n
  obtain ⟨hs₈b, hs₈f, habi₈, hbelow₈, hsplit₈, hs₈_base, hs₈_cnt, hs₈_nn, hs₈_nm,
    hs₈_iwo, hs₈_iwn, hs₈_ar, hs₈_pf, hs₈_k, hs₈_oid, hs₈_ohp, hs₈_ocp, hs₈_nhp, hs₈_ncp⟩ := hs₈
  obtain ⟨hw, hU, hV⟩ := rootHeaderValid_bounds hs₈b hsplit₈.root_hdr
  obtain ⟨hn_old, _, hNU_old⟩ := epochValid_iff_capacity_bounds.mp hev
  have hnU : n ≤ U := hn_old.trans hNU_old
  obtain ⟨hN_new_pos, hn_new, hN_new_2n, hNU_new⟩ := targetCap_bounds_of_pos hn hnU
  have hce_old : compactedEpochWords U V w N_old n = offCompItems U w N_old + iwOld := by
    unfold compactedEpochWords; rw [ite_eq_right (by omega)]
  have h225_old : 225 ≤ offCompItems U w N_old := le_offCompItems_225 U w N_old
  have h225_new : 225 ≤ offNew := le_offCompItems_225 U w N_new
  have hpeak_eq : peakF = arenaB + arenaW :=
    base_add_migratePeakWords base U V w N_old n
  have hfit_ar : Fits w (newMeta + offNew + arenaW) := hpeak_eq ▸ hfit_peak
  have hiwo_le_aw : iwOld ≤ arenaW := (le_max_left _ _).trans (Nat.le_add_right _ 6)
  have hfr_le_peak : x.frontier ≤ peakF := by wram_omega [hfr, hce_old, hpeak_eq]
  -- 7. `growZeroCode` + `mFr := mPeakFront`
  obtain ⟨hex_gz, hs₉b, -, hs₉f, hf₉⟩ :=
    exec_growZero (peakF - x.frontier) hs₈b (by fits) hs₈_k
      (by rw [hs₈f, Nat.add_sub_of_le hfr_le_peak]) le_rfl hfit_peak
  set s₉ := growZeroPost mK mRes mCur mIdx mZero mOne s₈
  obtain ⟨hex_fr10, hs₁₀b⟩ := RDemonicExec.copy_bdd mFr mPeakFront peakF hs₉b hs₉f.le
    ((hf₉ _ rfl).trans hs₈_pf)
  set s₁₀ := s₉.set mFr peakF
  have hf_8_10 : MigFrame _ s₈ s₁₀ := hf₉.set_right
  -- 8. `wCopyRight` shifting `[newMeta, newMeta + iwOld)` to `[oldItemDst, oldItemDst + iwOld)`
  let oldItemDst := arenaB + (arenaW - iwOld)
  have hdst_end : oldItemDst + iwOld = arenaB + arenaW := by
    dsimp only [oldItemDst]; rw [Nat.add_assoc, Nat.sub_add_cancel hiwo_le_aw]
  have hin_cr : s₁₀.regs ∘ srcCopyRight = WordEncoding.encode ((newMeta, oldItemDst), iwOld) :=
    (regs_pairSrc
      (regs_pairSrc (regs_reg1_eq mNewMeta ((hf_8_10 _ rfl).trans hs₈_nm))
        (regs_reg1_eq mOldItemDst ((hf_8_10 _ rfl).trans hs₈_oid)))
      (regs_reg1_eq mIwOld ((hf_8_10 _ rfl).trans hs₈_iwo))).eq
  obtain ⟨hpre_cr, hv_cr, hc_cr, hfr_cr, hcp_cr, hout_cr⟩ :=
    copyRightwardProg_spec (w := w) (srcBase := newMeta) (dstBase := oldItemDst) (len := iwOld)
      (s₀ := ⟨s₈.mem, peakF⟩) (fun a _ => hs₈b.mem_fits a) (by wram_omega)
      (by change oldItemDst + iwOld ≤ peakF; rw [hdst_end, hpeak_eq]) (by fits)
  obtain ⟨s₁₁, hex_cr, hs₁₁b, hs₁₁f, hs₁₁_fr, hs₁₁_mem, -, -, hf₁₁⟩ :=
    execWitness_mig wCopyRight factor_wCopyRight_le srcCopyRight ![] (fun i => Fin.elim0 i)
      tmpCopyRight_inj srcCopyRight_ne_tmp tmpCopyRight_ne_mFr srcCopyRight_ne_mFr
      ((newMeta, oldItemDst), iwOld) hs₁₀b le_rfl hs₉f (by simp [s₁₀, RData.set, peakF])
      hin_cr hpre_cr hv_cr hfr_cr
  have hf_8_11 := hf_8_10.trans hf₁₁
  -- 9. `mTmpA := mNewMeta; wWriteParams` #2 at `dstMetaBase = newMeta`
  obtain ⟨hex_cp12, hs₁₂b⟩ := RDemonicExec.copy_bdd mTmpA mNewMeta newMeta hs₁₁b hs₁₁f.le
    ((hf_8_11 _ rfl).trans hs₈_nm)
  set s₁₂ := s₁₁.set mTmpA newMeta
  have hf_8_12 : MigFrame _ s₈ s₁₂ := hf_8_11.set_right
  have hnm_le_oid : newMeta ≤ oldItemDst := by wram_omega
  have hhdr₁₁ : RootHeaderValid U V w N_old n n_init base s₁₁.mem :=
    rootHeaderValid_congr hsplit₈.root_hdr fun a ha => by
      rw [hs₁₁_mem]
      exact hout_cr a (fun h => by omega)
  obtain ⟨s₁₃, hex_wp2, hs₁₃b, hs₁₃f, hs₁₃_fr, hs₁₃_off, hhdr_wp2, hpar_wp2, hframe_wp2, hf₁₃⟩ :=
    exec_wWriteParams newMeta hs₁₂b le_rfl hs₁₁f (by simp [s₁₂, RData.set, hs₁₁_fr])
      hw hN_new_pos hNU_new hV (by fits [hsplit₈.root_hdr.fits_U]) hhdr₁₁
      (by wram_omega [hpeak_eq]) (by wram_omega [hpeak_eq])
      (show Fits w (newMeta + offNew) by fits) ((hf_8_12 _ rfl).trans hs₈_base)
      (by simp [s₁₂, RData.set])
      ((hf_8_12 _ rfl).trans hs₈_nn) ((hf_8_12 _ rfl).trans hs₈_cnt)
  have hf_8_13 := hf_8_12.trans hf₁₃
  -- 10. `mCur := 225; mHashBase := mNewMeta + mCur`
  obtain ⟨hex_c225, hs₁₄b⟩ := RDemonicExec.const_bdd mCur 225 hs₁₃b hs₁₃f.le (by fits)
  set s₁₄ := s₁₃.set mCur 225
  obtain ⟨hex_hb, hyb⟩ := RDemonicExec.add_bdd mHashBase mNewMeta mCur (newMeta + epochHdrWords)
    hs₁₄b hs₁₃f.le
    (by simp [s₁₄, RData.set, (hf_8_13 _ rfl).trans hs₈_nm, epochHdrWords, newMeta])
    (show Fits w (newMeta + 225) by fits)
  set y := s₁₄.set mHashBase (newMeta + epochHdrWords)
  have hf_8_y : MigFrame _ s₈ y := hf_8_13.set_right.set_right
  have hs₁₂_mem : s₁₂.mem = ((Memory.spec 0).clientState ⟨s₈.mem, peakF⟩
      (copyRightwardProg ((newMeta, oldItemDst), iwOld))).mem := hs₁₁_mem
  have hold_lt_nm : ∀ a < newMeta, y.mem a = s₈.mem a := fun a ha => by
    change s₁₃.mem a = s₈.mem a
    rw [hframe_wp2 a (fun h => ha.not_ge h.1), hs₁₂_mem]
    exact hout_cr a (fun h => ha.not_ge (hnm_le_oid.trans h.1))
  have hold_item_eq : ∀ j < iwOld, y.mem (oldItemDst + j) = s₈.mem (newMeta + j) := fun j hj => by
    change s₁₃.mem (oldItemDst + j) = s₈.mem (newMeta + j)
    rw [hframe_wp2 (oldItemDst + j) (fun h => by wram_omega), hs₁₂_mem]
    exact hcp_cr j hj
  have hrep_old_y := epochHashRep_congr hsplit₈.hash_rep (mem' := y.mem) fun a _ hhi =>
    hold_lt_nm a <| hhi.trans_le (Nat.add_le_add_left (offCompLM_le_offCompItems U w N_old) base)
  obtain ⟨s_fix_old, hinv_old, htot_old, hcpl_old⟩ := hsplit₈.coupled
  obtain ⟨hcpl_old_y, hgm_old_y⟩ := fixedCoupled_of_shift (s₀ := ⟨s₈.mem, s₈.frontier⟩)
    (s₁ := ⟨y.mem, y.frontier⟩) (dstItemBase := oldItemDst) hw hcpl_old htot_old
    (fun a ha => hold_lt_nm a ha.2) hold_item_eq
  have hpeak_lin := migratePeakWords_le_linear (V := V) hw hsplit₈.root_hdr.fits_U hV hn hev
  have hiwo_lin := compactedItemWords_le_linear (U := U) (V := V) (w := w) (N := N_old) (n := n)
    hw hU.le hV
  have hc_gz : 5 * (peakF - x.frontier) + 6 ≤ 7570 * n + 4436 := by
    have hsub : peakF - x.frontier ≤ migratePeakWords U V w N_old n := by
      rw [hfr]; dsimp only [peakF]
      rw [Nat.add_sub_add_left]; exact Nat.sub_le _ _
    clear * - hsub hpeak_lin; omega
  refine ⟨y, _,
    (hex_gz.mono hc_gz (fun _ h => h)).seq_eq (hex_fr10.seq_eq
      ((hex_cr.mono (Nat.mul_le_mul_left migFactor
          (by change memoryCost _ ⟨s₈.mem, peakF⟩ + 1 ≤ 4 * n + 5
              change memoryCost _ ⟨s₈.mem, peakF⟩ ≤
                2 * compactedItemWords U V w N_old n + 0 at hc_cr
              clear * - hc_cr hiwo_lin; omega))
        (fun _ h => h)).seq_eq (hex_cp12.seq_eq
        ((hex_wp2.mono (Nat.mul_le_mul_left migFactor
            (by clear * - hN_new_2n; omega : 11 * N_new + 101 ≤ 22 * n + 101))
          (fun _ h => h)).seq_eq (hex_c225.seq_eq hex_hb))))),
    ?_, ⟨hyb, hs₁₃f,
    abiPreserved_trans habi₈ (hf_8_y.abi rfl),
    fun addr haddr =>
      (hold_lt_nm addr (haddr.trans_le (Nat.le_add_right _ _))).trans (hbelow₈ addr haddr),
    hhdr_wp2, hpar_wp2, hrep_old_y,
    ⟨s_fix_old, hinv_old, (congrArg (totalSlots N_old) hgm_old_y).trans htot_old, hcpl_old_y⟩,
    (hf_8_y _ rfl).trans hs₈_base, (hf_8_y _ rfl).trans hs₈_cnt,
    by simp [y, s₁₄, RData.set, hs₁₃_fr], (hf_8_y _ rfl).trans hs₈_nm,
    by simp [y, s₁₄, RData.set, hs₁₃_off], (hf_8_y _ rfl).trans hs₈_iwn,
    (hf_8_y _ rfl).trans hs₈_ar, (hf_8_y _ rfl).trans hs₈_pf, (hf_8_y _ rfl).trans hs₈_oid,
    by simp [y, RData.set, newMeta],
    fun i => (hf_8_y.oldHp rfl i).trans (hs₈_ohp i),
    fun i => (hf_8_y.oldCp rfl i).trans (hs₈_ocp i),
    fun i => (hf_8_y.newHp rfl i).trans (hs₈_nhp i),
    fun i => (hf_8_y.newCp rfl i).trans (hs₈_ncp i)⟩⟩
  have hmn := Nat.le_mul_of_pos_right migFactor hn
  have hf1 := one_le_migFactor
  clear * - hn hmn hf1
  simp only [mul_add, add_mul, mul_assoc, Nat.mul_left_comm migFactor]
  omega


end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
