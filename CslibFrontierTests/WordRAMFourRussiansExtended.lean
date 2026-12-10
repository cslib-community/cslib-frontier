/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.FourRussians.Lowering
import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses

/-!
# Concrete Lowering and `FullWordFriendly` Client Tests

Exercises `LookupTableFriendly.toLookupTableCompatible`, `MixedOpFamily.exists_lowering`,
`FullWordFriendly`, and `MixedOpFamily.exists_lowering_widthOne` (in the `Lf = w` width-1 regime
for the non-constant operation `idBitOp`) by building concrete `StorageBackend.wordAligned` table
banks, checking the table-size bounds, and executing `L.emitOp` via `L.execBounded` to recover
exact bit-op outputs.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansExtended

open Cslib.WordRAM Cslib.WordRAM.FourRussians

private def sampleMixedFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 1
  compat := ![countZerosBitOp]
  friendly := ![popcountBitOp]
  compat_ok i := by
    fin_cases i
    exact countZerosBitOp_lookupTableCompatible
  friendly_ok j := by
    fin_cases j
    exact popcountBitOp_nonAdaptiveFriendly.toLookupTableFriendly

example :
    (sampleMixedFamily.toBasis .standard (some 4) (some 4)).interp 16
        (.inr ⟨0, by simp [sampleMixedFamily]⟩) ![4, 13] =
      some 1 ∧
      (sampleMixedFamily.toBasis .standard (some 4) (some 4)).interp 16
        (.inr ⟨1, by simp [sampleMixedFamily]⟩) ![4, 13] =
      some 3 := by
  simp only [sampleMixedFamily, MixedOpFamily.toBasis, extendBitOps]
  decide

private def idBitOp : BitOp := fun _ x => x.val

private theorem idBitOp_fullWordFriendly : FullWordFriendly idBitOp := by
  refine ⟨0, Fin.elim0, fun i => i.elim0, fun _ _ => ?_⟩
  refine ⟨0, 1, 0, 3, 0, 1, 2, .op (.copy 2 1), by decide, trivial,
    by simp [Code.ReadsWidth, Op.ReadsWidth], fun L w x d _ _ _ hX => ?_⟩
  dsimp only [capBitOps, Cslib.Program.Code.map]
  exact ⟨d.set 2 x.val, hX ▸ ExecWithin.copy,
    by simp only [Data.set, Function.update_self, idBitOp]⟩

private def idMixedFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 1
  compat := ![countZerosBitOp]
  friendly := ![idBitOp]
  compat_ok i := by
    fin_cases i
    exact countZerosBitOp_lookupTableCompatible
  friendly_ok j := by
    fin_cases j
    exact idBitOp_fullWordFriendly.toLookupTableFriendly

private noncomputable def bankOffset {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) (Lc Lf : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => bankOffset L Lc Lf t +
      if h : t < L.qTab then 2 ^ (L.subCap Lc Lf ⟨t, h⟩ + 1) else 0

private theorem bankOffset_mono {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) (Lc Lf : ℕ) :
    ∀ {i j : ℕ}, i ≤ j → bankOffset L Lc Lf i ≤ bankOffset L Lc Lf j
  | _, 0, hij => by
    obtain rfl : _ = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | i, j + 1, hij => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (bankOffset_mono L Lc Lf (Nat.lt_succ_iff.mp hlt)).trans (Nat.le_add_right _ _)

private theorem bankOffset_le_mul_two_pow {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf B : ℕ}
    (hB : ∀ t, L.subCap Lc Lf t + 1 ≤ B) :
    ∀ n, n ≤ L.qTab → bankOffset L Lc Lf n ≤ n * 2 ^ B
  | 0, _ => by simp [bankOffset]
  | n + 1, hn => by
    have hlt : n < L.qTab := hn
    have hstep : 2 ^ (L.subCap Lc Lf ⟨n, hlt⟩ + 1) ≤ 2 ^ B :=
      Nat.pow_le_pow_right two_pos (hB ⟨n, hlt⟩)
    have hprev := bankOffset_le_mul_two_pow L hB n hlt.le
    calc
      bankOffset L Lc Lf (n + 1) = bankOffset L Lc Lf n + 2 ^ (L.subCap Lc Lf ⟨n, hlt⟩ + 1) := by
        simp [bankOffset, hlt]
      _ ≤ n * 2 ^ B + 2 ^ B := Nat.add_le_add hprev hstep
      _ = (n + 1) * 2 ^ B := by ring

private theorem bankOffset_lt_two_pow {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf w : ℕ} (hw : 1 ≤ w)
    (hcw : ∀ t, L.cMax * (L.subCap Lc Lf t + 1) < w) (hw_q : 2 * L.qTab ≤ w) :
    Fits w (bankOffset L Lc Lf L.qTab) := by
  have hc2 := L.two_le_cMax
  have hB : ∀ t, L.subCap Lc Lf t + 1 ≤ (w - 1) / 2 := fun t => by
    have h2 : 2 * (L.subCap Lc Lf t + 1) ≤ w - 1 := by
      have := (Nat.mul_le_mul_right _ hc2).trans_lt (hcw t)
      omega
    omega
  have hsum := bankOffset_le_mul_two_pow L hB L.qTab le_rfl
  have hpow : L.qTab + (w - 1) / 2 < w := by omega
  calc
    bankOffset L Lc Lf L.qTab ≤ L.qTab * 2 ^ ((w - 1) / 2) := hsum
    _ < 2 ^ L.qTab * 2 ^ ((w - 1) / 2) :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ = 2 ^ (L.qTab + (w - 1) / 2) := (pow_add 2 _ _).symm
    _ < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two hpow

private theorem bankOffset_unique {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf a : ℕ} {t₁ t₂ : Fin L.qTab}
    (h1 : bankOffset L Lc Lf t₁.val < a ∧ a < bankOffset L Lc Lf (t₁.val + 1))
    (h2 : bankOffset L Lc Lf t₂.val < a ∧ a < bankOffset L Lc Lf (t₂.val + 1)) : t₁ = t₂ := by
  by_contra hne
  rcases Nat.lt_trichotomy t₁.val t₂.val with hlt | heq | hgt
  · have := bankOffset_mono L Lc Lf (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_eq_add_one] at this
    omega
  · exact hne (Fin.ext heq)
  · have := bankOffset_mono L Lc Lf (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_eq_add_one] at this
    omega

private noncomputable def bankMem {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) (Lc Lf a : ℕ) : ℕ :=
  if h : ∃ t : Fin L.qTab,
      bankOffset L Lc Lf t.val < a ∧ a < bankOffset L Lc Lf (t.val + 1) then
    let t := Classical.choose h
    let idx := a - bankOffset L Lc Lf t.val
    let k := Nat.log 2 idx
    let xv := idx - 2 ^ k
    if hk : xv < 2 ^ k then L.subOps t k ⟨xv, hk⟩ else 0
  else 0

private theorem bankMem_read_eq {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf : ℕ}
    (t : Fin L.qTab) {k : ℕ} (hk : k ≤ L.subCap Lc Lf t) (x : Fin (2 ^ k)) :
    bankMem L Lc Lf (bankOffset L Lc Lf t.val + prefixIndex k x.val) = L.subOps t k x := by
  let a := bankOffset L Lc Lf t.val + prefixIndex k x.val
  have h1 : 1 ≤ prefixIndex k x.val :=
    Nat.le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)
  have hlt_sub : prefixIndex k x.val < 2 ^ (L.subCap Lc Lf t + 1) := prefixIndex_lt hk x.isLt
  have hstep : bankOffset L Lc Lf (t.val + 1) =
      bankOffset L Lc Lf t.val + 2 ^ (L.subCap Lc Lf t + 1) := by
    simp [bankOffset, t.isLt]
  change bankMem L Lc Lf a = L.subOps t k x
  dsimp only [bankMem]
  split_ifs with hex hk_lt
  · have hch : Classical.choose hex = t :=
      bankOffset_unique L (Classical.choose_spec hex) ⟨by omega, by omega⟩
    have hidx : a - bankOffset L Lc Lf t.val = 2 ^ k + x.val := by
      simp [a, prefixIndex]
    have hlog : Nat.log 2 (2 ^ k + x.val) = k :=
      (Nat.log_eq_iff (Or.inr (by omega))).mpr ⟨by omega, by rw [pow_succ']; omega⟩
    have hxv : 2 ^ k + x.val - 2 ^ k = x.val := Nat.add_sub_cancel_left _ _
    have hres : ∀ (t' : Fin L.qTab) (_ : t' = t) (k' : ℕ) (_ : k' = k) (xv' : ℕ)
        (_ : xv' = x.val) (hfin : xv' < 2 ^ k'), L.subOps t' k' ⟨xv', hfin⟩ = L.subOps t k x := by
      rintro _ rfl _ rfl _ rfl _
      rfl
    exact hres _ hch _ (by rw [hch, hidx, hlog]) _ (by rw [hch, hidx, hlog, hxv]) _
  · have hch : Classical.choose hex = t :=
      bankOffset_unique L (Classical.choose_spec hex) ⟨by omega, by omega⟩
    have hidx : a - bankOffset L Lc Lf t.val = 2 ^ k + x.val := by
      simp [a, prefixIndex]
    have hlog : Nat.log 2 (2 ^ k + x.val) = k :=
      (Nat.log_eq_iff (Or.inr (by omega))).mpr ⟨by omega, by rw [pow_succ']; omega⟩
    rw [hch, hidx, hlog, Nat.add_sub_cancel_left] at hk_lt
    exact (hk_lt x.isLt).elim
  · exact (hex ⟨t, by omega, by omega⟩).elim

private theorem bankMem_bounded {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf w : ℕ}
    (hcw : ∀ t, L.cMax * (L.subCap Lc Lf t + 1) < w) (a : ℕ) : Fits w (bankMem L Lc Lf a) := by
  dsimp only [bankMem]
  split_ifs with h hk
  · set t := Classical.choose h
    have ht : bankOffset L Lc Lf t.val < a ∧ a < bankOffset L Lc Lf (t.val + 1) :=
      Classical.choose_spec h
    have hstep : bankOffset L Lc Lf (t.val + 1) =
        bankOffset L Lc Lf t.val + 2 ^ (L.subCap Lc Lf t + 1) := by
      simp [bankOffset, t.isLt]
    have hidx_pos : a - bankOffset L Lc Lf t.val ≠ 0 := by omega
    have h2k_lt : 2 ^ Nat.log 2 (a - bankOffset L Lc Lf t.val) < 2 ^ (L.subCap Lc Lf t + 1) :=
      lt_of_le_of_lt (Nat.pow_log_le_self 2 hidx_pos) (by omega)
    have hk_le : Nat.log 2 (a - bankOffset L Lc Lf t.val) ≤ L.subCap Lc Lf t :=
      Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp h2k_lt)
    have hc_lt : L.cMax * (Nat.log 2 (a - bankOffset L Lc Lf t.val) + 1) < w :=
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk_le)).trans_lt (hcw t)
    exact ((L.subOps_compatible t).output_lt _ _).trans (Nat.pow_lt_pow_right Nat.one_lt_two hc_lt)
  · exact fits_zero w
  · exact fits_zero w

private noncomputable def mkBank {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) (Lc Lf w : ℕ) :
    TableBank StorageBackend.wordAligned L.qTab where
  layouts t := ⟨bankOffset L Lc Lf t.val, 2 ^ (L.subCap Lc Lf t + 1), w, w⟩
  caps := L.subCap Lc Lf
  ops := L.subOps
  tableEnd := bankOffset L Lc Lf L.qTab

private theorem mkBank_ok {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf w : ℕ} (hw : 1 ≤ w)
    (hcw : ∀ t, L.cMax * (L.subCap Lc Lf t + 1) < w) (hw_q : 2 * L.qTab ≤ w) :
    (mkBank L Lc Lf w).Ok w := by
  refine ⟨bankOffset_lt_two_pow L hw hcw hw_q, fun t => ?_⟩
  have hc2 := L.two_le_cMax
  have hcap_lt : L.subCap Lc Lf t + 1 < w := (Nat.le_mul_of_pos_left _ (by omega)).trans_lt (hcw t)
  have hstep : bankOffset L Lc Lf t.val + 2 ^ (L.subCap Lc Lf t + 1) ≤
      bankOffset L Lc Lf L.qTab := by
    simpa [bankOffset, t.isLt] using bankOffset_mono L Lc Lf t.isLt
  refine ⟨rfl, ?_, rfl, hcap_lt⟩
  rw [StorageBackend.wordAligned_ok]
  exact ⟨hw, le_rfl, hstep⟩

private theorem mkBank_rep {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) (Lc Lf w : ℕ) :
    (mkBank L Lc Lf w).Rep (bankMem L Lc Lf) := fun t k x hk => by
  rw [StorageBackend.wordAligned_read]
  exact bankMem_read_eq L t hk x

private theorem exec_mixed_client {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf w v : ℕ}
    (i : Fin (F.qCompat + F.qFriendly)) (k : ℕ) (x : Fin (2 ^ k))
    (haw : max (L.aMax * Lf) L.w₀ ≤ w) (hcw : L.cMax * (Lc + 1) < w) (hw_q : 2 * L.qTab ≤ w)
    (hkf : Fits w k) (hxf : Fits w x.val)
    (hi : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![k, x.val] = some v) :
    let N := (4 * L.qTab + 1) + (3 + L.nScr)
    let bank := mkBank L Lc Lf w
    let env : Fin (4 * L.qTab + 1) → Fin N := fun u => Fin.castAdd (3 + L.nScr) u
    let rk : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 0)
    let rx : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 1)
    let dst : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 2)
    let scr : Fin L.nScr → Fin N := fun j => Fin.natAdd (4 * L.qTab + 1) (Fin.natAdd 3 j)
    let d : Data N :=
      { regs := Fin.addCases bank.env (Fin.addCases ![k, x.val, 0] (fun _ => 0))
        mem := bankMem L Lc Lf }
    ∃ y, ExecBounded w bank.tableEnd (L.emitOp env i rk rx dst scr) d y L.K ∧
      y.mem = d.mem ∧ y.regs dst = v := by
  intro N bank env rk rx dst scr d
  have hsub_lt : ∀ t, L.cMax * (L.subCap Lc Lf t + 1) < w := fun t =>
    L.cMax_subCap_lt Lc Lf w t haw hcw
  have hw1 : 1 ≤ w := L.one_le_rSplit.trans (L.rSplit_lt_w₀.le.trans ((le_max_right _ _).trans haw))
  have hok := mkBank_ok L hw1 hsub_lt hw_q
  have hscr : Function.Injective scr := fun _ _ h =>
    Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ h)
  have hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u := fun j => by
    refine ⟨Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_,
        fun u => Fin.ne_of_val_ne ?_⟩
    · simp only [scr, rk, Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero]
      omega
    · simp only [scr, rx, Fin.val_natAdd, Fin.val_castAdd, Fin.val_one]
      omega
    · simp only [scr, dst, Fin.val_natAdd, Fin.val_castAdd]
      omega
    · have hu := u.isLt
      simp only [scr, env, Fin.val_natAdd, Fin.val_castAdd]
      omega
  have hd : d.Bounded w := ⟨fun reg => by
    dsimp only [d]
    by_cases h1 : reg.val < 4 * L.qTab + 1
    · rw [show reg = Fin.castAdd (3 + L.nScr) ⟨reg.val, h1⟩ from Fin.ext rfl,
        Fin.addCases_left]
      exact bank.env_bounded hok _
    · let v : Fin (3 + L.nScr) := ⟨reg.val - (4 * L.qTab + 1), by omega⟩
      rw [show reg = Fin.natAdd (4 * L.qTab + 1) v from Fin.ext (by simp [v]; omega),
        Fin.addCases_right]
      by_cases h2 : v.val < 3
      · rcases (by omega : v.val = 0 ∨ v.val = 1 ∨ v.val = 2) with hv | hv | hv
        · rw [show v = Fin.castAdd L.nScr 0 from Fin.ext hv, Fin.addCases_left]
          exact hkf
        · rw [show v = Fin.castAdd L.nScr 1 from Fin.ext hv, Fin.addCases_left]
          exact hxf
        · rw [show v = Fin.castAdd L.nScr 2 from Fin.ext hv, Fin.addCases_left]
          exact fits_zero w
      · rw [show v = Fin.natAdd 3 ⟨v.val - 3, by omega⟩ from Fin.ext (by simp; omega),
          Fin.addCases_right]
        exact fits_zero w, bankMem_bounded L hsub_lt⟩
  have henv : d.regs ∘ env = bank.env := funext fun u => by
    dsimp only [d, env, Function.comp_apply]
    rw [Fin.addCases_left]
  have hrk : d.regs rk = k := by
    dsimp only [d, rk]
    rw [Fin.addCases_right, Fin.addCases_left]
    rfl
  have hrx : d.regs rx = x.val := by
    dsimp only [d, rx]
    rw [Fin.addCases_right, Fin.addCases_left]
    rfl
  obtain ⟨y, hy, hym, hyd, _⟩ := L.execBounded bank env i rk rx dst scr d v rfl rfl hok
    (mkBank_rep L Lc Lf w) haw hscr hdis hd henv (by simpa only [hrk, hrx] using hi)
  exact ⟨y, hy, hym, hyd⟩

example :
    ∃ (c r : ℕ) (p : Program .standard r) (t : ℕ),
      2 ≤ c ∧ t ≤ 2 ^ (c * 3) ∧ Executes (c * 3) p (.init [2, 3]) 2 t := by
  obtain ⟨c, hc2, r, p, _, hrun⟩ :=
    popcountBitOp_nonAdaptiveFriendly.toLookupTableFriendly.toLookupTableCompatible
  obtain ⟨t, ht, hex⟩ := hrun 2 ⟨3, by decide⟩
  have hpop : popcountBitOp 2 ⟨3, by decide⟩ = 2 := by
    simp only [popcountBitOp]
    decide
  exact ⟨c, r, p, t, hc2, ht, hpop ▸ hex⟩

example :
    let L := Classical.choice (sampleMixedFamily.exists_lowering StorageBackend.wordAligned
      (by norm_num : (0 : ℝ) < 1 / 2))
    let w := max (4 * L.aMax) (max L.w₀ (max (L.cMax * 3 + 1) (2 * L.qTab)))
    let bank := mkBank L 2 4 w
    let N := (4 * L.qTab + 1) + (3 + L.nScr)
    let env : Fin (4 * L.qTab + 1) → Fin N := fun u => Fin.castAdd (3 + L.nScr) u
    let rk : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 0)
    let rx : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 1)
    let dst : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 2)
    let scr : Fin L.nScr → Fin N := fun j => Fin.natAdd (4 * L.qTab + 1) (Fin.natAdd 3 j)
    let d : Data N :=
      { regs := Fin.addCases bank.env (Fin.addCases ![2, 3, 0] (fun _ => 0))
        mem := bankMem L 2 4 }
    (∃ C : ℕ, ((∑ t : Fin L.qTab,
        2 ^ (L.subCap 2 4 t + 1) * 2 ^ (L.cMax * (L.subCap 2 4 t + 1)) : ℕ) : ℝ) ≤
        (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * 2) + (2 : ℝ) ^ ((1 / 2 : ℝ) * 4))) ∧
      (∃ y₀, ExecBounded w bank.tableEnd (L.emitOp env ⟨0, by decide⟩ rk rx dst scr) d y₀ L.K ∧
        y₀.mem = d.mem ∧ y₀.regs dst = 0) ∧
      (∃ y₁, ExecBounded w bank.tableEnd (L.emitOp env ⟨1, by decide⟩ rk rx dst scr) d y₁ L.K ∧
        y₁.mem = d.mem ∧ y₁.regs dst = 2) := by
  intro L w bank N env rk rx dst scr d
  have haw : max (L.aMax * 4) L.w₀ ≤ w :=
    max_le (Nat.mul_comm L.aMax 4 ▸ le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hcw : L.cMax * (2 + 1) < w := by
    have : L.cMax * 3 + 1 ≤ w :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  have hw_q : 2 * L.qTab ≤ w :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2w : 2 < w := by nlinarith [L.two_le_cMax, hcw]
  have hkf : Fits w 2 := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right Nat.one_lt_two h2w)
  have hxf : Fits w 3 := (by decide : 3 < 2 ^ 2).trans (Nat.pow_lt_pow_right Nat.one_lt_two h2w)
  have hi0 : (sampleMixedFamily.toBasis .standard (some 2) (some 4)).interp w
      (.inr ⟨0, by decide⟩) ![2, 3] = some 0 := by
    simp only [sampleMixedFamily, MixedOpFamily.toBasis, extendBitOps]
    decide
  have hi1 : (sampleMixedFamily.toBasis .standard (some 2) (some 4)).interp w
      (.inr ⟨1, by decide⟩) ![2, 3] = some 2 := by
    simp only [sampleMixedFamily, MixedOpFamily.toBasis, extendBitOps]
    decide
  exact ⟨⟨L.size_bound.choose, L.size_bound.choose_spec 2 4⟩,
    exec_mixed_client L ⟨0, by decide⟩ 2 ⟨3, by decide⟩ haw hcw hw_q hkf hxf hi0,
    exec_mixed_client L ⟨1, by decide⟩ 2 ⟨3, by decide⟩ haw hcw hw_q hkf hxf hi1⟩

example :
    have hfull : ∀ j : Fin 1, FullWordFriendly (idMixedFamily.friendly j) := fun j => by
      fin_cases j
      exact idBitOp_fullWordFriendly
    let L := (idMixedFamily.exists_lowering_widthOne StorageBackend.wordAligned hfull
      (by norm_num : (0 : ℝ) < 1 / 2)).choose
    let w := max 4 (max L.w₀ (max (L.cMax + 1) (2 * L.qTab)))
    let bank := mkBank L 0 w w
    let N := (4 * L.qTab + 1) + (3 + L.nScr)
    let env : Fin (4 * L.qTab + 1) → Fin N := fun u => Fin.castAdd (3 + L.nScr) u
    let rk : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 0)
    let rx : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 1)
    let dst : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 2)
    let scr : Fin L.nScr → Fin N := fun j => Fin.natAdd (4 * L.qTab + 1) (Fin.natAdd 3 j)
    let d13 : Data N :=
      { regs := Fin.addCases bank.env (Fin.addCases ![w, 13, 0] (fun _ => 0))
        mem := bankMem L 0 w }
    let d5 : Data N :=
      { regs := Fin.addCases bank.env (Fin.addCases ![w, 5, 0] (fun _ => 0))
        mem := bankMem L 0 w }
    L.aMax = 1 ∧ max w L.w₀ ≤ w ∧
      (∃ C : ℕ, ((∑ t : Fin L.qTab,
        2 ^ (L.subCap 0 w t + 1) * 2 ^ (L.cMax * (L.subCap 0 w t + 1)) : ℕ) : ℝ) ≤
        (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * 0) + (2 : ℝ) ^ ((1 / 2 : ℝ) * w))) ∧
      (∃ y₁, ExecBounded w bank.tableEnd (L.emitOp env ⟨1, by decide⟩ rk rx dst scr) d13 y₁ L.K ∧
        y₁.mem = d13.mem ∧ y₁.regs dst = 13) ∧
      (∃ y₂, ExecBounded w bank.tableEnd (L.emitOp env ⟨1, by decide⟩ rk rx dst scr) d5 y₂ L.K ∧
        y₂.mem = d5.mem ∧ y₂.regs dst = 5) := by
  intro hfull L w bank N env rk rx dst scr d13 d5
  have ha1 : L.aMax = 1 :=
    (idMixedFamily.exists_lowering_widthOne StorageBackend.wordAligned hfull
      (by norm_num : (0 : ℝ) < 1 / 2)).choose_spec
  have haw : max (L.aMax * w) L.w₀ ≤ w := by
    rw [ha1, one_mul]
    exact max_le le_rfl ((le_max_left _ _).trans (le_max_right _ _))
  have hcw : L.cMax * (0 + 1) < w := by
    have : L.cMax + 1 ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  have hw_q : 2 * L.qTab ≤ w :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h4w : 4 ≤ w := le_max_left _ _
  have hwf : Fits w w := Nat.lt_two_pow_self
  have h13w : Fits w 13 := (by decide : 13 < 2 ^ 4).trans_le (Nat.pow_le_pow_right two_pos h4w)
  have h5w : Fits w 5 := (by decide : 5 < 2 ^ 4).trans_le (Nat.pow_le_pow_right two_pos h4w)
  have hidx : (⟨1, by decide⟩ : Fin (idMixedFamily.qCompat + idMixedFamily.qFriendly)) =
      Fin.natAdd 1 (0 : Fin 1) := Fin.ext rfl
  have hi13 : (idMixedFamily.toBasis .standard (some 0) (some w)).interp w
      (.inr ⟨1, by decide⟩) ![w, 13] = some 13 := by
    rw [hidx]
    simp only [idMixedFamily, MixedOpFamily.toBasis, extendBitOps, Fin.addCases_right, idBitOp,
      Option.all_some, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dite_eq_left_of_eq_true (eq_true ⟨decide_eq_true le_rfl, h13w⟩)]
  have hi5 : (idMixedFamily.toBasis .standard (some 0) (some w)).interp w
      (.inr ⟨1, by decide⟩) ![w, 5] = some 5 := by
    rw [hidx]
    simp only [idMixedFamily, MixedOpFamily.toBasis, extendBitOps, Fin.addCases_right, idBitOp,
      Option.all_some, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dite_eq_left_of_eq_true (eq_true ⟨decide_eq_true le_rfl, h5w⟩)]
  exact ⟨ha1, max_le le_rfl ((le_max_left _ _).trans (le_max_right _ _)),
    ⟨L.size_bound.choose, L.size_bound.choose_spec 0 w⟩,
    exec_mixed_client L ⟨1, by decide⟩ w ⟨13, h13w⟩ haw hcw hw_q hwf h13w hi13,
    exec_mixed_client L ⟨1, by decide⟩ w ⟨5, h5w⟩ haw hcw hw_q hwf h5w hi5⟩

end CslibFrontierTests.WordRAMFourRussiansExtended
