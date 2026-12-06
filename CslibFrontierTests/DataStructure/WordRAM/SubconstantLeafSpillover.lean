/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Concrete and Native Word-RAM Tests for `LeafSpillover`

Direct tests of two-word leaf spillover packing/unpacking arithmetic and `0 ≤ mSp ≤ 2 * w`-bit
bitstream slot I/O (`LeafSpillover`) toward `#5349` ([LiLiangYuZhou2024], Sections 3.4 and 5.2;
[Patrascu2008], Lemma 3) via plain `public import`: pure three-word-spanning (`base = 1`,
`bitPos = 30`, `mSp = 20`) round-trip, disjoint-preservation, and bounds checks; native
`ExecWithin 16` and `ExecWithin 11` (`¬ReadsWidth`, `y ≠ x`) pack/unpack checks across normal,
Barrett `diffHi = 0 ∧ V ≤ diffLo`, Barrett `0 < diffHi` borrow with `addCarry` carry
(`mSp = 28 > 16`), degenerate `V = 1`, and minimum word-width (`w = 11`, `mSp = 15 > 11`) regimes;
and shared-code `writeLeafSlotGenProg`/`readLeafSlotGenProg` across all four slot-width regimes
(`mSp = 0`, `mSp = 10 ≤ w`, `mSp = 20`, and `mSp = 32 = 2 * w`) using nonzero `base`, nonzero word
offsets, and explicit independent expected physical memory words.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafSpillover

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
  Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private def mkTestData {r k : ℕ} (frontier : Fin r) (fVal : ℕ) (vals : Fin k → ℕ)
    (mem : ℕ → ℕ) : Data r where
  regs reg := if h : reg.val < k then vals ⟨reg.val, h⟩ else if reg = frontier then fVal else 0
  mem := mem

private theorem runNativeShared {δ α : Type} [WordEncoding δ] [WordEncoding α]
    {prog : δ → Memory.Prog α} {safe : ℕ → δ → Memory.State → Prop}
    (hreal : Realizes .exact prog WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)) :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin (WordEncoding.width δ) → Fin r)
      (res : Fin (WordEncoding.width α) → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      ∀ (w : ℕ) (d : δ) (s : Memory.State),
        (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s → safe w d s →
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog d)) →
        ∃ x y : Data r,
          x = mkTestData frontier s.frontier (WordEncoding.encode d) s.mem ∧
          x.regs ∘ src = WordEncoding.encode d ∧ memoryState frontier x = s ∧
          ExecWithin w c x y (C * (memoryCost (prog d) s + 1)) ∧
          memoryState frontier y = (Memory.spec w).clientState s (prog d) ∧
          ∀ i, y.regs (res i) =
            WordEncoding.encode ((Memory.spec w).clientResult s (prog d)) i := by
  obtain ⟨r, C, frontier, src, res, c, hwidth, hbank, hsrcBank, hrun⟩ :=
    exists_emitted_not_readsWidth hreal
  refine ⟨r, C, frontier, src, res, c, hwidth, fun w d s hfit hwf hsafe hhistory => ?_⟩
  let x := mkTestData frontier s.frontier (WordEncoding.encode d) s.mem
  have hstate : memoryState frontier x = s := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestData]
    rw [dite_eq_right (Nat.not_lt_of_ge hbank), ite_eq_left rfl])
  have hsrc : x.regs ∘ src = WordEncoding.encode d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestData]
    rw [dite_eq_left (show (src i).val < WordEncoding.width δ from hsrcBank i ▸ i.isLt)]
    exact congrArg (WordEncoding.encode d) (Fin.ext (hsrcBank i))
  have hx : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestData]
    split_ifs with hinput hfrontier
    · exact hfit ⟨reg.val, hinput⟩
    · exact hwf.frontier_fits
    · exact Nat.two_pow_pos w, hwf.mem_fits⟩
  obtain ⟨y, hex, hm, hout⟩ := hrun w d x hx hsrc (hstate ▸ hsafe) (hstate ▸ hhistory)
  rw [hstate] at hex hm hout
  exact ⟨x, y, rfl, hsrc, hstate, by simpa only [add_zero] using hex, hm, hout⟩

private theorem ne_of_reg_ne_init {r k : ℕ} {frontier : Fin r} {fVal : ℕ}
    {vals : Fin k → ℕ} {mem : ℕ → ℕ} {x y : Data r} {reg : Fin r} {v : ℕ}
    (hinit : x = mkTestData frontier fVal vals mem) (hy : y.regs reg = v)
    (hv0 : v ≠ 0) (hvf : v ≠ fVal) (hvals : ∀ j, vals j ≠ v) : y ≠ x := by
  intro heq
  rw [heq, hinit] at hy
  dsimp only [mkTestData] at hy
  split at hy
  · exact hvals ⟨reg.val, ‹_›⟩ hy
  · split at hy
    · exact hvf hy.symm
    · exact hv0 hy.symm

private theorem runPackUnpackCase {w Q V n' mSp q v spVal mLoVal mHiVal : ℕ}
    (h1 : 11 ≤ w ∧ V < 2 ^ w ∧ Q ≤ 2 ^ w ∧ q < Q ∧ v < V ∧ 1 ≤ n' ∧ 2 * n' < 2 ^ w ∧
      2 ^ mSp ≤ (Q * V) / n' ∧ (Q * V) / n' < 2 ^ (mSp + 1) ∧ spVal = (q * V + v) / 2 ^ mSp ∧
      mLoVal = ((q * V + v) % 2 ^ mSp) % 2 ^ w ∧ mHiVal = ((q * V + v) % 2 ^ mSp) / 2 ^ w)
    (hfit_p : ∀ i, Fits w (WordEncoding.encode
      ((⟨w, V, barrettMuLo w V, barrettMuHi w V, mSp⟩ : LeafSpillParams), (q, v)) i))
    (hfit_u : ∀ i, Fits w (WordEncoding.encode
      ((⟨w, V, barrettMuLo w V, barrettMuHi w V, mSp⟩ : LeafSpillParams),
        (⟨spVal, mLoVal, mHiVal⟩ : LeafSpillWord)) i))
    (hne_p : (spVal ≠ 0 ∧ ∀ j, WordEncoding.encode
        ((⟨w, V, barrettMuLo w V, barrettMuHi w V, mSp⟩ : LeafSpillParams), (q, v)) j ≠ spVal) ∨
      (mLoVal ≠ 0 ∧ ∀ j, WordEncoding.encode
        ((⟨w, V, barrettMuLo w V, barrettMuHi w V, mSp⟩ : LeafSpillParams), (q, v)) j ≠ mLoVal))
    (hne_u : q ≠ 0 ∧ ∀ j, WordEncoding.encode
      ((⟨w, V, barrettMuLo w V, barrettMuHi w V, mSp⟩ : LeafSpillParams),
        (⟨spVal, mLoVal, mHiVal⟩ : LeafSpillWord)) j ≠ q) :
    let sp : LeafSpillParams := ⟨w, V, barrettMuLo w V, barrettMuHi w V, mSp⟩
    (memoryCost (packLeafSpilloverGenProg (sp, (q, v))) ⟨fun _ => 0, 0⟩ = 0 ∧
      memoryCost (unpackLeafSpilloverGenProg (sp, ⟨spVal, mLoVal, mHiVal⟩)) ⟨fun _ => 0, 0⟩ = 0) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp, (q, v)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin w c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = spVal ∧ y.regs (res 1) = mLoVal ∧ y.regs (res 2) = mHiVal ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode (sp, (⟨spVal, mLoVal, mHiVal⟩ : LeafSpillWord)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin w c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = q ∧ y.regs (res 1) = v ∧ y ≠ x) := by
  obtain ⟨hw, hVw, hQw, hq, hv, hn1, h2n, hlog1, hlog2, hspV, hloV, hhiV⟩ := h1
  have hdiv_ne : (Q * V) / n' ≠ 0 := by
    have := Nat.two_pow_pos mSp
    omega
  have hmSp : mSp = Spillover.memBits (Q * V) n' := le_antisymm
    (Nat.le_log_of_pow_le Nat.one_lt_two hlog1)
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hdiv_ne hlog2))
  intro sp
  let sw : LeafSpillWord := ⟨spVal, mLoVal, mHiVal⟩
  let s₀ : Memory.State := ⟨fun _ => 0, 0⟩
  have hwf0 : Memory.WellFormed w s₀ := ⟨Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w⟩
  have hP_lt : q * V + v < Q * V := Nat.mul_comm q V ▸ Nat.mul_add_lt_mul_of_lt_of_lt hq hv
  let enc := Spillover.encode n' (⟨q * V + v, hP_lt⟩ : Fin (Q * V))
  obtain ⟨hpre_p, hft_p⟩ := packLeafSpillover_framedTriple (w := w) (sp := sp) (s := s₀)
    rfl hw rfl hVw hmSp hQw hq hv ((Spillover.spillUniv_le_two_mul hn1).trans h2n.le)
  have hsw_lo : mLoVal < 2 ^ w := hloV ▸ Nat.mod_lt _ (Nat.two_pow_pos w)
  have hsw_eq : mLoVal + mHiVal * 2 ^ w = enc.2.val := by
    rw [hloV, hhiV, hmSp, Nat.mul_comm _ (2 ^ w)]
    exact Nat.mod_add_div _ _
  have hsw_sp : sw.spill = enc.1.val := by
    dsimp only [sw, enc, Spillover.encode]
    rw [hspV, hmSp]
  have hdec_lt : Spillover.decodeVal (enc.1, enc.2) < Q * V := by
    rw [Spillover.decodeVal_encode]
    exact hP_lt
  obtain ⟨hpre_u, hft_u⟩ := unpackLeafSpillover_framedTriple (w := w) (k := enc.1) (m := enc.2)
    (sw := sw) (sp := sp) (s := s₀) rfl hw rfl hVw rfl rfl hmSp hQw hsw_sp hsw_eq hsw_lo hdec_lt
  refine ⟨⟨memoryCost_packLeafSpilloverGenProg _ _, memoryCost_unpackLeafSpilloverGenProg _ _⟩,
    ?_, ?_⟩
  · obtain ⟨r, _, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_packLeafSpilloverGen
    obtain ⟨x, y, hinit, hsrc, hms, hex, hm, hout⟩ :=
      hrun w (sp, (q, v)) s₀ hfit_p hwf0 hpre_p hft_p.validHistory
    obtain ⟨_, hsp_e, hm_e, hlo_e, _⟩ := hft_p.post
    have hlo_w : _ < 2 ^ w := hlo_e.trans_le (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _))
    have hme := hm_e.trans hsw_eq.symm
    have hr0 : y.regs (res 0) = spVal := by
      refine (hout 0).trans (hsp_e.trans ?_)
      rw [hspV, hmSp]
      rfl
    set out := (Memory.spec w).clientResult s₀ (packLeafSpilloverGenProg (sp, (q, v)))
    have h1 : out.mLo = mLoVal := by
      have hmod := congrArg (· % 2 ^ w) hme
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hlo_w, Nat.mod_eq_of_lt hsw_lo] at hmod
    have h2 : out.mHi = mHiVal :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos w) (Nat.add_left_cancel (h1 ▸ hme))
    have hr1 : y.regs (res 1) = mLoVal := (hout 1).trans h1
    have hr2 : y.regs (res 2) = mHiVal := (hout 2).trans h2
    have hst : memoryState f y = s₀ := by
      rw [hm, clientState_width, clientState_packLeafSpilloverGenProg]
    have hne : y ≠ x := by
      rcases hne_p with ⟨hsp0, hsp_in⟩ | ⟨hlo0, hlo_in⟩
      · exact ne_of_reg_ne_init hinit hr0 hsp0 hsp0 hsp_in
      · exact ne_of_reg_ne_init hinit hr1 hlo0 hlo0 hlo_in
    exact ⟨r, _, f, src, res, c, x, y, hnw, hsrc, hms, hex, hst, hr0, hr1, hr2, hne⟩
  · obtain ⟨r, _, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_unpackLeafSpilloverGen
    obtain ⟨x, y, hinit, hsrc, hms, hex, hm, hout⟩ :=
      hrun w (sp, sw) s₀ hfit_u hwf0 hpre_u hft_u.validHistory
    obtain ⟨_, hq_e, hv_e, _, _, _⟩ := hft_u.post
    have hdec := Spillover.decodeVal_encode n' ⟨q * V + v, hP_lt⟩
    have hr0 : y.regs (res 0) = q := (hout 0).trans (hq_e.trans (by
      rw [hdec]
      dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < V),
        Nat.div_eq_of_lt hv, Nat.zero_add]))
    have hr1 : y.regs (res 1) = v := (hout 1).trans (hv_e.trans (by
      rw [hdec]
      dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]))
    have hst : memoryState f y = s₀ := by
      rw [hm, clientState_width, clientState_unpackLeafSpilloverGenProg]
    exact ⟨r, _, f, src, res, c, x, y, hnw, hsrc, hms, hex, hst, hr0, hr1,
      ne_of_reg_ne_init hinit hr0 hne_u.1 hne_u.1 hne_u.2⟩

private theorem runLeafSlotWritePair {totalBits fr : ℕ} {before after₁ after₂ : ℕ → ℕ}
    {a₁ a₂ : BitAccess} {mLo₁ mHi₁ mLo₂ mHi₂ : ℕ}
    (hfr_fit : Fits 16 fr) (hbefore : ∀ a, before a < 2 ^ 16)
    (h₁ : a₁.wordBits = 16 ∧ a₁.width ≤ 32 ∧ a₁.bitPos + a₁.width ≤ totalBits ∧
      (16 < a₁.width → a₁.bitPos + 16 < 2 ^ 16) ∧ a₁.base + packedWords totalBits 1 16 ≤ fr)
    (h₂ : a₂.wordBits = 16 ∧ a₂.width ≤ 32 ∧ a₂.bitPos + a₂.width ≤ totalBits ∧
      (16 < a₂.width → a₂.bitPos + 16 < 2 ^ 16) ∧ a₂.base + packedWords totalBits 1 16 ≤ fr)
    (hfit₁ : ∀ i, Fits 16 (WordEncoding.encode (a₁, (mLo₁, mHi₁)) i))
    (hfit₂ : ∀ i, Fits 16 (WordEncoding.encode (a₂, (mLo₂, mHi₂)) i))
    (hw₁ : writeLeafSlot a₁.base a₁.bitPos a₁.width 16 before mLo₁ mHi₁ = after₁)
    (hw₂ : writeLeafSlot a₂.base a₂.bitPos a₂.width 16 after₁ mLo₂ mHi₂ = after₂) :
    ∃ (rW T₁ T₂ : ℕ) (fW : Fin rW) (srcW : Fin 6 → Fin rW) (cW : Code .exact rW)
      (x₁ y₁ x₂ y₂ : Data rW),
      ¬cW.ReadsWidth ∧
      x₁.regs ∘ srcW = WordEncoding.encode (a₁, (mLo₁, mHi₁)) ∧
      memoryState fW x₁ = ⟨before, fr⟩ ∧ ExecWithin 16 cW x₁ y₁ T₁ ∧
      memoryState fW y₁ = ⟨after₁, fr⟩ ∧
      x₂.regs ∘ srcW = WordEncoding.encode (a₂, (mLo₂, mHi₂)) ∧
      memoryState fW x₂ = ⟨after₁, fr⟩ ∧ ExecWithin 16 cW x₂ y₂ T₂ ∧
      memoryState fW y₂ = ⟨after₂, fr⟩ := by
  have hwf0 : Memory.WellFormed 16 ⟨before, fr⟩ := ⟨hfr_fit, hbefore⟩
  have hwf1 : Memory.WellFormed 16 ⟨after₁, fr⟩ := ⟨hfr_fit, fun a => by
    rw [← hw₁]
    exact writeLeafSlot_lt_two_pow h₁.2.1 hbefore a⟩
  obtain ⟨rW, _, fW, srcW, _, cW, hnw, hrun⟩ := runNativeShared realizes_writeLeafSlotGen
  have hft1 := writeLeafSlotGenProg_framedTriple (w := 16) (totalBits := totalBits) (a := a₁)
    (mLo := mLo₁) (mHi := mHi₁) (s := ⟨before, fr⟩) h₁.1 h₁.2.1 h₁.2.2.1 hwf0 h₁.2.2.2.2
  have hft2 := writeLeafSlotGenProg_framedTriple (w := 16) (totalBits := totalBits) (a := a₂)
    (mLo := mLo₂) (mHi := mHi₂) (s := ⟨after₁, fr⟩) h₂.1 h₂.2.1 h₂.2.2.1 hwf1 h₂.2.2.2.2
  obtain ⟨x₁, y₁, _, hsrc₁, hms₁, hex₁, hm₁, _⟩ := hrun 16 (a₁, (mLo₁, mHi₁)) ⟨before, fr⟩
    hfit₁ hwf0 ⟨totalBits, h₁.1, by decide, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, h₁.2.2.2.2⟩
    hft1.validHistory
  obtain ⟨x₂, y₂, _, hsrc₂, hms₂, hex₂, hm₂, _⟩ := hrun 16 (a₂, (mLo₂, mHi₂)) ⟨after₁, fr⟩
    hfit₂ hwf1 ⟨totalBits, h₂.1, by decide, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2⟩
    hft2.validHistory
  have hst₁ : memoryState fW y₁ = ⟨after₁, fr⟩ := by
    rw [hm₁, clientState_width, clientState_writeLeafSlotGenProg, h₁.1, hw₁]
  have hst₂ : memoryState fW y₂ = ⟨after₂, fr⟩ := by
    rw [hm₂, clientState_width, clientState_writeLeafSlotGenProg, h₂.1, hw₂]
  exact ⟨rW, _, _, fW, srcW, cW, x₁, y₁, x₂, y₂, hnw, hsrc₁, hms₁, hex₁, hst₁,
    hsrc₂, hms₂, hex₂, hst₂⟩

private theorem runLeafSlotReadPair {totalBits fr : ℕ} {a₁ a₂ : BitAccess} {m : ℕ → ℕ}
    {rLo₁ rHi₁ rLo₂ rHi₂ : ℕ}
    (hfr_fit : Fits 16 fr) (hm_fit : ∀ a, m a < 2 ^ 16)
    (h₁ : a₁.wordBits = 16 ∧ a₁.width ≤ 32 ∧ a₁.bitPos + a₁.width ≤ totalBits ∧
      (16 < a₁.width → a₁.bitPos + 16 < 2 ^ 16) ∧ a₁.base + packedWords totalBits 1 16 ≤ fr)
    (h₂ : a₂.wordBits = 16 ∧ a₂.width ≤ 32 ∧ a₂.bitPos + a₂.width ≤ totalBits ∧
      (16 < a₂.width → a₂.bitPos + 16 < 2 ^ 16) ∧ a₂.base + packedWords totalBits 1 16 ≤ fr)
    (hfit₁ : ∀ i, Fits 16 (WordEncoding.encode a₁ i))
    (hfit₂ : ∀ i, Fits 16 (WordEncoding.encode a₂ i))
    (hr₁ : readLeafSlot a₁.base a₁.bitPos a₁.width 16 m = (rLo₁, rHi₁))
    (hr₂ : readLeafSlot a₂.base a₂.bitPos a₂.width 16 m = (rLo₂, rHi₂))
    (hne₁ : rLo₁ ≠ 0 → rLo₁ ≠ fr ∧ ∀ j, WordEncoding.encode a₁ j ≠ rLo₁)
    (hne₂ : rLo₂ ≠ 0 → rLo₂ ≠ fr ∧ ∀ j, WordEncoding.encode a₂ j ≠ rLo₂) :
    ∃ (rR T₁ T₂ : ℕ) (fR : Fin rR) (srcR : Fin 4 → Fin rR) (resR : Fin 2 → Fin rR)
      (cR : Code .exact rR) (x₁ y₁ x₂ y₂ : Data rR),
      ¬cR.ReadsWidth ∧
      x₁.regs ∘ srcR = WordEncoding.encode a₁ ∧
      memoryState fR x₁ = ⟨m, fr⟩ ∧ ExecWithin 16 cR x₁ y₁ T₁ ∧
      memoryState fR y₁ = ⟨m, fr⟩ ∧
      y₁.regs (resR 0) = rLo₁ ∧ y₁.regs (resR 1) = rHi₁ ∧ (rLo₁ ≠ 0 → y₁ ≠ x₁) ∧
      x₂.regs ∘ srcR = WordEncoding.encode a₂ ∧
      memoryState fR x₂ = ⟨m, fr⟩ ∧ ExecWithin 16 cR x₂ y₂ T₂ ∧
      memoryState fR y₂ = ⟨m, fr⟩ ∧
      y₂.regs (resR 0) = rLo₂ ∧ y₂.regs (resR 1) = rHi₂ ∧ (rLo₂ ≠ 0 → y₂ ≠ x₂) := by
  have hwf : Memory.WellFormed 16 ⟨m, fr⟩ := ⟨hfr_fit, hm_fit⟩
  obtain ⟨rR, _, fR, srcR, resR, cR, hnw, hrun⟩ := runNativeShared realizes_readLeafSlotGen
  have hft1 := readLeafSlotGenProg_framedTriple (w := 16) (totalBits := totalBits) (a := a₁)
    (s := ⟨m, fr⟩) h₁.1 (by decide) h₁.2.2.1 h₁.2.2.2.2
  have hft2 := readLeafSlotGenProg_framedTriple (w := 16) (totalBits := totalBits) (a := a₂)
    (s := ⟨m, fr⟩) h₂.1 (by decide) h₂.2.2.1 h₂.2.2.2.2
  obtain ⟨x₁, y₁, hinit₁, hsrc₁, hms₁, hex₁, hm₁, hout₁⟩ := hrun 16 a₁ ⟨m, fr⟩
    hfit₁ hwf ⟨totalBits, h₁.1, by decide, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, h₁.2.2.2.2⟩
    hft1.validHistory
  obtain ⟨x₂, y₂, hinit₂, hsrc₂, hms₂, hex₂, hm₂, hout₂⟩ := hrun 16 a₂ ⟨m, fr⟩
    hfit₂ hwf ⟨totalBits, h₂.1, by decide, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2⟩
    hft2.validHistory
  have hst₁ : memoryState fR y₁ = ⟨m, fr⟩ := by
    rw [hm₁, clientState_width, clientState_readLeafSlotGenProg]
  have hst₂ : memoryState fR y₂ = ⟨m, fr⟩ := by
    rw [hm₂, clientState_width, clientState_readLeafSlotGenProg]
  have hy10 : y₁.regs (resR 0) = rLo₁ := by
    have h := hout₁ 0
    rw [clientResult_width, clientResult_readLeafSlotGenProg, h₁.1, hr₁] at h
    exact h
  have hy11 : y₁.regs (resR 1) = rHi₁ := by
    have h := hout₁ 1
    rw [clientResult_width, clientResult_readLeafSlotGenProg, h₁.1, hr₁] at h
    exact h
  have hy20 : y₂.regs (resR 0) = rLo₂ := by
    have h := hout₂ 0
    rw [clientResult_width, clientResult_readLeafSlotGenProg, h₂.1, hr₂] at h
    exact h
  have hy21 : y₂.regs (resR 1) = rHi₂ := by
    have h := hout₂ 1
    rw [clientResult_width, clientResult_readLeafSlotGenProg, h₂.1, hr₂] at h
    exact h
  exact ⟨rR, _, _, fR, srcR, resR, cR, x₁, y₁, x₂, y₂, hnw, hsrc₁, hms₁, hex₁, hst₁, hy10, hy11,
    fun hnz => ne_of_reg_ne_init hinit₁ hy10 hnz (hne₁ hnz).1 (hne₁ hnz).2,
    hsrc₂, hms₂, hex₂, hst₂, hy20, hy21,
    fun hnz => ne_of_reg_ne_init hinit₂ hy20 hnz (hne₂ hnz).1 (hne₂ hnz).2⟩

/-- Concrete three-word-spanning (`base = 1`, `bitPos = 30`, `mSp = 20`), zero-width (`mSp = 0`),
bounds, exact pair round-trip, independent physical memory words, and disjoint-preservation checks
on `readLeafSlot` / `writeLeafSlot`. -/
theorem test_leafSlot_pure_cross_word_and_disjoint :
    let m₀ : ℕ → ℕ := fun a => if a = 1 then 1365 else if a = 2 then 43690 else 777
    let m₁ := writeLeafSlot 1 30 20 16 m₀ 4660 11
    let m₂ := writeLeafSlot 1 50 20 16 m₁ 51966 7
    let mZ := writeLeafSlot 1 30 0 16 m₁ 999 9
    let mF := writeBitsAt 1 19 11 16 m₂ 1357
    m₁ = Function.update (Function.update (Function.update m₀ 2 10922) 3 50317) 4 778 ∧
    readLeafSlot 1 30 20 16 m₁ = (4660, 11) ∧
    readLeafSlot 1 30 20 16 m₂ = (4660, 11) ∧ readLeafSlot 1 50 20 16 m₂ = (51966, 7) ∧
    readLeafSlot 1 30 0 16 mZ = (0, 0) ∧ mZ 2 = m₁ 2 ∧
    readLeafSlot 1 30 20 16 mF = (4660, 11) ∧ readBitsAt 1 19 11 16 mF = 1357 ∧
    readBitsAt 1 70 13 16 m₂ = readBitsAt 1 70 13 16 m₀ ∧
    (readLeafSlot 1 30 20 16 m₂).1 < 2 ^ 16 ∧ (readLeafSlot 1 30 20 16 m₂).2 < 2 ^ 4 ∧
    readLeafSlotVal 1 30 20 16 m₂ < 2 ^ 20 := by
  intro m₀ m₁ m₂ mZ mF
  have hm₁ : m₁ = Function.update (Function.update (Function.update m₀ 2 10922) 3 50317) 4 778 := by
    funext j
    by_cases h₂ : j = 2
    · subst j
      decide
    by_cases h₃ : j = 3
    · subst j
      decide
    by_cases h₄ : j = 4
    · subst j
      decide
    simp [m₁, writeLeafSlot, writeBitsAt, writeBitSlice, h₂, h₃, h₄]
  have hself₁ : readLeafSlot 1 30 20 16 m₁ = (4660, 11) :=
    readLeafSlot_writeLeafSlot_self (by decide) (by decide) (by decide) m₀
  have hself₂ : readLeafSlot 1 50 20 16 m₂ = (51966, 7) :=
    readLeafSlot_writeLeafSlot_self (by decide) (by decide) (by decide) m₁
  have hd_sl : readLeafSlot 1 30 20 16 m₂ = (4660, 11) :=
    (readLeafSlot_writeLeafSlot_of_disjoint (base := 1) (off₁ := 50) (mSp₁ := 20) (off₂ := 30)
      (mSp₂ := 20) (w := 16) (mLo := 51966) (mHi := 7) (by decide) (Or.inr (by decide)) m₁).trans
      hself₁
  have hd_fb : readLeafSlot 1 30 20 16 mF = (4660, 11) :=
    (readLeafSlot_writeBitsAt_of_disjoint (base := 1) (bitOff := 19) (width := 11) (slotOff := 30)
      (mSp := 20) (w := 16) (val := 1357) (by decide) (Or.inl (by decide)) m₂).trans hd_sl
  have hbd := readLeafSlot_bounds 1 30 20 16 m₂
  refine ⟨hm₁, hself₁, hd_sl, hself₂, rfl, rfl, hd_fb,
    readBitsAt_writeBitsAt_self 1 19 11 16 _ (by decide), ?_, hbd.1, hbd.2.1, hbd.2.2⟩
  dsimp only [m₂, m₁]
  rw [readBitsAt_writeLeafSlot_of_disjoint (by decide) (Or.inl (by decide)),
    readBitsAt_writeLeafSlot_of_disjoint (by decide) (Or.inl (by decide))]

/-- Native `ExecWithin 16` pack/unpack round-trips: normal (`V = 50, mSp = 11`) and Barrett
`diffHi = 0 ∧ V ≤ diffLo` correction (`V = 3, mSp = 8`), stating both pack and unpack for both
cases along with zero memory cost. -/
theorem test_native_pack_unpack_normal_and_barrett_v3 :
    let sp1 : LeafSpillParams := ⟨16, 50, barrettMuLo 16 50, barrettMuHi 16 50, 11⟩
    let sp2 : LeafSpillParams := ⟨16, 3, barrettMuLo 16 3, barrettMuHi 16 3, 8⟩
    (memoryCost (packLeafSpilloverGenProg (sp1, (321, 37))) ⟨fun _ => 0, 0⟩ = 0 ∧
      memoryCost (unpackLeafSpilloverGenProg (sp1, ⟨7, 1751, 0⟩)) ⟨fun _ => 0, 0⟩ = 0) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp1, (321, 37)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = 7 ∧ y.regs (res 1) = 1751 ∧ y.regs (res 2) = 0 ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp1, (⟨7, 1751, 0⟩ : LeafSpillWord)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = 321 ∧ y.regs (res 1) = 37 ∧ y ≠ x) ∧
    (memoryCost (packLeafSpilloverGenProg (sp2, (300, 0))) ⟨fun _ => 0, 0⟩ = 0 ∧
      memoryCost (unpackLeafSpilloverGenProg (sp2, ⟨3, 132, 0⟩)) ⟨fun _ => 0, 0⟩ = 0) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp2, (300, 0)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = 3 ∧ y.regs (res 1) = 132 ∧ y.regs (res 2) = 0 ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp2, (⟨3, 132, 0⟩ : LeafSpillWord)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = 300 ∧ y.regs (res 1) = 0 ∧ y ≠ x) := by
  have h1 := runPackUnpackCase (w := 16) (Q := 500) (V := 50) (n' := 8) (mSp := 11) (q := 321)
    (v := 37) (spVal := 7) (mLoVal := 1751) (mHiVal := 0) (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    (Or.inl ⟨by decide, fun j => by fin_cases j <;> decide⟩)
    ⟨by decide, fun j => by fin_cases j <;> decide⟩
  have h2 := runPackUnpackCase (w := 16) (Q := 1000) (V := 3) (n' := 8) (mSp := 8) (q := 300)
    (v := 0) (spVal := 3) (mLoVal := 132) (mHiVal := 0) (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    (Or.inr ⟨by decide, fun j => by fin_cases j <;> decide⟩)
    ⟨by decide, fun j => by fin_cases j <;> decide⟩
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩

/-- Native `ExecWithin 16` pack/unpack round-trip at `V = 40522, Q = 65535, n' = 8, mSp = 28 > 16`,
exercising `addCarry` carry (`50028 + 25051 ≥ 2 ^ 16`) and Barrett `0 < diffHi` borrow. -/
theorem test_native_pack_unpack_barrett_borrow_and_carry :
    let sp : LeafSpillParams := ⟨16, 40522, barrettMuLo 16 40522, barrettMuHi 16 40522, 28⟩
    (memoryCost (packLeafSpilloverGenProg (sp, (65534, 25051))) ⟨fun _ => 0, 0⟩ = 0 ∧
      memoryCost (unpackLeafSpilloverGenProg (sp, ⟨9, 9543, 3657⟩)) ⟨fun _ => 0, 0⟩ = 0) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp, (65534, 25051)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = 9 ∧ y.regs (res 1) = 9543 ∧ y.regs (res 2) = 3657 ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode (sp, (⟨9, 9543, 3657⟩ : LeafSpillWord)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = 65534 ∧ y.regs (res 1) = 25051 ∧ y ≠ x) :=
  runPackUnpackCase (w := 16) (Q := 65535) (V := 40522) (n' := 8) (mSp := 28) (q := 65534)
    (v := 25051) (spVal := 9) (mLoVal := 9543) (mHiVal := 3657) (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    (Or.inl ⟨by decide, fun j => by fin_cases j <;> decide⟩)
    ⟨by decide, fun j => by fin_cases j <;> decide⟩

/-- Native pack/unpack boundary round-trips: degenerate `V = 1` (`sp.valBound ≤ 1`) at `w = 16`,
and the exact minimum word-width boundary `w = 11` with two-word spillover (`mSp = 15 > 11`). -/
theorem test_native_pack_unpack_unit_valBound_and_min_word_width :
    let sp1 : LeafSpillParams := ⟨16, 1, barrettMuLo 16 1, barrettMuHi 16 1, 5⟩
    let sp11 : LeafSpillParams := ⟨11, 500, barrettMuLo 11 500, barrettMuHi 11 500, 15⟩
    (memoryCost (packLeafSpilloverGenProg (sp1, (321, 0))) ⟨fun _ => 0, 0⟩ = 0 ∧
      memoryCost (unpackLeafSpilloverGenProg (sp1, ⟨10, 1, 0⟩)) ⟨fun _ => 0, 0⟩ = 0) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp1, (321, 0)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = 10 ∧ y.regs (res 1) = 1 ∧ y.regs (res 2) = 0 ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp1, (⟨10, 1, 0⟩ : LeafSpillWord)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = 321 ∧ y.regs (res 1) = 0 ∧ y ≠ x) ∧
    (memoryCost (packLeafSpilloverGenProg (sp11, (800, 319))) ⟨fun _ => 0, 0⟩ = 0 ∧
      memoryCost (unpackLeafSpilloverGenProg (sp11, ⟨12, 959, 3⟩)) ⟨fun _ => 0, 0⟩ = 0) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp11, (800, 319)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 11 c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = 12 ∧ y.regs (res 1) = 959 ∧ y.regs (res 2) = 3 ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp11, (⟨12, 959, 3⟩ : LeafSpillWord)) ∧
      memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 11 c x y T ∧
      memoryState f y = ⟨fun _ => 0, 0⟩ ∧
      y.regs (res 0) = 800 ∧ y.regs (res 1) = 319 ∧ y ≠ x) := by
  have h1 := runPackUnpackCase (w := 16) (Q := 500) (V := 1) (n' := 8) (mSp := 5) (q := 321)
    (v := 0) (spVal := 10) (mLoVal := 1) (mHiVal := 0) (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    (Or.inl ⟨by decide, fun j => by fin_cases j <;> decide⟩)
    ⟨by decide, fun j => by fin_cases j <;> decide⟩
  have h11 := runPackUnpackCase (w := 11) (Q := 1000) (V := 500) (n' := 8) (mSp := 15) (q := 800)
    (v := 319) (spVal := 12) (mLoVal := 959) (mHiVal := 3) (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    (Or.inl ⟨by decide, fun j => by fin_cases j <;> decide⟩)
    ⟨by decide, fun j => by fin_cases j <;> decide⟩
  exact ⟨h1.1, h1.2.1, h1.2.2, h11.1, h11.2.1, h11.2.2⟩

/-- Shared-code native `ExecWithin 16` (`¬ReadsWidth`): one compiled `cW` and one compiled `cR`,
each run on both an active 20-bit three-word-spanning slot (`base = 1`, `bitPos = 30`, updating
independent expected words `2`, `3`, and `4`, `y ≠ x`) and a zero-width no-op (`mSp = 0`). -/
theorem test_native_leafSlot_write_read_shared_code :
    let aActive : BitAccess := ⟨1, 30, 20, 16⟩
    let aZero : BitAccess := ⟨1, 30, 0, 16⟩
    let before : ℕ → ℕ := fun i => if i = 1 then 1365 else if i = 2 then 43690 else 777
    let after := Function.update (Function.update (Function.update before 2 10922) 3 50317) 4 778
    (∃ (rW T₁ T₀ : ℕ) (fW : Fin rW) (srcW : Fin 6 → Fin rW) (cW : Code .exact rW)
      (x₁ y₁ x₀ y₀ : Data rW),
      ¬cW.ReadsWidth ∧ x₁.regs ∘ srcW = WordEncoding.encode (aActive, (4660, 11)) ∧
      memoryState fW x₁ = ⟨before, 8⟩ ∧ ExecWithin 16 cW x₁ y₁ T₁ ∧
      memoryState fW y₁ = ⟨after, 8⟩ ∧ y₁ ≠ x₁ ∧
      x₀.regs ∘ srcW = WordEncoding.encode (aZero, (999, 9)) ∧
      memoryState fW x₀ = ⟨after, 8⟩ ∧ ExecWithin 16 cW x₀ y₀ T₀ ∧
      memoryState fW y₀ = ⟨after, 8⟩) ∧
    (∃ (rR T₁ T₀ : ℕ) (fR : Fin rR) (srcR : Fin 4 → Fin rR) (resR : Fin 2 → Fin rR)
      (cR : Code .exact rR) (x₁ y₁ x₀ y₀ : Data rR),
      ¬cR.ReadsWidth ∧ x₁.regs ∘ srcR = WordEncoding.encode aActive ∧
      memoryState fR x₁ = ⟨after, 8⟩ ∧ ExecWithin 16 cR x₁ y₁ T₁ ∧
      memoryState fR y₁ = ⟨after, 8⟩ ∧
      y₁.regs (resR 0) = 4660 ∧ y₁.regs (resR 1) = 11 ∧ y₁ ≠ x₁ ∧
      x₀.regs ∘ srcR = WordEncoding.encode aZero ∧
      memoryState fR x₀ = ⟨after, 8⟩ ∧ ExecWithin 16 cR x₀ y₀ T₀ ∧
      memoryState fR y₀ = ⟨after, 8⟩ ∧
      y₀.regs (resR 0) = 0 ∧ y₀.regs (resR 1) = 0) := by
  intro aActive aZero before after
  have hbefore : ∀ j, before j < 2 ^ 16 := fun j => by
    dsimp only [before]
    split_ifs <;> decide
  have hw₁ : writeLeafSlot 1 30 20 16 before 4660 11 = after := by
    funext j
    by_cases h₂ : j = 2
    · subst j
      decide
    by_cases h₃ : j = 3
    · subst j
      decide
    by_cases h₄ : j = 4
    · subst j
      decide
    simp [after, writeLeafSlot, writeBitsAt, writeBitSlice, h₂, h₃, h₄]
  have hafter : ∀ j, after j < 2 ^ 16 := fun j => by
    rw [← hw₁]
    exact writeLeafSlot_lt_two_pow (by decide) hbefore j
  have hread₁ : readLeafSlot 1 30 20 16 after = (4660, 11) := by
    rw [← hw₁]
    exact readLeafSlot_writeLeafSlot_self (by decide) (by decide) (by decide) before
  constructor
  · obtain ⟨rW, T₁, T₀, fW, srcW, cW, x₁, y₁, x₀, y₀, hnw, hsrc₁, hms₁, hex₁, hst₁,
        hsrc₀, hms₀, hex₀, hst₀⟩ :=
      runLeafSlotWritePair (totalBits := 64) (fr := 8) (before := before) (after₁ := after)
        (after₂ := after) (a₁ := aActive) (a₂ := aZero) (mLo₁ := 4660) (mHi₁ := 11)
        (mLo₂ := 999) (mHi₂ := 9) (by decide) hbefore (by decide) (by decide)
        (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) hw₁ rfl
    refine ⟨rW, T₁, T₀, fW, srcW, cW, x₁, y₁, x₀, y₀, hnw, hsrc₁, hms₁, hex₁, hst₁,
      fun heq => ?_, hsrc₀, hms₀, hex₀, hst₀⟩
    have hmem := congrArg Memory.State.mem
      (hms₁.symm.trans ((congrArg (memoryState fW) heq).symm.trans hst₁))
    exact (by decide : before 2 ≠ after 2) (congrFun hmem 2)
  · obtain ⟨rR, T₁, T₀, fR, srcR, resR, cR, x₁, y₁, x₀, y₀, hnw, hsrc₁, hms₁, hex₁, hst₁,
        hr10, hr11, hne₁, hsrc₀, hms₀, hex₀, hst₀, hr00, hr01, _⟩ :=
      runLeafSlotReadPair (totalBits := 64) (fr := 8) (a₁ := aActive) (a₂ := aZero) (m := after)
        (rLo₁ := 4660) (rHi₁ := 11) (rLo₂ := 0) (rHi₂ := 0) (by decide) hafter
        (by decide) (by decide) (fun i => by fin_cases i <;> decide)
        (fun i => by fin_cases i <;> decide) hread₁ rfl
        (fun _ => ⟨by decide, fun j => by fin_cases j <;> decide⟩)
        (fun h => absurd rfl h)
    exact ⟨rR, T₁, T₀, fR, srcR, resR, cR, x₁, y₁, x₀, y₀, hnw, hsrc₁, hms₁, hex₁, hst₁,
      hr10, hr11, hne₁ (by decide), hsrc₀, hms₀, hex₀, hst₀, hr00, hr01⟩

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`), independent physical memory word checks, and
distinct-width disjointness for the single-word (`base = 1`, `bitPos = 21`, `mSp = 10 ≤ 16`) and
exact full two-word (`base = 1`, `bitPos = 31`, `mSp = 32 = 2 * 16`) leaf-slot branches. -/
theorem test_native_leafSlot_single_and_double_word_boundaries :
    let aSingle : BitAccess := ⟨1, 21, 10, 16⟩
    let aFull : BitAccess := ⟨1, 31, 32, 16⟩
    let before : ℕ → ℕ := fun i => if i = 1 then 1365 else if i = 2 then 43690 else 777
    let after₁ := Function.update before 2 54602
    let after₂ := Function.update (Function.update (Function.update before 2 21834) 3 35098) 4 21990
    readLeafSlot 1 21 10 16 after₂ = (682, 0) ∧
    readLeafSlot 1 31 32 16 after₂ = (4660, 43981) ∧
    (∃ (rW T₁ T₂ : ℕ) (fW : Fin rW) (srcW : Fin 6 → Fin rW) (cW : Code .exact rW)
      (x₁ y₁ x₂ y₂ : Data rW),
      ¬cW.ReadsWidth ∧ x₁.regs ∘ srcW = WordEncoding.encode (aSingle, (682, 0)) ∧
      memoryState fW x₁ = ⟨before, 9⟩ ∧ ExecWithin 16 cW x₁ y₁ T₁ ∧
      memoryState fW y₁ = ⟨after₁, 9⟩ ∧ y₁ ≠ x₁ ∧
      x₂.regs ∘ srcW = WordEncoding.encode (aFull, (4660, 43981)) ∧
      memoryState fW x₂ = ⟨after₁, 9⟩ ∧ ExecWithin 16 cW x₂ y₂ T₂ ∧
      memoryState fW y₂ = ⟨after₂, 9⟩ ∧ y₂ ≠ x₂) ∧
    (∃ (rR T₁ T₂ : ℕ) (fR : Fin rR) (srcR : Fin 4 → Fin rR) (resR : Fin 2 → Fin rR)
      (cR : Code .exact rR) (x₁ y₁ x₂ y₂ : Data rR),
      ¬cR.ReadsWidth ∧ x₁.regs ∘ srcR = WordEncoding.encode aSingle ∧
      memoryState fR x₁ = ⟨after₂, 9⟩ ∧ ExecWithin 16 cR x₁ y₁ T₁ ∧
      memoryState fR y₁ = ⟨after₂, 9⟩ ∧
      y₁.regs (resR 0) = 682 ∧ y₁.regs (resR 1) = 0 ∧ y₁ ≠ x₁ ∧
      x₂.regs ∘ srcR = WordEncoding.encode aFull ∧
      memoryState fR x₂ = ⟨after₂, 9⟩ ∧ ExecWithin 16 cR x₂ y₂ T₂ ∧
      memoryState fR y₂ = ⟨after₂, 9⟩ ∧
      y₂.regs (resR 0) = 4660 ∧ y₂.regs (resR 1) = 43981 ∧ y₂ ≠ x₂) := by
  intro aSingle aFull before after₁ after₂
  have hbefore : ∀ j, before j < 2 ^ 16 := fun j => by
    dsimp only [before]
    split_ifs <;> decide
  have hw₁ : writeLeafSlot 1 21 10 16 before 682 0 = after₁ := by
    funext j
    by_cases h₂ : j = 2
    · subst j
      decide
    by_cases h₃ : j = 3
    · subst j
      decide
    simp [after₁, writeLeafSlot, writeBitsAt, writeBitSlice, h₂, h₃]
  have hw₂ : writeLeafSlot 1 31 32 16 after₁ 4660 43981 = after₂ := by
    funext j
    by_cases h₂ : j = 2
    · subst j
      decide
    by_cases h₃ : j = 3
    · subst j
      decide
    by_cases h₄ : j = 4
    · subst j
      decide
    simp [after₂, after₁, writeLeafSlot, writeBitsAt, writeBitSlice, h₂, h₃, h₄]
  have hafter₁ : ∀ j, after₁ j < 2 ^ 16 := fun j => by
    rw [← hw₁]
    exact writeLeafSlot_lt_two_pow (by decide) hbefore j
  have hafter₂ : ∀ j, after₂ j < 2 ^ 16 := fun j => by
    rw [← hw₂]
    exact writeLeafSlot_lt_two_pow (by decide) hafter₁ j
  have hdisj : readLeafSlot 1 21 10 16 after₂ = (682, 0) := by
    rw [← hw₂, readLeafSlot_writeLeafSlot_of_disjoint (by decide) (Or.inr (by decide)), ← hw₁]
    exact readLeafSlot_writeLeafSlot_self (by decide) (by decide) (by decide) before
  have hread₂ : readLeafSlot 1 31 32 16 after₂ = (4660, 43981) := by
    rw [← hw₂]
    exact readLeafSlot_writeLeafSlot_self (by decide) (by decide) (by decide) after₁
  refine ⟨hdisj, hread₂, ?_, ?_⟩
  · obtain ⟨rW, T₁, T₂, fW, srcW, cW, x₁, y₁, x₂, y₂, hnw, hsrc₁, hms₁, hex₁, hst₁,
        hsrc₂, hms₂, hex₂, hst₂⟩ :=
      runLeafSlotWritePair (totalBits := 80) (fr := 9) (before := before) (after₁ := after₁)
        (after₂ := after₂) (a₁ := aSingle) (a₂ := aFull) (mLo₁ := 682) (mHi₁ := 0)
        (mLo₂ := 4660) (mHi₂ := 43981) (by decide) hbefore (by decide) (by decide)
        (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) hw₁ hw₂
    refine ⟨rW, T₁, T₂, fW, srcW, cW, x₁, y₁, x₂, y₂, hnw, hsrc₁, hms₁, hex₁, hst₁,
      fun heq => ?_, hsrc₂, hms₂, hex₂, hst₂, fun heq => ?_⟩
    · have hmem := congrArg Memory.State.mem
        (hms₁.symm.trans ((congrArg (memoryState fW) heq).symm.trans hst₁))
      exact (by decide : before 2 ≠ after₁ 2) (congrFun hmem 2)
    · have hmem := congrArg Memory.State.mem
        (hms₂.symm.trans ((congrArg (memoryState fW) heq).symm.trans hst₂))
      exact (by decide : after₁ 3 ≠ after₂ 3) (congrFun hmem 3)
  · obtain ⟨rR, T₁, T₂, fR, srcR, resR, cR, x₁, y₁, x₂, y₂, hnw, hsrc₁, hms₁, hex₁, hst₁,
        hr10, hr11, hne₁, hsrc₂, hms₂, hex₂, hst₂, hr20, hr21, hne₂⟩ :=
      runLeafSlotReadPair (totalBits := 80) (fr := 9) (a₁ := aSingle) (a₂ := aFull) (m := after₂)
        (rLo₁ := 682) (rHi₁ := 0) (rLo₂ := 4660) (rHi₂ := 43981) (by decide) hafter₂
        (by decide) (by decide) (fun i => by fin_cases i <;> decide)
        (fun i => by fin_cases i <;> decide) hdisj hread₂
        (fun _ => ⟨by decide, fun j => by fin_cases j <;> decide⟩)
        (fun _ => ⟨by decide, fun j => by fin_cases j <;> decide⟩)
    exact ⟨rR, T₁, T₂, fR, srcR, resR, cR, x₁, y₁, x₂, y₂, hnw, hsrc₁, hms₁, hex₁, hst₁,
      hr10, hr11, hne₁ (by decide), hsrc₂, hms₂, hex₂, hst₂, hr20, hr21, hne₂ (by decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafSpillover

end
