/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover

/-!
# Concrete and Native Word-RAM Tests for `Bitstream` and `LeafSpillover`

Tests arbitrary-bit-offset bitstream access (`Bitstream`), two-word spillover packing/unpacking,
and `0 ≤ mSp ≤ 2 * w`-bit bitstream slot I/O toward `#5349` ([LiLiangYuZhou2024], Sections 3.4,
5.2; [Patrascu2008], Lemma 3) via plain `public import`: cross-word (`bitPos % w + k > w`) native
`writeBitsAtGenProg`/`readBitsAtGenProg` with disjoint-preservation and frame checks, pure
cross-word/disjoint slot laws, native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) packing/unpacking
across normal, degenerate `V = 1`, and both Barrett correction regimes (`addCarry` carry,
`mSp = 28 > 16`), and shared-code `writeLeafSlotGenProg`/`readLeafSlotGenProg` across all four
slot-width regimes (`mSp = 0`, `mSp = 10 ≤ w`, `mSp = 20`, and `mSp = 32 = 2 * w`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafSpillover

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
  Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover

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
      ∀ (w : ℕ) (d : δ) (s₀ : Memory.State),
        (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s₀ → safe w d s₀ →
        (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (prog d)) →
        ∃ x y : Data r,
          x.regs ∘ src = WordEncoding.encode d ∧ (∀ i, x.regs (res i) = 0) ∧
          memoryState frontier x = s₀ ∧
          ExecWithin w c x y (C * (memoryCost (prog d) s₀ + 1)) ∧
          memoryState frontier y = (Memory.spec w).clientState (memoryState frontier x) (prog d) ∧
          ∀ i, y.regs (res i) =
            WordEncoding.encode
              ((Memory.spec w).clientResult (memoryState frontier x) (prog d)) i := by
  obtain ⟨n, C, emit, hspec⟩ := hreal
  let k := WordEncoding.width δ
  let l := WordEncoding.width α
  let r := k + (l + n + 1) + 1
  let frontier : Fin r := ⟨k + (l + n + 1), by omega⟩
  let src : Fin k → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (l + n + 1) → Fin r := fun j => ⟨k + j.val, by omega⟩
  obtain ⟨hnw, hrun⟩ := hspec frontier src tmp
    (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only [tmp] at this; omega))
    (fun _ _ h => by have := congrArg Fin.val h; dsimp only [src, tmp] at this; omega)
    (fun _ h => by have := congrArg Fin.val h; dsimp only [tmp, frontier] at this; omega)
    (fun _ h => by have := congrArg Fin.val h; dsimp only [src, frontier] at this; omega)
  refine ⟨r, C, frontier, src, fun i => tmp (Fin.castAdd (n + 1) i), emit frontier src tmp, hnw,
    fun w d s₀ hfit hwf hpre hvh => ?_⟩
  let x := mkTestData frontier s₀.frontier (WordEncoding.encode d) s₀.mem
  have hms : memoryState frontier x = s₀ := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestData, frontier]
    rw [dite_eq_right (by omega), ite_eq_left rfl])
  have hsrc : x.regs ∘ src = WordEncoding.encode d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestData, src]
    rw [dite_eq_left i.isLt]
  have hres0 : ∀ i : Fin l, x.regs (tmp (Fin.castAdd (n + 1) i)) = 0 := fun i => by
    dsimp only [x, mkTestData, tmp, frontier]
    rw [dite_eq_right (by dsimp only [k]; omega),
      ite_eq_right fun h => by have := congrArg Fin.val h; dsimp only [k, l] at this; omega]
  have hxb : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestData]
    split_ifs with h1 h2 <;> [exact hfit ⟨reg.val, h1⟩; exact hwf.frontier_fits;
      exact Nat.two_pow_pos w], hwf.mem_fits⟩
  obtain ⟨y, hex, hm, hout, _⟩ := hrun w d x hxb hsrc (hms ▸ hpre) (hms ▸ hvh)
  exact ⟨x, y, hsrc, hres0, hms, by rw [hms] at hex; simpa only [Nat.add_zero] using hex, hm, hout⟩

private theorem runPackUnpackCase {Q V n' mSp q v spVal mLoVal mHiVal : ℕ}
    (h1 : V < 2 ^ 16 ∧ Q ≤ 2 ^ 16 ∧ q < Q ∧ v < V ∧ 1 ≤ n' ∧ 2 * n' < 2 ^ 16 ∧
      2 ^ mSp ≤ (Q * V) / n' ∧ (Q * V) / n' < 2 ^ (mSp + 1) ∧ spVal = (q * V + v) / 2 ^ mSp ∧
      mLoVal = ((q * V + v) % 2 ^ mSp) % 2 ^ 16 ∧ mHiVal = ((q * V + v) % 2 ^ mSp) / 2 ^ 16 ∧
      0 < spVal ∧ 0 < q)
    (hfit_p : ∀ i, Fits 16 (WordEncoding.encode
      ((⟨16, V, barrettMuLo 16 V, barrettMuHi 16 V, mSp⟩ : LeafSpillParams), (q, v)) i))
    (hfit_u : ∀ i, Fits 16 (WordEncoding.encode
      ((⟨16, V, barrettMuLo 16 V, barrettMuHi 16 V, mSp⟩ : LeafSpillParams),
        (⟨spVal, mLoVal, mHiVal⟩ : LeafSpillWord)) i)) :
    let sp : LeafSpillParams := ⟨16, V, barrettMuLo 16 V, barrettMuHi 16 V, mSp⟩
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp, (q, v)) ∧
      (∀ i, x.regs (res i) = 0) ∧ memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y =
        (Memory.spec 16).clientState (memoryState f x) (packLeafSpilloverGenProg (sp, (q, v))) ∧
      (∀ i, y.regs (res i) =
        WordEncoding.encode
          ((Memory.spec 16).clientResult (memoryState f x)
            (packLeafSpilloverGenProg (sp, (q, v)))) i) ∧
      y.regs (res 0) = spVal ∧ y.regs (res 1) = mLoVal ∧ y.regs (res 2) = mHiVal ∧
      y.mem = (fun _ => 0) ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode (sp, (⟨spVal, mLoVal, mHiVal⟩ : LeafSpillWord)) ∧
      (∀ i, x.regs (res i) = 0) ∧ memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y =
        (Memory.spec 16).clientState (memoryState f x)
          (unpackLeafSpilloverGenProg (sp, ⟨spVal, mLoVal, mHiVal⟩)) ∧
      (∀ i, y.regs (res i) =
        WordEncoding.encode
          ((Memory.spec 16).clientResult (memoryState f x)
            (unpackLeafSpilloverGenProg (sp, ⟨spVal, mLoVal, mHiVal⟩))) i) ∧
      y.regs (res 0) = q ∧ y.regs (res 1) = v ∧ y.mem = (fun _ => 0) ∧ y ≠ x) := by
  obtain ⟨hVw, hQw, hq, hv, hn1, h2n, hlog1, hlog2, hspV, hloV, hhiV, hsp_nz, hq_nz⟩ := h1
  have hmSp : mSp = Spillover.memBits (Q * V) n' := le_antisymm
    (Nat.le_log_of_pow_le Nat.one_lt_two hlog1)
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by have := Nat.two_pow_pos mSp; omega) hlog2))
  intro sp
  let sw : LeafSpillWord := ⟨spVal, mLoVal, mHiVal⟩
  let s₀ : Memory.State := ⟨fun _ => 0, 0⟩
  have hwf0 : Memory.WellFormed 16 s₀ := ⟨by decide, fun _ => Nat.two_pow_pos 16⟩
  have hP_lt : q * V + v < Q * V := Nat.mul_comm q V ▸ Nat.mul_add_lt_mul_of_lt_of_lt hq hv
  let enc := Spillover.encode n' (⟨q * V + v, hP_lt⟩ : Fin (Q * V))
  obtain ⟨hpre_p, hft_p⟩ := packLeafSpillover_framedTriple (w := 16) (sp := sp) (s := s₀)
    rfl (by decide) rfl hVw hmSp hQw hq hv ((Spillover.spillUniv_le_two_mul hn1).trans h2n.le)
  have hsw_lo : mLoVal < 2 ^ 16 := hloV ▸ Nat.mod_lt _ (by decide)
  have hsw_eq : mLoVal + mHiVal * 2 ^ 16 = enc.2.val := by
    rw [hloV, hhiV, hmSp, Nat.mul_comm _ (2 ^ 16)]
    exact Nat.mod_add_div _ _
  obtain ⟨hpre_u, hft_u⟩ := unpackLeafSpillover_framedTriple (w := 16) (k := enc.1) (m := enc.2)
    (sw := sw) (sp := sp) (s := s₀) rfl (by decide) rfl hVw rfl rfl hmSp hQw
    (by dsimp only [sw, enc, Spillover.encode]; rw [hspV, hmSp]) hsw_eq hsw_lo
    (by rw [Spillover.decodeVal_encode]; exact hP_lt)
  constructor
  · obtain ⟨r, _, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_packLeafSpilloverGen
    obtain ⟨x, y, hsrc, hres0, hms, hex, hm, hout⟩ :=
      hrun 16 (sp, (q, v)) s₀ hfit_p hwf0 hpre_p hft_p.validHistory
    obtain ⟨ht, hsp_e, hm_e, hlo_e, _⟩ := hft_p.post
    have hlo_w : _ < 2 ^ 16 := hlo_e.trans_le (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _))
    have hme := hm_e.trans hsw_eq.symm
    have hr0 : y.regs (res 0) = spVal :=
      (hout 0).trans (by rw [hms]; exact hsp_e.trans (by rw [hspV, hmSp]; rfl))
    set out := (Memory.spec 16).clientResult s₀ (packLeafSpilloverGenProg (sp, (q, v)))
    have h1 : out.mLo = mLoVal := by omega
    have h2 : out.mHi = mHiVal := by omega
    exact ⟨r, _, f, src, res, c, x, y, hnw, hsrc, hres0, hms, hex, hm, hout, hr0,
      (hout 1).trans (by rw [hms]; exact h1), (hout 2).trans (by rw [hms]; exact h2),
      congrArg Memory.State.mem ((hms ▸ hm).trans ht),
      fun heq => by have := hres0 0; rw [← heq, hr0] at this; omega⟩
  · obtain ⟨r, _, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_unpackLeafSpilloverGen
    obtain ⟨x, y, hsrc, hres0, hms, hex, hm, hout⟩ :=
      hrun 16 (sp, sw) s₀ hfit_u hwf0 hpre_u hft_u.validHistory
    obtain ⟨ht, hq_e, hv_e, _, _, _⟩ := hft_u.post
    have hdec := Spillover.decodeVal_encode n' ⟨q * V + v, hP_lt⟩
    have hr0 : y.regs (res 0) = q := (hout 0).trans (by
      rw [hms]
      exact hq_e.trans (by
        rw [hdec]
        dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < V),
          Nat.div_eq_of_lt hv, Nat.zero_add]))
    exact ⟨r, _, f, src, res, c, x, y, hnw, hsrc, hres0, hms, hex, hm, hout, hr0,
      (hout 1).trans (by
        rw [hms]
        exact hv_e.trans (by
          rw [hdec]
          dsimp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv])),
      congrArg Memory.State.mem ((hms ▸ hm).trans ht),
      fun heq => by have := hres0 0; rw [← heq, hr0] at this; omega⟩

private theorem runLeafSlotWritePair {a₁ a₂ : BitAccess} {mLo₁ mHi₁ mLo₂ mHi₂ : ℕ}
    (h₁ : a₁.wordBits = 16 ∧ a₁.width ≤ 32 ∧ a₁.bitPos + a₁.width ≤ 64 ∧
      (16 < a₁.width → a₁.bitPos + 16 < 2 ^ 16) ∧ a₁.base + packedWords 64 1 16 ≤ 8)
    (h₂ : a₂.wordBits = 16 ∧ a₂.width ≤ 32 ∧ a₂.bitPos + a₂.width ≤ 64 ∧
      (16 < a₂.width → a₂.bitPos + 16 < 2 ^ 16) ∧ a₂.base + packedWords 64 1 16 ≤ 8)
    (hfit₁ : ∀ i, Fits 16 (WordEncoding.encode (a₁, (mLo₁, mHi₁)) i))
    (hfit₂ : ∀ i, Fits 16 (WordEncoding.encode (a₂, (mLo₂, mHi₂)) i)) :
    let m₁ := writeLeafSlot a₁.base a₁.bitPos a₁.width 16 (fun _ => 0) mLo₁ mHi₁
    let m₂ := writeLeafSlot a₂.base a₂.bitPos a₂.width 16 m₁ mLo₂ mHi₂
    ∃ (rW T₁ T₂ : ℕ) (fW : Fin rW) (srcW : Fin 6 → Fin rW) (cW : Code .exact rW)
      (x₁ y₁ x₂ y₂ : Data rW),
      ¬cW.ReadsWidth ∧
      x₁.regs ∘ srcW = WordEncoding.encode (a₁, (mLo₁, mHi₁)) ∧
      memoryState fW x₁ = ⟨fun _ => 0, 8⟩ ∧ ExecWithin 16 cW x₁ y₁ T₁ ∧
      memoryState fW y₁ =
        (Memory.spec 16).clientState (memoryState fW x₁)
          (writeLeafSlotGenProg (a₁, (mLo₁, mHi₁))) ∧
      y₁.mem = m₁ ∧
      x₂.regs ∘ srcW = WordEncoding.encode (a₂, (mLo₂, mHi₂)) ∧
      memoryState fW x₂ = ⟨m₁, 8⟩ ∧ ExecWithin 16 cW x₂ y₂ T₂ ∧
      memoryState fW y₂ =
        (Memory.spec 16).clientState (memoryState fW x₂)
          (writeLeafSlotGenProg (a₂, (mLo₂, mHi₂))) ∧
      y₂.mem = m₂ := by
  intro m₁ m₂
  have hwf0 : Memory.WellFormed 16 ⟨fun _ => 0, 8⟩ := ⟨by decide, fun _ => Nat.two_pow_pos 16⟩
  have hwf1 : Memory.WellFormed 16 ⟨m₁, 8⟩ := ⟨show 8 < 2 ^ 16 by decide, fun a => by
    dsimp only [Fits, m₁]
    exact writeLeafSlot_lt_two_pow h₁.2.1 (fun _ => Nat.two_pow_pos 16) a⟩
  obtain ⟨rW, _, fW, srcW, _, cW, hnw, hrun⟩ := runNativeShared realizes_writeLeafSlotGen
  have hft1 := writeLeafSlotGenProg_framedTriple (w := 16) (totalBits := 64) (a := a₁)
    (mLo := mLo₁) (mHi := mHi₁) (s := ⟨fun _ => 0, 8⟩) h₁.1 h₁.2.1 h₁.2.2.1 hwf0 h₁.2.2.2.2
  have hft2 := writeLeafSlotGenProg_framedTriple (w := 16) (totalBits := 64) (a := a₂)
    (mLo := mLo₂) (mHi := mHi₂) (s := ⟨m₁, 8⟩) h₂.1 h₂.2.1 h₂.2.2.1 hwf1 h₂.2.2.2.2
  obtain ⟨x₁, y₁, hsrc₁, _, hms₁, hex₁, hm₁, _⟩ := hrun 16 (a₁, (mLo₁, mHi₁)) ⟨fun _ => 0, 8⟩
    hfit₁ hwf0 ⟨64, h₁.1, by decide, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, h₁.2.2.2.2⟩ hft1.validHistory
  obtain ⟨x₂, y₂, hsrc₂, _, hms₂, hex₂, hm₂, _⟩ := hrun 16 (a₂, (mLo₂, mHi₂)) ⟨m₁, 8⟩
    hfit₂ hwf1 ⟨64, h₂.1, by decide, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2⟩ hft2.validHistory
  exact ⟨rW, _, _, fW, srcW, cW, x₁, y₁, x₂, y₂, hnw, hsrc₁, hms₁, hex₁, hm₁,
    congrArg Memory.State.mem ((hms₁ ▸ hm₁).trans hft1.post), hsrc₂, hms₂, hex₂, hm₂,
    congrArg Memory.State.mem ((hms₂ ▸ hm₂).trans hft2.post)⟩

private theorem runLeafSlotReadPair {a₁ a₂ : BitAccess} {m : ℕ → ℕ} {rLo₁ rHi₁ rLo₂ rHi₂ : ℕ}
    (hm_fit : ∀ a, m a < 2 ^ 16)
    (h₁ : a₁.wordBits = 16 ∧ a₁.width ≤ 32 ∧ a₁.bitPos + a₁.width ≤ 64 ∧
      (16 < a₁.width → a₁.bitPos + 16 < 2 ^ 16) ∧ a₁.base + packedWords 64 1 16 ≤ 8)
    (h₂ : a₂.wordBits = 16 ∧ a₂.width ≤ 32 ∧ a₂.bitPos + a₂.width ≤ 64 ∧
      (16 < a₂.width → a₂.bitPos + 16 < 2 ^ 16) ∧ a₂.base + packedWords 64 1 16 ≤ 8)
    (hfit₁ : ∀ i, Fits 16 (WordEncoding.encode a₁ i))
    (hfit₂ : ∀ i, Fits 16 (WordEncoding.encode a₂ i))
    (hr₁ : readLeafSlot a₁.base a₁.bitPos a₁.width 16 m = (rLo₁, rHi₁))
    (hr₂ : readLeafSlot a₂.base a₂.bitPos a₂.width 16 m = (rLo₂, rHi₂)) :
    ∃ (rR T₁ T₂ : ℕ) (fR : Fin rR) (srcR : Fin 4 → Fin rR) (resR : Fin 2 → Fin rR)
      (cR : Code .exact rR) (x₁ y₁ x₂ y₂ : Data rR),
      ¬cR.ReadsWidth ∧
      x₁.regs ∘ srcR = WordEncoding.encode a₁ ∧ (∀ i, x₁.regs (resR i) = 0) ∧
      memoryState fR x₁ = ⟨m, 8⟩ ∧ ExecWithin 16 cR x₁ y₁ T₁ ∧
      memoryState fR y₁ =
        (Memory.spec 16).clientState (memoryState fR x₁) (readLeafSlotGenProg a₁) ∧
      (∀ i, y₁.regs (resR i) =
        WordEncoding.encode
          ((Memory.spec 16).clientResult (memoryState fR x₁) (readLeafSlotGenProg a₁)) i) ∧
      y₁.regs (resR 0) = rLo₁ ∧ y₁.regs (resR 1) = rHi₁ ∧ y₁.mem = m ∧
      x₂.regs ∘ srcR = WordEncoding.encode a₂ ∧ (∀ i, x₂.regs (resR i) = 0) ∧
      memoryState fR x₂ = ⟨m, 8⟩ ∧ ExecWithin 16 cR x₂ y₂ T₂ ∧
      memoryState fR y₂ =
        (Memory.spec 16).clientState (memoryState fR x₂) (readLeafSlotGenProg a₂) ∧
      (∀ i, y₂.regs (resR i) =
        WordEncoding.encode
          ((Memory.spec 16).clientResult (memoryState fR x₂) (readLeafSlotGenProg a₂)) i) ∧
      y₂.regs (resR 0) = rLo₂ ∧ y₂.regs (resR 1) = rHi₂ ∧ y₂.mem = m := by
  have hwf : Memory.WellFormed 16 ⟨m, 8⟩ := ⟨show 8 < 2 ^ 16 by decide, hm_fit⟩
  obtain ⟨rR, _, fR, srcR, resR, cR, hnw, hrun⟩ := runNativeShared realizes_readLeafSlotGen
  have hft1 := readLeafSlotGenProg_framedTriple (w := 16) (totalBits := 64) (a := a₁) (s := ⟨m, 8⟩)
    h₁.1 (by decide) h₁.2.2.1 h₁.2.2.2.2
  have hft2 := readLeafSlotGenProg_framedTriple (w := 16) (totalBits := 64) (a := a₂) (s := ⟨m, 8⟩)
    h₂.1 (by decide) h₂.2.2.1 h₂.2.2.2.2
  obtain ⟨x₁, y₁, hsrc₁, hres₁, hms₁, hex₁, hm₁, hout₁⟩ := hrun 16 a₁ ⟨m, 8⟩
    hfit₁ hwf ⟨64, h₁.1, by decide, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, h₁.2.2.2.2⟩ hft1.validHistory
  obtain ⟨x₂, y₂, hsrc₂, hres₂, hms₂, hex₂, hm₂, hout₂⟩ := hrun 16 a₂ ⟨m, 8⟩
    hfit₂ hwf ⟨64, h₂.1, by decide, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2⟩ hft2.validHistory
  have hc1 := hft1.post.1.trans hr₁
  have hc2 := hft2.post.1.trans hr₂
  exact ⟨rR, _, _, fR, srcR, resR, cR, x₁, y₁, x₂, y₂, hnw, hsrc₁, hres₁, hms₁, hex₁, hm₁, hout₁,
    (hout₁ 0).trans (by rw [hms₁, hc1]; rfl), (hout₁ 1).trans (by rw [hms₁, hc1]; rfl),
    congrArg Memory.State.mem ((hms₁ ▸ hm₁).trans hft1.post.2),
    hsrc₂, hres₂, hms₂, hex₂, hm₂, hout₂,
    (hout₂ 0).trans (by rw [hms₂, hc2]; rfl), (hout₂ 1).trans (by rw [hms₂, hc2]; rfl),
    congrArg Memory.State.mem ((hms₂ ▸ hm₂).trans hft2.post.2)⟩

/-- Concrete cross-word (`bitPos = 13, k = 7, w = 16`, spanning words `0` and `1`) bitstream laws
and native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) checks for `writeBitsAtGenProg` and
`readBitsAtGenProg`. -/
theorem test_native_bitstream_cross_word_write_read :
    let a : BitAccess := ⟨0, 13, 7, 16⟩
    let m₀ : ℕ → ℕ := fun addr => if addr = 0 then 1365 else if addr = 1 then 43690 else 777
    let m₁ := writeBitsAt 0 13 7 16 m₀ 93
    readBitsAt 0 13 7 16 m₁ = 93 ∧
    readBitsAt 0 0 13 16 m₁ = readBitsAt 0 0 13 16 m₀ ∧
    readBitsAt 0 20 12 16 m₁ = readBitsAt 0 20 12 16 m₀ ∧
    m₁ 4 = m₀ 4 ∧
    (∃ (rW TW : ℕ) (fW : Fin rW) (srcW : Fin 5 → Fin rW) (cW : Code .exact rW) (x y : Data rW),
      ¬cW.ReadsWidth ∧ x.regs ∘ srcW = WordEncoding.encode (a, 93) ∧
      memoryState fW x = ⟨m₀, 4⟩ ∧ ExecWithin 16 cW x y TW ∧
      memoryState fW y =
        (Memory.spec 16).clientState (memoryState fW x) (writeBitsAtGenProg (a, 93)) ∧
      readBitsAt 0 13 7 16 y.mem = 93 ∧ y.mem = m₁ ∧ y ≠ x) ∧
    (∃ (rR TR : ℕ) (fR : Fin rR) (srcR : Fin 4 → Fin rR) (resR : Fin 1 → Fin rR)
      (cR : Code .exact rR) (x y : Data rR),
      ¬cR.ReadsWidth ∧ x.regs ∘ srcR = WordEncoding.encode a ∧ x.regs (resR 0) = 0 ∧
      memoryState fR x = ⟨m₁, 4⟩ ∧ ExecWithin 16 cR x y TR ∧
      memoryState fR y = (Memory.spec 16).clientState (memoryState fR x) (readBitsAtGenProg a) ∧
      (∀ i, y.regs (resR i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState fR x)
          (readBitsAtGenProg a)) i) ∧
      y.regs (resR 0) = 93 ∧ y.mem = m₁ ∧ y ≠ x) := by
  intro a m₀ m₁
  have hself : readBitsAt 0 13 7 16 m₁ = 93 := readBitsAt_writeBitsAt_self 0 13 7 16 m₀ (by decide)
  have hwf0 : Memory.WellFormed 16 ⟨m₀, 4⟩ :=
    ⟨by decide, fun addr => by dsimp only [Fits, m₀]; split_ifs <;> decide⟩
  have hwf1 : Memory.WellFormed 16 ⟨m₁, 4⟩ := ⟨by decide, fun addr => by
    dsimp only [Fits, m₁]
    exact writeBitsAt_lt_two_pow (by decide) hwf0.mem_fits 93 _⟩
  have hpre (m : ℕ → ℕ) : BitAccessPre 16 a ⟨m, 4⟩ :=
    ⟨32, rfl, by decide, by decide, by decide, show 0 + packedWords 32 1 16 ≤ 4 by decide⟩
  refine ⟨hself,
    by dsimp only [m₁]
       exact readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)) m₀ 93,
    by dsimp only [m₁]
       exact readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)) m₀ 93,
    by dsimp only [m₁]
       exact writeBitsAt_outside (totalBits := 32) (by decide) (by decide) m₀ 93 (by decide),
    ?_, ?_⟩
  · obtain ⟨rW, _, fW, srcW, _, cW, hnw, hrun⟩ := runNativeShared realizes_writeBitsAtGen
    have hftW := writeBitsAtGenProg_framedTriple (w := 16) (totalBits := 32) (a := a) (val := 93)
      (s := ⟨m₀, 4⟩) rfl (by decide) (by decide) hwf0 (by decide)
    obtain ⟨x, y, hsrc, _, hms, hex, hm, _⟩ := hrun 16 (a, 93) ⟨m₀, 4⟩
      (fun i => by fin_cases i <;> decide) hwf0 (hpre _) hftW.validHistory
    have hym : y.mem = m₁ := by
      have h := congrArg Memory.State.mem ((hms ▸ hm).trans hftW.post)
      dsimp only [memoryState, a] at h
      exact h
    have hxm : x.mem = m₀ := congrArg Memory.State.mem hms
    exact ⟨rW, _, fW, srcW, cW, x, y, hnw, hsrc, hms, hex, hm, hym ▸ hself, hym,
      fun heq => by
        have h0 := hym ▸ hself
        rw [heq, hxm] at h0
        dsimp only [m₀] at h0
        exact absurd h0 (by decide)⟩
  · obtain ⟨rR, _, fR, srcR, resR, cR, hnw, hrun⟩ := runNativeShared realizes_readBitsAtGen
    have hftR := readBitsAtGenProg_framedTriple (w := 16) (totalBits := 32) (a := a) (s := ⟨m₁, 4⟩)
      rfl (by decide) (by decide) (by decide)
    obtain ⟨x, y, hsrc, hres, hms, hex, hm, hout⟩ := hrun 16 a ⟨m₁, 4⟩
      (fun i => by fin_cases i <;> decide) hwf1 (hpre _) hftR.validHistory
    have hr0 : y.regs (resR 0) = 93 := (hout 0).trans (by
      rw [hms]
      have h := hftR.post.1
      dsimp only [a] at h
      exact h.trans hself)
    exact ⟨rR, _, fR, srcR, resR, cR, x, y, hnw, hsrc, hres 0, hms, hex, hm, hout, hr0,
      congrArg Memory.State.mem ((hms ▸ hm).trans hftR.post.2),
      fun heq => by have := hres 0; rw [← heq, hr0] at this; omega⟩

/-- Concrete two-word (`mSp = 20 > 16`), zero-width (`mSp = 0`), bounds, round-trip, and
disjoint-preservation checks on `readLeafSlot` / `writeLeafSlot`. -/
theorem test_leafSlot_pure_cross_word_and_disjoint :
    let m₀ : ℕ → ℕ := fun a => if a = 2 then 43690 else 0
    let m₁ := writeLeafSlot 0 11 20 16 m₀ 4660 11
    let m₂ := writeLeafSlot 0 31 20 16 m₁ 51966 7
    let mZ := writeLeafSlot 0 11 0 16 m₁ 999 9
    let mF := writeBitsAt 0 0 11 16 m₂ 1357
    readLeafSlotVal 0 11 20 16 m₁ = 4660 + 11 * 2 ^ 16 ∧
    readLeafSlot 0 11 20 16 m₂ = (4660, 11) ∧ readLeafSlot 0 31 20 16 m₂ = (51966, 7) ∧
    readLeafSlot 0 11 0 16 mZ = (0, 0) ∧ mZ 1 = m₁ 1 ∧
    readLeafSlot 0 11 20 16 mF = (4660, 11) ∧ readBitsAt 0 0 11 16 mF = 1357 ∧
    readBitsAt 0 51 13 16 m₂ = readBitsAt 0 51 13 16 m₀ ∧
    (readLeafSlot 0 11 20 16 m₂).1 < 2 ^ 16 ∧ (readLeafSlot 0 11 20 16 m₂).2 < 2 ^ 4 ∧
    readLeafSlotVal 0 11 20 16 m₂ < 2 ^ 20 := by
  intro m₀ m₁ m₂ mZ mF
  have hd_sl := readLeafSlot_writeLeafSlot_of_disjoint (base := 0) (off₁ := 31) (mSp₁ := 20)
    (off₂ := 11) (mSp₂ := 20) (w := 16) (mLo := 51966) (mHi := 7) (by decide) (Or.inr (by decide))
    m₁
  have hd_fb := readLeafSlot_writeBitsAt_of_disjoint (base := 0) (bitOff := 0) (width := 11)
    (slotOff := 11) (mSp := 20) (w := 16) (val := 1357) (by decide) (Or.inl (by decide)) m₂
  have hbd := readLeafSlot_bounds 0 11 20 16 m₂
  refine ⟨readLeafSlotVal_writeLeafSlot_self (by decide) (by decide) (by decide) m₀,
    by rw [hd_sl]; dsimp only [m₁, m₀]; decide, by dsimp only [m₂, m₁, m₀]; decide,
    by dsimp only [mZ, m₁, m₀]; decide, rfl, by rw [hd_fb, hd_sl]; dsimp only [m₁, m₀]; decide,
    readBitsAt_writeBitsAt_self 0 0 11 16 _ (by decide), ?_, hbd.1, hbd.2.1, hbd.2.2⟩
  dsimp only [m₂, m₁]
  rw [readBitsAt_writeLeafSlot_of_disjoint (by decide) (Or.inl (by decide)),
    readBitsAt_writeLeafSlot_of_disjoint (by decide) (Or.inl (by decide))]

/-- Native `ExecWithin 16` pack/unpack round-trips: normal (`V = 50, mSp = 11`) and Barrett
`diffHi = 0 ∧ V ≤ diffLo` correction (`V = 3, mSp = 8`), stating both pack and unpack for both
cases. -/
theorem test_native_pack_unpack_normal_and_barrett_v3 :
    let sp1 : LeafSpillParams := ⟨16, 50, barrettMuLo 16 50, barrettMuHi 16 50, 11⟩
    let sp2 : LeafSpillParams := ⟨16, 3, barrettMuLo 16 3, barrettMuHi 16 3, 8⟩
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp1, (321, 37)) ∧
      (∀ i, x.regs (res i) = 0) ∧ memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y =
        (Memory.spec 16).clientState (memoryState f x) (packLeafSpilloverGenProg (sp1, (321, 37))) ∧
      (∀ i, y.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x)
          (packLeafSpilloverGenProg (sp1, (321, 37)))) i) ∧
      y.regs (res 0) = 7 ∧ y.regs (res 1) = 1751 ∧ y.regs (res 2) = 0 ∧
      y.mem = (fun _ => 0) ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp1, (⟨7, 1751, 0⟩ : LeafSpillWord)) ∧
      (∀ i, x.regs (res i) = 0) ∧ memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y =
        (Memory.spec 16).clientState (memoryState f x)
          (unpackLeafSpilloverGenProg (sp1, ⟨7, 1751, 0⟩)) ∧
      (∀ i, y.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x)
          (unpackLeafSpilloverGenProg (sp1, ⟨7, 1751, 0⟩))) i) ∧
      y.regs (res 0) = 321 ∧ y.regs (res 1) = 37 ∧ y.mem = (fun _ => 0) ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp2, (300, 0)) ∧
      (∀ i, x.regs (res i) = 0) ∧ memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y =
        (Memory.spec 16).clientState (memoryState f x) (packLeafSpilloverGenProg (sp2, (300, 0))) ∧
      (∀ i, y.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x)
          (packLeafSpilloverGenProg (sp2, (300, 0)))) i) ∧
      y.regs (res 0) = 3 ∧ y.regs (res 1) = 132 ∧ y.regs (res 2) = 0 ∧
      y.mem = (fun _ => 0) ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp2, (⟨3, 132, 0⟩ : LeafSpillWord)) ∧
      (∀ i, x.regs (res i) = 0) ∧ memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y =
        (Memory.spec 16).clientState (memoryState f x)
          (unpackLeafSpilloverGenProg (sp2, ⟨3, 132, 0⟩)) ∧
      (∀ i, y.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x)
          (unpackLeafSpilloverGenProg (sp2, ⟨3, 132, 0⟩))) i) ∧
      y.regs (res 0) = 300 ∧ y.regs (res 1) = 0 ∧ y.mem = (fun _ => 0) ∧ y ≠ x) := by
  have h1 := runPackUnpackCase (Q := 500) (V := 50) (n' := 8) (mSp := 11) (q := 321) (v := 37)
    (spVal := 7) (mLoVal := 1751) (mHiVal := 0) (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
  have h2 := runPackUnpackCase (Q := 1000) (V := 3) (n' := 8) (mSp := 8) (q := 300) (v := 0)
    (spVal := 3) (mLoVal := 132) (mHiVal := 0) (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Native `ExecWithin 16` pack/unpack round-trip at `V = 40522, Q = 65535, n' = 8, mSp = 28 > 16`,
exercising `addCarry` carry (`50028 + 25051 ≥ 2 ^ 16`) and Barrett `0 < diffHi` borrow. -/
theorem test_native_pack_unpack_barrett_borrow_and_carry :
    let sp : LeafSpillParams := ⟨16, 40522, barrettMuLo 16 40522, barrettMuHi 16 40522, 28⟩
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp, (65534, 25051)) ∧
      (∀ i, x.regs (res i) = 0) ∧ memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y =
        (Memory.spec 16).clientState (memoryState f x)
          (packLeafSpilloverGenProg (sp, (65534, 25051))) ∧
      (∀ i, y.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x)
          (packLeafSpilloverGenProg (sp, (65534, 25051)))) i) ∧
      y.regs (res 0) = 9 ∧ y.regs (res 1) = 9543 ∧ y.regs (res 2) = 3657 ∧
      y.mem = (fun _ => 0) ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp, (⟨9, 9543, 3657⟩ : LeafSpillWord)) ∧
      (∀ i, x.regs (res i) = 0) ∧ memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y =
        (Memory.spec 16).clientState (memoryState f x)
          (unpackLeafSpilloverGenProg (sp, ⟨9, 9543, 3657⟩)) ∧
      (∀ i, y.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x)
          (unpackLeafSpilloverGenProg (sp, ⟨9, 9543, 3657⟩))) i) ∧
      y.regs (res 0) = 65534 ∧ y.regs (res 1) = 25051 ∧ y.mem = (fun _ => 0) ∧ y ≠ x) :=
  runPackUnpackCase (Q := 65535) (V := 40522) (n' := 8) (mSp := 28) (q := 65534) (v := 25051)
    (spVal := 9) (mLoVal := 9543) (mHiVal := 3657) (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)

/-- Native `ExecWithin 16` pack/unpack round-trip in the degenerate `V = 1` (`sp.valBound ≤ 1`)
branch (`Q = 500, n' = 8, mSp = 5, q = 321, v = 0`). -/
theorem test_native_pack_unpack_unit_valBound :
    let sp : LeafSpillParams := ⟨16, 1, barrettMuLo 16 1, barrettMuHi 16 1, 5⟩
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 7 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp, (321, 0)) ∧
      (∀ i, x.regs (res i) = 0) ∧ memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y =
        (Memory.spec 16).clientState (memoryState f x) (packLeafSpilloverGenProg (sp, (321, 0))) ∧
      (∀ i, y.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x)
          (packLeafSpilloverGenProg (sp, (321, 0)))) i) ∧
      y.regs (res 0) = 10 ∧ y.regs (res 1) = 1 ∧ y.regs (res 2) = 0 ∧
      y.mem = (fun _ => 0) ∧ y ≠ x) ∧
    (∃ (r T : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 2 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (sp, (⟨10, 1, 0⟩ : LeafSpillWord)) ∧
      (∀ i, x.regs (res i) = 0) ∧ memoryState f x = ⟨fun _ => 0, 0⟩ ∧ ExecWithin 16 c x y T ∧
      memoryState f y =
        (Memory.spec 16).clientState (memoryState f x)
          (unpackLeafSpilloverGenProg (sp, ⟨10, 1, 0⟩)) ∧
      (∀ i, y.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x)
          (unpackLeafSpilloverGenProg (sp, ⟨10, 1, 0⟩))) i) ∧
      y.regs (res 0) = 321 ∧ y.regs (res 1) = 0 ∧ y.mem = (fun _ => 0) ∧ y ≠ x) :=
  runPackUnpackCase (Q := 500) (V := 1) (n' := 8) (mSp := 5) (q := 321) (v := 0)
    (spVal := 10) (mLoVal := 1) (mHiVal := 0) (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)

/-- Shared-code native `ExecWithin 16` (`¬ReadsWidth`): ONE compiled `cW` and ONE compiled `cR`,
each run on BOTH an active 20-bit cross-word slot (`y ≠ x`) and a zero-width no-op (`mSp = 0`). -/
theorem test_native_leafSlot_write_read_shared_code :
    let aActive : BitAccess := ⟨0, 11, 20, 16⟩; let aZero : BitAccess := ⟨0, 11, 0, 16⟩
    let m₁ := writeLeafSlot 0 11 20 16 (fun _ => 0) 4660 11
    (∃ (rW T₁ T₀ : ℕ) (fW : Fin rW) (srcW : Fin 6 → Fin rW) (cW : Code .exact rW)
      (x₁ y₁ x₀ y₀ : Data rW),
      ¬cW.ReadsWidth ∧ x₁.regs ∘ srcW = WordEncoding.encode (aActive, (4660, 11)) ∧
      memoryState fW x₁ = ⟨fun _ => 0, 8⟩ ∧ ExecWithin 16 cW x₁ y₁ T₁ ∧
      memoryState fW y₁ =
        (Memory.spec 16).clientState (memoryState fW x₁)
          (writeLeafSlotGenProg (aActive, (4660, 11))) ∧
      readLeafSlotVal 0 11 20 16 y₁.mem = 4660 + 11 * 2 ^ 16 ∧ y₁ ≠ x₁ ∧
      x₀.regs ∘ srcW = WordEncoding.encode (aZero, (999, 9)) ∧
      memoryState fW x₀ = ⟨m₁, 8⟩ ∧ ExecWithin 16 cW x₀ y₀ T₀ ∧
      memoryState fW y₀ =
        (Memory.spec 16).clientState (memoryState fW x₀)
          (writeLeafSlotGenProg (aZero, (999, 9))) ∧
      y₀.mem = m₁ ∧ readLeafSlotVal 0 11 20 16 y₀.mem = 4660 + 11 * 2 ^ 16) ∧
    (∃ (rR T₁ T₀ : ℕ) (fR : Fin rR) (srcR : Fin 4 → Fin rR) (resR : Fin 2 → Fin rR)
      (cR : Code .exact rR) (x₁ y₁ x₀ y₀ : Data rR),
      ¬cR.ReadsWidth ∧ x₁.regs ∘ srcR = WordEncoding.encode aActive ∧
      (∀ i, x₁.regs (resR i) = 0) ∧ memoryState fR x₁ = ⟨m₁, 8⟩ ∧ ExecWithin 16 cR x₁ y₁ T₁ ∧
      memoryState fR y₁ =
        (Memory.spec 16).clientState (memoryState fR x₁) (readLeafSlotGenProg aActive) ∧
      (∀ i, y₁.regs (resR i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState fR x₁)
          (readLeafSlotGenProg aActive)) i) ∧
      y₁.regs (resR 0) = 4660 ∧ y₁.regs (resR 1) = 11 ∧ y₁.mem = m₁ ∧ y₁ ≠ x₁ ∧
      x₀.regs ∘ srcR = WordEncoding.encode aZero ∧ (∀ i, x₀.regs (resR i) = 0) ∧
      memoryState fR x₀ = ⟨m₁, 8⟩ ∧ ExecWithin 16 cR x₀ y₀ T₀ ∧
      memoryState fR y₀ =
        (Memory.spec 16).clientState (memoryState fR x₀) (readLeafSlotGenProg aZero) ∧
      (∀ i, y₀.regs (resR i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState fR x₀)
          (readLeafSlotGenProg aZero)) i) ∧
      y₀.regs (resR 0) = 0 ∧ y₀.regs (resR 1) = 0 ∧ y₀.mem = m₁) := by
  intro aActive aZero m₁
  have hval1 : readLeafSlotVal 0 11 20 16 m₁ = 4660 + 11 * 2 ^ 16 :=
    readLeafSlotVal_writeLeafSlot_self (by decide) (by decide) (by decide) _
  have hread1 : readLeafSlot 0 11 20 16 m₁ = (4660, 11) := by dsimp only [m₁]; decide
  constructor
  · obtain ⟨rW, T₁, T₀, fW, srcW, cW, x₁, y₁, x₀, y₀, hnw, hsrc₁, hms₁, hex₁, hm₁, hy1_mem,
        hsrc₀, hms₀, hex₀, hm₀, hy0_mem⟩ :=
      runLeafSlotWritePair (a₁ := aActive) (a₂ := aZero) (mLo₁ := 4660) (mHi₁ := 11)
        (mLo₂ := 999) (mHi₂ := 9) (by decide) (by decide)
        (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    dsimp only [aActive, aZero] at hy1_mem hms₀ hy0_mem
    have hy1_m1 : y₁.mem = m₁ := hy1_mem
    have hy0_m1 : y₀.mem = m₁ := hy0_mem.trans (by dsimp only [writeLeafSlot]; rfl)
    have hms₀' : memoryState fW x₀ = ⟨m₁, 8⟩ := hms₀
    have hx1_mem : x₁.mem = fun _ => 0 := congrArg Memory.State.mem hms₁
    exact ⟨rW, T₁, T₀, fW, srcW, cW, x₁, y₁, x₀, y₀, hnw, hsrc₁, hms₁, hex₁, hm₁, hy1_m1 ▸ hval1,
      fun heq => by
        have h0 := hy1_m1 ▸ hval1
        rw [heq, hx1_mem] at h0
        exact absurd h0 (by decide),
      hsrc₀, hms₀', hex₀, hm₀, hy0_m1, hy0_m1 ▸ hval1⟩
  · obtain ⟨rR, T₁, T₀, fR, srcR, resR, cR, x₁, y₁, x₀, y₀, hnw, hsrc₁, hres₁, hms₁, hex₁, hm₁,
        hout₁, hr10, hr11, hy1_mem, hsrc₀, hres₀, hms₀, hex₀, hm₀, hout₀, hr00, hr01, hy0_mem⟩ :=
      runLeafSlotReadPair (a₁ := aActive) (a₂ := aZero) (m := m₁) (rLo₁ := 4660) (rHi₁ := 11)
        (rLo₂ := 0) (rHi₂ := 0)
        (fun a => writeLeafSlot_lt_two_pow (by decide) (fun _ => Nat.two_pow_pos 16) a)
        (by decide) (by decide) (fun i => by fin_cases i <;> decide)
        (fun i => by fin_cases i <;> decide) hread1 rfl
    exact ⟨rR, T₁, T₀, fR, srcR, resR, cR, x₁, y₁, x₀, y₀, hnw, hsrc₁, hres₁, hms₁, hex₁, hm₁,
      hout₁, hr10, hr11, hy1_mem,
      fun heq => by have := hres₁ 0; rw [← heq, hr10] at this; omega,
      hsrc₀, hres₀, hms₀, hex₀, hm₀, hout₀, hr00, hr01, hy0_mem⟩

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) and distinct-width disjointness checks for the
single-word (`mSp = 10 ≤ 16`) and exact full two-word (`mSp = 32 = 2 * 16`) leaf-slot branches. -/
theorem test_native_leafSlot_single_and_double_word_boundaries :
    let aSingle : BitAccess := ⟨0, 5, 10, 16⟩; let aFull : BitAccess := ⟨0, 15, 32, 16⟩
    let m₁ := writeLeafSlot 0 5 10 16 (fun _ => 0) 682 0
    let m₂ := writeLeafSlot 0 15 32 16 m₁ 4660 43981
    readLeafSlot 0 5 10 16 m₂ = (682, 0) ∧
    readLeafSlotVal 0 15 32 16 m₂ = 4660 + 43981 * 2 ^ 16 ∧
    (∃ (rW T₁ T₂ : ℕ) (fW : Fin rW) (srcW : Fin 6 → Fin rW) (cW : Code .exact rW)
      (x₁ y₁ x₂ y₂ : Data rW),
      ¬cW.ReadsWidth ∧ x₁.regs ∘ srcW = WordEncoding.encode (aSingle, (682, 0)) ∧
      memoryState fW x₁ = ⟨fun _ => 0, 8⟩ ∧ ExecWithin 16 cW x₁ y₁ T₁ ∧
      memoryState fW y₁ =
        (Memory.spec 16).clientState (memoryState fW x₁)
          (writeLeafSlotGenProg (aSingle, (682, 0))) ∧
      y₁.mem = m₁ ∧ y₁ ≠ x₁ ∧
      x₂.regs ∘ srcW = WordEncoding.encode (aFull, (4660, 43981)) ∧
      memoryState fW x₂ = ⟨m₁, 8⟩ ∧ ExecWithin 16 cW x₂ y₂ T₂ ∧
      memoryState fW y₂ =
        (Memory.spec 16).clientState (memoryState fW x₂)
          (writeLeafSlotGenProg (aFull, (4660, 43981))) ∧
      y₂.mem = m₂ ∧ y₂ ≠ x₂) ∧
    (∃ (rR T₁ T₂ : ℕ) (fR : Fin rR) (srcR : Fin 4 → Fin rR) (resR : Fin 2 → Fin rR)
      (cR : Code .exact rR) (x₁ y₁ x₂ y₂ : Data rR),
      ¬cR.ReadsWidth ∧ x₁.regs ∘ srcR = WordEncoding.encode aSingle ∧
      (∀ i, x₁.regs (resR i) = 0) ∧ memoryState fR x₁ = ⟨m₂, 8⟩ ∧ ExecWithin 16 cR x₁ y₁ T₁ ∧
      memoryState fR y₁ =
        (Memory.spec 16).clientState (memoryState fR x₁) (readLeafSlotGenProg aSingle) ∧
      (∀ i, y₁.regs (resR i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState fR x₁)
          (readLeafSlotGenProg aSingle)) i) ∧
      y₁.regs (resR 0) = 682 ∧ y₁.regs (resR 1) = 0 ∧ y₁.mem = m₂ ∧ y₁ ≠ x₁ ∧
      x₂.regs ∘ srcR = WordEncoding.encode aFull ∧ (∀ i, x₂.regs (resR i) = 0) ∧
      memoryState fR x₂ = ⟨m₂, 8⟩ ∧ ExecWithin 16 cR x₂ y₂ T₂ ∧
      memoryState fR y₂ =
        (Memory.spec 16).clientState (memoryState fR x₂) (readLeafSlotGenProg aFull) ∧
      (∀ i, y₂.regs (resR i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState fR x₂)
          (readLeafSlotGenProg aFull)) i) ∧
      y₂.regs (resR 0) = 4660 ∧ y₂.regs (resR 1) = 43981 ∧ y₂.mem = m₂ ∧ y₂ ≠ x₂) := by
  intro aSingle aFull m₁ m₂
  have hdisj : readLeafSlot 0 5 10 16 m₂ = (682, 0) := by
    dsimp only [m₂]
    rw [readLeafSlot_writeLeafSlot_of_disjoint (base := 0) (off₁ := 15) (mSp₁ := 32) (off₂ := 5)
      (mSp₂ := 10) (w := 16) (mLo := 4660) (mHi := 43981) (by decide) (Or.inr (by decide)) m₁]
    dsimp only [m₁]
    decide
  have hval2 : readLeafSlotVal 0 15 32 16 m₂ = 4660 + 43981 * 2 ^ 16 :=
    readLeafSlotVal_writeLeafSlot_self (by decide) (by decide) (by decide) m₁
  have hread2 : readLeafSlot 0 15 32 16 m₂ = (4660, 43981) := by dsimp only [m₂, m₁]; decide
  refine ⟨hdisj, hval2, ?_, ?_⟩
  · obtain ⟨rW, T₁, T₂, fW, srcW, cW, x₁, y₁, x₂, y₂, hnw, hsrc₁, hms₁, hex₁, hm₁, hy1_mem,
        hsrc₂, hms₂, hex₂, hm₂, hy2_mem⟩ :=
      runLeafSlotWritePair (a₁ := aSingle) (a₂ := aFull) (mLo₁ := 682) (mHi₁ := 0)
        (mLo₂ := 4660) (mHi₂ := 43981) (by decide) (by decide)
        (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    dsimp only [aSingle, aFull] at hy1_mem hms₂ hy2_mem
    have hy1_m1 : y₁.mem = m₁ := hy1_mem
    have hy2_m2 : y₂.mem = m₂ := hy2_mem
    have hms₂' : memoryState fW x₂ = ⟨m₁, 8⟩ := hms₂
    have hx1_mem : x₁.mem = fun _ => 0 := congrArg Memory.State.mem hms₁
    have hx2_mem : x₂.mem = m₁ := congrArg Memory.State.mem hms₂'
    exact ⟨rW, T₁, T₂, fW, srcW, cW, x₁, y₁, x₂, y₂, hnw, hsrc₁, hms₁, hex₁, hm₁, hy1_m1,
      fun heq => by
        have h0 : readLeafSlotVal 0 5 10 16 y₁.mem = 682 := by
          rw [hy1_m1]
          dsimp only [m₁]
          decide
        rw [heq, hx1_mem] at h0
        exact absurd h0 (by decide),
      hsrc₂, hms₂', hex₂, hm₂, hy2_m2,
      fun heq => by
        have h0 := hy2_m2 ▸ hval2
        rw [heq, hx2_mem] at h0
        dsimp only [m₁] at h0
        exact absurd h0 (by decide)⟩
  · obtain ⟨rR, T₁, T₂, fR, srcR, resR, cR, x₁, y₁, x₂, y₂, hnw, hsrc₁, hres₁, hms₁, hex₁, hm₁,
        hout₁, hr10, hr11, hy1_mem, hsrc₂, hres₂, hms₂, hex₂, hm₂, hout₂, hr20, hr21, hy2_mem⟩ :=
      runLeafSlotReadPair (a₁ := aSingle) (a₂ := aFull) (m := m₂) (rLo₁ := 682) (rHi₁ := 0)
        (rLo₂ := 4660) (rHi₂ := 43981)
        (fun a => writeLeafSlot_lt_two_pow (by decide)
          (fun b => writeLeafSlot_lt_two_pow (by decide) (fun _ => Nat.two_pow_pos 16) b) a)
        (by decide) (by decide) (fun i => by fin_cases i <;> decide)
        (fun i => by fin_cases i <;> decide) hdisj hread2
    exact ⟨rR, T₁, T₂, fR, srcR, resR, cR, x₁, y₁, x₂, y₂, hnw, hsrc₁, hres₁, hms₁, hex₁, hm₁,
      hout₁, hr10, hr11, hy1_mem,
      fun heq => by have := hres₁ 0; rw [← heq, hr10] at this; omega,
      hsrc₂, hres₂, hms₂, hex₂, hm₂, hout₂, hr20, hr21, hy2_mem,
      fun heq => by have := hres₂ 0; rw [← heq, hr20] at this; omega⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantLeafSpillover

end
