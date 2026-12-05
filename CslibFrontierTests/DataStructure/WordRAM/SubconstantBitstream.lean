/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

/-!
# Concrete and Native Word-RAM Tests for `Bitstream`

Direct tests of arbitrary-bit-offset bitstream access (`Bitstream`) toward `#5349`
([LiLiangYuZhou2024], Sections 3.4 and 5.2) via plain `public import`: pure cross-word
round-trip, disjoint-interval preservation, padded-block outside-word framing, word-boundedness
(`writeBitsAt_lt_two_pow`), two-word width-boundary behavior (`w = 8`, words `[0, 0, 1]`,
`bitPos = 7`, `k = 16` returning `0`), and shared-code native `ExecWithin 16` (`¬ReadsWidth`,
`y ≠ x`) checks for `writeBitsAtGenProg` and `readBitsAtGenProg` across cross-word (`k = 7`),
full-word (`k = w = 16`), and zero-width (`k = 0`) accesses, including
`clientState_readBitsAtGenProg`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantBitstream

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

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

private theorem execWriteCase {r C : ℕ} {fW : Fin r} {srcW : Fin 5 → Fin r} {resW : Fin 0 → Fin r}
    {cW : Code .exact r}
    (hrun : ∀ (w : ℕ) (d : BitAccess × ℕ) (s₀ : Memory.State),
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s₀ →
      BitAccessPre w d.1 s₀ →
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (writeBitsAtGenProg d)) →
      ∃ x y : Data r,
        x.regs ∘ srcW = WordEncoding.encode d ∧ (∀ i, x.regs (resW i) = 0) ∧
        memoryState fW x = s₀ ∧
        ExecWithin w cW x y (C * (memoryCost (writeBitsAtGenProg d) s₀ + 1)) ∧
        memoryState fW y =
          (Memory.spec w).clientState (memoryState fW x) (writeBitsAtGenProg d) ∧
        ∀ i, y.regs (resW i) =
          WordEncoding.encode
            ((Memory.spec w).clientResult (memoryState fW x) (writeBitsAtGenProg d)) i)
    {a : BitAccess} {val : ℕ} {m : ℕ → ℕ}
    (hw : a.wordBits = 16) (hkw : a.width ≤ 16) (hpos : a.bitPos < 32)
    (hfr : a.base + packedWords 32 1 16 ≤ 4) (hwf : Memory.WellFormed 16 ⟨m, 4⟩)
    (hfit : ∀ i, Fits 16 (WordEncoding.encode (a, val) i)) :
    ∃ (T : ℕ) (x y : Data r),
      x.regs ∘ srcW = WordEncoding.encode (a, val) ∧ memoryState fW x = ⟨m, 4⟩ ∧
      ExecWithin 16 cW x y T ∧
      memoryState fW y =
        (Memory.spec 16).clientState (memoryState fW x) (writeBitsAtGenProg (a, val)) ∧
      y.mem = writeBitsAt a.base a.bitPos a.width 16 m val := by
  have hft := writeBitsAtGenProg_framedTriple (w := 16) (totalBits := 32) (a := a) (val := val)
    (s := ⟨m, 4⟩) hw hkw hpos hwf hfr
  obtain ⟨x, y, hsrc, _, hms, hex, hm, _⟩ := hrun 16 (a, val) ⟨m, 4⟩ hfit hwf
    ⟨32, hw, by decide, hkw, hpos, hfr⟩ hft.validHistory
  exact ⟨_, x, y, hsrc, hms, hex, hm, congrArg Memory.State.mem ((hms ▸ hm).trans hft.post)⟩

private theorem execReadCase {r C : ℕ} {fR : Fin r} {srcR : Fin 4 → Fin r} {resR : Fin 1 → Fin r}
    {cR : Code .exact r}
    (hrun : ∀ (w : ℕ) (d : BitAccess) (s₀ : Memory.State),
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s₀ →
      BitAccessPre w d s₀ →
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (readBitsAtGenProg d)) →
      ∃ x y : Data r,
        x.regs ∘ srcR = WordEncoding.encode d ∧ (∀ i, x.regs (resR i) = 0) ∧
        memoryState fR x = s₀ ∧
        ExecWithin w cR x y (C * (memoryCost (readBitsAtGenProg d) s₀ + 1)) ∧
        memoryState fR y =
          (Memory.spec w).clientState (memoryState fR x) (readBitsAtGenProg d) ∧
        ∀ i, y.regs (resR i) =
          WordEncoding.encode
            ((Memory.spec w).clientResult (memoryState fR x) (readBitsAtGenProg d)) i)
    {a : BitAccess} {m : ℕ → ℕ} {expected : ℕ}
    (hw : a.wordBits = 16) (hkw : a.width ≤ 16) (hpos : a.bitPos < 32)
    (hfr : a.base + packedWords 32 1 16 ≤ 4) (hwf : Memory.WellFormed 16 ⟨m, 4⟩)
    (hfit : ∀ i, Fits 16 (WordEncoding.encode a i))
    (hval : readBitsAt a.base a.bitPos a.width 16 m = expected) :
    ∃ (T : ℕ) (x y : Data r),
      x.regs ∘ srcR = WordEncoding.encode a ∧ x.regs (resR 0) = 0 ∧ memoryState fR x = ⟨m, 4⟩ ∧
      ExecWithin 16 cR x y T ∧
      memoryState fR y = (Memory.spec 16).clientState (memoryState fR x) (readBitsAtGenProg a) ∧
      (∀ i, y.regs (resR i) =
        WordEncoding.encode
          ((Memory.spec 16).clientResult (memoryState fR x) (readBitsAtGenProg a)) i) ∧
      y.regs (resR 0) = expected ∧ y.mem = m := by
  have hft := readBitsAtGenProg_framedTriple (w := 16) (totalBits := 32) (a := a) (s := ⟨m, 4⟩)
    hw (by decide) hpos hfr
  obtain ⟨x, y, hsrc, hres, hms, hex, hm, hout⟩ := hrun 16 a ⟨m, 4⟩ hfit hwf
    ⟨32, hw, by decide, hkw, hpos, hfr⟩ hft.validHistory
  exact ⟨_, x, y, hsrc, hres 0, hms, hex, hm, hout,
    (hout 0).trans (by rw [hms]; exact hft.post.1.trans hval),
    congrArg Memory.State.mem ((hms ▸ hm).trans hft.post.2)⟩

/-- Pure bitstream laws: cross-word round-trip (`bitPos = 13, k = 7` and `bitPos = 7, k = 16` at
`w = 16`), disjoint preservation, outside-block framing, word-boundedness, zero-width read/write,
and the documented two-word behavior beyond `k ≤ w` (`w = 8`, words `[0, 0, 1]`, `bitPos = 7`,
`k = 16` gives `0`). -/
theorem test_bitstream_pure_laws_and_two_word_boundary :
    let m₀ : ℕ → ℕ := fun addr => if addr = 0 then 1365 else if addr = 1 then 43690 else 777
    let m₁ := writeBitsAt 0 13 7 16 m₀ 93
    let m₂ := writeBitsAt 0 7 16 16 m₀ 46605
    let mZero := writeBitsAt 0 13 0 16 m₁ 0
    readBitsAt 0 13 7 16 m₁ = 93 ∧
    readBitsAt 0 13 7 16 m₁ < 2 ^ 7 ∧
    readBitsAt 0 0 13 16 m₁ = readBitsAt 0 0 13 16 m₀ ∧
    readBitsAt 0 20 12 16 m₁ = readBitsAt 0 20 12 16 m₀ ∧
    m₁ 4 = m₀ 4 ∧
    (∀ addr, m₁ addr < 2 ^ 16) ∧
    readBitsAt 0 7 16 16 m₂ = 46605 ∧
    readBitsAt 0 0 7 16 m₂ = readBitsAt 0 0 7 16 m₀ ∧
    readBitsAt 0 23 9 16 m₂ = readBitsAt 0 23 9 16 m₀ ∧
    readBitsAt 0 13 0 16 mZero = 0 ∧
    readBitsAt 0 13 7 16 mZero = 93 ∧
    readBitsAt 0 7 16 8 (fun addr => if addr = 2 then 1 else 0) = 0 := by
  intro m₀ m₁ m₂ mZero
  have hfit₀ : ∀ addr, m₀ addr < 2 ^ 16 := fun addr => by dsimp only [m₀]; split_ifs <;> decide
  have hself₁ : readBitsAt 0 13 7 16 m₁ = 93 :=
    readBitsAt_writeBitsAt_self 0 13 7 16 m₀ (by decide)
  refine ⟨hself₁, readBitsAt_lt 0 13 7 16 m₁,
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)) m₀ 93,
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)) m₀ 93,
    writeBitsAt_outside (totalBits := 32) (by decide) (by decide) m₀ 93 (by decide),
    fun addr => writeBitsAt_lt_two_pow (by decide) hfit₀ 93 addr,
    readBitsAt_writeBitsAt_self 0 7 16 16 m₀ (by decide),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)) m₀ 46605,
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)) m₀ 46605,
    readBitsAt_writeBitsAt_self 0 13 0 16 m₁ (by decide),
    (readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)) m₁ 0).trans hself₁,
    by decide⟩

/-- Shared-code native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) checks: ONE compiled `cW` and ONE
compiled `cR` exercised on cross-word `k = 7` (`bitPos = 13`), exact full-word `k = w = 16`
(`bitPos = 7`), and zero-width `k = 0` (`bitPos = 13`), linking native execution to
`clientState_writeBitsAtGenProg`, `clientState_readBitsAtGenProg`,
`clientResult_readBitsAtGenProg`, and exact memory costs. -/
theorem test_native_bitstream_shared_code_write_read :
    let a₇ : BitAccess := ⟨0, 13, 7, 16⟩
    let a₁₆ : BitAccess := ⟨0, 7, 16, 16⟩
    let a₀ : BitAccess := ⟨0, 13, 0, 16⟩
    let m₀ : ℕ → ℕ := fun addr => if addr = 0 then 1365 else if addr = 1 then 43690 else 777
    let m₁ := writeBitsAt 0 13 7 16 m₀ 93
    let m₂ := writeBitsAt 0 7 16 16 m₀ 46605
    let mZ := writeBitsAt 0 13 0 16 m₁ 0
    memoryCost (writeBitsAtGenProg (a₇, 93)) ⟨m₀, 4⟩ = 4 ∧
    memoryCost (readBitsAtGenProg a₇) ⟨m₁, 4⟩ = 2 ∧
    (Memory.spec 0).clientState ⟨m₀, 4⟩ (writeBitsAtGenProg (a₇, 93)) = ⟨m₁, 4⟩ ∧
    (Memory.spec 0).clientState ⟨m₁, 4⟩ (readBitsAtGenProg a₇) = ⟨m₁, 4⟩ ∧
    (Memory.spec 0).clientResult ⟨m₁, 4⟩ (readBitsAtGenProg a₇) = 93 ∧
    (∃ (rW T₁ T₂ T₀ : ℕ) (fW : Fin rW) (srcW : Fin 5 → Fin rW) (cW : Code .exact rW)
      (x₁ y₁ x₂ y₂ x₀ y₀ : Data rW),
      ¬cW.ReadsWidth ∧
      x₁.regs ∘ srcW = WordEncoding.encode (a₇, 93) ∧ memoryState fW x₁ = ⟨m₀, 4⟩ ∧
      ExecWithin 16 cW x₁ y₁ T₁ ∧
      memoryState fW y₁ =
        (Memory.spec 16).clientState (memoryState fW x₁) (writeBitsAtGenProg (a₇, 93)) ∧
      readBitsAt 0 13 7 16 y₁.mem = 93 ∧ y₁.mem = m₁ ∧ y₁ ≠ x₁ ∧
      x₂.regs ∘ srcW = WordEncoding.encode (a₁₆, 46605) ∧ memoryState fW x₂ = ⟨m₀, 4⟩ ∧
      ExecWithin 16 cW x₂ y₂ T₂ ∧
      memoryState fW y₂ =
        (Memory.spec 16).clientState (memoryState fW x₂) (writeBitsAtGenProg (a₁₆, 46605)) ∧
      readBitsAt 0 7 16 16 y₂.mem = 46605 ∧ y₂.mem = m₂ ∧ y₂ ≠ x₂ ∧
      x₀.regs ∘ srcW = WordEncoding.encode (a₀, 0) ∧ memoryState fW x₀ = ⟨m₁, 4⟩ ∧
      ExecWithin 16 cW x₀ y₀ T₀ ∧
      memoryState fW y₀ =
        (Memory.spec 16).clientState (memoryState fW x₀) (writeBitsAtGenProg (a₀, 0)) ∧
      y₀.mem = mZ ∧ readBitsAt 0 13 7 16 y₀.mem = 93) ∧
    (∃ (rR T₁ T₂ T₀ : ℕ) (fR : Fin rR) (srcR : Fin 4 → Fin rR) (resR : Fin 1 → Fin rR)
      (cR : Code .exact rR) (x₁ y₁ x₂ y₂ x₀ y₀ : Data rR),
      ¬cR.ReadsWidth ∧
      x₁.regs ∘ srcR = WordEncoding.encode a₇ ∧ x₁.regs (resR 0) = 0 ∧
      memoryState fR x₁ = ⟨m₁, 4⟩ ∧ ExecWithin 16 cR x₁ y₁ T₁ ∧
      memoryState fR y₁ = (Memory.spec 16).clientState (memoryState fR x₁) (readBitsAtGenProg a₇) ∧
      (∀ i, y₁.regs (resR i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState fR x₁)
          (readBitsAtGenProg a₇)) i) ∧
      y₁.regs (resR 0) = 93 ∧ y₁.mem = m₁ ∧ y₁ ≠ x₁ ∧
      x₂.regs ∘ srcR = WordEncoding.encode a₁₆ ∧ x₂.regs (resR 0) = 0 ∧
      memoryState fR x₂ = ⟨m₂, 4⟩ ∧ ExecWithin 16 cR x₂ y₂ T₂ ∧
      memoryState fR y₂ = (Memory.spec 16).clientState (memoryState fR x₂) (readBitsAtGenProg a₁₆) ∧
      (∀ i, y₂.regs (resR i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState fR x₂)
          (readBitsAtGenProg a₁₆)) i) ∧
      y₂.regs (resR 0) = 46605 ∧ y₂.mem = m₂ ∧ y₂ ≠ x₂ ∧
      x₀.regs ∘ srcR = WordEncoding.encode a₀ ∧ x₀.regs (resR 0) = 0 ∧
      memoryState fR x₀ = ⟨m₁, 4⟩ ∧ ExecWithin 16 cR x₀ y₀ T₀ ∧
      memoryState fR y₀ = (Memory.spec 16).clientState (memoryState fR x₀) (readBitsAtGenProg a₀) ∧
      (∀ i, y₀.regs (resR i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState fR x₀)
          (readBitsAtGenProg a₀)) i) ∧
      y₀.regs (resR 0) = 0 ∧ y₀.mem = m₁) := by
  intro a₇ a₁₆ a₀ m₀ m₁ m₂ mZ
  have hself₁ : readBitsAt 0 13 7 16 m₁ = 93 :=
    readBitsAt_writeBitsAt_self 0 13 7 16 m₀ (by decide)
  have hself₂ : readBitsAt 0 7 16 16 m₂ = 46605 :=
    readBitsAt_writeBitsAt_self 0 7 16 16 m₀ (by decide)
  have hselfZ : readBitsAt 0 13 7 16 mZ = 93 :=
    (readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)) m₁ 0).trans hself₁
  have hwf₀ : Memory.WellFormed 16 ⟨m₀, 4⟩ :=
    ⟨by decide, fun addr => by dsimp only [Fits, m₀]; split_ifs <;> decide⟩
  have hwf₁ : Memory.WellFormed 16 ⟨m₁, 4⟩ := ⟨by decide, fun addr => by
    dsimp only [Fits, m₁]; exact writeBitsAt_lt_two_pow (by decide) hwf₀.mem_fits 93 addr⟩
  have hwf₂ : Memory.WellFormed 16 ⟨m₂, 4⟩ := ⟨by decide, fun addr => by
    dsimp only [Fits, m₂]; exact writeBitsAt_lt_two_pow (by decide) hwf₀.mem_fits 46605 addr⟩
  refine ⟨memoryCost_writeBitsAtGenProg a₇ 93 ⟨m₀, 4⟩, memoryCost_readBitsAtGenProg a₇ ⟨m₁, 4⟩,
    clientState_writeBitsAtGenProg a₇ 93 ⟨m₀, 4⟩, clientState_readBitsAtGenProg a₇ ⟨m₁, 4⟩,
    (clientResult_readBitsAtGenProg a₇ ⟨m₁, 4⟩).trans hself₁, ?_, ?_⟩
  · obtain ⟨rW, _, fW, srcW, _, cW, hnw, hrun⟩ := runNativeShared realizes_writeBitsAtGen
    obtain ⟨T₁, x₁, y₁, hsrc₁, hms₁, hex₁, hm₁, hy₁m⟩ := execWriteCase (a := a₇) (val := 93) hrun
      rfl (by decide) (by decide) (by decide) hwf₀ (fun i => by fin_cases i <;> decide)
    obtain ⟨T₂, x₂, y₂, hsrc₂, hms₂, hex₂, hm₂, hy₂m⟩ := execWriteCase (a := a₁₆) (val := 46605)
      hrun rfl (by decide) (by decide) (by decide) hwf₀ (fun i => by fin_cases i <;> decide)
    obtain ⟨T₀, x₀, y₀, hsrc₀, hms₀, hex₀, hm₀, hy₀m⟩ := execWriteCase (a := a₀) (val := 0) hrun
      rfl (by decide) (by decide) (by decide) hwf₁ (fun i => by fin_cases i <;> decide)
    change y₁.mem = m₁ at hy₁m
    change y₂.mem = m₂ at hy₂m
    change y₀.mem = mZ at hy₀m
    exact ⟨rW, T₁, T₂, T₀, fW, srcW, cW, x₁, y₁, x₂, y₂, x₀, y₀, hnw,
      hsrc₁, hms₁, hex₁, hm₁, hy₁m ▸ hself₁, hy₁m,
      fun heq => by
        have h := hy₁m ▸ hself₁
        rw [heq, show x₁.mem = m₀ from congrArg Memory.State.mem hms₁] at h
        dsimp only [m₀] at h
        exact absurd h (by decide),
      hsrc₂, hms₂, hex₂, hm₂, hy₂m ▸ hself₂, hy₂m,
      fun heq => by
        have h := hy₂m ▸ hself₂
        rw [heq, show x₂.mem = m₀ from congrArg Memory.State.mem hms₂] at h
        dsimp only [m₀] at h
        exact absurd h (by decide),
      hsrc₀, hms₀, hex₀, hm₀, hy₀m, hy₀m ▸ hselfZ⟩
  · obtain ⟨rR, _, fR, srcR, resR, cR, hnw, hrun⟩ := runNativeShared realizes_readBitsAtGen
    obtain ⟨T₁, x₁, y₁, hsrc₁, hres₁, hms₁, hex₁, hm₁, hout₁, hr₁, hy₁m⟩ := execReadCase (a := a₇)
      hrun rfl (by decide) (by decide) (by decide) hwf₁ (fun i => by fin_cases i <;> decide) hself₁
    obtain ⟨T₂, x₂, y₂, hsrc₂, hres₂, hms₂, hex₂, hm₂, hout₂, hr₂, hy₂m⟩ := execReadCase (a := a₁₆)
      hrun rfl (by decide) (by decide) (by decide) hwf₂ (fun i => by fin_cases i <;> decide) hself₂
    obtain ⟨T₀, x₀, y₀, hsrc₀, hres₀, hms₀, hex₀, hm₀, hout₀, hr₀, hy₀m⟩ := execReadCase (a := a₀)
      hrun rfl (by decide) (by decide) (by decide) hwf₁ (fun i => by fin_cases i <;> decide)
      (Nat.lt_one_iff.mp (readBitsAt_lt 0 13 0 16 m₁))
    exact ⟨rR, T₁, T₂, T₀, fR, srcR, resR, cR, x₁, y₁, x₂, y₂, x₀, y₀, hnw,
      hsrc₁, hres₁, hms₁, hex₁, hm₁, hout₁, hr₁, hy₁m,
      fun heq => by rw [← heq, hr₁] at hres₁; omega,
      hsrc₂, hres₂, hms₂, hex₂, hm₂, hout₂, hr₂, hy₂m,
      fun heq => by rw [← heq, hr₂] at hres₂; omega,
      hsrc₀, hres₀, hms₀, hex₀, hm₀, hout₀, hr₀, hy₀m⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantBitstream

end
