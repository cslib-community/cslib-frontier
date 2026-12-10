/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FourRussians.Compile
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UpdateSimp

/-!
# Mixed Op Families, Friendly Compatibility, and Mixed-Op Lowering

Defines `MixedOpFamily` (`MixedOpFamily.toBasis`) and proves
`LookupTableFriendly.toLookupTableCompatible` and `MixedOpFamily.exists_lowering` (plus its
width-1 specialization `MixedOpFamily.exists_lowering_widthOne` using `FullWordFriendly`),
compiling mixed compatible and friendly bit operations into bounded lookup tables over a
`StorageBackend` and width-independent compiled emitters.

## Main definitions

* `Cslib.WordRAM.FourRussians.MixedOpFamily`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.toBasis`: mixed compatible/friendly `BitOp` families.
* `Cslib.WordRAM.FourRussians.FullWordFriendly`: width-1 friendly witness permitting `L = w`.

## Main results

* `Cslib.WordRAM.FourRussians.LookupTableFriendly.toLookupTableCompatible`: reduces every
  friendly bit operation to a compatible one.
* `Cslib.WordRAM.FourRussians.MixedOpFamily.exists_lowering`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.exists_lowering_widthOne`: lowers mixed op families to
  table lookups plus width-independent code.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

private def clearMappedCode {N : ℕ} : {m : ℕ} → (Fin m → Fin N) → Code .standard N
  | 0, _ => .skip
  | m + 1, f =>
    .seq (clearMappedCode (fun j : Fin m => f j.castSucc)) (.op (.const (f (Fin.last m)) 0))

private theorem clearMappedCode_not_readsWidth {N : ℕ} :
    ∀ {m : ℕ} (f : Fin m → Fin N), ¬(clearMappedCode f).ReadsWidth
  | 0, _ => id
  | _ + 1, _ => not_or.mpr ⟨clearMappedCode_not_readsWidth _, id⟩

private theorem clearMappedCode_execBounded {N w L : ℕ} :
    ∀ {m : ℕ} (f : Fin m → Fin N) (d : Data N),
      ∃ y, ExecBounded w L (clearMappedCode f) d y m ∧ y.mem = d.mem ∧
        (∀ j : Fin m, y.regs (f j) = 0) ∧
        (∀ reg : Fin N, (∀ j : Fin m, f j ≠ reg) → y.regs reg = d.regs reg)
  | 0, _, d => ⟨d, ExecBoundedExact.skip.within, rfl, fun j => j.elim0, fun _ _ => rfl⟩
  | m + 1, f, d => by
    obtain ⟨y₁, hy₁, hm₁, h0, hpres⟩ :=
      clearMappedCode_execBounded (fun j : Fin m => f j.castSucc) d
    refine ⟨y₁.set (f (Fin.last m)) 0, hy₁.seq (.const (fits_zero w)), hm₁,
      Fin.lastCases (by simp [Data.set]) fun k => by
        by_cases hfl : f k.castSucc = f (Fin.last m) <;> simp [Data.set, hfl, h0 k],
      fun reg hne => by simp [Data.set, Function.update_of_ne (hne (Fin.last m)).symm,
        hpres reg fun k => hne k.castSucc]⟩

private def mulConstCode {N : ℕ} (dst src : Fin N) : ℕ → Code .standard N
  | 0 => .op (.const dst 0)
  | c + 1 => .seq (mulConstCode dst src c) (.op (Op.bin .add dst dst src))

private theorem mulConstCode_not_readsWidth {N : ℕ} (dst src : Fin N) :
    ∀ c : ℕ, ¬(mulConstCode dst src c).ReadsWidth
  | 0 => id
  | _ + 1 => not_or.mpr ⟨mulConstCode_not_readsWidth dst src _, Op.readsWidth_bin _ _ _ _⟩

private theorem mulConstCode_execWithin {N w : ℕ} (dst src : Fin N) (hne : dst ≠ src)
    (d : Data N) : ∀ c : ℕ, Fits w (c * d.regs src) →
    ExecWithin w (mulConstCode dst src c) d (d.set dst (c * d.regs src)) (c + 1)
  | 0, _ => by simpa [mulConstCode] using ExecWithin.const (fits_zero w)
  | c + 1, hfit => by
    have ih := mulConstCode_execWithin dst src hne d c
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hfit)
    have hadd : ExecWithin w (.op (Op.bin .add dst dst src))
        (d.set dst (c * d.regs src)) (d.set dst ((c + 1) * d.regs src)) 1 := by
      simpa [BinOp.eval, Data.set, Function.update_self, Function.update_of_ne hne.symm,
        Nat.succ_mul] using ExecWithin.bin (w := w) (f := .add) (d := dst) (i := dst) (j := src)
        (x := d.set dst (c * d.regs src))
        (by simpa [BinOp.eval, Data.set, Function.update_self, Function.update_of_ne hne.symm,
          Nat.succ_mul] using hfit)
    exact ih.seq hadd

private def clearMemCode {N : ℕ} (rLim rIdx rZero rOne : Fin N) : Code .standard N :=
  .seq (.op (.const rIdx 0)) (.seq (.op (.const rZero 0)) (.seq (.op (.const rOne 1))
    (.loop (.lt rIdx rLim) (.seq (.op (.store rIdx rZero)) (.op (Op.bin .add rIdx rIdx rOne))))))

private theorem clearMemCode_not_readsWidth {N : ℕ} (rLim rIdx rZero rOne : Fin N) :
    ¬(clearMemCode rLim rIdx rZero rOne).ReadsWidth :=
  not_or.mpr ⟨id, not_or.mpr ⟨id, not_or.mpr ⟨id, not_or.mpr ⟨id, Op.readsWidth_bin _ _ _ _⟩⟩⟩⟩

private theorem clearMemLoop_execWithin {N w : ℕ} (rLim rIdx rZero rOne : Fin N)
    (h10 : rIdx ≠ rLim) (h12 : rIdx ≠ rZero) (h13 : rIdx ≠ rOne) (lim : ℕ) (hfit : Fits w lim) :
    ∀ k (d : Data N), d.regs rLim = lim → d.regs rZero = 0 → d.regs rOne = 1 →
      d.regs rIdx ≤ lim → lim - d.regs rIdx ≤ k →
      ∃ y, ExecWithin w (.loop (.lt rIdx rLim) (.seq (.op (.store rIdx rZero))
          (.op (Op.bin .add rIdx rIdx rOne)))) d y (4 * (lim - d.regs rIdx) + 2) ∧
        (∀ a < lim, a < d.regs rIdx → y.mem a = d.mem a) ∧
        (∀ a < lim, d.regs rIdx ≤ a → y.mem a = 0) ∧
        (∀ a, lim ≤ a → y.mem a = d.mem a) ∧
        ∀ reg, reg ≠ rIdx → y.regs reg = d.regs reg
  | 0, d, hl, _, _, hle, hk => by
    have heq : d.regs rIdx = lim := by omega
    refine ⟨d, ExecWithin.mono (.loop_exit (by simp [Cond.Holds, hl, heq])) (by simp [heq]),
      fun _ _ _ => rfl, fun _ _ _ => by omega, fun _ _ => rfl, fun _ _ => rfl⟩
  | k + 1, d, hl, hz, h1, hle, hk => by
    by_cases hlt : d.regs rIdx < lim
    · have hst : ExecWithin (B := .standard) w (.op (.store rIdx rZero)) d
          (d.write (d.regs rIdx) 0) 1 := hz ▸ .store
      have hadd : ExecWithin w (.op (Op.bin .add rIdx rIdx rOne))
          (d.write (d.regs rIdx) 0) ((d.write (d.regs rIdx) 0).set rIdx (d.regs rIdx + 1)) 1 := by
        simpa [BinOp.eval, h1, Data.write] using ExecWithin.bin (w := w)
          (f := .add) (d := rIdx) (i := rIdx) (j := rOne) (x := d.write (d.regs rIdx) 0)
          (by simpa [BinOp.eval, h1, Data.write, Fits] using Nat.lt_of_le_of_lt hlt hfit)
      let d₁ := (d.write (d.regs rIdx) 0).set rIdx (d.regs rIdx + 1)
      have hd₁r : d₁.regs rIdx = d.regs rIdx + 1 := by simp [d₁, Data.set, Data.write]
      obtain ⟨y, hy, hm1, hm2, hm3, hpres⟩ := clearMemLoop_execWithin rLim rIdx rZero rOne h10
        h12 h13 lim hfit k d₁
        (by simp [d₁, Data.set, Data.write, Function.update_of_ne h10.symm, hl])
        (by simp [d₁, Data.set, Data.write, Function.update_of_ne h12.symm, hz])
        (by simp [d₁, Data.set, Data.write, Function.update_of_ne h13.symm, h1])
        (by omega) (by omega)
      refine ⟨y, ExecWithin.mono (.loop_iter (by simpa [Cond.Holds, hl] using hlt)
        (hst.seq hadd) hy) (by omega),
        fun a ha _ => by simpa [d₁, Data.set, Data.write,
          Function.update_of_ne (by omega : a ≠ d.regs rIdx)] using hm1 a ha (by omega),
        fun a ha ha' => by
          by_cases hax : a = d.regs rIdx
          · subst hax
            simpa [d₁, Data.set, Data.write] using hm1 _ ha (by omega)
          · exact hm2 a ha (by omega),
        fun a ha => by simpa [d₁, Data.set, Data.write,
          Function.update_of_ne (by omega : a ≠ d.regs rIdx)] using hm3 a ha,
        fun reg hr => by
          simpa [d₁, Data.set, Data.write, Function.update_of_ne hr] using hpres reg hr⟩
    · have heq : d.regs rIdx = lim := by omega
      refine ⟨d, ExecWithin.mono (.loop_exit (by simp [Cond.Holds, hl, heq])) (by simp [heq]),
        fun _ _ _ => rfl, fun _ _ _ => by omega, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem clearMemCode_execWithin {N w : ℕ} (rLim rIdx rZero rOne : Fin N)
    (hw : 1 ≤ w) (h0 : rLim ≠ rIdx ∧ rLim ≠ rZero ∧ rLim ≠ rOne)
    (h12 : rIdx ≠ rZero) (h13 : rIdx ≠ rOne) (h23 : rZero ≠ rOne) (d : Data N) (lim : ℕ)
    (hlim : d.regs rLim = lim) (hfit : Fits w lim) :
    ∃ y, ExecWithin w (clearMemCode rLim rIdx rZero rOne) d y (4 * lim + 5) ∧
      (∀ a < lim, y.mem a = 0) ∧ (∀ a, lim ≤ a → y.mem a = d.mem a) ∧
      ∀ reg, reg ≠ rIdx → reg ≠ rZero → reg ≠ rOne → y.regs reg = d.regs reg := by
  let d₁ := ((d.set rIdx 0).set rZero 0).set rOne 1
  have h1 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) d (d.set rIdx 0) 1 :=
    .const (fits_zero w)
  have h2 : ExecWithin (B := .standard) w (.op (.const rZero 0)) (d.set rIdx 0)
      ((d.set rIdx 0).set rZero 0) 1 := .const (fits_zero w)
  have h3 : ExecWithin (B := .standard) w (.op (.const rOne 1)) ((d.set rIdx 0).set rZero 0) d₁ 1 :=
    .const (Nat.one_lt_two_pow_iff.mpr (by omega))
  obtain ⟨y, hy, _, hm2, hm3, hpres⟩ := clearMemLoop_execWithin rLim rIdx rZero rOne h0.1.symm
    h12 h13 lim hfit lim d₁
    (by
      dsimp only [d₁, Data.set]
      update_simp
      exact hlim)
    (by simp [d₁, Data.set, Function.update_of_ne h23]) (by simp [d₁, Data.set])
    (by simp [d₁, Data.set, Function.update_of_ne h13, Function.update_of_ne h12]) (by omega)
  exact ⟨y, ExecWithin.mono (h1.seq (h2.seq (h3.seq hy))) (by omega),
    fun a ha => hm2 a ha (by simp [d₁, Data.set, Function.update_of_ne h13,
      Function.update_of_ne h12]), hm3, fun reg hr1 hr2 hr3 => by
      simpa [d₁, Data.set, Function.update_of_ne hr1, Function.update_of_ne hr2,
        Function.update_of_ne hr3] using hpres reg hr1⟩

private theorem isRegOnlyCode_allOps {B : Basis} {r : ℕ} {c : Code B r} (h : IsRegOnlyCode c) :
    Code.AllOps IsRegOnlyOp c := by
  induction c with
  | skip => trivial
  | rand => exact h.elim
  | op => exact h
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | branch _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

private def clearMemAndRegsCode {N : ℕ} (rLim rIdx rZero rOne rTwo : Fin N) :
    Code .standard N :=
  .seq (clearMemCode rLim rIdx rZero rOne) (clearMappedCode ![rIdx, rZero, rOne, rTwo])

private theorem clearMemAndRegsCode_not_readsWidth {N : ℕ}
    (rLim rIdx rZero rOne rTwo : Fin N) :
    ¬(clearMemAndRegsCode rLim rIdx rZero rOne rTwo).ReadsWidth :=
  not_or.mpr ⟨clearMemCode_not_readsWidth _ _ _ _, clearMappedCode_not_readsWidth _⟩

private theorem clearMemAndRegsCode_execWithin {N w lim : ℕ}
    (rLim rIdx rZero rOne rTwo : Fin N)
    (map5 : Fin 5 → Fin N) (hmap : map5 = ![rLim, rIdx, rZero, rOne, rTwo])
    (hinj : Function.Injective map5) (hw : 1 ≤ w) (d : Data N)
    (hrlim : d.regs rLim = lim) (hfit : Fits w lim) (hzero : ∀ a, lim ≤ a → d.mem a = 0) :
    ∃ y, ExecWithin w (clearMemAndRegsCode rLim rIdx rZero rOne rTwo) d y (4 * lim + 9) ∧
      y.mem = (fun _ => 0) ∧
      (y.regs rIdx = 0 ∧ y.regs rZero = 0 ∧ y.regs rOne = 0 ∧ y.regs rTwo = 0) ∧
      ∀ reg, reg ≠ rIdx → reg ≠ rZero → reg ≠ rOne → reg ≠ rTwo → y.regs reg = d.regs reg := by
  have hne : ∀ a b : Fin 5, a ≠ b → map5 a ≠ map5 b := fun a b hab h => hab (hinj h)
  obtain ⟨y₁, hy₁, hm1, hm2, hpres1⟩ := clearMemCode_execWithin rLim rIdx rZero rOne hw
    ⟨by simpa [hmap] using hne 0 1 (by decide), by simpa [hmap] using hne 0 2 (by decide),
      by simpa [hmap] using hne 0 3 (by decide)⟩ (by simpa [hmap] using hne 1 2 (by decide))
    (by simpa [hmap] using hne 1 3 (by decide)) (by simpa [hmap] using hne 2 3 (by decide))
    d lim hrlim hfit
  obtain ⟨y₂, hy₂, hm_eq, h0, hpres2⟩ := clearMappedCode_execBounded (L := 0) (w := w)
    ![rIdx, rZero, rOne, rTwo] y₁
  refine ⟨y₂, ExecWithin.mono (hy₁.seq hy₂.toExecWithin) (by omega), funext fun a => by
      rw [hm_eq]
      by_cases ha : a < lim
      · exact hm1 a ha
      · rw [hm2 a (Nat.not_lt.mp ha), hzero a (Nat.not_lt.mp ha)],
    ⟨h0 0, h0 1, h0 2, h0 3⟩, fun reg h1 h2 h3 h4 => by
      rw [hpres2 reg fun j => by
          fin_cases j
          · exact h1.symm
          · exact h2.symm
          · exact h3.symm
          · exact h4.symm,
        hpres1 reg h1 h2 h3]⟩

private def friendlyInitCode (nReg nWork : ℕ) (srcL srcX : Fin nReg) (s cOp : ℕ) :
    Code .standard (nReg + nWork + 8) :=
  let N := nReg + nWork + 8
  let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let rTmp : Fin N := ⟨nReg + nWork + 7, by omega⟩
  .seq (.seq (.op (.const rOne 1)) (.seq (.op (.const rTwo 2))
    (.seq (.op (.load ⟨srcL.val, by omega⟩ rOne)) (.seq (.op (.load ⟨srcX.val, by omega⟩ rTwo))
      (.seq (.op (.copy rTmp ⟨srcL.val, by omega⟩)) (.seq (.op (.const rZero (s + 1)))
        (.seq (.op (Op.bin .add rTmp rTmp rZero))
          (.seq (mulConstCode rIdx rTmp cOp)
            (.seq (.op (.const rLim 1)) (.seq (.op (Op.bin .shiftLeft rLim rLim rIdx))
              (.op (.const rTmp 0))))))))))))
    (clearMemAndRegsCode rLim rIdx rZero rOne rTwo)

private theorem friendlyInitCode_not_readsWidth (nReg nWork : ℕ) (srcL srcX : Fin nReg)
    (s cOp : ℕ) : ¬(friendlyInitCode nReg nWork srcL srcX s cOp).ReadsWidth :=
  not_or.mpr ⟨not_or.mpr ⟨id, not_or.mpr ⟨id, not_or.mpr ⟨id, not_or.mpr ⟨id,
    not_or.mpr ⟨id, not_or.mpr ⟨id, not_or.mpr ⟨Op.readsWidth_bin _ _ _ _,
      not_or.mpr ⟨mulConstCode_not_readsWidth _ _ _, not_or.mpr ⟨id,
        not_or.mpr ⟨Op.readsWidth_bin _ _ _ _, id⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
    clearMemAndRegsCode_not_readsWidth _ _ _ _ _⟩

private def friendlyInitPre (nReg nWork L : ℕ) (srcL srcX : Fin nReg) (s cOp : ℕ)
    (x : Fin (2 ^ L)) : Data (nReg + nWork + 8) :=
  let N := nReg + nWork + 8
  { regs := fun reg =>
      if reg = ⟨nReg + nWork + 7, by omega⟩ then 0
      else if reg = ⟨nReg + nWork + 2, by omega⟩ then 2 ^ (cOp * (L + s + 1))
      else if reg = ⟨nReg + nWork + 3, by omega⟩ then cOp * (L + s + 1)
      else if reg = ⟨nReg + nWork + 4, by omega⟩ then s + 1
      else if reg = ⟨nReg + nWork + 6, by omega⟩ then 2
      else if reg = ⟨nReg + nWork + 5, by omega⟩ then 1
      else if reg = ⟨srcX.val, by omega⟩ then x.val
      else if reg = ⟨srcL.val, by omega⟩ then L else 0
    mem := (Data.init [L, x.val] : Data N).mem }

private theorem friendlyInitCode_pre {nReg nWork w s cOp L : ℕ} (srcL srcX : Fin nReg)
    (hne : srcL ≠ srcX) (hw : 2 ≤ w) (hs1 : Fits w (s + 1)) (hsum : Fits w (L + s + 1))
    (hlim : Fits w (2 ^ (cOp * (L + s + 1)))) (x : Fin (2 ^ L)) :
    let N := nReg + nWork + 8
    let rSrcL : Fin N := ⟨srcL.val, by omega⟩
    let rSrcX : Fin N := ⟨srcX.val, by omega⟩
    let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
    let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
    let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
    let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
    let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
    let rTmp : Fin N := ⟨nReg + nWork + 7, by omega⟩
    ExecWithin w (.seq (.op (.const rOne 1)) (.seq (.op (.const rTwo 2))
      (.seq (.op (.load rSrcL rOne)) (.seq (.op (.load rSrcX rTwo))
        (.seq (.op (.copy rTmp rSrcL)) (.seq (.op (.const rZero (s + 1)))
          (.seq (.op (Op.bin .add rTmp rTmp rZero)) (.seq (mulConstCode rIdx rTmp cOp)
            (.seq (.op (.const rLim 1)) (.seq (.op (Op.bin .shiftLeft rLim rLim rIdx))
              (.op (.const rTmp 0)))))))))))) (.init [L, x.val])
      (friendlyInitPre nReg nWork L srcL srcX s cOp x) (cOp + 11) := by
  intro N rSrcL rSrcX rLim rIdx rZero rOne rTwo rTmp
  let lim := 2 ^ (cOp * (L + s + 1))
  have h12 : rOne ≠ rTwo := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self _))
  have hL2 : rSrcL ≠ rTwo := Fin.ne_of_val_ne (Nat.ne_of_lt
    (srcL.isLt.trans (Nat.lt_add_of_pos_right (Nat.add_pos_right nWork (by decide : 0 < 6)))))
  have hsne : rSrcL ≠ rSrcX :=
    fun h => hne (Fin.ext (by simpa [rSrcL, rSrcX] using congrArg Fin.val h))
  have hTZ : rTmp ≠ rZero :=
    Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) (nReg + nWork)))
  have hIT : rIdx ≠ rTmp :=
    Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide) (nReg + nWork)))
  have hLI : rLim ≠ rIdx := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self _))
  have hf1 : Fits w (1 : ℕ) := Nat.one_lt_two_pow_iff.mpr (by omega)
  have hf2 : Fits w (2 : ℕ) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos hw)
  let d₂ := ((Data.init [L, x.val] : Data N).set rOne 1).set rTwo 2
  let d₅ := ((d₂.set rSrcL L).set rSrcX x.val).set rTmp L
  let d₆ := d₅.set rZero (s + 1)
  let d₇ := d₆.set rTmp (L + s + 1)
  let d₉ := (d₇.set rIdx (cOp * (L + s + 1))).set rLim 1
  have h3 : ExecWithin (B := .standard) w (.op (.load rSrcL rOne)) d₂ (d₂.set rSrcL L) 1 := by
    simpa [d₂, Data.set, Data.init, Function.update_of_ne h12] using
      ExecWithin.load (w := w) (d := rSrcL) (a := rOne) (x := d₂)
  have h4 : ExecWithin (B := .standard) w (.op (.load rSrcX rTwo))
      (d₂.set rSrcL L) ((d₂.set rSrcL L).set rSrcX x.val) 1 := by
    simpa [d₂, Data.set, Data.init, Function.update_of_ne hL2.symm] using
      ExecWithin.load (w := w) (d := rSrcX) (a := rTwo) (x := d₂.set rSrcL L)
  have h5 : ExecWithin (B := .standard) w (.op (.copy rTmp rSrcL))
      ((d₂.set rSrcL L).set rSrcX x.val) d₅ 1 := by
    simpa [d₅, Data.set, Function.update_of_ne hsne] using
      ExecWithin.copy (w := w) (d := rTmp) (s := rSrcL) (x := (d₂.set rSrcL L).set rSrcX x.val)
  have h7 : ExecWithin w (.op (Op.bin .add rTmp rTmp rZero)) d₆ d₇ 1 := by
    rw [show d₇ = d₆.set rTmp (L + (s + 1)) from congrArg (d₆.set rTmp) (Nat.add_assoc L s 1)]
    simpa [d₆, d₅, Data.set, Function.update_of_ne hTZ, BinOp.eval] using
      ExecWithin.bin (w := w) (f := .add) (d := rTmp) (i := rTmp) (j := rZero) (x := d₆)
        (by simpa [d₆, d₅, Data.set, Function.update_of_ne hTZ, BinOp.eval, Nat.add_assoc]
          using hsum)
  have h8 : ExecWithin w (mulConstCode rIdx rTmp cOp) d₇ (d₇.set rIdx (cOp * (L + s + 1)))
      (cOp + 1) := by
    have htmp : d₇.regs rTmp = L + s + 1 := by simp [d₇, Data.set]
    simpa [htmp] using mulConstCode_execWithin rIdx rTmp hIT d₇ cOp
      (htmp ▸ Nat.lt_two_pow_self.trans hlim)
  have h10 : ExecWithin w (.op (Op.bin .shiftLeft rLim rLim rIdx)) d₉ (d₉.set rLim lim) 1 := by
    have hev : 1 <<< (cOp * (L + s + 1)) = lim := by simp [lim, Nat.shiftLeft_eq]
    simpa [d₉, Data.set, Function.update_of_ne hLI.symm, BinOp.eval, hev] using
      ExecWithin.bin (w := w) (f := .shiftLeft) (d := rLim) (i := rLim) (j := rIdx) (x := d₉)
        (by simpa [d₉, Data.set, Function.update_of_ne hLI.symm, BinOp.eval, hev] using hlim)
  have hd_eq : (d₉.set rLim lim).set rTmp 0 = friendlyInitPre nReg nWork L srcL srcX s cOp x :=
    Data.ext (funext fun reg => by
      have ⟨_, _⟩ : _ ∧ _ := ⟨srcL.isLt, srcX.isLt⟩
      dsimp only [friendlyInitPre]
      split_ifs <;>
        update_simp [d₉, d₇, d₆, d₅, d₂, Data.init, rSrcL, rSrcX, rLim, rIdx, rZero, rOne,
          rTwo, rTmp, lim, N] <;>
        subst reg <;>
        simp [d₂, Data.set, rSrcL, rSrcX, rOne, rTwo, N, Function.update, Fin.ext_iff] <;>
        split_ifs <;> omega) rfl
  exact hd_eq ▸ ExecWithin.mono ((ExecWithin.const hf1).seq ((ExecWithin.const hf2).seq
    (h3.seq (h4.seq (h5.seq ((ExecWithin.const hs1).seq (h7.seq (h8.seq ((ExecWithin.const hf1).seq
      (h10.seq (.const (fits_zero w)))))))))))) (by omega)

private theorem friendlyInitCode_execWithin {nReg nWork w s cOp L : ℕ} (srcL srcX : Fin nReg)
    (hne : srcL ≠ srcX) (hw : 2 ≤ w) (hcOp : 2 ≤ cOp)
    (hs1 : Fits w (s + 1)) (hsum : Fits w (L + s + 1))
    (hlim : Fits w (2 ^ (cOp * (L + s + 1)))) (x : Fin (2 ^ L)) :
    let N := nReg + nWork + 8
    let lim := 2 ^ (cOp * (L + s + 1))
    let rSrcL : Fin N := ⟨srcL.val, by omega⟩
    let rSrcX : Fin N := ⟨srcX.val, by omega⟩
    let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
    ∃ y, ExecWithin w (friendlyInitCode nReg nWork srcL srcX s cOp)
        (.init [L, x.val]) y (4 * lim + cOp + 20) ∧
      y.mem = (fun _ => 0) ∧ y.regs rSrcL = L ∧ y.regs rSrcX = x.val ∧ y.regs rLim = lim ∧
      ∀ reg, reg ≠ rSrcL → reg ≠ rSrcX → reg ≠ rLim → y.regs reg = 0 := by
  intro N lim rSrcL rSrcX rLim
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  have hpre := friendlyInitCode_pre (nReg := nReg) (nWork := nWork) srcL srcX hne hw hs1 hsum hlim x
  let d_pre := friendlyInitPre nReg nWork L srcL srcX s cOp x
  have h4lim : 4 ≤ lim := Nat.pow_le_pow_right two_pos (by nlinarith : 2 ≤ cOp * (L + s + 1))
  obtain ⟨y, hy, hm, hy0, hpres⟩ := clearMemAndRegsCode_execWithin (lim := lim)
    rLim rIdx rZero rOne rTwo ![rLim, rIdx, rZero, rOne, rTwo] rfl
    (fun a b h => Fin.ext (by
      fin_cases a <;> fin_cases b <;> simp [rLim, rIdx, rZero, rOne, rTwo] at h ⊢))
    (by omega) d_pre (by simp [d_pre, friendlyInitPre, rLim, lim, Fin.ext_iff]) hlim (fun a ha => by
      simp only [d_pre, friendlyInitPre, Data.init, show a ≠ 0 by omega, ↓reduceIte,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (Nat.le_sub_of_add_le
        ((by simp : ([L, x.val] : List ℕ).length + 1 ≤ 3).trans ((by decide : 3 ≤ 4).trans
          (h4lim.trans ha))))]
      rfl)
  have hkp : ∀ a : Fin N, a.val < nReg + nWork + 3 →
      y.regs a = if a = rLim then lim else if a = rSrcX then x.val
        else if a = rSrcL then L else 0 := fun a hlt => by
    have ha : ∀ b : ℕ, nReg + nWork + 3 ≤ b → ∀ hb, a ≠ ⟨b, hb⟩ :=
      fun _ h _ he => absurd (congrArg Fin.val he) (Nat.ne_of_lt (hlt.trans_le h))
    rw [hpres a (ha _ (by omega) _) (ha _ (by omega) _) (ha _ (by omega) _) (ha _ (by omega) _)]
    have := srcL.isLt
    have := srcX.isLt
    dsimp only [d_pre, friendlyInitPre, rLim, rSrcX, rSrcL, lim]
    split_ifs <;> simp_all [Fin.ext_iff]
  have hsne : rSrcL ≠ rSrcX :=
    fun h => hne (Fin.ext (by simpa [rSrcL, rSrcX] using congrArg Fin.val h))
  refine ⟨y, ExecWithin.mono (hpre.seq hy) (by omega), hm,
    (by
      have h := hkp rSrcL (Nat.lt_trans srcL.isLt (by omega))
      have := srcL.isLt
      dsimp only [rLim, rSrcX, rSrcL] at h
      split_ifs at h <;> simp_all [Fin.ext_iff] <;> omega),
    (by
      have h := hkp rSrcX (Nat.lt_trans srcX.isLt (by omega))
      have := srcX.isLt
      dsimp only [rLim, rSrcX] at h
      split_ifs at h <;> simp_all [Fin.ext_iff] <;> omega),
    by simpa [rLim] using hkp rLim (Nat.lt_succ_self _),
    fun reg hl hx hln => ?_⟩
  by_cases h1 : reg = rIdx
  · exact h1 ▸ hy0.1
  by_cases h2 : reg = rZero
  · exact h2 ▸ hy0.2.1
  by_cases h3 : reg = rOne
  · exact h3 ▸ hy0.2.2.1
  by_cases h4 : reg = rTwo
  · exact h4 ▸ hy0.2.2.2
  rw [hpres reg h1 h2 h3 h4]
  dsimp only [d_pre, friendlyInitPre, rLim, rIdx, rZero, rOne, rTwo, rSrcX, rSrcL] at *
  split_ifs <;> simp_all

private def friendlySubCode (nReg nWork rSub : ℕ) (hr : rSub + 3 ≤ nWork)
    (d s0 s1 : Fin nReg) (p : Program .standard rSub) : Code .standard (nReg + nWork + 8) :=
  let N := nReg + nWork + 8
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
  .seq (.seq (.op (.const rZero 0)) (.seq (.op (.const rOne 1)) (.seq (.op (.const rTwo 2))
    (.seq (.op (.store rZero rTwo)) (.seq (.op (.store rOne ⟨s0.val, by omega⟩))
      (.op (.store rTwo ⟨s1.val, by omega⟩)))))))
    (.seq ((ofProgramCode p).rename wMap)
      (.seq (.op (.copy ⟨d.val, by omega⟩ (wMap ⟨rSub + 2, by omega⟩)))
        (.seq (clearMappedCode wMap)
          (clearMemAndRegsCode ⟨nReg + nWork + 2, by omega⟩ ⟨nReg + nWork + 3, by omega⟩
            rZero rOne rTwo))))

private theorem friendlySubCode_not_readsWidth (nReg nWork rSub : ℕ) (hr : rSub + 3 ≤ nWork)
    (d s0 s1 : Fin nReg) (p : Program .standard rSub) (hnw : ¬p.ReadsWidth) :
    ¬(friendlySubCode nReg nWork rSub hr d s0 s1 p).ReadsWidth := by
  simp only [friendlySubCode, Code.ReadsWidth, Op.ReadsWidth, Code.readsWidth_rename]
  exact not_or.mpr ⟨not_or.mpr ⟨id, not_or.mpr ⟨id, not_or.mpr ⟨id,
    not_or.mpr ⟨id, not_or.mpr ⟨id, id⟩⟩⟩⟩⟩,
    not_or.mpr ⟨ofProgramCode_not_readsWidth hnw, not_or.mpr ⟨id,
      not_or.mpr ⟨clearMappedCode_not_readsWidth _,
        clearMemAndRegsCode_not_readsWidth _ _ _ _ _⟩⟩⟩⟩

private theorem friendlySubCode_pre {nReg nWork w rSub k : ℕ}
    (s0 s1 : Fin nReg) (hw : 2 ≤ w) (x : Fin (2 ^ k)) (dat : Data (nReg + nWork + 8))
    (hmem : dat.mem = (fun _ => 0))
    (hk : dat.regs ⟨s0.val, by omega⟩ = k) (hx : dat.regs ⟨s1.val, by omega⟩ = x.val) :
    let N := nReg + nWork + 8
    let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
    let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
    let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
    let d₁ : Data N :=
      { regs := Function.update (Function.update (Function.update dat.regs rZero 0) rOne 1) rTwo 2
        mem := (Data.init [k, x.val] : Data rSub).mem }
    ExecWithin (B := .standard) w (.seq (.op (.const rZero 0))
      (.seq (.op (.const rOne 1)) (.seq (.op (.const rTwo 2))
        (.seq (.op (.store rZero rTwo)) (.seq (.op (.store rOne ⟨s0.val, by omega⟩))
          (.op (.store rTwo ⟨s1.val, by omega⟩))))))) dat d₁ 6 := by
  intro N rZero rOne rTwo d₁
  let rArg0 : Fin N := ⟨s0.val, by omega⟩
  let rArg1 : Fin N := ⟨s1.val, by omega⟩
  let p2 := ((dat.set rZero 0).set rOne 1).set rTwo 2
  let p3 := p2.write 0 2
  let p4 := p3.write 1 k
  have h02 : rZero ≠ rTwo :=
    Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide) (nReg + nWork)))
  have h01 : rZero ≠ rOne :=
    Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide) (nReg + nWork)))
  have h12 : rOne ≠ rTwo :=
    Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide) (nReg + nWork)))
  have hs0 : ExecWithin (B := .standard) w (.op (.store rZero rTwo)) p2 p3 1 := by
    simpa [p3, p2, Data.write, Data.set, Function.update_of_ne h02,
      Function.update_of_ne h01] using
      ExecWithin.store (w := w) (a := rZero) (s := rTwo) (x := p2)
  have hs1 : ExecWithin (B := .standard) w (.op (.store rOne rArg0)) p3 p4 1 := by
    have hlt0 := s0.isLt
    have hra0 : p3.regs rArg0 = k := by
      dsimp only [p3, p2, Data.write, Data.set, rArg0, rTwo, rOne, rZero]
      update_simp
      exact hk
    have hst := ExecWithin.store (B := .standard) (w := w) (a := rOne) (s := rArg0) (x := p3)
    rw [hra0] at hst
    simpa [p4, p3, p2, Data.write, Data.set, Function.update_of_ne h12] using hst
  have hs2 : ExecWithin (B := .standard) w (.op (.store rTwo rArg1)) p4 d₁ 1 := by
    have hlt1 := s1.isLt
    have hra1 : p4.regs rArg1 = x.val := by
      dsimp only [p4, p3, p2, Data.write, Data.set, rArg1, rTwo, rOne, rZero]
      update_simp
      exact hx
    have hm4 : p4.write 2 x.val = d₁ := Data.ext rfl (funext fun a => by
      rcases a with _ | _ | _ | a <;> simp [p4, p3, p2, d₁, Data.write, Data.set, hmem, Data.init])
    have hpr2 : p4.regs rTwo = 2 := by simp [p4, p3, p2, Data.write, Data.set]
    have hst := ExecWithin.store (B := .standard) (w := w) (a := rTwo) (s := rArg1) (x := p4)
    rw [hra1, hpr2, hm4] at hst
    exact hst
  exact (ExecWithin.const (fits_zero w)).seq
    ((ExecWithin.const (Nat.one_lt_two_pow_iff.mpr (by omega))).seq
      ((ExecWithin.const (lt_of_lt_of_le (by omega : 2 < 2 ^ 2)
        (Nat.pow_le_pow_right two_pos hw))).seq (hs0.seq (hs1.seq hs2))))

private theorem friendlySubCode_comap {nReg nWork rSub k : ℕ} (hr : rSub + 3 ≤ nWork)
    (x : Fin (2 ^ k)) (dat : Data (nReg + nWork + 8))
    (hr0 : ∀ {m : ℕ} (hm : m < nReg + nWork + 8),
      nReg ≤ m → nReg + nWork + 2 ≠ m → dat.regs ⟨m, hm⟩ = 0) :
    let N := nReg + nWork + 8
    let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
    let d₁ : Data N :=
      { regs := Function.update (Function.update (Function.update dat.regs
          ⟨nReg + nWork + 4, by omega⟩ 0) ⟨nReg + nWork + 5, by omega⟩ 1)
          ⟨nReg + nWork + 6, by omega⟩ 2
        mem := (Data.init [k, x.val] : Data rSub).mem }
    d₁.comap wMap = embedData ![0, 0, 0] (.init [k, x.val]) := by
  intro N wMap d₁
  have hbw : ∀ (u : Fin (rSub + 3)) (b : ℕ) (hb : b < N), nReg + nWork ≤ b →
      wMap u ≠ ⟨b, hb⟩ := fun u _ _ hge => Fin.ne_of_val_ne
    (Nat.ne_of_lt ((Nat.add_lt_add_left (u.isLt.trans_le hr) nReg).trans_le hge))
  have hr0_w : ∀ u : Fin (rSub + 3), dat.regs (wMap u) = 0 := fun u => hr0
    ((Nat.add_lt_add_left (u.isLt.trans_le hr) nReg).trans (Nat.lt_add_of_pos_right (by decide)))
    (Nat.le_add_right _ _) (Nat.ne_of_gt ((Nat.add_lt_add_left (u.isLt.trans_le hr) nReg).trans
      (Nat.lt_add_of_pos_right (by decide))))
  refine Data.ext (funext (Fin.addCases (fun a => ?_) (fun u => ?_))) rfl
  · simp only [Data.comap, d₁, embedData, Function.comp_def]
    rw [Function.update_of_ne (hbw _ _ _ (by omega)), Function.update_of_ne (hbw _ _ _ (by omega)),
      Function.update_of_ne (hbw _ _ _ (by omega)), hr0_w _, Fin.append_left]
    rfl
  · simp only [Data.comap, d₁, embedData, Function.comp_def]
    rw [Function.update_of_ne (hbw _ _ _ (by omega)), Function.update_of_ne (hbw _ _ _ (by omega)),
      Function.update_of_ne (hbw _ _ _ (by omega)), hr0_w _, Fin.append_right]
    fin_cases u <;> rfl

private theorem friendlySubCode_post {nReg nWork rSub v : ℕ} (hr : rSub + 3 ≤ nWork)
    (d : Fin nReg) (dat d₃ d₄ : Data (nReg + nWork + 8)) (d₂ : Data (nReg + nWork + 8))
    (hr0 : ∀ {m : ℕ} (hm : m < nReg + nWork + 8),
      nReg ≤ m → nReg + nWork + 2 ≠ m → dat.regs ⟨m, hm⟩ = 0)
    (hm4 : d₄.mem = dat.mem)
    (h3_0 : ∀ u : Fin (rSub + 3), d₃.regs ⟨nReg + u.val, by omega⟩ = 0)
    (hpres3 : ∀ reg : Fin (nReg + nWork + 8),
      (∀ u : Fin (rSub + 3), (⟨nReg + u.val, by omega⟩ : Fin (nReg + nWork + 8)) ≠ reg) →
      d₃.regs reg = (d₂.set ⟨d.val, by omega⟩ v).regs reg)
    (h4_0 : d₄.regs ⟨nReg + nWork + 3, by omega⟩ = 0 ∧
      d₄.regs ⟨nReg + nWork + 4, by omega⟩ = 0 ∧ d₄.regs ⟨nReg + nWork + 5, by omega⟩ = 0 ∧
      d₄.regs ⟨nReg + nWork + 6, by omega⟩ = 0)
    (hpres4 : ∀ reg : Fin (nReg + nWork + 8),
      reg ≠ ⟨nReg + nWork + 3, by omega⟩ → reg ≠ ⟨nReg + nWork + 4, by omega⟩ →
      reg ≠ ⟨nReg + nWork + 5, by omega⟩ → reg ≠ ⟨nReg + nWork + 6, by omega⟩ →
      d₄.regs reg = d₃.regs reg)
    (hd2_out : ∀ reg : Fin (nReg + nWork + 8),
      (∀ u : Fin (rSub + 3), (⟨nReg + u.val, by omega⟩ : Fin (nReg + nWork + 8)) ≠ reg) →
      reg ≠ ⟨nReg + nWork + 4, by omega⟩ → reg ≠ ⟨nReg + nWork + 5, by omega⟩ →
      reg ≠ ⟨nReg + nWork + 6, by omega⟩ → d₂.regs reg = dat.regs reg) :
    d₄ = dat.set ⟨d.val, by omega⟩ v := by
  let N := nReg + nWork + 8
  let rDst : Fin N := ⟨d.val, by omega⟩
  let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
  have hdl := d.isLt
  refine Data.ext (funext fun reg => ?_) hm4
  by_cases hrd : reg = rDst
  · subst hrd
    have hdt : ∀ {b : ℕ} (hb : b < N), nReg + nWork ≤ b → rDst ≠ ⟨b, hb⟩ :=
      fun _ h => Fin.ne_of_val_ne (Nat.ne_of_lt (hdl.trans_le (le_trans (Nat.le_add_right _ _) h)))
    rw [hpres4 rDst (hdt _ (by omega)) (hdt _ (by omega)) (hdt _ (by omega)) (hdt _ (by omega)),
      hpres3 rDst (fun u => Fin.ne_of_val_ne
        (Nat.ne_of_gt (hdl.trans_le (Nat.le_add_right nReg u.val)))),
      Data.set_regs, Function.update_self, Data.set_regs, Function.update_self]
  by_cases hrw : ∃ u, wMap u = reg
  · obtain ⟨u, rfl⟩ := hrw
    have hul := u.isLt
    have hwt : ∀ {b : ℕ} (hb : b < N), nReg + nWork ≤ b → wMap u ≠ ⟨b, hb⟩ :=
      fun _ h => Fin.ne_of_val_ne
        (Nat.ne_of_lt ((Nat.add_lt_add_left (hul.trans_le hr) nReg).trans_le h))
    rw [hpres4 (wMap u) (hwt _ (by omega)) (hwt _ (by omega)) (hwt _ (by omega))
        (hwt _ (by omega)), h3_0 u, Data.set_regs, Function.update_of_ne hrd,
      hr0 ((Nat.add_lt_add_left (hul.trans_le hr) nReg).trans
          (Nat.lt_add_of_pos_right (by decide : 0 < 8)))
        (Nat.le_add_right nReg u.val)
        (Nat.ne_of_gt ((Nat.add_lt_add_left (hul.trans_le hr) nReg).trans
          (Nat.lt_add_of_pos_right (by decide : 0 < 2))))]
  have hnw : ∀ u, wMap u ≠ reg := fun u hu => hrw ⟨u, hu⟩
  have hfin : ∀ {reg1 : Fin N}, reg1 ≠ rDst → nReg + nWork ≤ reg1.val → reg1 ≠ rLim →
      d₄.regs reg1 = 0 → d₄.regs reg1 = (dat.set rDst v).regs reg1 := fun {reg1} hrd' hge hnL h0 =>
    by
      have hrl : nReg + nWork + 2 ≠ reg1.val := fun he => hnL (Fin.ext he.symm)
      rw [h0, Data.set_regs, Function.update_of_ne hrd',
        hr0 reg1.isLt (le_trans (Nat.le_add_right nReg nWork) hge) hrl]
  by_cases h1 : reg = rIdx
  · exact hfin (h1 ▸ hrd) (by simp [h1, rIdx])
      (h1 ▸ Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) (nReg + nWork))))
      (h1 ▸ h4_0.1)
  by_cases h2 : reg = rZero
  · exact hfin (h2 ▸ hrd) (by simp [h2, rZero])
      (h2 ▸ Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) (nReg + nWork))))
      (h2 ▸ h4_0.2.1)
  by_cases h3 : reg = rOne
  · exact hfin (h3 ▸ hrd) (by simp [h3, rOne])
      (h3 ▸ Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) (nReg + nWork))))
      (h3 ▸ h4_0.2.2.1)
  by_cases h4 : reg = rTwo
  · exact hfin (h4 ▸ hrd) (by simp [h4, rTwo])
      (h4 ▸ Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) (nReg + nWork))))
      (h4 ▸ h4_0.2.2.2)
  rw [hpres4 reg h1 h2 h3 h4, hpres3 reg hnw, Data.set_regs, Function.update_of_ne hrd,
    hd2_out reg hnw h2 h3 h4, Data.set_regs, Function.update_of_ne hrd]

private theorem friendlySubCode_execWithin {nReg nWork w rSub cOp lim k t v : ℕ}
    (hr : rSub + 3 ≤ nWork) (d s0 s1 : Fin nReg) (p : Program .standard rSub) (hnw : ¬p.ReadsWidth)
    (hcOp : 2 ≤ cOp) (hw : 2 ≤ w) (hw0 : cOp * (k + 1) ≤ w) (hlen : Fits w p.length)
    (hlim_le : 2 ^ (cOp * (k + 1)) ≤ lim) (hlim_fit : Fits w lim)
    (x : Fin (2 ^ k)) (dat : Data (nReg + nWork + 8)) (hmem : dat.mem = (fun _ => 0))
    (hrlim : dat.regs ⟨nReg + nWork + 2, by omega⟩ = lim)
    (hr0 : ∀ {m : ℕ} (hm : m < nReg + nWork + 8),
      nReg ≤ m → nReg + nWork + 2 ≠ m → dat.regs ⟨m, hm⟩ = 0)
    (hk : dat.regs ⟨s0.val, by omega⟩ = k) (hx : dat.regs ⟨s1.val, by omega⟩ = x.val)
    (he : Executes (cOp * (k + 1)) p (.init [k, x.val]) v t) :
    ExecWithin w (friendlySubCode nReg nWork rSub hr d s0 s1 p) dat
      (dat.set ⟨d.val, by omega⟩ v) ((2 * p.length + 6) * t + rSub + 4 * lim + 25) := by
  let N := nReg + nWork + 8
  let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let rDst : Fin N := ⟨d.val, by omega⟩
  let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
  let d₁ : Data N :=
    { regs := Function.update (Function.update (Function.update dat.regs rZero 0) rOne 1) rTwo 2
      mem := (Data.init [k, x.val] : Data rSub).mem }
  have hpre := friendlySubCode_pre (nWork := nWork) (rSub := rSub) s0 s1 hw x dat hmem hk hx
  have hin : InputFits (cOp * (k + 1)) [k, x.val] :=
    ⟨lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right two_pos (by nlinarith)),
      fun a ha => by
        rcases List.mem_pair.mp ha with rfl | rfl
        · exact Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by nlinarith))
        · exact x.isLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by nlinarith))⟩
  obtain ⟨y_p, hyp_bnd, hymem, hyval, _⟩ :=
    ofProgramCode_execBounded hnw (by omega : 1 ≤ w) hw0 hlen.le (Data.Bounded.init hin) he
  have hinjW : Function.Injective wMap := fun _ _ h => Fin.ext (by simpa [wMap] using h)
  have hren := ExecWithin.rename hinjW (x := d₁) ((show d₁.comap wMap = embedData ![0, 0, 0]
    (.init [k, x.val]) from friendlySubCode_comap hr x dat hr0).symm ▸ hyp_bnd.toExecWithin)
  let d₂ := y_p.extend wMap d₁
  have hcopy : ExecWithin w (.op (.copy (B := .standard) rDst (wMap ⟨rSub + 2, by omega⟩))) d₂
      (d₂.set rDst v) 1 := ((Data.extend_regs_of_eq hinjW _ _ _ _ rfl).trans hyval) ▸
    ExecWithin.copy (B := .standard) (w := w) (d := rDst) (s := wMap ⟨rSub + 2, by omega⟩)
  obtain ⟨d₃, hd₃, hm3, h3_0, hpres3⟩ := clearMappedCode_execBounded (L := 0) (w := w) wMap
    (d₂.set rDst v)
  have hwL : ∀ u : Fin (rSub + 3), wMap u ≠ rLim := fun u => Fin.ne_of_val_ne (Nat.ne_of_lt
    ((Nat.add_lt_add_left (u.isLt.trans_le hr) nReg).trans
      (Nat.lt_add_of_pos_right (by decide : 0 < 2))))
  have hL : ∀ {b : ℕ} (hb : b < N), nReg + nWork + 4 ≤ b → rLim ≠ ⟨b, hb⟩ := fun _ h =>
    Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h))
  obtain ⟨d₄, hd₄, hm4, h4_0, hpres4⟩ := clearMemAndRegsCode_execWithin (lim := lim)
    rLim rIdx rZero rOne rTwo ![rLim, rIdx, rZero, rOne, rTwo] rfl (fun a b h => Fin.ext (by
      fin_cases a <;> fin_cases b <;> simp [rLim, rIdx, rZero, rOne, rTwo] at h ⊢)) (by omega) d₃
    (by
      have hLd : rLim ≠ rDst := Fin.ne_of_val_ne (Nat.ne_of_gt (d.isLt.trans
        (Nat.lt_add_of_pos_right (Nat.add_pos_right nWork (by decide : 0 < 2)))))
      rw [hpres3 rLim hwL, Data.set_regs, Function.update_of_ne hLd,
        Data.extend_regs_of_notMem _ _ (fun ⟨u, hu⟩ => hwL u hu)]
      simpa only [d₁, Function.update_of_ne (hL rTwo.isLt (Nat.le_add_right _ 2)),
        Function.update_of_ne (hL rOne.isLt (Nat.le_succ _)),
        Function.update_of_ne (hL rZero.isLt le_rfl)] using hrlim)
    hlim_fit (fun a ha => by
      have h4a : 4 ≤ a := ((by decide : 4 ≤ 2 ^ 2).trans
        (Nat.pow_le_pow_right two_pos (by nlinarith))).trans (hlim_le.trans ha)
      rw [hm3, show (d₂.set rDst v).mem a = y_p.mem a from rfl, hymem a (hlim_le.trans ha)]
      simp [Data.init, show a ≠ 0 by omega, List.getElem?_eq_none
        (Nat.le_sub_of_add_le ((by simp : ([k, x.val] : List ℕ).length + 1 ≤ 4).trans h4a))])
  have hfinal := friendlySubCode_post hr d dat d₃ d₄ d₂ hr0 (hm4.trans hmem.symm) h3_0 hpres3 h4_0
    hpres4 (fun reg hnw h2 h3 h4 => by
      dsimp only [d₂, d₁]
      rw [Data.extend_regs_of_notMem _ _ (fun ⟨u, hu⟩ => hnw u hu)]
      update_simp)
  exact hfinal ▸ ExecWithin.mono (hpre.seq (hren.seq (hcopy.seq (hd₃.toExecWithin.seq hd₄))))
    (by omega)

private theorem expandCode_capBitOps {B : Basis} {q r r' : ℕ} {ops : Fin q → BitOp}
    {cF : Op (extendBitOps B ops (fun _ => none)) r → Code .standard r'}
    {cC : (kMax : ℕ) → Op (extendBitOps B ops (fun _ => some kMax)) r → Code .standard r'}
    (h1 : ∀ kMax d v, cC kMax (.const d v) = cF (.const d v))
    (h2 : ∀ kMax d s, cC kMax (.copy d s) = cF (.copy d s))
    (h3 : ∀ kMax f d args, cC kMax (.alu (.inl f) d args) = cF (.alu (.inl f) d args))
    (h4 : ∀ kMax i d args, cC kMax (.alu (.inr i) d args) = cF (.alu (.inr i) d args))
    (h5 : ∀ kMax d a, cC kMax (.load d a) = cF (.load d a))
    (h6 : ∀ kMax a s, cC kMax (.store a s) = cF (.store a s))
    (liftReg : Fin r → Fin r') (kMax : ℕ) (c : Code (extendBitOps B ops (fun _ => none)) r) :
    expandCode (cC kMax) liftReg (capBitOps kMax c) = expandCode cF liftReg c := by
  induction c with
  | skip | rand _ _ => rfl
  | op o =>
    cases o with
    | const d v => exact h1 kMax d v
    | copy d s => exact h2 kMax d s
    | alu f d args => cases f with | inl f => exact h3 _ f _ _ | inr i => exact h4 _ i _ _
    | load d a => exact h5 kMax d a
    | store a s => exact h6 kMax a s
  | seq _ _ ih1 ih2 => exact congrArg₂ Code.seq ih1 ih2
  | branch _ _ _ ih1 ih2 => exact congrArg₂ (Code.branch _) ih1 ih2
  | loop _ _ ih => exact congrArg (Code.loop _) ih
  | loopUntil _ _ ih => exact congrArg (Code.loopUntil _) ih

private def localCappedSim (B : Basis) {q : ℕ} (ops : Fin q → BitOp) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    (extendBitOps B ops (fun _ => some k₁)).Simulates
      (extendBitOps B ops (fun _ => some k₂)) where
  toFun := id
  arity_eq _ := rfl
  eval_some w f args {v} h := by
    cases f with
    | inl g => exact h
    | inr i =>
      dsimp only [extendBitOps] at args
      change (if h : Option.all (fun x => decide (args 0 ≤ x)) (some k₁) = true ∧
          args 1 < 2 ^ args 0 then
        some (ops i (args 0) ⟨args 1, h.2⟩) else none) = some v at h
      change (if h : Option.all (fun x => decide (args 0 ≤ x)) (some k₂) = true ∧
          args 1 < 2 ^ args 0 then
        some (ops i (args 0) ⟨args 1, h.2⟩) else none) = some v
      split_ifs at h with c1
      split_ifs with c2
      · exact h
      · have hk1 : args 0 ≤ k₁ := of_decide_eq_true (by simpa only [Option.all_some] using c1.1)
        exact absurd ⟨by simpa only [Option.all_some] using decide_eq_true (hk1.trans hk), c1.2⟩ c2
  readsWidth_of_map _ h := h

private theorem capBitOps_mapSimulates_capped {q r : ℕ} (ops : Fin q → BitOp) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (c : Code (extendBitOps .standard ops (fun _ => none)) r) :
    (capBitOps k₁ c).mapSimulates (localCappedSim .standard ops hk) = capBitOps k₂ c := by
  induction c with
  | skip | rand _ _ => rfl
  | op o => cases o with | alu f _ _ => cases f <;> rfl | const | copy | load | store => rfl
  | seq _ _ ih1 ih2 | branch _ _ _ ih1 ih2 =>
    simp only [capBitOps, Code.mapSimulates, Cslib.Program.Code.map, id_eq] at ih1 ih2 ⊢
    simp [ih1, ih2]
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [capBitOps, Code.mapSimulates, Cslib.Program.Code.map, id_eq] at ih ⊢
    simp [ih]

private theorem pairData_bounded {r w : ℕ} (a b : Fin r) {va vb : ℕ} {mem : ℕ → ℕ}
    (ha : Fits w va) (hb : Fits w vb) (hm : ∀ addr, Fits w (mem addr)) :
    ({ regs := Function.update (Function.update (fun _ => 0) a va) b vb,
       mem := mem } : Data r).Bounded w :=
  ⟨fun i => by
    by_cases h1 : i = b
    · simpa [h1] using hb
    by_cases h2 : i = a
    · simpa [h2, show a ≠ b from h2 ▸ h1] using ha
    simp [h1, h2, fits_zero], hm⟩

private noncomputable def regPatchEmb {r N : ℕ} (regMap : Fin r → Fin N) (d_bg : Data N)
    (z : Data r) : Data N :=
  { regs := Function.extend regMap z.regs d_bg.regs, mem := d_bg.mem }

private theorem regPatchEmb_apply {r N : ℕ} {regMap : Fin r → Fin N}
    (hinj : Function.Injective regMap) (d_bg : Data N) (z : Data r) (a : Fin r) :
    (regPatchEmb regMap d_bg z).regs (regMap a) = z.regs a :=
  hinj.extend_apply z.regs d_bg.regs a

private theorem regPatchEmb_outside {r N : ℕ} {regMap : Fin r → Fin N} (d_bg : Data N)
    (z : Data r) {reg : Fin N} (hne : ∀ a, regMap a ≠ reg) :
    (regPatchEmb regMap d_bg z).regs reg = d_bg.regs reg :=
  Function.extend_apply' z.regs d_bg.regs reg fun ⟨a, ha⟩ => hne a ha

private theorem regPatchEmb_set {r N : ℕ} {regMap : Fin r → Fin N}
    (hinj : Function.Injective regMap) (d_bg : Data N) (z : Data r) (a : Fin r) (v : ℕ) :
    (regPatchEmb regMap d_bg z).set (regMap a) v = regPatchEmb regMap d_bg (z.set a v) := by
  refine Data.ext (funext fun reg => ?_) rfl
  by_cases h : ∃ a', regMap a' = reg
  · obtain ⟨a', rfl⟩ := h
    rw [regPatchEmb_apply hinj]
    rcases eq_or_ne a' a with rfl | ha
    · simp [Data.set]
    · simp [Data.set, Function.update_of_ne (hinj.ne ha), Function.update_of_ne ha,
        regPatchEmb_apply hinj]
  · rw [Data.set_regs, Function.update_of_ne (fun he => h ⟨a, he.symm⟩),
      regPatchEmb_outside _ _ (fun x hx => h ⟨x, hx⟩),
      regPatchEmb_outside _ _ (fun x hx => h ⟨x, hx⟩)]

private theorem regPatchEmb_bounded {r N w : ℕ} {regMap : Fin r → Fin N} {d_bg : Data N}
    (hd : d_bg.Bounded w) {z : Data r} (hz : z.Bounded w) :
    (regPatchEmb regMap d_bg z).Bounded w :=
  ⟨fun reg => by
    dsimp only [regPatchEmb, Function.extend]
    split_ifs
    exacts [hz.1 _, hd.1 reg], hd.2⟩

private theorem expandCode_extendBitOps_execBounded {q r N w lim K : ℕ} {ops : Fin q → BitOp}
    {caps? : Fin q → Option ℕ} (regMap : Fin r → Fin N) (emb : Data r → Data N)
    (Inv : Data r → Prop)
    (compileOp : Op (extendBitOps .standard ops caps?) r → Code .standard N)
    (hK : 1 ≤ K) (hconst : ∀ d v, compileOp (.const d v) = .op (.const (regMap d) v))
    (hcopy : ∀ d s, compileOp (.copy d s) = .op (.copy (regMap d) (regMap s)))
    (halu_std : ∀ g d args,
      compileOp (.alu (Sum.inl g) d args) = .op (.alu g (regMap d) (regMap ∘ args)))
    (hreg : ∀ z a, (emb z).regs (regMap a) = z.regs a)
    (hset : ∀ z a v, emb (z.set a v) = (emb z).set (regMap a) v)
    (hinv : ∀ (o : Op (extendBitOps .standard ops caps?) r) z u,
      IsRegOnlyOp o → Inv z → o.eval w z = some u → Inv u)
    (hinr : ∀ i d args z u, Inv z →
      (Op.alu (Sum.inr i) d args : Op (extendBitOps .standard ops caps?) r).eval w z = some u →
      ∃ y, ExecBounded w lim (compileOp (.alu (Sum.inr i) d args)) (emb z) y K ∧
        y = emb u ∧ Inv u)
    {c : Code (extendBitOps .standard ops caps?) r} {x y : Data r} {T : ℕ}
    (hc : Code.AllOps IsRegOnlyOp c) (hx : Inv x) (hex : ExecBounded w 0 c x y T) :
    ∃ y', ExecBounded w lim (expandCode compileOp regMap c) (emb x) y' (K * T) ∧
      y' = emb y ∧ Inv y := by
  obtain ⟨hex', hy⟩ := expandCode_execBounded_inv (L' := lim) (liftReg := regMap) emb
    (fun z => Inv z) IsRegOnlyOp hK
    (fun t z => by
      simp only [Cond.holds_rename]
      cases t <;> simp [Cond.Holds, Data.comap, hreg])
    (fun o z u ho _ hz heo => by
      have hiu : Inv u := hinv o z u ho hz heo
      cases o with
      | const d v =>
        simp only [Op.eval_const, Data.put] at heo
        split_ifs at heo with hv
        obtain rfl := Option.some.inj heo
        exact ⟨hconst d v ▸ (hset z d v).symm ▸ (ExecBounded.const hv).mono hK, hiu⟩
      | copy d s =>
        obtain rfl := Option.some.inj (by simpa [Op.eval] using heo)
        refine ⟨?_, hiu⟩
        rw [hcopy d s, hset, ← hreg z s]
        exact ExecBounded.copy.mono hK
      | load _ _ | store _ _ => exact ho.elim
      | alu f d args =>
        cases f with
        | inl g =>
          have heo' := lift_stdAlu_eval (B := .standard) regMap emb (fun a v => (hset z a v).symm)
            (show (Op.alu g d args : Op .standard r).eval w z = some u from heo)
          exact ⟨halu_std g d args ▸ (ExecBounded.op (B := .standard)
            (Op.BoundedAccess.of_isRegOnly (by simp [IsRegOnlyOp])) heo').mono hK, hiu⟩
        | inr i =>
          obtain ⟨_, hstep, rfl, hiu'⟩ := hinr i d args z u hz heo
          exact ⟨hstep, hiu'⟩)
    hc hx hex
  exact ⟨_, hex', rfl, hy⟩

private theorem expandCode_extendBitOps_execWithin {q r N w K : ℕ} {ops : Fin q → BitOp}
    {caps? : Fin q → Option ℕ} (regMap : Fin r → Fin N) (emb : Data r → Data N)
    (compileOp : Op (extendBitOps .standard ops caps?) r → Code .standard N)
    (hK : 1 ≤ K) (hconst : ∀ d v, compileOp (.const d v) = .op (.const (regMap d) v))
    (hcopy : ∀ d s, compileOp (.copy d s) = .op (.copy (regMap d) (regMap s)))
    (halu_std : ∀ g d args,
      compileOp (.alu (Sum.inl g) d args) = .op (.alu g (regMap d) (regMap ∘ args)))
    (hreg : ∀ z a, (emb z).regs (regMap a) = z.regs a)
    (hset : ∀ z a v, emb (z.set a v) = (emb z).set (regMap a) v)
    (hinr : ∀ i d args z u,
      (Op.alu (Sum.inr i) d args : Op (extendBitOps .standard ops caps?) r).eval w z = some u →
      ∃ y, ExecWithin w (compileOp (.alu (Sum.inr i) d args)) (emb z) y K ∧ y = emb u)
    {c : Code (extendBitOps .standard ops caps?) r} {x y : Data r} {T : ℕ}
    (hc : IsRegOnlyCode c) (hex : ExecWithin w c x y T) :
    ∃ y', ExecWithin w (expandCode compileOp regMap c) (emb x) y' (K * T) ∧ y' = emb y := by
  rcases hex with ⟨n, hn, hex⟩
  have hcond : ∀ (t : Cond r) z, (t.rename regMap).Holds (emb z) ↔ t.Holds z := fun t z => by
    simp only [Cond.holds_rename]
    cases t <;> simp [Cond.Holds, Data.comap, hreg]
  have hmain : ExecWithin w (expandCode compileOp regMap c) (emb x) (emb y) (K * n) := by
    clear hn
    induction hex with
    | skip => exact Cslib.Program.ExecWithin.skip
    | @op o x₀ y₀ ho =>
      cases o with
      | const d v =>
        simp only [Op.eval_const, Data.put] at ho
        split_ifs at ho with hv
        obtain rfl := Option.some.inj ho
        simpa [expandCode, hconst d v, hset, Nat.mul_one] using
          (ExecWithin.const hv (d := regMap d) (x := emb x₀)).mono hK
      | copy d s =>
        obtain rfl := Option.some.inj (by simpa [Op.eval] using ho)
        simpa [expandCode, hcopy d s, hset, ← hreg x₀ s, Nat.mul_one] using
          (ExecWithin.copy (d := regMap d) (s := regMap s) (x := emb x₀)).mono hK
      | load _ _ | store _ _ => exact hc.elim
      | alu f d args =>
        cases f with
        | inl g =>
          have ho' := lift_stdAlu_eval (B := .standard) regMap emb (fun a v => (hset x₀ a v).symm)
            (show (Op.alu g d args : Op .standard r).eval w x₀ = some y₀ from ho)
          simpa [expandCode, halu_std g d args, Nat.mul_one] using (ExecWithin.op ho').mono hK
        | inr i =>
          obtain ⟨y', hy', rfl⟩ := hinr i d args x₀ y₀ ho
          simpa only [expandCode, Nat.mul_one] using hy'
    | seq _ _ ih1 ih2 => simpa only [expandCode, Nat.mul_add] using (ih1 hc.1).seq (ih2 hc.2)
    | branch_pos ht _ ih =>
      exact (ExecWithin.branch_pos ((hcond _ _).mpr ht) (ih hc.1)).mono (by nlinarith)
    | branch_neg ht _ ih =>
      exact (ExecWithin.branch_neg (mt (hcond _ _).mp ht) (ih hc.2)).mono (by nlinarith)
    | loop_exit ht => exact (ExecWithin.loop_exit (mt (hcond _ _).mp ht)).mono (by nlinarith)
    | loop_iter ht _ _ hb hl =>
      exact (ExecWithin.loop_iter ((hcond _ _).mpr ht) (hb hc) (hl hc)).mono (by nlinarith)
    | loopUntil_exit ht =>
      exact (Cslib.Program.ExecWithin.loopUntil_exit ((hcond _ _).mpr ht)).mono (by nlinarith)
    | loopUntil_iter ht _ _ hb hl =>
      exact (Cslib.Program.ExecWithin.loopUntil_iter (mt (hcond _ _).mp ht)
        (hb hc) (hl hc)).mono (by nlinarith)
  exact ⟨emb y, ExecWithin.mono hmain (Nat.mul_le_mul_left K hn), rfl⟩

private def friendlyCompileOp {q nReg nWork : ℕ} {ops : Fin q → BitOp}
    (rSub : Fin q → ℕ) (pSub : ∀ i, Program .standard (rSub i))
    (hrSub : ∀ i, rSub i + 3 ≤ nWork) {caps? : Fin q → Option ℕ} :
    Op (extendBitOps .standard ops caps?) nReg → Code .standard (nReg + nWork + 8)
  | .const d v => .op (.const ⟨d.val, by omega⟩ v)
  | .copy d s => .op (.copy ⟨d.val, by omega⟩ ⟨s.val, by omega⟩)
  | .load _ _ | .store _ _ => .skip
  | .alu (Sum.inl f) d args =>
    .op (.alu f ⟨d.val, by omega⟩ (fun j => ⟨(args j).val, by omega⟩))
  | .alu (Sum.inr i) d args =>
    friendlySubCode nReg nWork (rSub i) (hrSub i) d
      (args ⟨0, by simp [extendBitOps]⟩) (args ⟨1, by simp [extendBitOps]⟩) (pSub i)

private def friendlyFullCode {q nReg nWork : ℕ} {ops : Fin q → BitOp}
    (rSub : Fin q → ℕ) (pSub : ∀ i, Program .standard (rSub i))
    (hrSub : ∀ i, rSub i + 3 ≤ nWork) (srcL srcX : Fin nReg) (s cOp : ℕ)
    (code : Code (extendBitOps .standard ops (fun _ => none)) nReg) :
    Code .standard (nReg + nWork + 8) :=
  .seq (friendlyInitCode nReg nWork srcL srcX s cOp)
    (expandCode (friendlyCompileOp rSub pSub hrSub) (fun u => ⟨u.val, by omega⟩) code)

private theorem friendlyFullCode_not_readsWidth {q nReg nWork : ℕ} {ops : Fin q → BitOp}
    (rSub : Fin q → ℕ) (pSub : ∀ i, Program .standard (rSub i))
    (hrSub : ∀ i, rSub i + 3 ≤ nWork) (hp : ∀ i, ¬(pSub i).ReadsWidth)
    (srcL srcX : Fin nReg) (s cOp : ℕ)
    {code : Code (extendBitOps .standard ops (fun _ => none)) nReg} (hcode : ¬code.ReadsWidth) :
    ¬(friendlyFullCode rSub pSub hrSub srcL srcX s cOp code).ReadsWidth := by
  refine not_or.mpr ⟨friendlyInitCode_not_readsWidth nReg nWork srcL srcX s cOp,
    expandCode_not_readsWidth (fun o ho => ?_) hcode⟩
  cases o with
  | const | copy | load | store => exact id
  | alu f _ _ =>
    cases f with
    | inl g => exact ho
    | inr i =>
      exact friendlySubCode_not_readsWidth nReg nWork (rSub i) (hrSub i) _ _ _ (pSub i) (hp i)

private theorem friendly_arith_bounds {cOp L s T nWork Lmax C : ℕ}
    (hc2 : 2 ≤ cOp)
    (hMC : (2 * Lmax + 15 + nWork + 25) * (T + 1) + cOp + 40 + cOp * (s + 2) ≤ C) :
    let M := (2 * Lmax + 15 + nWork + 25) * (T + 1) + cOp + 40
    let w := C * (L + 1)
    let lim := 2 ^ (cOp * (L + s + 1))
    let K_step := (2 * Lmax + 6) * lim + nWork + 4 * lim + 25
    2 ≤ w ∧ cOp * (L + s + 1) < w ∧ s + 1 < w ∧ L + s + 1 < w ∧ Lmax < M ∧ M ≤ C ∧
      4 * lim + cOp + 20 + K_step * T + 1 ≤ 2 ^ w := by
  intro M w lim K_step
  have hcMC : cOp ≤ M := (Nat.le_add_left cOp _).trans (Nat.le_add_right _ 40)
  have hM1 : 40 ≤ M := Nat.le_add_left 40 _
  have hC2 : 2 ≤ C :=
    ((by decide : 2 ≤ 40).trans hM1).trans ((Nat.le_add_right M _).trans hMC)
  have hw2 : 2 ≤ w := (by omega : 2 ≤ 2 * (L + 1)).trans (Nat.mul_le_mul_right _ hC2)
  have hlim_exp : cOp * (L + s + 1) < w := by
    have h1 : cOp * (L + s + 1) ≤ M * L + cOp * (s + 1) := by nlinarith only [hcMC]
    have h2 : cOp * (s + 1) < M + cOp * (s + 2) := by nlinarith only [hc2, hM1]
    have h_exp : (M + cOp * (s + 2)) * (L + 1) =
        M * L + cOp * (s + 2) * L + M + cOp * (s + 2) := by ring
    exact lt_of_lt_of_le (h1.trans_lt (by omega :
      M * L + cOp * (s + 1) < (M + cOp * (s + 2)) * (L + 1))) (Nat.mul_le_mul_right _ hMC)
  have hs_w : s + 1 < w := (by nlinarith only [hc2] : s + 1 < cOp * (s + 2)).trans_le
    ((by omega : cOp * (s + 2) ≤ C).trans (Nat.le_mul_of_pos_right C (by omega)))
  have hLs_w : L + s + 1 < w :=
    (by nlinarith only [hc2] : L + s + 1 < cOp * (L + s + 1)).trans hlim_exp
  have htime : 4 * lim + cOp + 20 + K_step * T + 1 ≤ 2 ^ w := by
    have h1 : 4 * lim + cOp + 20 + K_step * T + 1 =
        (4 + (2 * Lmax + 10) * T) * lim + ((nWork + 25) * T + cOp + 21) := by
      dsimp only [K_step]
      ring
    have h2 : (nWork + 25) * T + cOp + 21 ≤ ((nWork + 25) * T + cOp + 21) * lim :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ two_pos)
    have hT : (2 * Lmax + 10 + nWork + 25) * T ≤ (2 * Lmax + 15 + nWork + 25) * (T + 1) := by
      gcongr <;> omega
    have h3 : 4 + (2 * Lmax + 10) * T + ((nWork + 25) * T + cOp + 21) ≤ M := by
      dsimp only [M]
      linarith
    have h_exp_le : M + cOp * (L + s + 1) ≤ w :=
      (Nat.add_le_add (Nat.le_mul_of_pos_right M (Nat.zero_lt_succ L)) (Nat.mul_le_mul_left cOp
        ((Nat.le_add_left (L + s + 1) (s * L + L + 1)).trans_eq
          (by ring : s * L + L + 1 + (L + s + 1) = (s + 2) * (L + 1))))).trans
        (Nat.mul_assoc cOp (s + 2) (L + 1) ▸ ((Nat.add_mul M (cOp * (s + 2)) (L + 1)).symm.trans_le
          (Nat.mul_le_mul_right _ hMC)))
    exact ((by linarith [h1, h2] : _ ≤ _ * lim).trans (Nat.mul_le_mul_right lim h3)).trans
      ((Nat.mul_le_mul Nat.lt_two_pow_self.le le_rfl).trans ((pow_add 2 M
        (cOp * (L + s + 1))).symm.trans_le (Nat.pow_le_pow_right two_pos h_exp_le)))
  exact ⟨hw2, hlim_exp, hs_w, hLs_w, by
      dsimp only [M]
      nlinarith only [Nat.succ_pos T], by omega, htime⟩

private theorem extendBitOps_aluInr_some {q nReg w cap : ℕ} {ops : Fin q → BitOp}
    {i : Fin q} {d : Fin nReg}
    {args : Fin ((extendBitOps .standard ops (fun _ => some cap)).Arity (Sum.inr i)) → Fin nReg}
    {z u : Data nReg}
    (heo : (Op.alu (Sum.inr i) d args :
      Op (extendBitOps .standard ops (fun _ => some cap)) nReg).eval w z = some u) :
    let i0 : Fin ((extendBitOps .standard ops (fun _ => some cap)).Arity (Sum.inr i)) :=
      ⟨0, by simp [extendBitOps]⟩
    let i1 : Fin ((extendBitOps .standard ops (fun _ => some cap)).Arity (Sum.inr i)) :=
      ⟨1, by simp [extendBitOps]⟩
    z.regs (args i0) ≤ cap ∧
      ∃ h : z.regs (args i1) < 2 ^ z.regs (args i0),
        Fits w (ops i (z.regs (args i0)) ⟨z.regs (args i1), h⟩) ∧
        u = z.set d (ops i (z.regs (args i0)) ⟨z.regs (args i1), h⟩) := by
  intro i0 i1
  change ((if h : Option.all (fun x => decide (z.regs (args i0) ≤ x)) (some cap) = true ∧
      z.regs (args i1) < 2 ^ z.regs (args i0) then
    some (ops i (z.regs (args i0)) ⟨z.regs (args i1), h.2⟩) else none).bind
    (Data.put w z d)) = some u at heo
  rcases Option.bind_eq_some_iff.mp heo with ⟨val, hval, hput⟩
  split_ifs at hval with hcond
  obtain rfl := Option.some.inj hval
  dsimp only [Data.put] at hput
  split_ifs at hput with hfit
  exact ⟨of_decide_eq_true (by simpa only [Option.all_some] using hcond.1),
    hcond.2, hfit, (Option.some.inj hput).symm⟩

private theorem friendly_sub_step {q nReg nWork w cOp L s : ℕ}
    {ops : Fin q → BitOp} (rSub : Fin q → ℕ) (pSub : ∀ i, Program .standard (rSub i))
    (hrSub : ∀ i, rSub i + 3 ≤ nWork)
    (hpSpec : ∀ i, ¬(pSub i).ReadsWidth ∧ ∀ k (x : Fin (2 ^ k)),
      ∃ t ≤ 2 ^ (cOp * (k + 1)),
        Executes (cOp * (k + 1)) (pSub i) (.init [k, x.val]) (ops i k x) t)
    (srcL srcX : Fin nReg) (y_init : Data (nReg + nWork + 8))
    (hc2 : 2 ≤ cOp) (hw2 : 2 ≤ w) (hlim_exp : cOp * (L + s + 1) < w)
    (hlen_max : ∀ i, (pSub i).length < w)
    (hym : y_init.mem = (fun _ => 0))
    (hyLim : y_init.regs ⟨nReg + nWork + 2, by omega⟩ = 2 ^ (cOp * (L + s + 1)))
    (hy0 : ∀ reg : Fin (nReg + nWork + 8),
      reg ≠ ⟨srcL.val, by omega⟩ → reg ≠ ⟨srcX.val, by omega⟩ →
      reg ≠ ⟨nReg + nWork + 2, by omega⟩ → y_init.regs reg = 0) :
    let lift : Fin nReg → Fin (nReg + nWork + 8) := fun u => ⟨u.val, by omega⟩
    let K_step := (2 * Finset.sup Finset.univ (fun i => (pSub i).length) + 6) *
      2 ^ (cOp * (L + s + 1)) + nWork + 4 * 2 ^ (cOp * (L + s + 1)) + 25
    ∀ i d args z u,
      (Op.alu (Sum.inr i) d args :
        Op (extendBitOps .standard ops (fun _ => some (L + s))) nReg).eval w z = some u →
      ∃ y, ExecWithin w (friendlyCompileOp rSub pSub hrSub (caps? := fun _ => some (L + s))
        (.alu (Sum.inr i) d args)) (regPatchEmb lift y_init z) y K_step ∧
        y = regPatchEmb lift y_init u := by
  intro lift K_step i d args z u heo
  have hlinj : Function.Injective lift :=
    fun _ _ h => Fin.ext (by simpa [lift] using congrArg Fin.val h)
  obtain ⟨hk_le, hk2, _, rfl⟩ := extendBitOps_aluInr_some heo
  obtain ⟨t_p, ht_p, hex_p⟩ := (hpSpec i).2 (z.regs (args ⟨0, by simp [extendBitOps]⟩))
    ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩
  have h_mul_le : cOp * (z.regs (args ⟨0, by simp [extendBitOps]⟩) + 1) ≤ cOp * (L + s + 1) :=
    Nat.mul_le_mul_left cOp (Nat.succ_le_succ hk_le)
  have hsub := friendlySubCode_execWithin (hrSub i) d (args ⟨0, by simp [extendBitOps]⟩)
    (args ⟨1, by simp [extendBitOps]⟩) (pSub i) (hpSpec i).1 hc2 hw2
    (lt_of_le_of_lt h_mul_le hlim_exp).le (lt_of_lt_of_le (hlen_max i) Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right two_pos h_mul_le) (Nat.pow_lt_pow_right Nat.one_lt_two hlim_exp)
    ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ (regPatchEmb lift y_init z) hym
    ((regPatchEmb_outside y_init z fun a => Fin.ne_of_val_ne (Nat.ne_of_lt (a.isLt.trans
      (Nat.lt_add_of_pos_right (Nat.add_pos_right nWork (by decide : 0 < 2)))))).trans hyLim)
    (fun {m} hm hnm hmL => (regPatchEmb_outside y_init z
        (fun a => Fin.ne_of_val_ne (Nat.ne_of_lt (a.isLt.trans_le hnm)))).trans
      (hy0 ⟨m, hm⟩ (Fin.ne_of_val_ne (Nat.ne_of_gt (srcL.isLt.trans_le hnm)))
        (Fin.ne_of_val_ne (Nat.ne_of_gt (srcX.isLt.trans_le hnm))) (Fin.ne_of_val_ne hmL.symm)))
    (regPatchEmb_apply hlinj _ _ _) (regPatchEmb_apply hlinj _ _ _) hex_p
  have hcost : (2 * (pSub i).length + 6) * t_p + rSub i + 4 * 2 ^ (cOp * (L + s + 1)) + 25 ≤
      K_step := by
    have := Finset.le_sup (f := fun j => (pSub j).length) (Finset.mem_univ i)
    have := ht_p.trans (Nat.pow_le_pow_right two_pos h_mul_le)
    have := le_trans (Nat.le_add_right (rSub i) 3) (hrSub i)
    dsimp only [K_step]
    gcongr
  exact ⟨_, ((regPatchEmb_set hlinj y_init z d _).symm ▸ hsub).mono hcost, rfl⟩

private theorem friendly_init_emb {nReg nWork L : ℕ} (srcL srcX : Fin nReg)
    (y_init : Data (nReg + nWork + 8)) (x : Fin (2 ^ L))
    (hyL : y_init.regs ⟨srcL.val, by omega⟩ = L) (hyX : y_init.regs ⟨srcX.val, by omega⟩ = x.val)
    (hy0 : ∀ reg : Fin (nReg + nWork + 8),
      reg ≠ ⟨srcL.val, by omega⟩ → reg ≠ ⟨srcX.val, by omega⟩ →
      reg ≠ ⟨nReg + nWork + 2, by omega⟩ → y_init.regs reg = 0) :
    let lift : Fin nReg → Fin (nReg + nWork + 8) := fun u => ⟨u.val, by omega⟩
    let d₀ : Data nReg :=
      { regs := Function.update (Function.update (fun _ => 0) srcL L) srcX x.val
        mem := fun _ => 0 }
    y_init = regPatchEmb lift y_init d₀ := by
  intro lift d₀
  have hlinj : Function.Injective lift :=
    fun _ _ h => Fin.ext (by simpa [lift] using congrArg Fin.val h)
  refine Data.ext (funext fun reg => ?_) rfl
  by_cases h : ∃ j, lift j = reg
  · obtain ⟨j, rfl⟩ := h
    rw [regPatchEmb_apply hlinj]
    by_cases h1 : j = srcX
    · subst h1
      simpa [d₀, lift] using hyX
    by_cases h2 : j = srcL
    · subst h2
      simpa [d₀, h1, lift] using hyL
    simp [hy0 (lift j) (fun he => h2 (hlinj he)) (fun he => h1 (hlinj he))
      (Fin.ne_of_val_ne (Nat.ne_of_lt ((j.isLt.trans_le (Nat.le_add_right nReg nWork)).trans
        (Nat.lt_add_of_pos_right (by decide : 0 < 2))))), d₀, h1, h2]
  · exact (regPatchEmb_outside y_init d₀ (fun j hj => h ⟨j, hj⟩)).symm

/-- Every `LookupTableFriendly` bit operation is `LookupTableCompatible`. -/
theorem LookupTableFriendly.toLookupTableCompatible {g : BitOp} :
    LookupTableFriendly g → LookupTableCompatible g := by
  rintro ⟨a, q, ops, _, hops, hrun⟩
  obtain ⟨s, T, w₀, nReg, srcL, srcX, dst, code, hne, hreg, hnw, hrun1⟩ := hrun 1 le_rfl
  let cOp := max 2 (Finset.sup Finset.univ fun i => Classical.choose (hops i))
  have hcOp : ∀ i, CompatibleAt cOp (ops i) := fun i => (Classical.choose_spec (hops i)).mono
    ((Finset.le_sup (f := fun j => Classical.choose (hops j)) (Finset.mem_univ i)).trans
      (le_max_right _ _))
  let rSub : Fin q → ℕ := fun i => Classical.choose (hcOp i).2
  let pSub : ∀ i, Program .standard (rSub i) :=
    fun i => Classical.choose (Classical.choose_spec (hcOp i).2)
  have hpSpec : ∀ i, ¬(pSub i).ReadsWidth ∧ ∀ k (x : Fin (2 ^ k)), ∃ t ≤ 2 ^ (cOp * (k + 1)),
      Executes (cOp * (k + 1)) (pSub i) (.init [k, x.val]) (ops i k x) t :=
    fun i => Classical.choose_spec (Classical.choose_spec (hcOp i).2)
  let nWork := Finset.sup Finset.univ rSub + 3
  let hrSub : ∀ i, rSub i + 3 ≤ nWork :=
    fun i => Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ i)) 3
  let lift : Fin nReg → Fin (nReg + nWork + 8) := fun u => ⟨u.val, by omega⟩
  let Lmax := Finset.sup Finset.univ fun i => (pSub i).length
  let C := max 2 (max (a + w₀)
    ((2 * Lmax + 15 + nWork + 25) * (T + 1) + cOp + 40 + cOp * (s + 2)))
  refine ⟨C, le_max_left _ _, nReg + nWork + 8,
    (friendlyFullCode rSub pSub hrSub srcL srcX s cOp code).program (lift dst),
    Code.not_readsWidth_program (friendlyFullCode_not_readsWidth rSub pSub hrSub
      (fun i => (hpSpec i).1) srcL srcX s cOp hnw) _, fun L x => ?_⟩
  let w := C * (L + 1)
  have hc2 : 2 ≤ cOp := le_max_left _ _
  obtain ⟨hw2, hlim_exp, hs_w, hLs_w, hLmax, hMC', htime⟩ := friendly_arith_bounds
    (cOp := cOp) (L := L) (s := s) (T := T) (nWork := nWork) (Lmax := Lmax) (C := C) hc2
    ((le_max_right _ _).trans (le_max_right _ _))
  let d₀ : Data nReg :=
    { regs := Function.update (Function.update (fun _ => 0) srcL L) srcX x.val, mem := fun _ => 0 }
  obtain ⟨y_init, hy_init, hym, hyL, hyX, hyLim, hy0⟩ := friendlyInitCode_execWithin
    (nWork := nWork) (s := s) (L := L) srcL srcX hne hw2 hc2
    (lt_of_lt_of_le hs_w Nat.lt_two_pow_self.le) (lt_of_lt_of_le hLs_w Nat.lt_two_pow_self.le)
    (Nat.pow_lt_pow_right Nat.one_lt_two hlim_exp) x
  have h1aw : a + w₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2C : 2 ≤ C := le_max_left _ _
  have hw_ge : a * L ≤ C * (L + 1) ∧ w₀ ≤ C * (L + 1) ∧ L < C * (L + 1) :=
    ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨y_sub, hy_sub, hy_dst⟩ := hrun1 L w x d₀ (max_le hw_ge.1 hw_ge.2.1) (pairData_bounded
    srcL srcX (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hw_ge.2.2.le))
    (x.isLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two hw_ge.2.2)) (fun _ => fits_zero w))
    (by simp [d₀, Function.update_of_ne hne]) (by simp [d₀])
  have hlinj : Function.Injective lift :=
    fun _ _ h => Fin.ext (by simpa [lift] using congrArg Fin.val h)
  obtain ⟨_, hbody_ex, rfl⟩ := expandCode_extendBitOps_execWithin lift (regPatchEmb lift y_init)
    (friendlyCompileOp rSub pSub hrSub) (Nat.le_add_left 1 _) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (regPatchEmb_apply hlinj y_init)
    (fun z a v => (regPatchEmb_set hlinj y_init z a v).symm)
    (friendly_sub_step (L := L) (s := s) rSub pSub hrSub hpSpec srcL srcX y_init hc2 hw2 hlim_exp
      (fun i => ((Finset.le_sup (f := fun j => (pSub j).length) (Finset.mem_univ i)).trans_lt
        hLmax).trans_le (hMC'.trans (Nat.le_mul_of_pos_right C (Nat.succ_pos L)))) hym hyLim hy0)
    ((capBitOps_isRegOnly (L + s) code).mpr hreg) (Nat.div_one L ▸ hy_sub)
  rw [expandCode_capBitOps (cF := friendlyCompileOp rSub pSub hrSub) (cC := fun _ =>
    friendlyCompileOp rSub pSub hrSub) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) lift (L + s) code] at hbody_ex
  obtain ⟨n, hn, hex⟩ :=
    ((friendly_init_emb (nWork := nWork) srcL srcX y_init x hyL hyX hy0) ▸ hy_init).seq hbody_ex
  exact ⟨n + 1, (Nat.add_le_add_right hn 1).trans htime,
    ((regPatchEmb_apply hlinj y_init y_sub dst).trans hy_dst) ▸ hex.executes (lift dst)⟩

private theorem mixed_div_bound (cMax : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 1 ≤ r ∧ 2 * cMax ≤ r ∧
      ∀ N : ℕ, ((cMax + 1 : ℕ) : ℝ) * (N / r : ℕ) ≤ ε * N := by
  let r := max (2 * cMax) (max 1 ⌈((cMax + 1 : ℕ) : ℝ) / ε⌉₊)
  refine ⟨r, le_trans (le_max_left _ _) (le_max_right _ _), le_max_left _ _, fun N => ?_⟩
  have hceil : ((cMax + 1 : ℕ) : ℝ) / ε ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
  have hrpos : (0 : ℝ) < r := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  have hdiv : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / r :=
    (le_div_iff₀ hrpos).mpr (by exact_mod_cast Nat.div_mul_le_self N r)
  have hc_le : ((cMax + 1 : ℕ) : ℝ) ≤ ε * r :=
    mul_comm (r : ℝ) ε ▸ (div_le_iff₀ hε).mp hceil
  calc
    ((cMax + 1 : ℕ) : ℝ) * ((N / r : ℕ) : ℝ)
      ≤ ((cMax + 1 : ℕ) : ℝ) * ((N : ℝ) / r) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ (ε * r) * ((N : ℝ) / r) :=
      mul_le_mul_of_nonneg_right hc_le (div_nonneg (Nat.cast_nonneg N) hrpos.le)
    _ = ε * N := by field_simp

private theorem friendly_exp_sum_friendly {qF cMax r Lf : ℕ} {ε : ℝ}
    (sF : Fin qF → ℕ) (qFSub : Fin qF → ℕ)
    (hLr : ∀ N : ℕ, ((cMax + 1 : ℕ) : ℝ) * (N / r : ℕ) ≤ ε * N) :
    (∑ j : Fin qF, ∑ _ : Fin (qFSub j),
      ((2 ^ (Lf / r + sF j + 1) * 2 ^ (cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ)) ≤
      ((∑ j : Fin qF, qFSub j * 2 ^ ((cMax + 1) * (sF j + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (ε * Lf) := by
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hexp : (((Lf / r + sF j + 1) + cMax * (Lf / r + sF j + 1) : ℕ) : ℝ) ≤
      ((cMax + 1) * (sF j + 1) : ℕ) + ε * Lf := by
    rw [show (Lf / r + sF j + 1) + cMax * (Lf / r + sF j + 1) =
      (cMax + 1) * (Lf / r) + (cMax + 1) * (sF j + 1) by ring]
    have h1 := hLr Lf
    cast_linarith
  have hp : ((2 ^ ((Lf / r + sF j + 1) + cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ) ≤
      ((2 ^ ((cMax + 1) * (sF j + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (ε * Lf) := by
    have hrp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast] at hrp
    exact_mod_cast hrp
  have hsum : (∑ _ : Fin (qFSub j),
      ((2 ^ (Lf / r + sF j + 1) * 2 ^ (cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ)) =
      (qFSub j : ℝ) * ((2 ^ ((Lf / r + sF j + 1) + cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ) := by
    simp [← pow_add, Finset.sum_const, nsmul_eq_mul]
  exact hsum ▸ ((mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq (by
    push_cast
    ring))

private theorem friendly_exp_sum_bound {qC qF qTab cMax r : ℕ} {ε : ℝ}
    (sF : Fin qF → ℕ) (qFSub : Fin qF → ℕ)
    (equiv : (Fin qC ⊕ Σ j : Fin qF, Fin (qFSub j)) ≃ Fin qTab)
    (subCap : ℕ → ℕ → Fin qTab → ℕ)
    (hCapC : ∀ Lc Lf i, subCap Lc Lf (equiv (.inl i)) = Lc)
    (hCapF : ∀ Lc Lf j u, subCap Lc Lf (equiv (.inr ⟨j, u⟩)) = Lf / r + sF j)
    (hLr : ∀ N : ℕ, ((cMax + 1 : ℕ) : ℝ) * (N / r : ℕ) ≤ ε * N) :
    ∃ C : ℕ, ∀ Lc Lf,
      ((∑ t : Fin qTab, 2 ^ (subCap Lc Lf t + 1) * 2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ)
        ≤ (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
  let C := qC * 2 ^ (cMax + 1) + ∑ j : Fin qF, qFSub j * 2 ^ ((cMax + 1) * (sF j + 1))
  refine ⟨C, fun Lc Lf => ?_⟩
  have hC : ((∑ t : Fin qTab, 2 ^ (subCap Lc Lf t + 1) *
      2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ) =
      (∑ _ : Fin qC, ((2 ^ (Lc + 1) * 2 ^ (cMax * (Lc + 1)) : ℕ) : ℝ)) +
        ∑ j : Fin qF, ∑ _ : Fin (qFSub j),
          ((2 ^ (Lf / r + sF j + 1) * 2 ^ (cMax * (Lf / r + sF j + 1)) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← Fintype.sum_equiv equiv (fun x => ((2 ^ (subCap Lc Lf (equiv x) + 1) *
      2 ^ (cMax * (subCap Lc Lf (equiv x) + 1)) : ℕ) : ℝ)) _ (fun _ => rfl),
      Fintype.sum_sum_type, Fintype.sum_sigma]
    push_cast
    simp [hCapC, hCapF]
  have h1 : (∑ _ : Fin qC, ((2 ^ (Lc + 1) * 2 ^ (cMax * (Lc + 1)) : ℕ) : ℝ)) =
      ((qC * 2 ^ (cMax + 1) : ℕ) : ℝ) * (2 : ℝ) ^ ((cMax + 1) * Lc) := by
    have heq : 2 ^ (Lc + 1) * 2 ^ (cMax * (Lc + 1)) = 2 ^ (cMax + 1) * 2 ^ ((cMax + 1) * Lc) := by
      rw [← pow_add, ← pow_add, show Lc + 1 + cMax * (Lc + 1) = cMax + 1 + (cMax + 1) * Lc by ring]
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) ((cMax + 1) * Lc)]
    push_cast
    ring
  rw [hC]
  exact ((add_le_add (h1 ▸ mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_add_right _ _ : ((qC * 2 ^ (cMax + 1) : ℕ) : ℝ) ≤ (C : ℝ))
    (by positivity)) ((friendly_exp_sum_friendly sF qFSub hLr).trans
      (mul_le_mul_of_nonneg_right
        (show ((∑ j, qFSub j * 2 ^ ((cMax + 1) * (sF j + 1)) : ℕ) : ℝ) ≤ (C : ℝ) from by
          exact_mod_cast Nat.le_add_left _ _)
        (by positivity))))).trans_eq (by ring)

private def mixedFriendlyCompileOp {S : StorageBackend} (E : LookupEmitter S)
    {qTab r nReg qF : ℕ} (env : Fin (4 * qTab + 1) → Fin r)
    (tableIdx : Fin qF → Fin qTab) (regMap : Fin nReg → Fin r) (scrE : Fin E.nScr → Fin r)
    {opsF : Fin qF → BitOp} {caps? : Fin qF → Option ℕ} :
    Op (extendBitOps .standard opsF caps?) nReg → Code .standard r
  | .const d v => .op (.const (regMap d) v)
  | .copy d s => .op (.copy (regMap d) (regMap s))
  | .load _ _ | .store _ _ => .skip
  | .alu (Sum.inl g) d args => .op (.alu g (regMap d) (regMap ∘ args))
  | .alu (Sum.inr u) d args =>
    let t := tableIdx u
    let lay (b : Fin 4) := env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩)
    let fr := env (Fin.natAdd (4 * qTab) 0)
    .seq (E.emit lay fr (regMap (args ⟨0, by simp [extendBitOps]⟩))
      (regMap (args ⟨1, by simp [extendBitOps]⟩)) (regMap d) scrE)
      (clearMappedCode scrE)

private theorem mixedFriendlyCompileOp_not_readsWidth {S : StorageBackend} (E : LookupEmitter S)
    {qTab r nReg qF : ℕ} (env : Fin (4 * qTab + 1) → Fin r)
    (tableIdx : Fin qF → Fin qTab) (regMap : Fin nReg → Fin r) (scrE : Fin E.nScr → Fin r)
    {opsF : Fin qF → BitOp} (o : Op (extendBitOps .standard opsF (fun _ => none)) nReg)
    (ho : ¬o.ReadsWidth) :
    ¬(mixedFriendlyCompileOp E env tableIdx regMap scrE o).ReadsWidth := by
  cases o with
  | const | copy | load | store => exact id
  | alu f _ _ =>
    cases f with
    | inl g => simpa [mixedFriendlyCompileOp, Code.ReadsWidth, Op.ReadsWidth, extendBitOps,
      Basis.ReadsWidth] using ho
    | inr u => exact not_or.mpr ⟨E.not_readsWidth _ _ _ _ _ _, clearMappedCode_not_readsWidth _⟩

private theorem scr_split_prop {r rMax E_nScr nReg : ℕ} (scr : Fin (rMax + E_nScr) → Fin r)
    (hle : nReg ≤ rMax) (hscr : Function.Injective scr) :
    Function.Injective (fun a : Fin nReg => scr ⟨a.val, by omega⟩) ∧
      Function.Injective (fun s : Fin E_nScr => scr ⟨rMax + s.val, by omega⟩) ∧
      ∀ (a : Fin nReg) (s : Fin E_nScr),
        scr ⟨a.val, by omega⟩ ≠ scr ⟨rMax + s.val, by omega⟩ :=
  ⟨fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (rMax + E_nScr) → ℕ) (hscr h)),
   fun _ _ h => Fin.ext (Nat.add_left_cancel
     (congrArg (Fin.val : Fin (rMax + E_nScr) → ℕ) (hscr h))),
   fun a _ h => absurd (congrArg (Fin.val : Fin (rMax + E_nScr) → ℕ) (hscr h))
     (Nat.ne_of_lt (a.isLt.trans_le (hle.trans (Nat.le_add_right _ _))))⟩

private theorem mixedFriendly_step_post {S : StorageBackend} (E : LookupEmitter S)
    {r nReg rMax qF : ℕ} (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (srcLF srcXF : Fin nReg) {d₂ y_e y_c : Data r}
    (h2_0 : ∀ s : Fin E.nScr, d₂.regs (scr ⟨rMax + s.val, by omega⟩) = 0)
    (hscr_inj : Function.Injective scr)
    (u₀ : Fin qF) (opsF : Fin qF → BitOp) (d₀ : Fin nReg) (k₁ : ℕ) (x₁ : Fin (2 ^ k₁))
    (k₀ x₀ : ℕ) (z : Data nReg)
    (hym_e : y_e.mem = d₂.mem) (hyd_e : y_e.regs (scr ⟨d₀.val, by omega⟩) = opsF u₀ k₁ x₁)
    (hypres_e : ∀ reg, reg ≠ scr ⟨d₀.val, by omega⟩ →
      (∀ s : Fin E.nScr, scr ⟨rMax + s.val, by omega⟩ ≠ reg) →
      y_e.regs reg = (regPatchEmb (fun a : Fin nReg => scr ⟨a.val, by omega⟩)
        ((d₂.set (scr ⟨srcLF.val, by omega⟩) k₀).set (scr ⟨srcXF.val, by omega⟩) x₀) z).regs reg)
    (hym_c : y_c.mem = y_e.mem)
    (hc_0 : ∀ s : Fin E.nScr, y_c.regs (scr ⟨rMax + s.val, by omega⟩) = 0)
    (hc_pres : ∀ reg, (∀ s : Fin E.nScr, scr ⟨rMax + s.val, by omega⟩ ≠ reg) →
      y_c.regs reg = y_e.regs reg) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k₀).set (regMap srcXF) x₀
    y_c = regPatchEmb regMap d₂' (z.set d₀ (opsF u₀ k₁ x₁)) := by
  intro regMap d₂'
  let scrE (s : Fin E.nScr) : Fin r := scr ⟨rMax + s.val, by omega⟩
  obtain ⟨hreg_inj, _, hdis_RS⟩ := scr_split_prop scr hle hscr_inj
  refine Data.ext (funext fun reg => ?_) (hym_c.trans hym_e)
  by_cases h : ∃ a, regMap a = reg
  · obtain ⟨a, rfl⟩ := h
    rw [hc_pres _ (fun s => (hdis_RS a s).symm), regPatchEmb_apply hreg_inj]
    by_cases had : a = d₀
    · subst had
      simpa [Data.set] using hyd_e
    · rw [hypres_e _ (hreg_inj.ne had) (fun s => (hdis_RS a s).symm),
        regPatchEmb_apply hreg_inj, Data.set_regs, Function.update_of_ne had]
  · by_cases hs : ∃ s, scrE s = reg
    · obtain ⟨s, rfl⟩ := hs
      rw [hc_0 s, regPatchEmb_outside _ _ (fun a => hdis_RS a s)]
      dsimp only [d₂', Data.set, scrE]
      rw [Function.update_of_ne (fun h' => hdis_RS srcXF s h'.symm),
        Function.update_of_ne (fun h' => hdis_RS srcLF s h'.symm), h2_0 s]
    · rw [hc_pres reg (fun s hs' => hs ⟨s, hs'⟩),
        hypres_e reg (fun h' => h ⟨d₀, h'.symm⟩) (fun s hs' => hs ⟨s, hs'⟩),
        regPatchEmb_outside d₂' z (fun a ha => h ⟨a, ha⟩),
        regPatchEmb_outside d₂' _ (fun a ha => h ⟨a, ha⟩)]

private theorem mixedFriendly_env_eq {S : StorageBackend} (E : LookupEmitter S)
    {qTab r w rMax nReg : ℕ} (bank : TableBank S qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (rk rx dst : Fin r) (srcLF srcXF : Fin nReg)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (hok : bank.Ok w) {d d₂ : Data r} (henv : d.regs ∘ env = bank.env)
    (hpres12 : ∀ v', d₂.regs (env v') = d.regs (env v')) (t : Fin qTab) (z : Data nReg)
    (k₀ x₀ : ℕ) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k₀).set (regMap srcXF) x₀
    let emb := regPatchEmb regMap d₂'
    (∀ v', (emb z).regs (env v') = d.regs (env v')) ∧
      ((emb z).regs ∘ (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩)) =
        tableLayoutWords (bank.layouts t)) ∧
      TableLayout.Ok S.toStorageOps (bank.layouts t)
        ((emb z).regs (env (Fin.natAdd (4 * qTab) 0))) := by
  intro regMap d₂' emb
  have hdenv : ∀ v', (emb z).regs (env v') = d.regs (env v') := fun v' => by
    rw [regPatchEmb_outside d₂' z (fun a => (hdis ⟨a.val, by omega⟩).2.2.2 _)]
    simp [d₂', Data.set, regMap,
      Function.update_of_ne ((hdis ⟨srcXF.val, by omega⟩).2.2.2 v').symm,
      Function.update_of_ne ((hdis ⟨srcLF.val, by omega⟩).2.2.2 v').symm, hpres12 v']
  refine ⟨hdenv, funext fun b => by
      rw [Function.comp_apply, hdenv, ← Function.comp_apply (f := d.regs) (g := env), henv,
        bank.env_layout], by
    rw [hdenv, ← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end]
    exact (hok.2 t).2.1⟩

private theorem mixedFriendly_step {S : StorageBackend} (E : LookupEmitter S)
    {qTab r w rMax nReg qF capF : ℕ} (bank : TableBank S qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (tableIdx : Fin qF → Fin qTab)
    (opsF : Fin qF → BitOp) (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (rk rx dst : Fin r) (srcLF srcXF : Fin nReg) (hscr_inj : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (htab_ops : ∀ u, bank.ops (tableIdx u) = opsF u) (htab_cap : ∀ u, bank.caps (tableIdx u) = capF)
    (hok : bank.Ok w) {d : Data r} (hrep : bank.Rep d.mem) (hcapw : capF + 1 < w)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    (d₂ : Data r) (hd2 : d₂.Bounded w) (hm12 : d₂.mem = d.mem)
    (hpres12 : ∀ v', d₂.regs (env v') = d.regs (env v'))
    (h2_0 : ∀ s : Fin E.nScr, d₂.regs (scr ⟨rMax + s.val, by omega⟩) = 0)
    {k : ℕ} {x : Fin (2 ^ k)} (hrk : d.regs rk = k) (hrx : d.regs rx = x.val) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let scrE (s : Fin E.nScr) : Fin r := scr ⟨rMax + s.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k).set (regMap srcXF) x.val
    let emb := regPatchEmb regMap d₂'
    ∀ u₀ d₀ args z u, z.Bounded w ∧ z.mem = d.mem →
      (Op.alu (Sum.inr u₀) d₀ args :
        Op (extendBitOps .standard opsF (fun _ => some capF)) nReg).eval w z = some u →
      ∃ y, ExecBounded w bank.tableEnd
        (mixedFriendlyCompileOp E env tableIdx regMap scrE (caps? := fun _ => some capF)
          (.alu (Sum.inr u₀) d₀ args)) (emb z) y (max 1 (E.cost + E.nScr)) ∧
        y = emb u ∧ u.Bounded w ∧ u.mem = d.mem := by
  intro regMap scrE d₂' emb u₀ d₀ args z u hz heo
  obtain ⟨hreg_inj, hscrE_inj, hdis_RS⟩ := scr_split_prop scr hle hscr_inj
  have hstep_bd : u.Bounded w := (Exec.op heo).bounded hz.1
  obtain ⟨hkl, hk2, _, rfl⟩ := extendBitOps_aluInr_some heo
  obtain ⟨hdenv, hlay_e, hfr_ok⟩ := mixedFriendly_env_eq E bank env scr hle rk rx dst srcLF srcXF
    hdis hok henv hpres12 (tableIdx u₀) z k x.val
  obtain ⟨y_e, hy_e, hym_e, hyd_e, hypres_e⟩ := E.execBounded
    (fun b => env (Fin.castAdd 1 ⟨4 * (tableIdx u₀).val + b.val, by omega⟩))
    (env (Fin.natAdd (4 * qTab) 0)) (regMap (args ⟨0, by simp [extendBitOps]⟩))
    (regMap (args ⟨1, by simp [extendBitOps]⟩)) (regMap d₀) scrE (bank.layouts (tableIdx u₀))
    (bank.caps (tableIdx u₀)) (z.regs (args ⟨0, by simp [extendBitOps]⟩))
    ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ (emb z) hscrE_inj
    (fun j => ⟨(hdis _).2.2.2 _, (hdis_RS _ j).symm, (hdis_RS _ j).symm, (hdis_RS _ j).symm,
      fun _ => (hdis _).2.2.2 _⟩)
    (regPatchEmb_bounded ((hd2.set (hrk ▸ hd.1 rk)).set (hrx ▸ hd.1 rx)) hz.1)
    hlay_e (hok.2 (tableIdx u₀)).1 hfr_ok (hok.2 (tableIdx u₀)).2.2.1
    (htab_cap u₀ ▸ hcapw) (htab_cap u₀ ▸ hkl)
    (regPatchEmb_apply hreg_inj d₂' z (args ⟨0, by simp [extendBitOps]⟩))
    (regPatchEmb_apply hreg_inj d₂' z (args ⟨1, by simp [extendBitOps]⟩))
  obtain ⟨y_c, hy_c, hym_c, hc_0, hc_pres⟩ :=
    clearMappedCode_execBounded (w := w) (L := bank.tableEnd) scrE y_e
  have hyd_op : y_e.regs (scr ⟨d₀.val, by omega⟩) =
      opsF u₀ (z.regs (args ⟨0, by simp [extendBitOps]⟩))
        ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ := by
    rw [hyd_e, ← htab_ops u₀]
    simpa [emb, regPatchEmb, d₂', Data.set, hm12] using hrep (tableIdx u₀)
      (z.regs (args ⟨0, by simp [extendBitOps]⟩))
      ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ (htab_cap u₀ ▸ hkl)
  refine ⟨y_c, ?_, mixedFriendly_step_post E scr hle srcLF srcXF h2_0 hscr_inj u₀ opsF d₀
      (z.regs (args ⟨0, by simp [extendBitOps]⟩))
      ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ k x.val z hym_e hyd_op
      hypres_e hym_c hc_0 hc_pres, hstep_bd, hz.2⟩
  dsimp only [mixedFriendlyCompileOp]
  rw [hdenv, ← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end] at hy_e
  exact (hy_e.seq hy_c).mono (Nat.le_max_right 1 _)

private theorem mixedFriendly_pre_eq {E_nScr r nReg rMax k : ℕ}
    (scr : Fin (rMax + E_nScr) → Fin r) (hle : nReg ≤ rMax) (hscr_inj : Function.Injective scr)
    (srcLF srcXF : Fin nReg) (hsrc_ne : srcLF ≠ srcXF) (d d₂ : Data r) (x : Fin (2 ^ k))
    (h1_0 : ∀ a : Fin nReg, d₂.regs (scr ⟨a.val, by omega⟩) = 0) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let d₂' := (d₂.set (regMap srcLF) k).set (regMap srcXF) x.val
    let z₀ : Data nReg :=
      { regs := Function.update (Function.update (fun _ => 0) srcLF k) srcXF x.val, mem := d.mem }
    d₂' = regPatchEmb regMap d₂' z₀ := by
  intro regMap d₂' z₀
  obtain ⟨hreg_inj, _, _⟩ := scr_split_prop scr hle hscr_inj
  refine Data.ext (funext fun reg => ?_) rfl
  by_cases h : ∃ a, regMap a = reg
  · obtain ⟨a, rfl⟩ := h
    rw [regPatchEmb_apply hreg_inj]
    rcases eq_or_ne a srcXF with rfl | hax
    · simp [d₂', Data.set, z₀]
    · rcases eq_or_ne a srcLF with rfl | hal
      · simp [d₂', Data.set, z₀, regMap, Function.update_of_ne (hreg_inj.ne hsrc_ne),
          Function.update_of_ne hsrc_ne]
      · simp [d₂', Data.set, regMap, Function.update_of_ne (hreg_inj.ne hax),
          Function.update_of_ne (hreg_inj.ne hal), h1_0 a, z₀, hax, hal]
  · exact (regPatchEmb_outside d₂' z₀ (fun a ha => h ⟨a, ha⟩)).symm

private theorem mixedFriendly_inv {nReg qF capF w : ℕ} (opsF : Fin qF → BitOp)
    (mem₀ : ℕ → ℕ) (o : Op (extendBitOps .standard opsF (fun _ => some capF)) nReg)
    (z u : Data nReg) (ho : IsRegOnlyOp o) (hz : z.Bounded w ∧ z.mem = mem₀)
    (heo : o.eval w z = some u) :
    u.Bounded w ∧ u.mem = mem₀ := by
  refine ⟨(Exec.op heo).bounded hz.1, ?_⟩
  cases o with
  | const _ _ =>
    simp only [Op.eval_const, Data.put] at heo
    split_ifs at heo
    exact (Option.some.inj heo).symm ▸ hz.2
  | copy _ _ => exact (Option.some.inj (by simpa [Op.eval] using heo)).symm ▸ hz.2
  | load _ _ | store _ _ => exact ho.elim
  | alu f _ args =>
    dsimp only [Op.eval, Bind.bind, Option.bind] at heo
    rcases hv : (extendBitOps .standard opsF (fun _ => some capF)).interp w f (z.regs ∘ args) with
      _ | _
    · simp [hv] at heo
    · simp only [hv, Data.put] at heo
      split_ifs at heo
      exact (Option.some.inj heo).symm ▸ hz.2

private theorem mixedFriendly_execBounded {S : StorageBackend} (E : LookupEmitter S)
    {qTab r w rMax nReg qF capF T_run : ℕ} (bank : TableBank S qTab)
    (env : Fin (4 * qTab + 1) → Fin r) (tableIdx : Fin qF → Fin qTab)
    (opsF : Fin qF → BitOp) (scr : Fin (rMax + E.nScr) → Fin r) (hle : nReg ≤ rMax)
    (rk rx dst : Fin r) (srcLF srcXF dstF : Fin nReg)
    (code : Code (extendBitOps .standard opsF (fun _ => none)) nReg) (hreg : IsRegOnlyCode code)
    (hsrc_ne : srcLF ≠ srcXF) (hscr_inj : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (htab_ops : ∀ u, bank.ops (tableIdx u) = opsF u) (htab_cap : ∀ u, bank.caps (tableIdx u) = capF)
    (hok : bank.Ok w) {d : Data r} (hrep : bank.Rep d.mem) (hcapw : capF + 1 < w)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    {k : ℕ} {x : Fin (2 ^ k)} (hrk : d.regs rk = k) (hrx : d.regs rx = x.val)
    {y₀ : Data nReg} (hy₀ : ExecWithin w (capBitOps capF code)
      { regs := Function.update (Function.update (fun _ => 0) srcLF k) srcXF x.val, mem := d.mem }
      y₀ T_run) :
    let regMap (a : Fin nReg) : Fin r := scr ⟨a.val, by omega⟩
    let scrE (s : Fin E.nScr) : Fin r := scr ⟨rMax + s.val, by omega⟩
    ∃ y, ExecBounded w bank.tableEnd (.seq (clearMappedCode regMap) (.seq (clearMappedCode scrE)
        (.seq (.op (.copy (regMap srcLF) rk)) (.seq (.op (.copy (regMap srcXF) rx))
          (.seq (expandCode (mixedFriendlyCompileOp E env tableIdx regMap scrE) regMap code)
            (.op (.copy dst (regMap dstF)))))))) d y
        (nReg + E.nScr + 3 + max 1 (E.cost + E.nScr) * T_run) ∧
      y.mem = d.mem ∧ y.regs dst = y₀.regs dstF ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  intro regMap scrE
  obtain ⟨hreg_inj, _, hdis_RS⟩ := scr_split_prop scr hle hscr_inj
  obtain ⟨d₁, hd₁, hm1, h1_0, hpres1⟩ :=
    clearMappedCode_execBounded (w := w) (L := bank.tableEnd) regMap d
  obtain ⟨d₂, hd₂, hm2, h2_0, hpres2⟩ :=
    clearMappedCode_execBounded (w := w) (L := bank.tableEnd) scrE d₁
  let d₂' := (d₂.set (regMap srcLF) k).set (regMap srcXF) x.val
  have hcp1 : ExecBounded (B := .standard) w bank.tableEnd (.op (.copy (regMap srcLF) rk)) d₂
      (d₂.set (regMap srcLF) k) 1 := by
    rw [← hrk, ← hpres1 rk (fun a => (hdis _).1), ← hpres2 rk (fun s => (hdis _).1)]
    exact ExecBounded.copy
  have hrx' : (d₂.set (regMap srcLF) k).regs rx = x.val := by
    rw [Data.set_regs, Function.update_of_ne (hdis ⟨srcLF.val, by omega⟩).2.1.symm,
      hpres2 rx (fun s => (hdis _).2.1), hpres1 rx (fun a => (hdis _).2.1), hrx]
  have hcp2 : ExecBounded (B := .standard) w bank.tableEnd (.op (.copy (regMap srcXF) rx))
      (d₂.set (regMap srcLF) k) d₂' 1 :=
    (show d₂' = (d₂.set (regMap srcLF) k).set (regMap srcXF) ((d₂.set (regMap srcLF) k).regs rx)
      from by simp [d₂', hrx']) ▸ ExecBounded.copy
  let emb := regPatchEmb regMap d₂'
  have hd₂'_eq := mixedFriendly_pre_eq scr hle hscr_inj srcLF srcXF hsrc_ne d d₂ x
    (fun a => (hpres2 _ (fun s => (hdis_RS a s).symm)).trans (h1_0 a))
  obtain ⟨y_b, hy_b, rfl, _, hy₀_mem⟩ := expandCode_extendBitOps_execBounded (lim := bank.tableEnd)
    (K := max 1 (E.cost + E.nScr)) regMap emb (fun z => z.Bounded w ∧ z.mem = d.mem)
    (mixedFriendlyCompileOp E env tableIdx regMap scrE (caps? := fun _ => some capF))
    (Nat.le_max_left 1 _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (regPatchEmb_apply hreg_inj d₂')
    (fun z a v => (regPatchEmb_set hreg_inj d₂' z a v).symm) (mixedFriendly_inv opsF d.mem)
    (mixedFriendly_step E bank env tableIdx opsF scr hle rk rx dst srcLF srcXF hscr_inj hdis
      htab_ops htab_cap hok hrep hcapw hd henv d₂ (hd₂.bounded (hd₁.bounded hd)) (hm2.trans hm1)
      (fun v' => (hpres2 _ (fun s => (hdis _).2.2.2 v')).trans
        (hpres1 _ (fun a => (hdis _).2.2.2 v'))) h2_0 hrk hrx)
    (isRegOnlyCode_allOps ((capBitOps_isRegOnly capF code).mpr hreg))
    ⟨pairData_bounded srcLF srcXF (hrk ▸ hd.1 rk) (hrx ▸ hd.1 rx) hd.2, rfl⟩
    (ExecBounded.of_execWithin_regOnly ((capBitOps_isRegOnly capF code).mpr hreg) hy₀)
  dsimp only [emb] at hy_b
  rw [expandCode_capBitOps (cF := mixedFriendlyCompileOp E env tableIdx regMap scrE)
    (cC := fun kMax =>
      mixedFriendlyCompileOp E env tableIdx regMap scrE (caps? := fun _ => some kMax))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) regMap capF code, ← hd₂'_eq] at hy_b
  refine ⟨(emb y₀).set dst ((emb y₀).regs (regMap dstF)), (hd₁.seq (hd₂.seq (hcp1.seq
    (hcp2.seq (hy_b.seq ExecBounded.copy))))).mono (by omega), hm2.trans hm1,
    by simpa [Data.set, emb] using regPatchEmb_apply hreg_inj d₂' y₀ dstF, fun reg hdst hj => ?_⟩
  dsimp only [Data.set]
  rw [Function.update_of_ne hdst, regPatchEmb_outside d₂' y₀ (fun a h => hj ⟨a.val, by omega⟩ h)]
  dsimp only [d₂', Data.set, regMap]
  have hneX : scr ⟨srcXF.val, by omega⟩ ≠ reg := hj ⟨srcXF.val, by omega⟩
  have hneL : scr ⟨srcLF.val, by omega⟩ ≠ reg := hj ⟨srcLF.val, by omega⟩
  update_simp
  rw [hpres2 reg (fun s h => hj ⟨rMax + s.val, by omega⟩ h),
    hpres1 reg (fun a h => hj ⟨a.val, by omega⟩ h)]

/-- Mixed finite family pairing `LookupTableCompatible` (`compat`) and `LookupTableFriendly`
(`friendly`) bit operations for downstream lowering (`MixedOpFamily.exists_lowering`). -/
structure MixedOpFamily where
  /-- Number of compatible operations. -/
  qCompat : ℕ
  /-- Number of friendly operations. -/
  qFriendly : ℕ
  /-- Compatible bit operations (bounded at `Lc`). -/
  compat : Fin qCompat → BitOp
  /-- Friendly bit operations (bounded at `Lf`). -/
  friendly : Fin qFriendly → BitOp
  /-- Each `compat i` is `LookupTableCompatible`. -/
  compat_ok : ∀ i, LookupTableCompatible (compat i)
  /-- Each `friendly j` is `LookupTableFriendly`. -/
  friendly_ok : ∀ j, LookupTableFriendly (friendly j)

/-- Basis extending `B` with `F`'s compatible operations (capped at `capC?`) and friendly
operations (capped at `capF?`). -/
abbrev MixedOpFamily.toBasis (F : MixedOpFamily) (B : Basis := .standard)
    (capC? capF? : Option ℕ := none) : Basis :=
  extendBitOps B (Fin.addCases F.compat F.friendly)
    (Fin.addCases (fun _ => capC?) (fun _ => capF?))

private structure MixedPlan (F : MixedOpFamily) where
  qF : Fin F.qFriendly → ℕ
  opsF : ∀ j, Fin (qF j) → BitOp
  sF : Fin F.qFriendly → ℕ
  nRegF : Fin F.qFriendly → ℕ
  srcLF : ∀ j, Fin (nRegF j)
  srcXF : ∀ j, Fin (nRegF j)
  dstF : ∀ j, Fin (nRegF j)
  codeF : ∀ j, Code (extendBitOps .standard (opsF j) (fun _ => none)) (nRegF j)
  rMax : ℕ
  hrMax : ∀ j, nRegF j ≤ rMax
  qTab : ℕ
  equiv : (Fin F.qCompat ⊕ Σ j : Fin F.qFriendly, Fin (qF j)) ≃ Fin qTab

private def mixedSubOps {F : MixedOpFamily} (P : MixedPlan F) : Fin P.qTab → BitOp :=
  fun t => Sum.elim F.compat (fun p => P.opsF p.1 p.2) (P.equiv.symm t)

private def mixedSubCap {F : MixedOpFamily} (P : MixedPlan F) (r Lc Lf : ℕ) : Fin P.qTab → ℕ :=
  fun t => Sum.elim (fun _ => Lc) (fun p => Lf / r + P.sF p.1) (P.equiv.symm t)

private def mixedEmitOp {S : StorageBackend} (E : LookupEmitter S) {F : MixedOpFamily}
    (P : MixedPlan F) {r' : ℕ} (env : Fin (4 * P.qTab + 1) → Fin r')
    (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r')
    (scr : Fin (P.rMax + E.nScr) → Fin r') : Code .standard r' :=
  if hi : i.val < F.qCompat then
    let t := P.equiv (.inl ⟨i.val, hi⟩)
    E.emit (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩))
      (env (Fin.natAdd (4 * P.qTab) 0)) rk rx dst (fun s => scr ⟨s.val, by omega⟩)
  else
    let j : Fin F.qFriendly :=
      ⟨i.val - F.qCompat, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
    let regMap (a : Fin (P.nRegF j)) : Fin r' :=
      scr ⟨a.val, Nat.lt_add_right E.nScr (a.isLt.trans_le (P.hrMax j))⟩
    let scrE (s : Fin E.nScr) : Fin r' := scr ⟨P.rMax + s.val, by omega⟩
    .seq (clearMappedCode regMap) (.seq (clearMappedCode scrE)
      (.seq (.op (.copy (regMap (P.srcLF j)) rk)) (.seq (.op (.copy (regMap (P.srcXF j)) rx))
        (.seq (expandCode (mixedFriendlyCompileOp E env (fun u => P.equiv (.inr ⟨j, u⟩))
          regMap scrE) regMap (P.codeF j)) (.op (.copy dst (regMap (P.dstF j))))))))

private theorem mixedEmitOp_not_readsWidth {S : StorageBackend} (E : LookupEmitter S)
    {F : MixedOpFamily} (P : MixedPlan F) {r' : ℕ} (env : Fin (4 * P.qTab + 1) → Fin r')
    (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r')
    (scr : Fin (P.rMax + E.nScr) → Fin r') (hcodeF : ∀ j, ¬(P.codeF j).ReadsWidth) :
    ¬(mixedEmitOp E P env i rk rx dst scr).ReadsWidth := by
  dsimp only [mixedEmitOp]
  split_ifs with hi
  · exact E.not_readsWidth _ _ _ _ _ _
  · exact not_or.mpr ⟨clearMappedCode_not_readsWidth _, not_or.mpr
      ⟨clearMappedCode_not_readsWidth _, not_or.mpr ⟨id, not_or.mpr ⟨id, not_or.mpr
        ⟨expandCode_not_readsWidth (mixedFriendlyCompileOp_not_readsWidth E env _ _ _) (hcodeF _),
          id⟩⟩⟩⟩⟩

private theorem mixed_subCap_cMax_bound {F : MixedOpFamily} (P : MixedPlan F)
    {aMax cMax r w Lc Lf : ℕ} (haMax : 1 ≤ aMax) (h2c : 2 * cMax ≤ r)
    (hLc : cMax * (Lc + 1) < w) (hLf : aMax * Lf ≤ w)
    (hs : ∀ j, 2 * cMax * (P.sF j + 1) + 2 ≤ w) (t : Fin P.qTab) :
    cMax * (mixedSubCap P r Lc Lf t + 1) < w := by
  rcases h : P.equiv.symm t with _ | ⟨j, _⟩
  · simpa [mixedSubCap, h] using hLc
  · have := ((Nat.mul_le_mul_right (Lf / r) h2c).trans (Nat.mul_div_le Lf r))
    have := (Nat.le_mul_of_pos_left Lf haMax).trans hLf
    have := hs j
    simp only [mixedSubCap, h, Sum.elim_inr]
    nlinarith

private theorem mixed_toBasis_compat {F : MixedOpFamily} {w r' Lc Lf v : ℕ}
    {i : Fin (F.qCompat + F.qFriendly)} (hi : i.val < F.qCompat) {rk rx : Fin r'} {d : Data r'}
    (he : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
      some v) :
    d.regs rk ≤ Lc ∧ ∃ h : d.regs rx < 2 ^ d.regs rk,
      v = F.compat ⟨i.val, hi⟩ (d.regs rk) ⟨d.regs rx, h⟩ := by
  have hi_eq : Fin.castAdd F.qFriendly ⟨i.val, hi⟩ = i := Fin.ext rfl
  dsimp only [MixedOpFamily.toBasis, extendBitOps] at he
  split_ifs at he with hc
  rw [show Fin.addCases (fun _ => some Lc) (fun _ => some Lf) i = some Lc from
    by rw [← hi_eq, Fin.addCases_left]] at hc
  have hkc : d.regs rk ≤ Lc := by
    have h1 := hc.1
    simp only [Option.all_some, Matrix.cons_val_zero] at h1
    exact of_decide_eq_true h1
  refine ⟨hkc, hc.2, (Option.some.inj he).symm.trans ?_⟩
  have hfn : ∀ a b, Fin.addCases F.compat F.friendly i a b = F.compat ⟨i.val, hi⟩ a b :=
    fun a b => by conv_lhs => rw [← hi_eq, Fin.addCases_left]
  exact hfn _ _

private theorem mixed_toBasis_friendly {F : MixedOpFamily} {w r' Lc Lf v : ℕ}
    {i : Fin (F.qCompat + F.qFriendly)} (hni : ¬i.val < F.qCompat) {rk rx : Fin r'} {d : Data r'}
    (he : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
      some v) :
    let j : Fin F.qFriendly :=
      ⟨i.val - F.qCompat, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hni) i.isLt⟩
    d.regs rk ≤ Lf ∧
      ∃ h : d.regs rx < 2 ^ d.regs rk, v = F.friendly j (d.regs rk) ⟨d.regs rx, h⟩ := by
  let j : Fin F.qFriendly :=
    ⟨i.val - F.qCompat, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hni) i.isLt⟩
  have hi_eq : Fin.natAdd F.qCompat j = i :=
    Fin.ext (by simp [j, Nat.add_sub_cancel' (Nat.not_lt.mp hni)])
  dsimp only [MixedOpFamily.toBasis, extendBitOps] at he
  split_ifs at he with hc
  rw [← hi_eq, Fin.addCases_right] at hc
  have hkf : d.regs rk ≤ Lf := by
    have h1 := hc.1
    simp only [Option.all_some, Matrix.cons_val_zero] at h1
    exact of_decide_eq_true h1
  refine ⟨hkf, hc.2, (Option.some.inj he).symm.trans ?_⟩
  have hfn : ∀ a b, Fin.addCases F.compat F.friendly i a b = F.friendly j a b :=
    fun a b => by conv_lhs => rw [← hi_eq, Fin.addCases_right]
  exact hfn _ _

private theorem mixed_emit_compat {S : StorageBackend} (E : LookupEmitter S) {F : MixedOpFamily}
    (P : MixedPlan F) {r cMax r' w Lc Lf : ℕ} (hc2 : 2 ≤ cMax) (bank : TableBank S P.qTab)
    (env : Fin (4 * P.qTab + 1) → Fin r') (i : Fin (F.qCompat + F.qFriendly))
    (hi : i.val < F.qCompat) (rk rx dst : Fin r') (scr : Fin (P.rMax + E.nScr) → Fin r')
    (d : Data r') (v : ℕ) (hops : bank.ops = mixedSubOps P)
    (hcaps : bank.caps = mixedSubCap P r Lc Lf) (hok : bank.Ok w) (hrep : bank.Rep d.mem)
    (hcw : cMax * (Lc + 1) < w) (hscr : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    (he : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
      some v) :
    ∃ y, ExecBounded w bank.tableEnd (mixedEmitOp E P env i rk rx dst scr) d y E.cost ∧
      y.mem = d.mem ∧ y.regs dst = v ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  let t := P.equiv (.inl ⟨i.val, hi⟩)
  obtain ⟨hkc, hrx2, hv_eq⟩ := mixed_toBasis_compat hi he
  have hlay_e : d.regs ∘ (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩)) =
      tableLayoutWords (bank.layouts t) := funext fun b => by
    rw [Function.comp_apply, ← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_layout]
  have hfr_ok : TableLayout.Ok S.toStorageOps (bank.layouts t)
      (d.regs (env (Fin.natAdd (4 * _) 0))) := by
    rw [← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end]
    exact (hok.2 t).2.1
  obtain ⟨y, hy, hym, hyd, hyp⟩ := E.execBounded
    (fun b => env (Fin.castAdd 1 ⟨4 * t.val + b.val, by omega⟩))
    (env (Fin.natAdd (4 * _) 0)) rk rx dst (fun s => scr ⟨s.val, by omega⟩)
    (bank.layouts t) (bank.caps t) (d.regs rk) ⟨d.regs rx, hrx2⟩ d
    (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (P.rMax + E.nScr) → ℕ) (hscr h)))
    (fun s => ⟨(hdis _).2.2.2 _, (hdis _).1, (hdis _).2.1, (hdis _).2.2.1,
      fun _ => (hdis _).2.2.2 _⟩) hd hlay_e (hok.2 t).1 hfr_ok (hok.2 t).2.2.1
    (by simpa [hcaps, mixedSubCap, t] using
      ((Nat.le_mul_of_pos_left (Lc + 1) (by omega : 0 < cMax)).trans_lt hcw))
    (by simpa [hcaps, mixedSubCap, t] using hkc) rfl rfl
  have hread := hrep t (d.regs rk) ⟨d.regs rx, hrx2⟩ (by simpa [hcaps, mixedSubCap, t] using hkc)
  refine ⟨y, ?_, hym, (by simpa [hyd, hops, mixedSubOps, t, hv_eq] using hread),
    fun reg hdst hns => hyp reg hdst fun s => hns ⟨s.val, by omega⟩⟩
  rw [← Function.comp_apply (f := d.regs) (g := env), henv, bank.env_end] at hy
  simpa [mixedEmitOp, hi] using hy

private theorem mixed_emit_friendly {S : StorageBackend} (E : LookupEmitter S) {F : MixedOpFamily}
    (P : MixedPlan F) (aF TF w0F : Fin F.qFriendly → ℕ)
    (hsrcF : ∀ j, P.srcLF j ≠ P.srcXF j) (hregF : ∀ j, IsRegOnlyCode (P.codeF j))
    {r aMax cMax r' w Lc Lf : ℕ}
    (hrunF : ∀ j L w (x : Fin (2 ^ L)) (d : Data (P.nRegF j)),
      max (aF j * L) (w0F j) ≤ w → d.Bounded w → d.regs (P.srcLF j) = L →
      d.regs (P.srcXF j) = x.val →
      ∃ y, ExecWithin w (capBitOps (L / r + P.sF j) (P.codeF j)) d y (TF j) ∧
        y.regs (P.dstF j) = F.friendly j L x)
    (hc2 : 2 ≤ cMax) (h2c : 2 * cMax ≤ r) (haMax : ∀ j, aF j ≤ aMax) (haMax1 : 1 ≤ aMax)
    (bank : TableBank S P.qTab) (env : Fin (4 * P.qTab + 1) → Fin r')
    (i : Fin (F.qCompat + F.qFriendly)) (hni : ¬i.val < F.qCompat) (rk rx dst : Fin r')
    (scr : Fin (P.rMax + E.nScr) → Fin r') (d : Data r') (v : ℕ)
    (hops : bank.ops = mixedSubOps P) (hcaps : bank.caps = mixedSubCap P r Lc Lf)
    (hok : bank.Ok w) (hrep : bank.Rep d.mem)
    (haw : max (aMax * Lf) (max (Finset.univ.sup w0F)
      (2 * cMax * (Finset.univ.sup P.sF + 1) + 2)) ≤ w)
    (hscr : Function.Injective scr)
    (hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u)
    (hd : d.Bounded w) (henv : d.regs ∘ env = bank.env)
    (he : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
      some v) :
    ∃ y, ExecBounded w bank.tableEnd (mixedEmitOp E P env i rk rx dst scr) d y
        (P.rMax + E.nScr + 3 + max 1 (E.cost + E.nScr) * Finset.univ.sup TF) ∧
      y.mem = d.mem ∧ y.regs dst = v ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg := by
  let j : Fin F.qFriendly :=
    ⟨i.val - F.qCompat, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hni) i.isLt⟩
  obtain ⟨hkf, hrx2, hv_eq⟩ := mixed_toBasis_friendly hni he
  have hcF : Lf / r + P.sF j + 1 < w := by
    have := (Nat.mul_le_mul_right (Lf / r) h2c).trans (Nat.mul_div_le Lf r)
    have := (Nat.le_mul_of_pos_left Lf haMax1).trans ((le_max_left _ _).trans haw)
    have := Finset.le_sup (f := P.sF) (Finset.mem_univ j)
    have : 2 * cMax * (Finset.univ.sup P.sF + 1) + 2 ≤ w :=
      (le_max_right _ _).trans ((le_max_right _ _).trans haw)
    nlinarith
  let d₀ : Data (P.nRegF j) :=
    { regs := Function.update (Function.update (fun _ => 0) (P.srcLF j) (d.regs rk))
        (P.srcXF j) (d.regs rx), mem := d.mem }
  obtain ⟨y₀, hy₀, hy₀_dst⟩ := hrunF j (d.regs rk) w ⟨d.regs rx, hrx2⟩ d₀ (max_le
    ((Nat.mul_le_mul_left (aF j) hkf).trans
      ((Nat.mul_le_mul_right Lf (haMax j)).trans ((le_max_left _ _).trans haw)))
    ((Finset.le_sup (f := w0F) (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans haw))))
    (pairData_bounded (P.srcLF j) (P.srcXF j) (hd.1 rk) (hd.1 rx) hd.2)
    (by simp [d₀, hsrcF j]) (by simp [d₀])
  have hy₀' := hy₀.mapSimulates (localCappedSim .standard (P.opsF j)
    (Nat.add_le_add_right (Nat.div_le_div_right hkf) (P.sF j)))
  rw [capBitOps_mapSimulates_capped] at hy₀'
  obtain ⟨y, hy, hym, hyd, hyp⟩ := mixedFriendly_execBounded E bank env
    (fun u => P.equiv (.inr ⟨j, u⟩)) (P.opsF j) (capF := Lf / r + P.sF j) scr (P.hrMax j)
    rk rx dst (P.srcLF j) (P.srcXF j) (P.dstF j) (P.codeF j) (hregF j) (hsrcF j) hscr hdis
    (fun _ => by simp [hops, mixedSubOps]) (fun _ => by simp [hcaps, mixedSubCap])
    hok hrep hcF hd henv (x := ⟨d.regs rx, hrx2⟩) rfl rfl hy₀'
  have hcost_f : P.nRegF j + E.nScr + 3 + max 1 (E.cost + E.nScr) * TF j ≤
      P.rMax + E.nScr + 3 + max 1 (E.cost + E.nScr) * Finset.univ.sup TF := by
    have := P.hrMax j
    have := Finset.le_sup (f := TF) (Finset.mem_univ j)
    gcongr
  refine ⟨y, ?_, hym, hyd.trans (hy₀_dst.trans hv_eq.symm), hyp⟩
  simpa [mixedEmitOp, hni] using hy.mono hcost_f

private theorem mixed_subOps_compatible {F : MixedOpFamily} (P : MixedPlan F)
    (cC : Fin F.qCompat → ℕ) (hcC : ∀ i, CompatibleAt (cC i) (F.compat i))
    (cFOp : ∀ j, Fin (P.qF j) → ℕ) (hcFOp : ∀ j u, CompatibleAt (cFOp j u) (P.opsF j u))
    (t : Fin P.qTab) :
    CompatibleAt (max 2 (max (Finset.univ.sup cC)
      (Finset.univ.sup fun j => Finset.univ.sup (cFOp j)))) (mixedSubOps P t) := by
  rcases h : P.equiv.symm t with i | ⟨j, u⟩
  · simpa [mixedSubOps, h] using (hcC i).mono
      ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _) |>.trans (le_max_right _ _))
  · simpa [mixedSubOps, h] using (hcFOp j u).mono ((Finset.le_sup (Finset.mem_univ u)).trans
      (Finset.le_sup (f := fun j => Finset.univ.sup (cFOp j)) (Finset.mem_univ j)) |>.trans
      (le_max_right _ _) |>.trans (le_max_right _ _))

private theorem mixed_slack_lt {qC qF qTab cMax : ℕ} (sF : Fin qF → ℕ) (qFSub : Fin qF → ℕ)
    (equiv : (Fin qC ⊕ Σ j : Fin qF, Fin (qFSub j)) ≃ Fin qTab) (hc2 : 2 ≤ cMax) (w₀ : ℕ)
    (hw0_s : 2 * cMax * (Finset.univ.sup sF + 1) + 2 ≤ w₀) (t : Fin qTab) :
    Sum.elim (fun _ => 0) (fun p : Σ j : Fin qF, Fin (qFSub j) => sF p.1) (equiv.symm t) < w₀ := by
  rcases h : equiv.symm t with _ | ⟨j, _⟩
  · simpa [Sum.elim_inl, h] using (by omega : 0 < w₀)
  · have := Finset.le_sup (f := sF) (Finset.mem_univ j)
    simp only [Sum.elim_inr]
    nlinarith

private theorem MixedOpFamily.exists_lowering_aux (F : MixedOpFamily) (S : StorageBackend)
    {ε : ℝ} (hε : 0 < ε) (aF : Fin F.qFriendly → ℕ)
    (qF : Fin F.qFriendly → ℕ) (opsF : ∀ j, Fin (qF j) → BitOp)
    (hopsF : ∀ j i, LookupTableCompatible (opsF j i))
    (hstepF : ∀ j r, 1 ≤ r → ∃ s T w₀ nReg, ∃ (srcL srcX dst : Fin nReg)
        (code : Code (extendBitOps .standard (opsF j) (fun _ => none)) nReg),
        srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
        ∀ L w (x : Fin (2 ^ L)) (d : Data nReg), max (aF j * L) w₀ ≤ w → d.Bounded w →
          d.regs srcL = L → d.regs srcX = x.val →
          ∃ y, ExecWithin w (capBitOps (L / r + s) code) d y T ∧ y.regs dst = F.friendly j L x) :
    let aMax := max 1 (Finset.univ.sup aF)
    ∃ (qTab cMax nScr K w₀ rSplit : ℕ) (subOps : Fin qTab → BitOp) (isCompat : Fin qTab → Bool)
      (slack : Fin qTab → ℕ) (subCap : ℕ → ℕ → Fin qTab → ℕ)
      (emitOp : ∀ {r : ℕ}, (env : Fin (4 * qTab + 1) → Fin r) → Fin (F.qCompat + F.qFriendly) →
        Fin r → Fin r → Fin r → (Fin nScr → Fin r) → Code .standard r),
      2 ≤ cMax ∧ 1 ≤ K ∧ 1 ≤ rSplit ∧ rSplit < w₀ ∧ (∀ t, slack t < w₀) ∧
      (∀ Lc Lf t, subCap Lc Lf t = if isCompat t then Lc else Lf / rSplit + slack t) ∧
      (∀ Lc Lf w t, max (aMax * Lf) w₀ ≤ w → cMax * (Lc + 1) < w →
        cMax * (subCap Lc Lf t + 1) < w) ∧ (∀ t, CompatibleAt cMax (subOps t)) ∧ (∃ C : ℕ, ∀ Lc Lf,
        ((∑ t : Fin qTab, 2 ^ (subCap Lc Lf t + 1) * 2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ) ≤
        (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      (∀ {r} env i rk rx dst scr, ¬(emitOp (r := r) env i rk rx dst scr).ReadsWidth) ∧
      (∀ {r w Lc Lf} (bank : TableBank S qTab) (env : Fin (4 * qTab + 1) → Fin r)
        (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r) (scr : Fin nScr → Fin r)
        (d : Data r) (v : ℕ), bank.ops = subOps → bank.caps = subCap Lc Lf → bank.Ok w →
        bank.Rep d.mem → max (aMax * Lf) w₀ ≤ w → cMax * (Lc + 1) < w → Function.Injective scr →
        (∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u) → d.Bounded w →
        d.regs ∘ env = bank.env →
        (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
          some v →
        ∃ y, ExecBounded w bank.tableEnd (emitOp env i rk rx dst scr) d y K ∧ y.mem = d.mem ∧
          y.regs dst = v ∧ ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg) := by
  intro aMax
  choose cC hcC using F.compat_ok
  choose cFOp hcFOp using hopsF
  let cMax := max 2 (max (Finset.univ.sup cC) (Finset.univ.sup fun j => Finset.univ.sup (cFOp j)))
  obtain ⟨r, hr1, h2c, hLr⟩ := mixed_div_bound cMax hε
  choose sF TF w0F nRegF srcLF srcXF dstF codeF hsrcF hregF hnwF hrunF using fun j => hstepF j r hr1
  let rMax := Finset.sup Finset.univ nRegF
  let E := Classical.choice S.exists_lookupEmitter
  let qTab := Fintype.card (Fin F.qCompat ⊕ Σ j : Fin F.qFriendly, Fin (qF j))
  let equiv := Fintype.equivFin (Fin F.qCompat ⊕ Σ j : Fin F.qFriendly, Fin (qF j))
  let P : MixedPlan F := ⟨qF, opsF, sF, nRegF, srcLF, srcXF, dstF, codeF, rMax,
    fun j => Finset.le_sup (f := nRegF) (Finset.mem_univ j), qTab, equiv⟩
  let K := max 1 (max E.cost (rMax + E.nScr + 3 + max 1 (E.cost + E.nScr) * Finset.univ.sup TF))
  let w₀ := max (r + 1) (max (Finset.univ.sup w0F) (2 * cMax * (Finset.univ.sup sF + 1) + 2))
  let isCompat : Fin qTab → Bool := fun t => (equiv.symm t).isLeft
  let slack : Fin qTab → ℕ := fun t => Sum.elim (fun _ => 0) (fun p => sF p.1) (equiv.symm t)
  refine ⟨qTab, cMax, rMax + E.nScr, K, w₀, r, mixedSubOps P, isCompat, slack, mixedSubCap P r,
    mixedEmitOp E P, le_max_left _ _, le_max_left _ _, hr1,
    lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_left _ _),
    mixed_slack_lt sF qF equiv (le_max_left _ _) w₀ ((le_max_right _ _).trans (le_max_right _ _)),
    fun _ _ t => by
      rcases h : equiv.symm t with _ | _ <;> simp [mixedSubCap, P, isCompat, slack, h],
    fun Lc Lf w t haw hcw => mixed_subCap_cMax_bound P (le_max_left _ _) h2c hcw
      ((le_max_left _ _).trans haw) (fun j => (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ j)))) 2).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans haw)))) t,
    mixed_subOps_compatible P cC hcC cFOp hcFOp,
    friendly_exp_sum_bound sF qF equiv (mixedSubCap P r) (fun _ _ _ => by simp [mixedSubCap, P])
      (fun _ _ _ _ => by simp [mixedSubCap, P]) hLr,
    fun env i rk rx dst scr => mixedEmitOp_not_readsWidth E P env i rk rx dst scr hnwF,
    fun {r' w Lc Lf} bank env i rk rx dst scr d v hops hcaps hok hrep haw hcw hscr hdis hd
        henv he => ?_⟩
  by_cases hi : i.val < F.qCompat
  · obtain ⟨y, hy, hym, hyd, hyp⟩ := mixed_emit_compat E P (le_max_left _ _) bank env i hi rk rx dst
      scr d v hops hcaps hok hrep hcw hscr hdis hd henv he
    exact ⟨y, hy.mono ((le_max_left _ _).trans (le_max_right _ _)), hym, hyd, hyp⟩
  · obtain ⟨y, hy, hym, hyd, hyp⟩ := mixed_emit_friendly E P aF TF w0F hsrcF hregF hrunF
      (le_max_left _ _) h2c (fun j => (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _))
      (le_max_left _ _) bank env i hi rk rx dst scr d v hops hcaps hok hrep (max_le
        ((le_max_left _ _).trans haw) ((le_max_right _ _).trans ((le_max_right _ _).trans haw)))
      hscr hdis hd henv he
    exact ⟨y, hy.mono ((le_max_right _ _).trans (le_max_right _ _)), hym, hyd, hyp⟩

/-- Lowers a `MixedOpFamily` into bounded lookup tables (`subOps`, `subCap`) over `S` and a
width-independent emitter `emitOp` with table-size bound
`C * (2 ^ ((cMax + 1) * Lc) + 2 ^ (ε * Lf))`, exposing `rSplit`, `isCompat`, and additive
slack. -/
theorem MixedOpFamily.exists_lowering (F : MixedOpFamily) (S : StorageBackend) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (aMax qTab cMax nScr K w₀ rSplit : ℕ) (subOps : Fin qTab → BitOp) (isCompat : Fin qTab → Bool)
      (slack : Fin qTab → ℕ) (subCap : ℕ → ℕ → Fin qTab → ℕ)
      (emitOp : ∀ {r : ℕ}, (env : Fin (4 * qTab + 1) → Fin r) →
        Fin (F.qCompat + F.qFriendly) → Fin r → Fin r → Fin r →
        (Fin nScr → Fin r) → Code .standard r),
      1 ≤ aMax ∧ 2 ≤ cMax ∧ 1 ≤ K ∧ 1 ≤ rSplit ∧ rSplit < w₀ ∧ (∀ t, slack t < w₀) ∧
      (∀ Lc Lf t, subCap Lc Lf t = if isCompat t then Lc else Lf / rSplit + slack t) ∧
      (∀ Lc Lf w t, max (aMax * Lf) w₀ ≤ w → cMax * (Lc + 1) < w →
        cMax * (subCap Lc Lf t + 1) < w) ∧ (∀ t, CompatibleAt cMax (subOps t)) ∧
      (∃ C : ℕ, ∀ Lc Lf, ((∑ t : Fin qTab,
        2 ^ (subCap Lc Lf t + 1) * 2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ) ≤
        (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      (∀ {r} env i rk rx dst scr, ¬(emitOp (r := r) env i rk rx dst scr).ReadsWidth) ∧
      (∀ {r w Lc Lf} (bank : TableBank S qTab) (env : Fin (4 * qTab + 1) → Fin r)
        (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r) (scr : Fin nScr → Fin r)
        (d : Data r) (v : ℕ), bank.ops = subOps → bank.caps = subCap Lc Lf → bank.Ok w →
        bank.Rep d.mem → max (aMax * Lf) w₀ ≤ w → cMax * (Lc + 1) < w → Function.Injective scr →
        (∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u) → d.Bounded w →
        d.regs ∘ env = bank.env →
        (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
          some v →
        ∃ y, ExecBounded w bank.tableEnd (emitOp env i rk rx dst scr) d y K ∧ y.mem = d.mem ∧
          y.regs dst = v ∧
          ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg) := by
  choose aF qF opsF _ hopsF hstepF using F.friendly_ok
  obtain ⟨qTab, cMax, nScr, K, w₀, rSplit, subOps, isCompat, slack, subCap, emitOp, rest⟩ :=
    F.exists_lowering_aux S hε aF qF opsF hopsF hstepF
  exact ⟨max 1 (Finset.univ.sup aF), qTab, cMax, nScr, K, w₀, rSplit, subOps, isCompat, slack,
    subCap, emitOp, le_max_left _ _, rest⟩

/-- Width-1 friendly witness (`a = 1` in `LookupTableFriendly`), enabling exact `L = w`. -/
@[expose] def FullWordFriendly (g : BitOp) : Prop :=
  ∃ (q : ℕ) (ops : Fin q → BitOp), (∀ i, LookupTableCompatible (ops i)) ∧ ∀ r, 1 ≤ r →
    ∃ (s T w₀ nReg : ℕ) (srcL srcX dst : Fin nReg)
      (code : Code (extendBitOps .standard ops (fun _ => none)) nReg),
      srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
      ∀ L w (x : Fin (2 ^ L)) (d : Data nReg), max L w₀ ≤ w → d.Bounded w →
        d.regs srcL = L → d.regs srcX = x.val →
        ∃ y, ExecWithin w (capBitOps (L / r + s) code) d y T ∧ y.regs dst = g L x

/-- Companion to `MixedOpFamily.exists_lowering` returning `aMax = 1` when every friendly op
satisfies `FullWordFriendly`, allowing exact `L = w`. -/
theorem MixedOpFamily.exists_lowering_widthOne (F : MixedOpFamily) (S : StorageBackend)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (qTab cMax nScr K w₀ rSplit : ℕ) (subOps : Fin qTab → BitOp) (isCompat : Fin qTab → Bool)
      (slack : Fin qTab → ℕ) (subCap : ℕ → ℕ → Fin qTab → ℕ)
      (emitOp : ∀ {r : ℕ}, (env : Fin (4 * qTab + 1) → Fin r) →
        Fin (F.qCompat + F.qFriendly) → Fin r → Fin r → Fin r →
        (Fin nScr → Fin r) → Code .standard r),
      2 ≤ cMax ∧ 1 ≤ K ∧ 1 ≤ rSplit ∧ rSplit < w₀ ∧ (∀ t, slack t < w₀) ∧
      (∀ Lc Lf t, subCap Lc Lf t = if isCompat t then Lc else Lf / rSplit + slack t) ∧
      (∀ Lc Lf w t, max Lf w₀ ≤ w → cMax * (Lc + 1) < w → cMax * (subCap Lc Lf t + 1) < w) ∧
      (∀ t, CompatibleAt cMax (subOps t)) ∧ (∃ C : ℕ, ∀ Lc Lf, ((∑ t : Fin qTab,
        2 ^ (subCap Lc Lf t + 1) * 2 ^ (cMax * (subCap Lc Lf t + 1)) : ℕ) : ℝ) ≤
        (C : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      (∀ {r} env i rk rx dst scr, ¬(emitOp (r := r) env i rk rx dst scr).ReadsWidth) ∧
      (∀ {r w Lc Lf} (bank : TableBank S qTab) (env : Fin (4 * qTab + 1) → Fin r)
        (i : Fin (F.qCompat + F.qFriendly)) (rk rx dst : Fin r) (scr : Fin nScr → Fin r)
        (d : Data r) (v : ℕ), bank.ops = subOps → bank.caps = subCap Lc Lf → bank.Ok w →
        bank.Rep d.mem → max Lf w₀ ≤ w → cMax * (Lc + 1) < w → Function.Injective scr →
        (∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u) → d.Bounded w →
        d.regs ∘ env = bank.env →
        (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![d.regs rk, d.regs rx] =
          some v →
        ∃ y, ExecBounded w bank.tableEnd (emitOp env i rk rx dst scr) d y K ∧ y.mem = d.mem ∧
          y.regs dst = v ∧
          ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg) := by
  choose qF opsF hopsF hstepF using hfull
  have haOne : max 1 (Finset.univ.sup (fun _ : Fin F.qFriendly => 1)) = 1 :=
    Nat.le_antisymm (max_le le_rfl (Finset.sup_le fun _ _ => le_rfl)) (le_max_left _ _)
  have hraw := F.exists_lowering_aux S hε (fun _ => 1) qF opsF hopsF
    (fun j r hr => by simpa [Nat.one_mul] using hstepF j r hr)
  simpa only [haOne, Nat.one_mul] using hraw

end Cslib.WordRAM.FourRussians

