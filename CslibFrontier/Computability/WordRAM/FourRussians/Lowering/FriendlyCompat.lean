/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FourRussians.Lowering.Shared
import CslibFrontier.Computability.WordRAM.BoundedAllocation
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.UpdateSimp

/-!
# Lowering Friendly Bit Operations to Compatible Bit Operations

Reduces every `LookupTableFriendly` bit operation to `LookupTableCompatible` by compiling each
friendly self-reduction into a width-independent standard Word-RAM program that delegates
sub-table calls to compiled `CompatibleAt` subroutines.

## Main results

* `Cslib.WordRAM.FourRussians.LookupTableFriendly.toLookupTableCompatible`: reduces every
  friendly bit operation to a compatible one.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM

private def clearMemAndRegsCode {N : ℕ} (rLim rIdx rZero rOne rTwo : Fin N) :
    Code .standard N :=
  .seq (.op (.const rTwo 0))
    (.seq (zeroFillSliceCode rTwo rLim rIdx rZero rOne)
      (clearMappedCode ![rIdx, rZero, rOne, rTwo]))

private theorem clearMemAndRegsCode_not_readsWidth {N : ℕ}
    (rLim rIdx rZero rOne rTwo : Fin N) :
    ¬(clearMemAndRegsCode rLim rIdx rZero rOne rTwo).ReadsWidth :=
  not_or.mpr ⟨id, not_or.mpr ⟨zeroFillSliceCode_not_readsWidth _ _ _ _ _,
    clearMappedCode_not_readsWidth _⟩⟩

private theorem clearMemAndRegsCode_execBounded {N w lim : ℕ}
    (rLim rIdx rZero rOne rTwo : Fin N) (hnd : [rLim, rIdx, rZero, rOne, rTwo].Nodup)
    (hw : 1 ≤ w) (d : Data N) (hrlim : d.regs rLim = lim) (hfit : Fits w lim)
    (hzero : ∀ a, lim ≤ a → d.mem a = 0) :
    ∃ y, ExecBounded w lim (clearMemAndRegsCode rLim rIdx rZero rOne rTwo) d y (6 * lim + 10) ∧
      y.mem = (fun _ => 0) ∧
      (y.regs rIdx = 0 ∧ y.regs rZero = 0 ∧ y.regs rOne = 0 ∧ y.regs rTwo = 0) ∧
      ∀ reg, reg ≠ rIdx → reg ≠ rZero → reg ≠ rOne → reg ≠ rTwo → y.regs reg = d.regs reg := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, -⟩ := hnd
  have hdb : [rTwo, rIdx, rZero, rOne].Nodup := by
    simp [h14, h24, h34, h12, h13, h23, eq_comm]
  have hdl : [rLim, rIdx, rZero, rOne].Nodup := by simp [h01, h02, h03, h12, h13, h23]
  have h1 : ExecBounded (B := .standard) w lim (.op (.const rTwo 0)) d (d.set rTwo 0) 1 :=
    ExecBounded.const (fits_zero w)
  have hlim2 : (d.set rTwo 0).regs rLim = lim := by wram_simp [hrlim, h04]
  have hr2 : (d.set rTwo 0).regs rTwo = 0 := by wram_simp
  obtain ⟨y₁, hy₁, hm1_out, hm1_zero, _, hy1_lim, _, hpres1⟩ :=
    zeroFillSliceCode_execBounded (L := lim) rTwo rLim rIdx rZero rOne hw hdb hdl
      (hlim2 ▸ hfit) (by
        rw [hr2, hlim2, zero_add]
        exact hfit.le)
      (by rw [hr2, hlim2, zero_add])
  rw [hlim2] at hy₁
  rw [hr2, hlim2, zero_add] at hm1_out hm1_zero
  obtain ⟨y₂, hy₂, hm_eq, h0, hpres2⟩ :=
    clearMappedCode_execBounded (L := lim) ![rIdx, rZero, rOne, rTwo] y₁
  refine ⟨y₂, (h1.seq (hy₁.seq hy₂)).mono (by omega), funext fun a => by
      rw [hm_eq]
      by_cases ha : a < lim
      · exact hm1_zero a (Nat.zero_le a) ha
      · exact (hm1_out a (Or.inr (Nat.not_lt.mp ha))).trans (hzero a (Nat.not_lt.mp ha)),
    ⟨h0 0, h0 1, h0 2, h0 3⟩, fun reg h1' h2' h3' h4' => by
      rw [hpres2 reg fun j => by
        fin_cases j
        · exact h1'.symm
        · exact h2'.symm
        · exact h3'.symm
        · exact h4'.symm]
      by_cases hreg_lim : reg = rLim
      · subst hreg_lim
        exact hy1_lim.trans (Data.set_regs_of_ne h04 0)
      · rw [hpres1 reg h4' hreg_lim h1' h2' h3', Data.set_regs_of_ne h4']⟩

private theorem execBounded_load_lt {r w L : ℕ} {d a : Fin r} {x : Data r} {v : ℕ}
    (ha : x.regs a < L) (hv : x.mem (x.regs a) = v) :
    ExecBounded (B := .standard) w L (.op (.load d a)) x (x.set d v) 1 :=
  hv ▸ ExecBounded.load ha

private theorem execBounded_store_lt {r w L : ℕ} {a s : Fin r} {x : Data r} {k v : ℕ}
    (ha : x.regs a = k) (hs : x.regs s = v) (hk : k < L) :
    ExecBounded (B := .standard) w L (.op (.store a s)) x (x.write k v) 1 :=
  ha ▸ hs ▸ ExecBounded.store (ha ▸ hk)

private def friendlyInitPreCode (nReg nWork : ℕ) (srcL srcX : Fin nReg) (s cOp : ℕ) :
    Code .standard (nReg + nWork + 8) :=
  let N := nReg + nWork + 8
  let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let rTmp : Fin N := ⟨nReg + nWork + 7, by omega⟩
  .seq (.op (.const rOne 1)) (.seq (.op (.const rTwo 2))
    (.seq (.op (.load ⟨srcL.val, by omega⟩ rOne)) (.seq (.op (.load ⟨srcX.val, by omega⟩ rTwo))
      (.seq (.op (.copy rTmp ⟨srcL.val, by omega⟩)) (.seq (.op (.const rZero (s + 1)))
        (.seq (.op (Op.bin .add rTmp rTmp rZero)) (.seq (.op (.const rIdx cOp))
          (.seq (.op (Op.bin .mul rIdx rIdx rTmp))
            (.seq (.op (.const rLim 1)) (.seq (.op (Op.bin .shiftLeft rLim rLim rIdx))
              (.op (.const rTmp 0))))))))))))

private def friendlyInitCode (nReg nWork : ℕ) (srcL srcX : Fin nReg) (s cOp : ℕ) :
    Code .standard (nReg + nWork + 8) :=
  .seq (friendlyInitPreCode nReg nWork srcL srcX s cOp)
    (clearMemAndRegsCode ⟨nReg + nWork + 2, by omega⟩ ⟨nReg + nWork + 3, by omega⟩
      ⟨nReg + nWork + 4, by omega⟩ ⟨nReg + nWork + 5, by omega⟩ ⟨nReg + nWork + 6, by omega⟩)

private theorem friendlyInitCode_not_readsWidth (nReg nWork : ℕ) (srcL srcX : Fin nReg)
    (s cOp : ℕ) : ¬(friendlyInitCode nReg nWork srcL srcX s cOp).ReadsWidth := by
  simp [friendlyInitCode, friendlyInitPreCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    clearMemAndRegsCode_not_readsWidth]

private theorem friendlyInitCode_pre {nReg nWork w s cOp L : ℕ} (srcL srcX : Fin nReg)
    (hne : srcL ≠ srcX) (hw : 2 ≤ w) (hcOp : 2 ≤ cOp) (hs1 : Fits w (s + 1))
    (hsum : Fits w (L + s + 1)) (hlim : Fits w (2 ^ (cOp * (L + s + 1)))) (x : Fin (2 ^ L)) :
    let N := nReg + nWork + 8
    let lim := 2 ^ (cOp * (L + s + 1))
    let rSrcL : Fin N := ⟨srcL.val, by omega⟩
    let rSrcX : Fin N := ⟨srcX.val, by omega⟩
    let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
    let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
    let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
    let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
    let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
    ∃ d_pre, ExecBounded w lim (friendlyInitPreCode nReg nWork srcL srcX s cOp)
        (.init [L, x.val]) d_pre 12 ∧
      d_pre.mem = (Data.init [L, x.val] : Data N).mem ∧
      d_pre.regs rLim = lim ∧ d_pre.regs rSrcL = L ∧ d_pre.regs rSrcX = x.val ∧
      ∀ reg : Fin N, reg ≠ rLim → reg ≠ rIdx → reg ≠ rZero → reg ≠ rOne → reg ≠ rTwo →
        reg ≠ rSrcL → reg ≠ rSrcX → d_pre.regs reg = 0 := by
  intro N lim rSrcL rSrcX rLim rIdx rZero rOne rTwo
  let rTmp : Fin N := ⟨nReg + nWork + 7, by omega⟩
  have := srcL.isLt
  have := srcX.isLt
  have hsne : rSrcL ≠ rSrcX :=
    fun h => hne (Fin.ext (by simpa [rSrcL, rSrcX] using congrArg Fin.val h))
  have h4lim : 4 ≤ lim := Nat.pow_le_pow_right two_pos (by nlinarith : 2 ≤ cOp * (L + s + 1))
  have hf1 : Fits w (1 : ℕ) := fits_one (by omega)
  have hf2 : Fits w (2 : ℕ) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos hw)
  have hcOp_fit : Fits w cOp :=
    ((Nat.le_mul_of_pos_right cOp (Nat.succ_pos _)).trans_lt Nat.lt_two_pow_self).trans hlim
  have hmul_fit : Fits w (cOp * (L + (s + 1))) :=
    Nat.lt_two_pow_self.trans (by simpa [Nat.add_assoc, Fits] using hlim)
  let d₂ := ((Data.init [L, x.val] : Data N).set rOne 1).set rTwo 2
  let d₄ := (d₂.set rSrcL L).set rSrcX x.val
  have hr1 : d₂.regs rOne = 1 := by wram_simp [d₂]
  have h3 := execBounded_load_lt (w := w) (L := lim) (d := rSrcL) (a := rOne) (v := L)
    (hr1.symm ▸ (by omega : 1 < lim)) (hr1.symm ▸ (by simp [d₂, Data.init] : d₂.mem 1 = L))
  have hr2 : (d₂.set rSrcL L).regs rTwo = 2 := by wram_simp [d₂]
  have h4 := execBounded_load_lt (w := w) (L := lim) (d := rSrcX) (a := rTwo) (v := x.val)
    (hr2.symm ▸ (by omega : 2 < lim))
    (hr2.symm ▸ (by simp [d₂, Data.init] : (d₂.set rSrcL L).mem 2 = x.val))
  have hreg8 : ∃ d_pre, ExecWithin w (.seq (.op (.copy rTmp rSrcL))
      (.seq (.op (.const rZero (s + 1)))
        (.seq (.op (Op.bin .add rTmp rTmp rZero)) (.seq (.op (.const rIdx cOp))
          (.seq (.op (Op.bin .mul rIdx rIdx rTmp)) (.seq (.op (.const rLim 1))
            (.seq (.op (Op.bin .shiftLeft rLim rLim rIdx)) (.op (.const rTmp 0)))))))))
      d₄ d_pre 8 ∧ d_pre.mem = d₄.mem ∧ d_pre.regs rLim = lim ∧
      d_pre.regs rSrcL = L ∧ d_pre.regs rSrcX = x.val ∧
      ∀ reg : Fin N, reg ≠ rLim → reg ≠ rIdx → reg ≠ rZero → reg ≠ rOne → reg ≠ rTwo →
        reg ≠ rSrcL → reg ≠ rSrcX → d_pre.regs reg = 0 := by
    wram_exec [d₄, d₂, Data.init, hs1,
      show Fits w (L + (s + 1)) from Nat.add_assoc L s 1 ▸ hsum, hcOp_fit, hmul_fit, hf1,
      show Fits w (1 <<< (cOp * (L + (s + 1)))) from by
        simpa [Nat.shiftLeft_eq, Nat.add_assoc] using hlim, fits_zero]
    refine ⟨rfl, by wram_simp [lim, Nat.shiftLeft_eq, Nat.one_mul, Nat.add_assoc],
      by wram_simp [d₄, d₂, Data.init], by wram_simp [d₄, d₂, Data.init],
      fun reg hL hI hZ hO hT hSL hSX => ?_⟩
    by_cases hrTmp : reg = rTmp <;> wram_simp [hrTmp, d₄, d₂, Data.init]
  obtain ⟨d_pre, hex8, hm, hL, hSL, hSX, h0⟩ := hreg8
  dsimp only [friendlyInitPreCode]
  exact ⟨d_pre, ((ExecBounded.const hf1).seq ((ExecBounded.const hf2).seq
    (h3.seq (h4.seq (ExecBounded.of_execWithin_regOnly
      (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hex8))))).mono (by omega),
    hm, hL, hSL, hSX, h0⟩

private theorem friendlyInitCode_execBounded {nReg nWork w s cOp L : ℕ} (srcL srcX : Fin nReg)
    (hne : srcL ≠ srcX) (hw : 2 ≤ w) (hcOp : 2 ≤ cOp)
    (hs1 : Fits w (s + 1)) (hsum : Fits w (L + s + 1))
    (hlim : Fits w (2 ^ (cOp * (L + s + 1)))) (x : Fin (2 ^ L)) :
    let N := nReg + nWork + 8
    let lim := 2 ^ (cOp * (L + s + 1))
    let rSrcL : Fin N := ⟨srcL.val, by omega⟩
    let rSrcX : Fin N := ⟨srcX.val, by omega⟩
    let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
    ∃ y, ExecBounded w lim (friendlyInitCode nReg nWork srcL srcX s cOp)
        (.init [L, x.val]) y (6 * lim + 22) ∧
      y.mem = (fun _ => 0) ∧ y.regs rSrcL = L ∧ y.regs rSrcX = x.val ∧ y.regs rLim = lim ∧
      ∀ reg, reg ≠ rSrcL → reg ≠ rSrcX → reg ≠ rLim → y.regs reg = 0 := by
  intro N lim rSrcL rSrcX rLim
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  obtain ⟨d_pre, hpre, hm_pre, hL, hSL, hSX, h0⟩ :=
    friendlyInitCode_pre (nReg := nReg) (nWork := nWork) srcL srcX hne hw hcOp hs1 hsum hlim x
  have h4lim : 4 ≤ lim := Nat.pow_le_pow_right two_pos (by nlinarith : 2 ≤ cOp * (L + s + 1))
  have hnd : [rLim, rIdx, rZero, rOne, rTwo].Nodup := by
    simp [rLim, rIdx, rZero, rOne, rTwo, Fin.ext_iff]
  obtain ⟨y, hy, hm, hy0, hpres⟩ := clearMemAndRegsCode_execBounded (lim := lim)
    rLim rIdx rZero rOne rTwo hnd (by omega) d_pre hL hlim (fun a ha => by
      simp only [hm_pre, Data.init, show a ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (Nat.le_sub_of_add_le
        ((by simp : ([L, x.val] : List ℕ).length + 1 ≤ 3).trans ((by decide : 3 ≤ 4).trans
          (h4lim.trans ha))))]
      rfl)
  have hne4 : ∀ r : Fin N, r.val < nReg + nWork + 3 →
      r ≠ rIdx ∧ r ≠ rZero ∧ r ≠ rOne ∧ r ≠ rTwo := fun r hr => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact Fin.ne_of_val_ne (Nat.ne_of_lt (hr.trans_le (by simp [rIdx, rZero, rOne, rTwo])))
  have hSL_ne := hne4 rSrcL (srcL.isLt.trans (by omega))
  have hSX_ne := hne4 rSrcX (srcX.isLt.trans (by omega))
  have hL_ne := hne4 rLim (show nReg + nWork + 2 < nReg + nWork + 3 by omega)
  refine ⟨y, (hpre.seq hy).mono (by omega), hm,
    (hpres rSrcL hSL_ne.1 hSL_ne.2.1 hSL_ne.2.2.1 hSL_ne.2.2.2).trans hSL,
    (hpres rSrcX hSX_ne.1 hSX_ne.2.1 hSX_ne.2.2.1 hSX_ne.2.2.2).trans hSX,
    (hpres rLim hL_ne.1 hL_ne.2.1 hL_ne.2.2.1 hL_ne.2.2.2).trans hL,
    fun reg hl hx hln => ?_⟩
  by_cases htail : reg = rIdx ∨ reg = rZero ∨ reg = rOne ∨ reg = rTwo
  · rcases htail with rfl | rfl | rfl | rfl <;> simp [hy0]
  · push Not at htail
    rw [hpres reg htail.1 htail.2.1 htail.2.2.1 htail.2.2.2]
    exact h0 reg hln htail.1 htail.2.1 htail.2.2.1 htail.2.2.2 hl hx

private def friendlySubPreCode (nReg nWork : ℕ) (s0 s1 : Fin nReg) :
    Code .standard (nReg + nWork + 8) :=
  let N := nReg + nWork + 8
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  .seq (.op (.const rZero 0)) (.seq (.op (.const rOne 1)) (.seq (.op (.const rTwo 2))
    (.seq (.op (.store rZero rTwo)) (.seq (.op (.store rOne ⟨s0.val, by omega⟩))
      (.op (.store rTwo ⟨s1.val, by omega⟩))))))

private def friendlySubCode (nReg nWork rSub : ℕ) (hr : rSub + 3 ≤ nWork)
    (d s0 s1 : Fin nReg) (p : Program .standard rSub) : Code .standard (nReg + nWork + 8) :=
  let N := nReg + nWork + 8
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
  .seq (friendlySubPreCode nReg nWork s0 s1)
    (.seq ((ofProgramCode p).rename wMap)
      (.seq (.op (.copy ⟨d.val, by omega⟩ (wMap ⟨rSub + 2, by omega⟩)))
        (.seq (clearMappedCode wMap)
          (clearMemAndRegsCode ⟨nReg + nWork + 2, by omega⟩ ⟨nReg + nWork + 3, by omega⟩
            rZero rOne rTwo))))

private theorem friendlySubCode_not_readsWidth (nReg nWork rSub : ℕ) (hr : rSub + 3 ≤ nWork)
    (d s0 s1 : Fin nReg) (p : Program .standard rSub) (hnw : ¬p.ReadsWidth) :
    ¬(friendlySubCode nReg nWork rSub hr d s0 s1 p).ReadsWidth := by
  simp only [friendlySubCode, friendlySubPreCode, Code.ReadsWidth, Op.ReadsWidth,
    Code.readsWidth_rename, ofProgramCode_not_readsWidth hnw, clearMappedCode_not_readsWidth,
    clearMemAndRegsCode_not_readsWidth]
  decide

private theorem friendlySubCode_pre {nReg nWork w rSub k lim : ℕ}
    (s0 s1 : Fin nReg) (hw : 2 ≤ w) (h4lim : 4 ≤ lim) (x : Fin (2 ^ k))
    (dat : Data (nReg + nWork + 8)) (hmem : dat.mem = (fun _ => 0))
    (hk : dat.regs ⟨s0.val, by omega⟩ = k) (hx : dat.regs ⟨s1.val, by omega⟩ = x.val) :
    let N := nReg + nWork + 8
    let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
    let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
    let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
    let d₁ : Data N :=
      { regs := Function.update (Function.update (Function.update dat.regs rZero 0) rOne 1) rTwo 2
        mem := (Data.init [k, x.val] : Data rSub).mem }
    ExecBounded (B := .standard) w lim (friendlySubPreCode nReg nWork s0 s1) dat d₁ 6 := by
  intro N rZero rOne rTwo d₁
  have := s0.isLt
  have := s1.isLt
  have hf1 : Fits w (1 : ℕ) := fits_one (by omega)
  have hf2 : Fits w (2 : ℕ) := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos hw)
  let p2 := ((dat.set rZero 0).set rOne 1).set rTwo 2
  have hs0 := execBounded_store_lt (w := w) (L := lim) (a := rZero) (s := rTwo) (x := p2)
    (k := 0) (v := 2) (by wram_simp [p2]) (by wram_simp [p2]) (by omega)
  have hs1 := execBounded_store_lt (w := w) (L := lim) (a := rOne) (s := ⟨s0.val, by omega⟩)
    (x := p2.write 0 2) (k := 1) (v := k) (by wram_simp [p2]) (by wram_simp [p2, hk]) (by omega)
  have hs2 := execBounded_store_lt (w := w) (L := lim) (a := rTwo) (s := ⟨s1.val, by omega⟩)
    (x := (p2.write 0 2).write 1 k) (k := 2) (v := x.val) (by wram_simp [p2])
    (by wram_simp [p2, hx]) (by omega)
  have hm : (((p2.write 0 2).write 1 k).write 2 x.val) = d₁ :=
    Data.ext rfl (funext fun a => by
      rcases a with _ | _ | _ | a <;> simp [p2, d₁, Data.write, Data.set, hmem, Data.init])
  dsimp only [friendlySubPreCode]
  exact (ExecBounded.const (fits_zero w)).seq ((ExecBounded.const hf1).seq
    ((ExecBounded.const hf2).seq (hs0.seq (hs1.seq (hm ▸ hs2)))))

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
      wMap u ≠ ⟨b, hb⟩ := fun u _ _ hge =>
    Fin.ne_of_val_ne (Nat.ne_of_lt ((Nat.add_lt_add_left (u.isLt.trans_le hr) nReg).trans_le hge))
  have hr0_w : ∀ u : Fin (rSub + 3), dat.regs (wMap u) = 0 := fun u => hr0
    ((Nat.add_lt_add_left (u.isLt.trans_le hr) nReg).trans (by omega))
    (Nat.le_add_right _ _)
    (Nat.ne_of_gt ((Nat.add_lt_add_left (u.isLt.trans_le hr) nReg).trans (by omega)))
  have hreg (j : Fin (rSub + 3)) : d₁.regs (wMap j) = 0 := by
    have h1 : wMap j ≠ ⟨nReg + nWork + 4, by omega⟩ := hbw j _ _ (by omega)
    have h2 : wMap j ≠ ⟨nReg + nWork + 5, by omega⟩ := hbw j _ _ (by omega)
    have h3 : wMap j ≠ ⟨nReg + nWork + 6, by omega⟩ := hbw j _ _ (by omega)
    dsimp only [d₁]
    update_simp
    exact hr0_w j
  refine Data.ext (funext (Fin.addCases (fun a => ?_) (fun u => ?_))) rfl
  · simp [Data.comap, embedData, hreg, Fin.append_left]
  · simp only [Data.comap, embedData, Function.comp_def, hreg, Fin.append_right]
    fin_cases u <;> rfl

private theorem friendlySubCode_post {nReg nWork rSub v : ℕ} (hr : rSub + 3 ≤ nWork)
    (d : Fin nReg) (dat d₃ d₄ d₂ : Data (nReg + nWork + 8))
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
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
  have hdl := d.isLt
  refine Data.ext (funext fun reg => ?_) hm4
  by_cases hrd : reg = rDst
  · subst hrd
    have hdr : rDst ≠ rIdx ∧ rDst ≠ rZero ∧ rDst ≠ rOne ∧ rDst ≠ rTwo ∧
        ∀ u, wMap u ≠ rDst := by
      refine ⟨?_, ?_, ?_, ?_, fun u => Fin.ne_of_val_ne
        (Nat.ne_of_gt (hdl.trans_le (Nat.le_add_right nReg u.val)))⟩ <;>
        exact Fin.ne_of_val_ne (Nat.ne_of_lt (hdl.trans_le
          (by simp [rIdx, rZero, rOne, rTwo, Nat.add_assoc])))
    rw [hpres4 rDst hdr.1 hdr.2.1 hdr.2.2.1 hdr.2.2.2.1, hpres3 rDst hdr.2.2.2.2,
      Data.set_regs, Function.update_self, Data.set_regs, Function.update_self]
  by_cases hrw : ∃ u, wMap u = reg
  · obtain ⟨u, rfl⟩ := hrw
    have hwu : wMap u ≠ rIdx ∧ wMap u ≠ rZero ∧ wMap u ≠ rOne ∧ wMap u ≠ rTwo := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Fin.ne_of_val_ne (by
        dsimp only [wMap, rIdx, rZero, rOne, rTwo]
        omega)
    rw [hpres4 (wMap u) hwu.1 hwu.2.1 hwu.2.2.1 hwu.2.2.2, h3_0 u, Data.set_regs,
      Function.update_of_ne hrd, hr0 (by omega) (Nat.le_add_right nReg u.val) (by omega)]
  have hnw : ∀ u, wMap u ≠ reg := fun u hu => hrw ⟨u, hu⟩
  by_cases htail : reg = rIdx ∨ reg = rZero ∨ reg = rOne ∨ reg = rTwo
  · have h0 : d₄.regs reg = 0 := by
      rcases htail with rfl | rfl | rfl | rfl <;> simp [rIdx, rZero, rOne, rTwo, h4_0]
    have hge : nReg + nWork + 3 ≤ reg.val := by
      rcases htail with rfl | rfl | rfl | rfl <;>
        · dsimp only [rIdx, rZero, rOne, rTwo]
          omega
    rw [h0, Data.set_regs, Function.update_of_ne hrd, hr0 reg.isLt (by omega) (by omega)]
  · push Not at htail
    rw [hpres4 reg htail.1 htail.2.1 htail.2.2.1 htail.2.2.2, hpres3 reg hnw, Data.set_regs,
      Function.update_of_ne hrd, hd2_out reg hnw htail.2.1 htail.2.2.1 htail.2.2.2,
      Data.set_regs, Function.update_of_ne hrd]

private theorem friendlySubCode_execBounded {nReg nWork w rSub cOp lim k t v : ℕ}
    (hr : rSub + 3 ≤ nWork) (d s0 s1 : Fin nReg) (p : Program .standard rSub) (hnw : ¬p.ReadsWidth)
    (hcOp : 2 ≤ cOp) (hw : 2 ≤ w) (hw0 : cOp * (k + 1) ≤ w) (hlen : Fits w p.length)
    (hlim_le : 2 ^ (cOp * (k + 1)) ≤ lim) (hlim_fit : Fits w lim)
    (x : Fin (2 ^ k)) (dat : Data (nReg + nWork + 8)) (hmem : dat.mem = (fun _ => 0))
    (hrlim : dat.regs ⟨nReg + nWork + 2, by omega⟩ = lim)
    (hr0 : ∀ {m : ℕ} (hm : m < nReg + nWork + 8),
      nReg ≤ m → nReg + nWork + 2 ≠ m → dat.regs ⟨m, hm⟩ = 0)
    (hk : dat.regs ⟨s0.val, by omega⟩ = k) (hx : dat.regs ⟨s1.val, by omega⟩ = x.val)
    (he : Executes (cOp * (k + 1)) p (.init [k, x.val]) v t) :
    ExecBounded w lim (friendlySubCode nReg nWork rSub hr d s0 s1 p) dat
      (dat.set ⟨d.val, by omega⟩ v) ((2 * p.length + 6) * t + rSub + 6 * lim + 20) := by
  let N := nReg + nWork + 8
  let rLim : Fin N := ⟨nReg + nWork + 2, by omega⟩
  let rIdx : Fin N := ⟨nReg + nWork + 3, by omega⟩
  let rZero : Fin N := ⟨nReg + nWork + 4, by omega⟩
  let rOne : Fin N := ⟨nReg + nWork + 5, by omega⟩
  let rTwo : Fin N := ⟨nReg + nWork + 6, by omega⟩
  let rDst : Fin N := ⟨d.val, by omega⟩
  let wMap : Fin (rSub + 3) → Fin N := fun j => ⟨nReg + j.val, by omega⟩
  let d₁ : Data N :=
    ⟨Function.update (Function.update (Function.update dat.regs rZero 0) rOne 1) rTwo 2,
      (Data.init [k, x.val] : Data rSub).mem⟩
  have h4lim : 4 ≤ lim :=
    ((by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by nlinarith))).trans hlim_le
  have hin : InputFits (cOp * (k + 1)) [k, x.val] :=
    ⟨lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right two_pos (by nlinarith)),
      fun a ha => by
        rcases List.mem_pair.mp ha with rfl | rfl
        · exact Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by nlinarith))
        · exact x.isLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by nlinarith))⟩
  obtain ⟨y_p, hyp_bnd, hymem, hyval, _⟩ :=
    ofProgramCode_execBounded hnw (by omega : 1 ≤ w) hw0 hlen.le (Data.Bounded.init hin) he
  have hinjW : Function.Injective wMap := fun _ _ h => Fin.ext (by simpa [wMap] using h)
  have hren := ExecBounded.rename hinjW (x' := d₁) ((show d₁.comap wMap = embedData ![0, 0, 0]
    (.init [k, x.val]) from friendlySubCode_comap hr x dat hr0).symm ▸ hyp_bnd.mono_bound hlim_le)
  let d₂ := y_p.extend wMap d₁
  have hcopy : ExecBounded w lim (.op (.copy (B := .standard) rDst (wMap ⟨rSub + 2, by omega⟩))) d₂
      (d₂.set rDst v) 1 := ((Data.extend_regs_of_eq hinjW _ _ _ _ rfl).trans hyval) ▸
    ExecBounded.copy
  obtain ⟨d₃, hd₃, hm3, h3_0, hpres3⟩ := clearMappedCode_execBounded (L := lim) (w := w) wMap
    (d₂.set rDst v)
  have hwL : ∀ u : Fin (rSub + 3), wMap u ≠ rLim :=
    fun u => Fin.ne_of_val_ne (show nReg + u.val ≠ nReg + nWork + 2 by omega)
  have hnd : [rLim, rIdx, rZero, rOne, rTwo].Nodup := by
    simp [rLim, rIdx, rZero, rOne, rTwo, Fin.ext_iff]
  have hLd : rLim ≠ rDst := Fin.ne_of_val_ne (show nReg + nWork + 2 ≠ d.val by omega)
  have hLim_d3 : d₃.regs rLim = lim := by
    rw [hpres3 rLim hwL]
    dsimp only [Data.set]
    update_simp
    rw [Data.extend_regs_of_forall_ne _ _ _ hwL]
    dsimp only [d₁, rLim, rZero, rOne, rTwo]
    update_simp
    exact hrlim
  obtain ⟨d₄, hd₄, hm4, h4_0, hpres4⟩ := clearMemAndRegsCode_execBounded (lim := lim)
    rLim rIdx rZero rOne rTwo hnd (by omega) d₃ hLim_d3 hlim_fit (fun a ha => by
      rw [hm3, show (d₂.set rDst v).mem a = y_p.mem a from rfl, hymem a (hlim_le.trans ha)]
      simp [Data.init, show a ≠ 0 by omega, List.getElem?_eq_none
        (Nat.le_sub_of_add_le ((by simp : ([k, x.val] : List ℕ).length + 1 ≤ 4).trans
          (h4lim.trans ha)))])
  exact (friendlySubCode_post hr d dat d₃ d₄ d₂ hr0 (hm4.trans hmem.symm) h3_0 hpres3 h4_0
    hpres4 (fun reg hnw h2 h3 h4 => by
      rw [Data.extend_regs_of_forall_ne _ _ _ hnw]
      dsimp only [d₁, rZero, rOne, rTwo]
      update_simp)) ▸
    ((friendlySubCode_pre (nWork := nWork) (rSub := rSub) s0 s1 hw h4lim x dat hmem hk hx).seq
      (hren.seq (hcopy.seq (hd₃.seq hd₄)))).mono (by omega)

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
    (hMC : (2 * Lmax + 15 + nWork + 25) * (T + 1) + 40 + cOp * (s + 2) ≤ C) :
    let M := (2 * Lmax + 15 + nWork + 25) * (T + 1) + 40
    let w := C * (L + 1)
    let lim := 2 ^ (cOp * (L + s + 1))
    let K_step := (2 * Lmax + 6) * lim + nWork + 6 * lim + 20
    2 ≤ w ∧ cOp * (L + s + 1) < w ∧ s + 1 < w ∧ L + s + 1 < w ∧ Lmax < M ∧ M ≤ C ∧
      6 * lim + 22 + K_step * T + 1 ≤ 2 ^ w := by
  intro M w lim K_step
  have hM1 : 40 ≤ M := Nat.le_add_left 40 _
  have hC2 : 2 ≤ C :=
    ((by decide : 2 ≤ 40).trans hM1).trans ((Nat.le_add_right M _).trans hMC)
  have hw2 : 2 ≤ w := (by omega : 2 ≤ 2 * (L + 1)).trans (Nat.mul_le_mul_right _ hC2)
  have hcMC : cOp ≤ M + cOp * (s + 2) := (Nat.le_mul_of_pos_right cOp (by omega)).trans
    (Nat.le_add_left _ _)
  have hlim_exp : cOp * (L + s + 1) < w := by
    have h_mulL : cOp * L ≤ cOp * (s + 2) * L := Nat.mul_le_mul_right L (by nlinarith only [hc2])
    have h1 : cOp * (L + s + 1) < (M + cOp * (s + 2)) * (L + 1) := by
      nlinarith only [hc2, hM1, h_mulL]
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hMC)
  have hs_w : s + 1 < w := (by nlinarith only [hc2] : s + 1 < cOp * (s + 2)).trans_le
    ((by omega : cOp * (s + 2) ≤ C).trans (Nat.le_mul_of_pos_right C (by omega)))
  have hLs_w : L + s + 1 < w :=
    (by nlinarith only [hc2] : L + s + 1 < cOp * (L + s + 1)).trans hlim_exp
  have htime : 6 * lim + 22 + K_step * T + 1 ≤ 2 ^ w := by
    have h1 : 6 * lim + 22 + K_step * T + 1 =
        (6 + (2 * Lmax + 12) * T) * lim + ((nWork + 20) * T + 23) := by
      dsimp only [K_step]
      ring
    have h2 : (nWork + 20) * T + 23 ≤ ((nWork + 20) * T + 23) * lim :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ two_pos)
    have hT : (2 * Lmax + 12 + nWork + 20) * T ≤ (2 * Lmax + 15 + nWork + 25) * (T + 1) := by
      gcongr <;> omega
    have h3 : 6 + (2 * Lmax + 12) * T + ((nWork + 20) * T + 23) ≤ M := by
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

private theorem friendly_sub_step {q nReg nWork w cOp L s : ℕ}
    {ops : Fin q → BitOp} (rSub : Fin q → ℕ) (pSub : ∀ i, Program .standard (rSub i))
    (hrSub : ∀ i, rSub i + 3 ≤ nWork)
    (hpSpec : ∀ i, ¬(pSub i).ReadsWidth ∧ ∀ k (x : Fin (2 ^ k)),
      ∃ t ≤ 2 ^ (cOp * (k + 1)),
        Executes (cOp * (k + 1)) (pSub i) (.init [k, x.val]) (ops i k x) t)
    (srcL srcX : Fin nReg) (y_init : Data (nReg + nWork + 8))
    (hc2 : 2 ≤ cOp) (hw2 : 2 ≤ w) (hlim_exp : cOp * (L + s + 1) < w)
    (hlen_max : ∀ i, (pSub i).length < w)
    (hyLim : y_init.regs ⟨nReg + nWork + 2, by omega⟩ = 2 ^ (cOp * (L + s + 1)))
    (hy0 : ∀ reg : Fin (nReg + nWork + 8),
      reg ≠ ⟨srcL.val, by omega⟩ → reg ≠ ⟨srcX.val, by omega⟩ →
      reg ≠ ⟨nReg + nWork + 2, by omega⟩ → y_init.regs reg = 0) :
    let lift : Fin nReg → Fin (nReg + nWork + 8) := fun u => ⟨u.val, by omega⟩
    let lim := 2 ^ (cOp * (L + s + 1))
    let K_step := (2 * Finset.sup Finset.univ (fun i => (pSub i).length) + 6) * lim +
      nWork + 6 * lim + 20
    ∀ i d args z u, z.mem = (fun _ => 0) →
      (Op.alu (Sum.inr i) d args :
        Op (extendBitOps .standard ops (fun _ => some (L + s))) nReg).eval w z = some u →
      ∃ y, ExecBounded w lim (friendlyCompileOp rSub pSub hrSub (caps? := fun _ => some (L + s))
        (.alu (Sum.inr i) d args)) (z.extend lift y_init) y K_step ∧
        y = u.extend lift y_init ∧ u.mem = (fun _ => 0) := by
  intro lift lim K_step i d args z u hz_mem heo
  have hlinj : Function.Injective lift :=
    fun _ _ h => Fin.ext (by simpa [lift] using congrArg Fin.val h)
  obtain ⟨hk_le, hk2, _, rfl⟩ := extendBitOps_aluInr_some heo
  obtain ⟨t_p, ht_p, hex_p⟩ := (hpSpec i).2 (z.regs (args ⟨0, by simp [extendBitOps]⟩))
    ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩
  have h_mul_le : cOp * (z.regs (args ⟨0, by simp [extendBitOps]⟩) + 1) ≤ cOp * (L + s + 1) :=
    Nat.mul_le_mul_left cOp (Nat.succ_le_succ hk_le)
  have hsub := friendlySubCode_execBounded (hrSub i) d (args ⟨0, by simp [extendBitOps]⟩)
    (args ⟨1, by simp [extendBitOps]⟩) (pSub i) (hpSpec i).1 hc2 hw2
    (lt_of_le_of_lt h_mul_le hlim_exp).le (lt_of_lt_of_le (hlen_max i) Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right two_pos h_mul_le) (Nat.pow_lt_pow_right Nat.one_lt_two hlim_exp)
    ⟨z.regs (args ⟨1, by simp [extendBitOps]⟩), hk2⟩ (z.extend lift y_init) hz_mem
    ((Data.extend_regs_of_forall_ne z y_init _ (fun a => Fin.ne_of_val_ne (Nat.ne_of_lt
      (a.isLt.trans_le (Nat.le_add_right nReg (nWork + 2)))))).trans hyLim)
    (fun {m} hm hnm hmL => (Data.extend_regs_of_forall_ne z y_init _
        (fun a => Fin.ne_of_val_ne (Nat.ne_of_lt (a.isLt.trans_le hnm)))).trans
      (hy0 ⟨m, hm⟩
        (Fin.ne_of_val_ne (Nat.ne_of_gt (srcL.isLt.trans_le hnm)))
        (Fin.ne_of_val_ne (Nat.ne_of_gt (srcX.isLt.trans_le hnm)))
        (Fin.ne_of_val_ne hmL.symm)))
    (Data.extend_regs_of_eq hlinj _ _ _ _ rfl) (Data.extend_regs_of_eq hlinj _ _ _ _ rfl) hex_p
  have hcost : (2 * (pSub i).length + 6) * t_p + rSub i + 6 * lim + 20 ≤ K_step := by
    have := Finset.le_sup (f := fun j => (pSub j).length) (Finset.mem_univ i)
    have := ht_p.trans (Nat.pow_le_pow_right two_pos h_mul_le)
    have := le_trans (Nat.le_add_right (rSub i) 3) (hrSub i)
    dsimp only [K_step, lim]
    gcongr
  exact ⟨_, ((Data.extend_set hlinj z y_init d _).symm ▸ hsub).mono hcost, rfl, hz_mem⟩

private theorem friendly_init_emb {nReg nWork L : ℕ} (srcL srcX : Fin nReg)
    (y_init : Data (nReg + nWork + 8)) (x : Fin (2 ^ L)) (hym : y_init.mem = (fun _ => 0))
    (hyL : y_init.regs ⟨srcL.val, by omega⟩ = L) (hyX : y_init.regs ⟨srcX.val, by omega⟩ = x.val)
    (hy0 : ∀ reg : Fin (nReg + nWork + 8),
      reg ≠ ⟨srcL.val, by omega⟩ → reg ≠ ⟨srcX.val, by omega⟩ →
      reg ≠ ⟨nReg + nWork + 2, by omega⟩ → y_init.regs reg = 0) :
    let lift : Fin nReg → Fin (nReg + nWork + 8) := fun u => ⟨u.val, by omega⟩
    let d₀ : Data nReg :=
      { regs := Function.update (Function.update (fun _ => 0) srcL L) srcX x.val
        mem := fun _ => 0 }
    y_init = d₀.extend lift y_init := by
  intro lift d₀
  have hlinj : Function.Injective lift :=
    fun _ _ h => Fin.ext (by simpa [lift] using congrArg Fin.val h)
  refine Data.ext (funext fun reg => ?_) hym
  by_cases h : ∃ j, lift j = reg
  · obtain ⟨j, rfl⟩ := h
    rw [Data.extend_regs_of_eq hlinj _ _ _ _ rfl]
    by_cases h1 : j = srcX
    · subst h1
      exact hyX.trans (by simp [d₀])
    by_cases h2 : j = srcL
    · subst h2
      exact hyL.trans (by simp [d₀, h1])
    rw [hy0 (lift j) (fun he => h2 (hlinj he)) (fun he => h1 (hlinj he))
      (Fin.ne_of_val_ne (Nat.ne_of_lt (j.isLt.trans_le (Nat.le_add_right nReg (nWork + 2)))))]
    simp [d₀, h1, h2]
  · exact (Data.extend_regs_of_forall_ne d₀ y_init reg (fun j hj => h ⟨j, hj⟩)).symm

/-- Every `LookupTableFriendly` bit operation is `LookupTableCompatible`. -/
theorem LookupTableFriendly.toLookupTableCompatible {g : BitOp} :
    LookupTableFriendly g → LookupTableCompatible g := by
  rintro ⟨a, _, q, ops, hops, hrun⟩
  obtain ⟨s, T, w₀, nReg, srcL, srcX, dst, code, hne, hreg, hnw, hrun1⟩ := hrun 1 le_rfl
  let cOp := max 2 (Finset.sup Finset.univ fun i => Classical.choose (hops i))
  have hcOp : ∀ i, CompatibleAt cOp (ops i) := fun i => (Classical.choose_spec (hops i)).mono
    ((Finset.le_sup (f := fun j => Classical.choose (hops j)) (Finset.mem_univ i)).trans
      (le_max_right _ _))
  choose rSub pSub hpSpec using fun i => (hcOp i).2
  let nWork := Finset.sup Finset.univ rSub + 3
  let hrSub : ∀ i, rSub i + 3 ≤ nWork :=
    fun i => Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ i)) 3
  let lift : Fin nReg → Fin (nReg + nWork + 8) := fun u => ⟨u.val, by omega⟩
  let Lmax := Finset.sup Finset.univ fun i => (pSub i).length
  let C := max 2 (max (a + w₀) ((2 * Lmax + 15 + nWork + 25) * (T + 1) + 40 + cOp * (s + 2)))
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
    ⟨Function.update (Function.update (fun _ => 0) srcL L) srcX x.val, fun _ => 0⟩
  obtain ⟨y_init, hy_init, hym, hyL, hyX, hyLim, hy0⟩ := friendlyInitCode_execBounded
    (nWork := nWork) (s := s) (L := L) srcL srcX hne hw2 hc2
    (lt_of_lt_of_le hs_w Nat.lt_two_pow_self.le) (lt_of_lt_of_le hLs_w Nat.lt_two_pow_self.le)
    (Nat.pow_lt_pow_right Nat.one_lt_two hlim_exp) x
  have h1aw : a + w₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hw_ge : a * L ≤ w ∧ w₀ ≤ w ∧ L < w := by
    dsimp only [w]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨y_sub, hy_sub, hy_dst⟩ := hrun1 L w x d₀ (max_le hw_ge.1 hw_ge.2.1) (pairData_bounded
    srcL srcX (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hw_ge.2.2.le))
    (x.isLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two hw_ge.2.2)) (fun _ => fits_zero w))
    (by simp [d₀, Function.update_of_ne hne]) (by simp [d₀])
  have hlinj : Function.Injective lift := fun _ _ h => by simpa [lift, Fin.ext_iff] using h
  have hcap_ro := (capBitOps_isRegOnly (L + s) code).mpr hreg
  obtain ⟨_, hbody_ex, rfl, _⟩ := expandCode_extendBitOps_execBounded
    (lim := 2 ^ (cOp * (L + s + 1))) lift (fun z => z.extend lift y_init)
    (fun z => z.mem = (fun _ => 0)) (friendlyCompileOp rSub pSub hrSub) (Nat.le_add_left 1 _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun z a => Data.extend_regs_of_eq hlinj z y_init a (lift a) rfl)
    (fun z a v => Data.extend_set hlinj z y_init a v)
    (fun _ _ _ ho hz heo => (isRegOnlyOp_mem_eq ho heo).trans hz)
    (friendly_sub_step (L := L) (s := s) rSub pSub hrSub hpSpec srcL srcX y_init hc2 hw2 hlim_exp
      (fun i => ((Finset.le_sup (f := fun j => (pSub j).length) (Finset.mem_univ i)).trans_lt
        hLmax).trans_le (hMC'.trans (Nat.le_mul_of_pos_right C (Nat.succ_pos L)))) hyLim hy0)
    (isRegOnlyCode_allOps hcap_ro) rfl
    (ExecBounded.of_execWithin_regOnly hcap_ro (Nat.div_one L ▸ hy_sub))
  rw [expandCode_capBitOps (cF := friendlyCompileOp rSub pSub hrSub) (cC := fun _ =>
    friendlyCompileOp rSub pSub hrSub) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) lift (L + s) code] at hbody_ex
  obtain ⟨n, hn, hex⟩ :=
    (((friendly_init_emb (nWork := nWork) srcL srcX y_init x hym hyL hyX hy0) ▸ hy_init).seq
      hbody_ex).toExecWithin
  exact ⟨n + 1, (Nat.add_le_add_right hn 1).trans htime,
    ((Data.extend_regs_of_eq hlinj y_sub y_init dst (lift dst) rfl).trans hy_dst) ▸
      hex.executes (lift dst)⟩

end Cslib.WordRAM.FourRussians
