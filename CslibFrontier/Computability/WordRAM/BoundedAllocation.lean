/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.BoundedExec
import CslibFrontier.Tactic.UpdateSimp

/-!
# Frontier-Bounded Indexed Memory Access and Slice Zero-Fill

Provides frontier-bounded `ExecBounded` specifications for `Allocation.readAt` and
`Allocation.writeAt`, together with a width-independent slice-clearing routine
`zeroFillSliceCode` that preserves both `rBase` and `rLen` (and permits `rBase = rLen`).

## Main definitions

* `Cslib.WordRAM.zeroFillSliceCode`: zeros `[rBase, rBase + rLen)` within `6 * rLen + 5`
  instructions without reading word width `w`, preserving `rBase`, `rLen`, and all registers
  outside `{rBase, rLen, rCur, rZero, rOne}`.

## Main results

* `Cslib.WordRAM.readAt_execBounded`, `Cslib.WordRAM.writeAt_execBounded`: frontier-bounded
  `2`-instruction specifications for `readAt` and `writeAt`.
* `Cslib.WordRAM.zeroFillSliceCode_not_readsWidth`,
  `Cslib.WordRAM.zeroFillSliceCode_execBounded`: width-independence and slice-clearing correctness
  admitting slices up to `base + len ≤ 2 ^ w` and aliased `rBase = rLen`.
-/

public section

namespace Cslib.WordRAM

variable {r : ℕ}

private theorem bin_eq {w L : ℕ} {op : BinOp} {dst a b : Fin r} {s : Data r} {v : ℕ}
    (hev : BinOp.eval op (s.regs a) (s.regs b) = v) (hfit : Fits w v) :
    ExecBounded (B := .standard) w L (.op (.bin op dst a b)) s (s.set dst v) 1 := by
  have hb : ExecBounded (B := .standard) w L (.op (.bin op dst a b)) s
      (s.set dst (BinOp.eval op (s.regs a) (s.regs b))) 1 :=
    .bin (by
      rw [hev]
      exact hfit)
  rwa [hev] at hb

/-- Frontier-bounded execution of `readAt tmp dst ptr idx` in `2` instructions when
`x.regs ptr + x.regs idx < L` and `Fits w (x.regs ptr + x.regs idx)`. -/
theorem readAt_execBounded {w L : ℕ} {tmp dst ptr idx : Fin r} {x : Data r}
    (hlt : x.regs ptr + x.regs idx < L) (hfit : Fits w (x.regs ptr + x.regs idx)) :
    ExecBounded w L (readAt tmp dst ptr idx) x
      ((x.set tmp (x.regs ptr + x.regs idx)).set dst (x.mem (x.regs ptr + x.regs idx))) 2 :=
  (bin_eq (op := .add) rfl hfit).seq (by
    simpa [Data.set] using
      ExecBounded.load (B := .standard) (w := w) (L := L) (d := dst) (a := tmp)
        (x := x.set tmp (x.regs ptr + x.regs idx)) (by simpa [Data.set] using hlt))

/-- Frontier-bounded execution of `writeAt tmp ptr idx src` in `2` instructions when
`src ≠ tmp`, `x.regs ptr + x.regs idx < L`, and `Fits w (x.regs ptr + x.regs idx)`. -/
theorem writeAt_execBounded {w L : ℕ} {tmp ptr idx src : Fin r} {x : Data r}
    (hs : src ≠ tmp) (hlt : x.regs ptr + x.regs idx < L)
    (hfit : Fits w (x.regs ptr + x.regs idx)) :
    ExecBounded w L (writeAt tmp ptr idx src) x
      ((x.set tmp (x.regs ptr + x.regs idx)).write (x.regs ptr + x.regs idx) (x.regs src)) 2 :=
  (bin_eq (op := .add) rfl hfit).seq (by
    simpa [Data.set, Function.update_of_ne hs] using
      ExecBounded.store (B := .standard) (w := w) (L := L) (a := tmp) (s := src)
        (x := x.set tmp (x.regs ptr + x.regs idx)) (by simpa [Data.set] using hlt))

private def zeroFillStep (rBase rCur rZero rOne : Fin r) : Code .standard r :=
  .seq (.op (.bin .add rBase rBase rCur))
    (.seq (.op (.store rBase rZero))
      (.seq (.op (.bin .sub rBase rBase rCur))
        (.op (.bin .add rCur rCur rOne))))

/-- Zero `mem[rBase, rBase + rLen)` within `6 * rLen + 5` instructions without reading word
width, preserving `rBase`, `rLen`, and all registers outside `{rBase, rLen, rCur, rZero, rOne}`
(and permitting `rBase = rLen`). -/
def zeroFillSliceCode (rBase rLen rCur rZero rOne : Fin r) : Code .standard r :=
  .seq (.op (.const rZero 0))
    (.seq (.op (.const rOne 1))
      (.seq (.op (.const rCur 0))
        (.loop (.lt rCur rLen) (zeroFillStep rBase rCur rZero rOne))))

theorem zeroFillSliceCode_not_readsWidth (rBase rLen rCur rZero rOne : Fin r) :
    ¬(zeroFillSliceCode rBase rLen rCur rZero rOne).ReadsWidth := by
  simp [zeroFillSliceCode, zeroFillStep, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

private def zeroFillState (rCur rZero rOne : Fin r) (base i : ℕ) (x : Data r) : Data r where
  regs :=
    Function.update (Function.update (Function.update x.regs rZero 0) rOne 1) rCur i
  mem := clear x.mem base i

private theorem zeroFillStep_execBounded {w L base len i : ℕ}
    (rBase rCur rZero rOne : Fin r)
    (hbc : rBase ≠ rCur) (hbz : rBase ≠ rZero) (hbo : rBase ≠ rOne)
    (hcz : rCur ≠ rZero) (hco : rCur ≠ rOne) (hzo : rZero ≠ rOne)
    (hfitLen : Fits w len) (htop : base + len ≤ 2 ^ w) (hle : base + len ≤ L)
    {x : Data r} (hxb : x.regs rBase = base) (hi : i < len) :
    ExecBounded w L (zeroFillStep rBase rCur rZero rOne)
      (zeroFillState rCur rZero rOne base i x)
      (zeroFillState rCur rZero rOne base (i + 1) x) 4 := by
  let s0 := zeroFillState rCur rZero rOne base i x
  have hs0_base : s0.regs rBase = base := by
    dsimp only [s0, zeroFillState]
    update_simp using hxb
  have hs0_cur : s0.regs rCur = i := by simp [s0, zeroFillState]
  have hs0_zero : s0.regs rZero = 0 := by
    dsimp only [s0, zeroFillState]
    update_simp
  have hs0_one : s0.regs rOne = 1 := by
    dsimp only [s0, zeroFillState]
    update_simp
  have hfit_bi : Fits w (base + i) := (Nat.add_lt_add_left hi base).trans_le htop
  have h1 : ExecBounded (B := .standard) w L (.op (.bin .add rBase rBase rCur))
      s0 (s0.set rBase (base + i)) 1 :=
    bin_eq (by simp only [BinOp.eval, hs0_base, hs0_cur]) hfit_bi
  let s1 := s0.set rBase (base + i)
  have h2 : ExecBounded (B := .standard) w L (.op (.store rBase rZero))
      s1 (s1.write (base + i) 0) 1 := by
    have hrB : s1.regs rBase = base + i := by simp [s1, Data.set]
    have hrZ : s1.regs rZero = 0 := by
      simp [s1, Data.set, Function.update_of_ne hbz.symm, hs0_zero]
    rw [← hrB, ← hrZ]
    exact .store (by
      rw [hrB]
      omega)
  let s2 := s1.write (base + i) 0
  have h3 : ExecBounded (B := .standard) w L (.op (.bin .sub rBase rBase rCur))
      s2 (s2.set rBase base) 1 := by
    have hrB : s2.regs rBase = base + i := by simp [s2, s1, Data.write, Data.set]
    have hrC : s2.regs rCur = i := by
      simp [s2, s1, Data.write, Data.set, Function.update_of_ne hbc.symm, hs0_cur]
    have hev : BinOp.eval .sub (s2.regs rBase) (s2.regs rCur) = base := by
      simp [BinOp.eval, hrB, hrC]
    exact bin_eq hev (lt_of_le_of_lt (Nat.le_add_right base i) hfit_bi)
  let s3 := s2.set rBase base
  have hs3_eq : s3 = s0.write (base + i) 0 := by
    have hss : (s0.set rBase (base + i)).set rBase base = s0 := by
      rw [Data.set_set, ← hs0_base, Data.set_eq_self]
    exact Data.ext (by
      change ((s0.set rBase (base + i)).set rBase base).regs = s0.regs
      rw [hss]) rfl
  have h4 : ExecBounded (B := .standard) w L (.op (.bin .add rCur rCur rOne))
      s3 (zeroFillState rCur rZero rOne base (i + 1) x) 1 := by
    rw [hs3_eq]
    have hstep := bin_eq (L := L) (op := .add) (dst := rCur) (a := rCur) (b := rOne)
      (s := s0.write (base + i) 0) (v := i + 1)
      (by simp [BinOp.eval, hs0_cur, hs0_one]) ((Nat.succ_le_of_lt hi).trans_lt hfitLen)
    have hfin : (s0.write (base + i) 0).set rCur (i + 1) =
        zeroFillState rCur rZero rOne base (i + 1) x := by
      refine Data.ext ?_ (clear_succ x.mem base i).symm
      change Function.update s0.regs rCur (i + 1) = _
      dsimp only [s0, zeroFillState]
      rw [Function.update_idem]
    rwa [hfin] at hstep
  exact h1.seq (h2.seq (h3.seq h4))

/-- Execute `zeroFillSliceCode` to zero `[base, base + len)` within `6 * len + 5` instructions,
admitting slices reaching the top of `w`-bit memory (`base + len ≤ 2 ^ w`) and `rBase = rLen`. -/
theorem zeroFillSliceCode_execBounded {w L : ℕ} (rBase rLen rCur rZero rOne : Fin r)
    (hw : 1 ≤ w) (hdb : [rBase, rCur, rZero, rOne].Nodup) (hdl : [rLen, rCur, rZero, rOne].Nodup)
    {x : Data r} (hfitLen : Fits w (x.regs rLen)) (htop : x.regs rBase + x.regs rLen ≤ 2 ^ w)
    (hle : x.regs rBase + x.regs rLen ≤ L) :
    ∃ y, ExecBounded w L (zeroFillSliceCode rBase rLen rCur rZero rOne) x y (6 * x.regs rLen + 5) ∧
      (∀ a, a < x.regs rBase ∨ x.regs rBase + x.regs rLen ≤ a → y.mem a = x.mem a) ∧
      (∀ a, x.regs rBase ≤ a → a < x.regs rBase + x.regs rLen → y.mem a = 0) ∧
      y.regs rBase = x.regs rBase ∧ y.regs rLen = x.regs rLen ∧ y.regs rOne = 1 ∧
      ∀ reg, reg ≠ rBase → reg ≠ rLen → reg ≠ rCur → reg ≠ rZero → reg ≠ rOne →
        y.regs reg = x.regs reg := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdb hdl
  obtain ⟨⟨hbc, hbz, hbo⟩, ⟨hcz, hco⟩, ⟨hzo, -⟩⟩ := hdb
  obtain ⟨⟨hlc, hlz, hlo⟩, -⟩ := hdl
  have hp1 : ExecBounded (B := .standard) w L (.op (.const rZero 0)) x (x.set rZero 0) 1 :=
    .const (fits_zero w)
  have hp2 : ExecBounded (B := .standard) w L (.op (.const rOne 1))
      (x.set rZero 0) ((x.set rZero 0).set rOne 1) 1 := .const (fits_one (by omega))
  have hp3 : ExecBounded (B := .standard) w L (.op (.const rCur 0))
      ((x.set rZero 0).set rOne 1) (zeroFillState rCur rZero rOne (x.regs rBase) 0 x) 1 := by
    have heq : (((x.set rZero 0).set rOne 1).set rCur 0) =
        zeroFillState rCur rZero rOne (x.regs rBase) 0 x :=
      Data.ext rfl (clear_zero x.mem (x.regs rBase)).symm
    rw [← heq]
    exact .const (fits_zero w)
  have hloop := ExecBounded.loop
    (xs := fun i => zeroFillState rCur rZero rOne (x.regs rBase) i x)
    (k := x.regs rLen) (T := 4) (cond := .lt rCur rLen)
    (fun i hi => by
      dsimp only [Cond.Holds, zeroFillState]
      update_simp using hi)
    (by
      dsimp only [Cond.Holds, zeroFillState]
      update_simp using Nat.lt_irrefl _)
    (fun i hi => zeroFillStep_execBounded rBase rCur rZero rOne hbc hbz hbo hcz hco hzo
      hfitLen htop hle rfl hi)
  refine ⟨_, (hp1.seq (hp2.seq (hp3.seq hloop))).mono (by omega),
    fun a ha => clear_of_not_owns fun hown => by
      dsimp only [Block.Owns] at hown
      omega,
    fun a hlo' hhi => clear_of_owns ⟨hlo', hhi⟩, ?_, ?_, ?_, fun reg _ _ h2 h3 h4 => ?_⟩
  · dsimp only [zeroFillState]
    update_simp
  · dsimp only [zeroFillState]
    update_simp
  · dsimp only [zeroFillState]
    update_simp
  · dsimp only [zeroFillState]
    update_simp

end Cslib.WordRAM
