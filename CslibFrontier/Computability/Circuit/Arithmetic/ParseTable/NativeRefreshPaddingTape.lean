/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshPadding
import CslibFrontier.Computability.WordRAM.RegisterLoad
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Pad every demanded tie word on one physical tape

A fixed native loop loads the register image of the next zero-extension job.
All source fields and descriptors remain below the immutable cutoff, and the
padded destinations are allocated in increasing disjoint order.

## Main definitions

* `Request.words` gives the eleven register values stored for a `Request`.
* `initial` sets up the loop `code` to visit the tape in `ticks` steps or fewer.

## Main results

* `exec` proves zero extension and preservation outside the destination intervals.
* `ticks_le` bounds the cost in terms of the number and maximum width of the requests.
-/

public section

namespace Cslib.RotationMap.NativeRefreshPadding.Tape

open Cslib.WordRAM

/-- One actual padded demand field, with its gathered source and allocated destination. -/
structure Request where
  /-- Address of the actual gathered source word. -/
  src : ℕ
  /-- Address of the complete padded destination. -/
  dst : ℕ
  /-- Width of the original field. -/
  old : ℕ
  /-- Width of the padded field. -/
  padded : ℕ
  /-- The original field fits the allocated destination. -/
  fits : old ≤ padded
  /-- The original field at the typed record address. -/
  bits : BitString old

/-- The literal register frame of one request. -/
@[expose] def Request.words (q : Request) : Fin 11 → ℕ :=
  (NativeRefreshPadding.initial q.src q.dst q.old q.padded (fun _ => 0)).regs

/-- Each job charges the native copy/clear, frame load, decrement and loop control. -/
def ticks (xs : List Request) : ℕ :=
  (xs.map fun q => 7 * q.old + 4 * (q.padded - q.old) + 32).sum + 2

/-- Each padding visit costs at most seven ticks per padded bit and fixed overhead. -/
theorem ticks_le (xs : List Request) (width : ℕ) (hWidth : ∀ q ∈ xs, q.padded ≤ width) :
    ticks xs ≤ (7 * width + 32) * xs.length + 2 := by
  have sumBound : (xs.map fun q => 7 * q.old + 4 * (q.padded - q.old) + 32).sum ≤
      (7 * width + 32) * xs.length := by
    induction xs with
    | nil => simp
    | cons q qs ih =>
      have tail := ih (fun t ht => hWidth t (List.mem_cons_of_mem q ht))
      have limit := hWidth q List.mem_cons_self
      have fits := q.fits
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      omega
  exact Nat.add_le_add_right sumBound 2

private abbrev bank : Fin 11 → Fin 15 := Fin.castAdd 4
private abbrev cursor : Fin 15 := 11
private abbrev left : Fin 15 := 12
private abbrev constOne : Fin 15 := 13
private abbrev constZero : Fin 15 := 14

private def finish : Code .exact 15 := .op (.exactBin .sub left left constOne)
private def visit : Code .exact 15 :=
  .seq (RegisterLoad.code cursor constOne bank)
    (.seq (NativeRefreshPadding.code.rename bank) finish)

/-- One fixed padding loop, including when no tie words need a copy. -/
def code : Code .exact 15 := .loop (.lt constZero left) visit

/-- The padding loop starts at its first literal register row. -/
@[expose] def initial (frames count : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  ⟨fun i => Fin.addCases (fun _ : Fin 11 => 0) ![frames, count, 1, 0] i, mem⟩

private theorem bank_ne (i : Fin 11) (j : Fin 15) (above : 11 ≤ j.val) : bank i ≠ j := by
  exact Fin.ne_of_val_ne (Nat.ne_of_lt (i.isLt.trans_le above))

private theorem step_exec {w : ℕ} (q : Request) (x : Data 15)
    (hRow : ∀ j : Fin 11, x.mem (x.regs cursor + j.val) = q.words j)
    (hRoom : Fits w (x.regs cursor + 11)) (hOne : x.regs constOne = 1)
    (hLeft : Fits w (x.regs left)) (hPos : 0 < x.regs left)
    (hOrder : q.src + q.old ≤ q.dst ∨ q.dst + q.padded ≤ q.src)
    (hSource : Fits w (q.src + q.old)) (hEnd : Fits w (q.dst + q.padded))
    (hRead : ∀ i : Fin q.old, x.mem (q.src + i.val) = (q.bits i).toNat) :
    ∃ y, ExecWithin w visit x y (7 * q.old + 4 * (q.padded - q.old) + 30) ∧
      y.regs cursor = x.regs cursor + 11 ∧ y.regs left = x.regs left - 1 ∧
      y.regs constOne = 1 ∧ y.regs constZero = x.regs constZero ∧
      (∀ j : Fin q.padded, y.mem (q.dst + j.val) = (BitString.zeroExtend q.bits j).toNat) ∧
      ∀ a, a < q.dst ∨ q.dst + q.padded ≤ a → y.mem a = x.mem a := by
  let inj := Fin.castAdd_injective 11 4
  obtain ⟨u, load, uMem, next, loaded, keep⟩ := RegisterLoad.exec cursor constOne bank x inj
    (fun j => bank_ne j cursor (by decide)) (fun j => bank_ne j constOne (by decide))
    (by decide) hOne hRoom
  have view : u.comap bank = NativeRefreshPadding.initial q.src q.dst q.old q.padded x.mem := by
    apply Data.ext
    · funext j
      exact (loaded j).trans (hRow j)
    · exact uMem
  obtain ⟨p, pad, padded, frame⟩ := NativeRefreshPadding.exec_separated q.src q.dst q.bits q.fits
    x.mem (hOrder.imp_right fun h => Or.inl ((Nat.add_le_add_left q.fits _).trans h))
    hSource hEnd (hRoom.of_le (by omega)) hRead
  let z := p.extend bank u
  have paddedRun := ExecWithin.rename inj (view.symm ▸ pad)
  have survives (j : Fin 15) (bound : 11 ≤ j.val) (ne : j ≠ cursor) :
      z.regs j = x.regs j :=
    (Data.extend_regs_of_forall_ne p u j (fun _ => bank_ne _ j bound)).trans
      (keep j ne (fun _ => bank_ne _ j bound))
  have ptr : z.regs cursor = x.regs cursor + 11 :=
    (Data.extend_regs_of_forall_ne p u _ (fun j => bank_ne j cursor (by decide))).trans next
  have hn : z.regs left = x.regs left := survives left (by decide) (by decide)
  have ho : z.regs constOne = 1 := (survives constOne (by decide) (by decide)).trans hOne
  have hz : z.regs constZero = x.regs constZero := survives constZero (by decide) (by decide)
  let y := z.set left (x.regs left - 1)
  have final : ExecWithin w finish z y 1 := by
    apply ExecWithin.op
    rw [Op.eval_exactBin, hn, ho]
    rw [BinOp.evalExact, ite_eq_left (Nat.succ_le_of_lt hPos)]
    exact Data.put_of_fits (hLeft.of_le (Nat.sub_le _ _))
  refine ⟨y, (load.seq (paddedRun.seq final)).mono (by omega), ?_, ?_, ?_, ?_, padded, frame⟩
  · simp only [y, Data.set_regs, Function.update_of_ne (by decide : cursor ≠ left), ptr]
  · simp only [y, Data.set_regs, Function.update_self]
  · simp only [y, Data.set_regs, Function.update_of_ne (by decide : constOne ≠ left), ho]
  · simp only [y, Data.set_regs, Function.update_of_ne (by decide : constZero ≠ left), hz]

/-- Padding zero-extends each requested field and preserves every cell outside the
destination intervals. -/
theorem exec {w : ℕ} (frames cutoff : ℕ) (xs : List Request) (mem : ℕ → ℕ)
    (hPair : xs.Pairwise (fun a b => a.dst + a.padded ≤ b.dst))
    (hFrames : frames + 11 * xs.length ≤ cutoff)
    (hSrc : ∀ q ∈ xs, q.src + q.old ≤ cutoff) (hDst : ∀ q ∈ xs, cutoff ≤ q.dst)
    (hEnd : ∀ q ∈ xs, Fits w (q.dst + q.padded))
    (hRow : ∀ (i : Fin xs.length) (j : Fin 11),
      mem (frames + 11 * i.val + j.val) = xs[i.val].words j)
    (hRead : ∀ q ∈ xs, ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat) :
    ∃ y, ExecWithin w code (initial frames xs.length mem) y (ticks xs) ∧
      (∀ q ∈ xs, ∀ j : Fin q.padded,
        y.mem (q.dst + j.val) = (BitString.zeroExtend q.bits j).toNat) ∧
      ∀ a, (∀ q ∈ xs, a < q.dst ∨ q.dst + q.padded ≤ a) → y.mem a = mem a := by
  have loop (xs : List Request) (base : ℕ) (x : Data 15)
      (pair : xs.Pairwise (fun a b => a.dst + a.padded ≤ b.dst))
      (registers : x.regs cursor = base ∧ x.regs left = xs.length ∧
        x.regs constOne = 1 ∧ x.regs constZero = 0)
      (frames : base + 11 * xs.length ≤ cutoff)
      (src : ∀ q ∈ xs, q.src + q.old ≤ cutoff) (dst : ∀ q ∈ xs, cutoff ≤ q.dst)
      (fit : ∀ q ∈ xs, Fits w (q.dst + q.padded))
      (words : ∀ (i : Fin xs.length) (j : Fin 11),
        x.mem (base + 11 * i.val + j.val) = xs[i.val].words j)
      (read : ∀ q ∈ xs, ∀ i : Fin q.old, x.mem (q.src + i.val) = (q.bits i).toNat) :
      ∃ y, ExecWithin w code x y (ticks xs) ∧
        (∀ q ∈ xs, ∀ j : Fin q.padded,
          y.mem (q.dst + j.val) = (BitString.zeroExtend q.bits j).toNat) ∧
        ∀ a, (∀ q ∈ xs, a < q.dst ∨ q.dst + q.padded ≤ a) → y.mem a = x.mem a := by
    induction xs generalizing base x with
    | nil =>
      have stopped : ¬(Cond.lt constZero left).Holds x := by
        change ¬x.regs constZero < x.regs left
        simp [registers.2.1, registers.2.2.2]
      exact ⟨x, ExecWithin.loop_exit stopped, by simp, fun _ _ => rfl⟩
    | cons q xs ih =>
      obtain ⟨ptr, count, one, zero⟩ := registers
      obtain ⟨disjoint, paired⟩ := List.pairwise_cons.mp pair
      have pos : 0 < x.regs left := by simp [count]
      have go : (Cond.lt constZero left).Holds x := by
        change x.regs constZero < x.regs left
        rwa [zero]
      have row (j : Fin 11) : x.mem (x.regs cursor + j.val) = q.words j := by
        rw [ptr]
        exact words 0 j
      have length := List.length_cons (a := q) (as := xs)
      have hCutoff : Fits w cutoff := (fit q List.mem_cons_self).of_le
        ((dst q List.mem_cons_self).trans (Nat.le_add_right _ _))
      have hRoom : Fits w (x.regs cursor + 11) := hCutoff.of_le (by rw [ptr]; omega)
      have leftFit : Fits w (x.regs left) := hCutoff.of_le (by omega)
      have hOrder := (src q List.mem_cons_self).trans (dst q List.mem_cons_self)
      obtain ⟨z, visitRun, zCursor, zLeft, zOne, zZero, padded, frame⟩ :=
        step_exec q x row hRoom one leftFit pos (Or.inl hOrder)
          (hCutoff.of_le (src q List.mem_cons_self)) (fit q List.mem_cons_self)
          (read q List.mem_cons_self)
      have unchanged (a : ℕ) (before : a < cutoff) : z.mem a = x.mem a :=
        frame a (Or.inl (before.trans_le (dst q List.mem_cons_self)))
      have tailRows (i : Fin xs.length) (j : Fin 11) :
          z.mem (base + 11 + 11 * i.val + j.val) = xs[i.val].words j := by
        have hi := i.isLt
        have hj := j.isLt
        rw [unchanged _ (by omega)]
        have old := words ⟨i.val + 1, by omega⟩ j
        rw [List.getElem_cons_succ] at old
        exact (congrArg x.mem (show base + 11 + 11 * i.val + j.val =
          base + 11 * (i.val + 1) + j.val by omega)).trans old
      have tailRead (p : Request) (hp : p ∈ xs) (i : Fin p.old) :
          z.mem (p.src + i.val) = (p.bits i).toNat := by
        have old := src p (List.mem_cons_of_mem _ hp)
        rw [unchanged _ (by have := i.isLt; omega)]
        exact read p (List.mem_cons_of_mem _ hp) i
      obtain ⟨y, rest, fields, outer⟩ := ih (base + 11) z paired
        ⟨zCursor.trans (by rw [ptr]), by omega, zOne, zZero.trans zero⟩ (by omega)
        (fun p hp => src p (List.mem_cons_of_mem _ hp))
        (fun p hp => dst p (List.mem_cons_of_mem _ hp))
        (fun p hp => fit p (List.mem_cons_of_mem _ hp)) tailRows tailRead
      refine ⟨y, (ExecWithin.loop_iter go visitRun rest).mono (by simp [ticks]; omega), ?_, ?_⟩
      · intro p hp j
        rcases List.mem_cons.mp hp with he | hp
        · subst p
          have hAddr (t : Request) (ht : t ∈ xs) : q.dst + j.val < t.dst := by
            have := j.isLt
            have := disjoint t ht
            omega
          exact (outer _ (fun t ht => Or.inl (hAddr t ht))).trans (padded j)
        · exact fields p hp j
      · intro a outside
        exact (outer a (fun p hp => outside p (List.mem_cons_of_mem _ hp))).trans
          (frame a (outside q List.mem_cons_self))
  exact loop xs frames (initial frames xs.length mem) hPair ⟨rfl, rfl, rfl, rfl⟩ hFrames
    hSrc hDst hEnd hRow hRead

end Cslib.RotationMap.NativeRefreshPadding.Tape
