/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpressionBank
import CslibFrontier.Computability.WordRAM.RegisterDispatch
import CslibFrontier.Computability.WordRAM.LayoutSpecialization
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Transfer public layout expressions into the registers of the next WordRAM phase

A static list of assignments shares a temporary bank. All result registers are written even
when their prior contents are arbitrary, and input registers remain available to the caller.

## Main results

* `for_outputs` compiles a finite bank to assignments with a common scratch size and
  time bound. It preserves memory and registers outside the scratch and destination banks.
-/

public section

namespace Cslib.WordRAM.LayoutExpression.Assignments


variable {n m R : ℕ}

private def ticks : {k : ℕ} → (Fin k → Expr n) → ℕ
  | 0, _ => 1
  | k + 1, e => (e 0).time + 1 + ticks (k := k) (e ∘ Fin.succ)

private def code (src : Fin n → Fin R) (tmp : Fin m → Fin R) (idle : Fin R) :
    {k : ℕ} → (e : Fin k → Expr n) → (∀ i, (e i).cells ≤ m) → (Fin k → Fin R) → Code .exact R
  | 0, _, _, _ => .op (.copy idle idle)
  | k + 1, e, room, dst =>
    let scratch := tmp ∘ Fin.castLE (room 0)
    .seq (.seq ((e 0).compile src scratch) (.op (.copy (dst 0) (scratch (e 0).result))))
      (code src tmp idle (k := k) (e ∘ Fin.succ) (fun i => room i.succ) (dst ∘ Fin.succ))

private theorem run {w k : ℕ} (env : Fin n → ℕ) (src : Fin n → Fin R)
    (tmp : Fin m → Fin R) (inject : Function.Injective tmp) (idle : Fin R)
    (e : Fin k → Expr n) (room : ∀ i, (e i).cells ≤ m) (dst : Fin k → Fin R)
    (distinct : Function.Injective dst) (safe : ∀ i j, tmp i ≠ src j)
    (aside : ∀ i j, tmp i ≠ dst j) (out : ∀ i j, dst i ≠ src j) (x : Data R)
    (inputs : ∀ i, x.regs (src i) = env i) (fits : ∀ i, Fits w ((e i).peak env)) :
    ∃ y, ExecWithin w (code src tmp idle e room dst) x y (ticks e) ∧ y.mem = x.mem ∧
      (∀ i, y.regs (dst i) = (e i).eval env) ∧
      ∀ a, (∀ i, tmp i ≠ a) → (∀ j, dst j ≠ a) → y.regs a = x.regs a := by
  induction k generalizing x with
  | zero =>
    exact ⟨x, ExecWithin.copy_self, rfl, (fun i => Fin.elim0 i), fun _ _ _ => rfl⟩
  | succ k ih =>
    let scratch := tmp ∘ Fin.castLE (room 0)
    have inj : Function.Injective scratch := fun _ _ eq =>
      Fin.ext (congrArg (fun t : Fin m => t.val) (inject eq))
    obtain ⟨y, first, value, same, keep⟩ := (e 0).compile_exec env src scratch inj
      (fun i _ => safe _ i) x inputs (fits 0)
    let z := y.set (dst 0) (y.regs (scratch (e 0).result))
    have copied : ExecWithin (B := .exact) w (.op (.copy (dst 0) (scratch (e 0).result))) y z 1 :=
      ExecWithin.copy
    have reads (i) : z.regs (src i) = env i := (Function.update_of_ne (out 0 i).symm ..).trans
      ((keep _ (fun _ => safe _ i)).trans (inputs i))
    obtain ⟨u, rest, mem, vals, frame⟩ := ih (e ∘ Fin.succ) (fun i => room i.succ)
      (dst ∘ Fin.succ) (distinct.comp (Fin.succ_injective k)) (fun i j => aside i j.succ)
      (fun i j => out i.succ j) z reads (fun i => fits i.succ)
    have saved : u.regs (dst 0) = z.regs (dst 0) :=
      frame _ (fun i => aside i 0) (fun j eq => Fin.succ_ne_zero j (distinct eq))
    refine ⟨u, (first.seq copied).seq rest, mem.trans same, ?_, ?_⟩
    · exact Fin.cases (saved.trans ((Function.update_self ..).trans value)) vals
    · intro a free untouched
      exact (frame _ free (fun j => untouched j.succ)).trans
        ((Function.update_of_ne (untouched 0).symm ..).trans (keep _ (fun _ => free _)))

/-- A fixed native bank writer tests the live input registers and requires only fitting outputs. -/
theorem for_outputs {α : Type*} {k : ℕ} (env : α → Fin n → ℕ) (f : α → Fin k → ℕ)
    (forms : Bank env f) :
    ∃ (size time : ℕ),
      ∀ {R} (src : Fin n → Fin R) (tmp : Fin size → Fin R) (dst : Fin k → Fin R) (_idle : Fin R),
        ∃ p : Code .exact R, ∀ a (x : Data R) w, Function.Injective tmp → Function.Injective dst →
          (∀ i j, tmp i ≠ src j) → (∀ i j, tmp i ≠ dst j) → (∀ i j, dst i ≠ src j) →
          (∀ i, x.regs (src i) = env a i) → (∀ i, Fits w (f a i)) →
          ∃ y, ExecWithin w p x y time ∧ y.mem = x.mem ∧ (∀ i, y.regs (dst i) = f a i) ∧
            ∀ s, (∀ i, tmp i ≠ s) → (∀ j, dst j ≠ s) → y.regs s = x.regs s := by
  classical
  choose e correct using forms
  let bank (mask : Fin n → Bool) (i : Fin k) := (e i).specialize mask
  let m := Finset.univ.sup (fun mask => Finset.univ.sup (fun i => (bank mask i).cells))
  let time := Finset.univ.sup (fun mask => ticks (bank mask))
  have room (mask i) : (bank mask i).cells ≤ m :=
    (Finset.le_sup (f := fun j => (bank mask j).cells) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun b => Finset.univ.sup (fun j => (bank b j).cells))
        (Finset.mem_univ mask))
  refine ⟨m + 1, 1 + (time + 2 * n), ?_⟩
  intro R src tmp dst idle
  let zero := tmp 0
  let scratch := tmp ∘ Fin.succ
  let kernel mask := code src scratch idle (bank mask) (room mask) dst
  refine ⟨.seq (.op (.const zero 0)) (dispatch zero src kernel), ?_⟩
  intro a x w inject distinct safe aside out inputs fits
  let mask (i) := decide (env a i = 0)
  have matchesInput (i) : mask i = true ↔ env a i = 0 := decide_eq_true_iff
  let z := x.set zero 0
  have zreads (i) : z.regs (src i) = env a i :=
    (Function.update_of_ne (safe 0 i).symm ..).trans (inputs i)
  have value (i) := Expr.specialize_spec matchesInput (e i)
  have cap (i) : Fits w ((bank mask i).peak (env a)) := by
    rw [show (bank mask i).peak (env a) = f a i from (value i).2.trans (correct i a)]
    exact fits i
  obtain ⟨y, go, mem, vals, frame⟩ := run (env a) src scratch
    (inject.comp (Fin.succ_injective m)) idle (bank mask) (room mask) dst distinct
    (fun i => safe i.succ) (fun i => aside i.succ) out z zreads cap
  have charge := Finset.le_sup (f := fun b => ticks (bank b)) (Finset.mem_univ mask)
  have selected := dispatch_exec zero src kernel mask (x := z) (Function.update_self ..)
    (fun i => by rw [zreads]; exact matchesInput i) (go.mono charge)
  have init : ExecWithin (B := .exact) w (.op (.const zero 0)) x z 1 :=
    ExecWithin.const (Nat.two_pow_pos _)
  exact ⟨y, init.seq selected, mem, fun i => (vals i).trans ((value i).1.trans (correct i a)),
    fun i free untouched => (frame i (fun j => free j.succ) untouched).trans
      (Function.update_of_ne (free 0).symm ..)⟩

end Cslib.WordRAM.LayoutExpression.Assignments
