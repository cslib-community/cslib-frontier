/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.Chain

/-!
# Reading a matroid exchange path from a BFS predecessor array

The added sink has index one, the source has index zero, and an original vertex `i` has
index `i + 2`. The subroutine follows the predecessor words backwards from the sink.
It writes only original vertex labels to a contiguous array, in the order in which
they are visited. The bitmap augmentation can scan that array in the same order.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM

private abbrev base : Fin 6 := 0
private abbrev out : Fin 6 := 1
private abbrev one : Fin 6 := 2
private abbrev two : Fin 6 := 3
private abbrev cur : Fin 6 := 4

local macro "readSink" : term =>
  `((let base : Fin 6 := 0
   let one : Fin 6 := 2
   let two : Fin 6 := 3
   let cur : Fin 6 := 4
   let tmp : Fin 6 := 5
   ram[ one ← #1; two ← #2; tmp ← base + one; cur ← *tmp ] : Code .standard 6))

local macro "emitVertex" : term =>
  `((let base : Fin 6 := 0
   let out : Fin 6 := 1
   let one : Fin 6 := 2
   let two : Fin 6 := 3
   let cur : Fin 6 := 4
   let tmp : Fin 6 := 5
   ram[ tmp ← cur - two; *out ← tmp; out ← out + one; tmp ← base + cur; cur ← *tmp ] :
     Code .standard 6))

/-- Read predecessors starting at the sink and emit unshifted original vertices.
Registers zero and one supply the predecessor base and the output cursor respectively. -/
@[expose] def traceback : Code .standard 6 := .seq readSink (.loop (.lt 2 4) emitVertex)

private def labels {n : ℕ} (p : List (Fin n)) : List ℕ := p.map (fun i => i.val + 2) ++ [0]

private def first {n : ℕ} (p : List (Fin n)) : ℕ := (labels p).headD 0

private theorem splitChain {n : ℕ} {i : Fin n} {p : List (Fin n)} {ρ : ℕ → ℕ}
    (h : (labels (i :: p)).IsChain (fun a b => ρ a = b)) :
    ρ (i.val + 2) = first p ∧ (labels p).IsChain (fun a b => ρ a = b) := by
  cases p <;> simpa [labels, first] using h

private theorem next_exec {w : ℕ} (b a j parent : ℕ) (x : Data 6)
    (hb : x.regs base = b) (ho : x.regs out = a) (h₁ : x.regs one = 1)
    (h₂ : x.regs two = 2) (hc : x.regs cur = j + 2) (hr : x.mem (b + (j + 2)) = parent)
    (hf : Fits w (b + (j + 2))) (ha : Fits w (a + 1)) (hsep : b + (j + 2) ≠ a) :
    ∃ y, Exec w emitVertex x y 5 ∧ y.regs base = b ∧ y.regs out = a + 1 ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs cur = parent ∧
      y.mem = Function.update x.mem a j := by
  have hj : Fits w j := hf.of_le (by omega)
  wram_exec [hb, ho, h₁, h₂, hc, hf, ha, hsep, hr, hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hb, ho, h₁, h₂, hc, hsep, hr]

private theorem loop_exec {n w : ℕ} (b : ℕ) (ρ : ℕ → ℕ) (p : List (Fin n))
    (hchain : (labels p).IsChain (fun a b => ρ a = b)) (x : Data 6)
    (hb : x.regs base = b) (h₁ : x.regs one = 1) (h₂ : x.regs two = 2)
    (hc : x.regs cur = first p) (hread : ∀ v < n + 2, x.mem (b + v) = ρ v)
    (hfit : Fits w (b + n + 2)) (hout : Fits w (x.regs out + p.length))
    (hsep : b + n + 2 ≤ x.regs out) :
    ∃ y, Exec w (.loop (.lt one cur) emitVertex) x y (7 * p.length + 2) ∧
      Block.HoldsList (x.regs out) (p.map Fin.val) y.mem ∧
      y.regs out = x.regs out + p.length ∧
      ∀ k, k < x.regs out ∨ x.regs out + p.length ≤ k → y.mem k = x.mem k := by
  induction p generalizing x with
  | nil =>
    have hstop : ¬(Cond.lt one cur).Holds x := by
      change ¬x.regs one < x.regs cur
      simp [hc, h₁, first, labels]
    exact ⟨x, Exec.loop_exit hstop, Block.holdsList_nil _ _, by simp, fun _ _ => rfl⟩
  | cons i p ih =>
    obtain ⟨hnext, hrest⟩ := splitChain hchain
    have hi := i.isLt
    have hcur : x.regs cur = i.val + 2 := hc
    have hgo : (Cond.lt one cur).Holds x := by
      change x.regs one < x.regs cur
      omega
    have hw : Fits w (x.regs out + 1) := hout.of_le (by simp)
    have hpos : Fits w (b + (i.val + 2)) := hfit.of_le (by omega)
    obtain ⟨a, ha, hab, hao, ha₁, ha₂, hac, ham⟩ :=
      next_exec b (x.regs out) i.val _ x hb rfl h₁ h₂ hcur (hread _ (by omega)) hpos hw
        (by omega)
    have read' (v) (hv : v < n + 2) : a.mem (b + v) = ρ v := by
      rw [ham, Function.update_of_ne (by omega)]
      exact hread _ hv
    obtain ⟨y, hy, htail, hcursor, hframe⟩ := ih hrest a hab ha₁ ha₂ (hac.trans hnext) read'
      (hout.of_le (by rw [hao, List.length_cons]; omega)) (by omega)
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · rw [show 7 * (i :: p).length + 2 = 5 + (7 * p.length + 2) + 2 by
        rw [List.length_cons, Nat.mul_succ]; omega]
      exact Exec.loop_iter hgo ha hy
    · apply Block.holdsList_cons_iff.mpr
      constructor
      · rw [hframe _ (Or.inl (by omega)), ham, Function.update_self]
      · simpa only [hao] using htail
    · rw [hcursor, hao, List.length_cons]
      omega
    · intro k hk
      rw [List.length_cons] at hk
      rw [hframe _ (by rw [hao]; omega), ham, Function.update_of_ne (by omega)]

/-- Materialize the internal vertices of a sink-to-source predecessor chain in their
backwards traversal order. The machine reads its first predecessor from the sink's own
array entry and writes no sentinel. Memory outside the emitted array is preserved. -/
theorem traceback_exec {n w : ℕ} (p : List (Fin n)) (x : Data 6)
    (hc : (1 :: (p.map (fun i => i.val + 2) ++ [0])).IsChain
      (fun a b => x.mem (x.regs 0 + a) = b))
    (hout : Fits w (x.regs 1 + p.length))
    (hsep : x.regs 0 + n + 2 ≤ x.regs 1) :
    ∃ y, Exec w traceback x y (7 * p.length + 6) ∧
      Block.HoldsList (x.regs 1) (p.map Fin.val) y.mem ∧
      y.regs 1 = x.regs 1 + p.length ∧ y.regs 2 = 1 ∧
      ∀ k, k < x.regs 1 ∨ x.regs 1 + p.length ≤ k → y.mem k = x.mem k := by
  let ρ := fun j => x.mem (x.regs 0 + j)
  have hstart : ρ 1 = first p ∧ (labels p).IsChain (fun a b => ρ a = b) := by
    cases p <;> simpa [first, labels, ρ] using hc
  have hfit : Fits w (x.regs 0 + n + 2) := hout.of_le (by omega)
  have h₁ : Fits w 1 := hfit.of_le (by omega)
  have h₂ : Fits w 2 := hfit.of_le (by omega)
  have ha : Fits w (x.regs base + 1) := hfit.of_le (by change _ ≤ x.regs base + n + 2; omega)
  have hp : ∃ y, Exec w readSink x y 4 ∧ y.regs base = x.regs base ∧
      y.regs out = x.regs out ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
      y.regs cur = ρ 1 ∧ y.mem = x.mem := by
    wram_exec [h₁, h₂, ha]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [ρ]
  obtain ⟨y, hy, hyb, hyo, hy₁, hy₂, hyc, hym⟩ := hp
  obtain ⟨z, hz, hwords, hcursor, hframe⟩ :=
    loop_exec (x.regs base) ρ p hstart.2 y hyb hy₁ hy₂ (hyc.trans hstart.1)
      (fun v _ => congrFun hym _) hfit (hyo ▸ hout) (hyo ▸ hsep)
  refine ⟨z, ?_, hyo ▸ hwords, hcursor.trans (congrArg (· + p.length) hyo),
    (hz.regs_eq (i := 2) (by decide)).trans hy₁, ?_⟩
  · rw [show 7 * p.length + 6 = 4 + (7 * p.length + 2) by omega]
    exact Exec.seq hy hz
  · intro k hk
    exact (hframe _ (hyo ▸ hk)).trans (congrFun hym k)

end Cslib.Algorithms.WordRAM.MatroidIntersection
