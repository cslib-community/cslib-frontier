/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.AccProg
import CslibFrontier.Tactic.CircuitBound

/-!
# The size of the program of low degree

The sizes of the codes of formulas (`Interpreter.size_quote`, …, `Interpreter.size_app`) and of
lists of trees (`Interpreter.size_listT`, `Interpreter.size_listT_le`,
`Interpreter.size_listT_map_le`, `Interpreter.size_listT_le_mul`). The program `Interpreter.accF`
has size linear in its parameters (`Interpreter.size_accF`).

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], module `Nc.Acc.Main`.

## Main results

* `Interpreter.size_accF`.
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Interpreter

open Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

section Size

theorem size_quote (c : Tree) : (Fm.quote c).code.size = c.size + 2 := by
  simp only [Fm.code, Tree.size, size_num]; ring

theorem size_id : Fm.id.code.size = 5 := by
  simp only [Fm.code, Tree.size, size_num]

theorem size_hd (a : Fm) : (Fm.hd a).code.size = a.code.size + 6 := by
  simp only [Fm.code, Tree.size, size_num]; ring

theorem size_tl (a : Fm) : (Fm.tl a).code.size = a.code.size + 8 := by
  simp only [Fm.code, Tree.size, size_num]; ring

theorem size_cons (a b : Fm) : (Fm.cons a b).code.size = a.code.size + b.code.size + 11 := by
  simp only [Fm.code, Tree.size, size_num]; ring

theorem size_ite (a b c : Fm) : (Fm.ite a b c).code.size = a.code.size + b.code.size +
    c.code.size + 14 := by
  simp only [Fm.code, Tree.size, size_num]; ring

theorem size_run (a b : Fm) : (Fm.run a b).code.size = a.code.size + b.code.size + 15 := by
  simp only [Fm.code, Tree.size, size_num]; ring

theorem size_guess : Fm.guess.code.size = 17 := by
  simp only [Fm.code, Tree.size, size_num]

theorem size_mul (a : Fm) : (Fm.mul a).code.size = a.code.size + 22 := by
  simp only [Fm.code, Tree.size, size_num]; ring

theorem size_app (p : Tree) (e : Fm) : (app p e).code.size = p.size + e.code.size + 17 := by
  rw [app, size_run, size_quote]; ring

theorem size_lett (e b : Fm) : (lett e b).code.size = b.code.size + e.code.size + 17 := by
  rw [lett, size_run, size_quote]; ring

attribute [circuit_simps]
  size_quote size_id size_hd size_tl size_cons size_ite size_run size_guess size_mul
  size_app size_lett

attribute [circuit_bound] Tree.size_ofBits size_num

/-- The size of a list of trees. -/
theorem size_listT (l : List Tree) : (listT l).size = (l.map fun t => t.size + 1).sum + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [listT, Tree.size, ih, List.map_cons, List.sum_cons]; omega

/-- A list of at most `X` trees of size at most `s` has size at most `X * (s + 1) + 1`. -/
theorem size_listT_le {l : List Tree} {s X : ℕ} (hl : l.length ≤ X)
    (h : ∀ t ∈ l, t.size ≤ s) : (listT l).size ≤ X * (s + 1) + 1 := by
  circuit_bound [size_listT]

/-- A mapped list of trees whose elements have size at most `s` has size at most
`l.length * (s + 1) + 1`. -/
@[circuit_bound] theorem size_listT_map_le {α : Type*} {l : List α} {f : α → Tree} {s : ℕ}
    (h : ∀ a ∈ l, (f a).size ≤ s) : (listT (l.map f)).size ≤ l.length * (s + 1) + 1 := by
  simpa using size_listT_le (l := l.map f) le_rfl (by simpa using h)

/-- At most `X` trees of size at most `a * u` make a list of size at most `(a + 2) * (X * u)`. -/
theorem size_listT_le_mul {l : List Tree} {X a u : ℕ} (hX : 1 ≤ X) (hu : 1 ≤ u)
    (hl : l.length ≤ X) (h : ∀ t ∈ l, t.size ≤ a * u) : (listT l).size ≤ (a + 2) * (X * u) := by
  have h1 := size_listT_le hl h
  have h2 : X ≤ X * u := Nat.le_mul_of_pos_right X hu
  nlinarith

private theorem size_gwd (M : ℕ) : (gwd M).code.size = 50 * M + 3 := by
  induction M with
  | zero => simp [gwd, size_quote, Tree.size]
  | succ M ih => simp only [circuit_simps, gwd, ih, one, Tree.size]; omega

private theorem size_walkF (m : ℕ) : (walkF m).code.size = (stepW.code.size + 17) * m + 5 := by
  induction m with
  | zero => simp [walkF, size_id]
  | succ m ih => rw [walkF, size_lett, ih]; ring

private theorem size_pairsF (m : ℕ) (l : Fm) : (pairsF m l).code.size = l.code.size +
    (2 * pairB.code.size + 30) * m := by
  induction m generalizing l with
  | zero => simp [pairsF]
  | succ m ih => rw [pairsF, ih, size_app, size_cons, size_quote]; ring

/-- The size of the program. -/
theorem size_accF : ∃ c : ℕ, ∀ (M m d : ℕ) (out : List Bool), out.length = M →
    (accF M m d out).code.size ≤ c * (M + m + 1) + 2 * d := by
  obtain ⟨c1, hc1⟩ : ∃ n, n = stepW.code.size := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ n, n = leafB.code.size := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ n, n = intB.code.size := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ n, n = pairB.code.size := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ n, n = (wordB lt0 lt1).code.size := ⟨_, rfl⟩
  obtain ⟨c6, hc6⟩ : ∃ n, n = lt2.size := ⟨_, rfl⟩
  obtain ⟨c7, hc7⟩ : ∃ n, n = (ofBits [true, false]).size := ⟨_, rfl⟩
  obtain ⟨c8, hc8⟩ : ∃ n, n = Fm.fail.code.size := ⟨_, rfl⟩
  have hloop : ∀ M m, (loopF M m).code.size ≤ 200 * M + (c1 + 17) * m + (c2 + c3 + c8 + 500) := by
    intro M m
    circuit_bound [loopF, leafF, intF, size_gwd, size_walkF, Tree.size, ← hc1, ← hc2, ← hc3, ← hc8]
  refine ⟨2 * (200 + c1 + 17 + c2 + c3 + c8 + 500) + (2 * c4 + 30) + 2 * c5 + c6 + c7 + 500,
      fun M m d out ho => ?_⟩
  circuit_bound [accF, treeF, size_pairsF, ← hc4, ← hc5, ← hc6, ← hc7, ho, List.map_cons,
    List.map_nil, listT, Tree.size]

end Size

end Cslib.Circuits.Arithmetic.Separation.Interpreter
