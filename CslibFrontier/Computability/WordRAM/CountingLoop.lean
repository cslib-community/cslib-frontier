/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Tactic.UpdateSimp

/-!
# Constant-cost counting loops

An indexed semantic invariant describes the state after each completed iteration. The native
counter increases by exactly one, and the limit register keeps the fixed endpoint. The rule
derives the counter bounds, decreasing rank and final index from these facts; clients still
prove execution of the actual body, including its word fits and memory semantics.

## Main results

* `ExecWithin.loop_count`: count from the current index to `N` with a body allowance `T`,
  charging `(N - index) * (T + 2) + 2`, including both loop-control instructions per iteration
  and the final test/exit. No one-past-end word-fit premise is required.
* `ExecWithin.loop_check_all` checks every visited index and retains the fixed invariant.
* `prefix_write_step`: advance a written-prefix and outside-prefix memory invariant across a
  single store at `d + j`.

This is an original specialization of `ExecWithin.loop_invariant`.
-/

public section

namespace Cslib.WordRAM

/-- Execute a native counting loop with an indexed semantic invariant. The invariant supplies
the unchanged limit register. Each body execution advances the counter by exactly one and
establishes the next semantic state. The bound excludes setup and the final program halt. -/
theorem ExecWithin.loop_count {B : Basis} {r w N T : ℕ} {index limit : Fin r}
    {body : Code B r} (P : ℕ → Data r → Prop)
    (hlimit : ∀ y, P (y.regs index) y → y.regs limit = N)
    (hbody : ∀ y, P (y.regs index) y → y.regs index < N →
      ∃ z, ExecWithin w body y z T ∧ P (y.regs index + 1) z ∧
        z.regs index = y.regs index + 1)
    {x : Data r} (hle : x.regs index ≤ N) (hx : P (x.regs index) x) :
    ∃ y, ExecWithin w (.loop (.lt index limit) body) x y
      ((N - x.regs index) * (T + 2) + 2) ∧ P N y ∧ y.regs index = N := by
  let I (y : Data r) := y.regs index ≤ N ∧ P (y.regs index) y
  obtain ⟨y, hy, hI, hstop⟩ := loop_invariant
    (cond := .lt index limit) (body := body) I (fun y => N - y.regs index) (by
    intro s hs hc
    have hlt : s.regs index < N := by
      simpa only [Cond.holds_lt, hlimit s hs.2] using hc
    obtain ⟨t, ht, hp, hi⟩ := hbody s hs.2 hlt
    refine ⟨t, ht, ⟨by omega, ?_⟩, by omega⟩
    simpa only [hi] using hp) ⟨hle, hx⟩
  have hend : y.regs index = N := by
    have := hI.1
    simp only [Cond.holds_lt, hlimit y hI.2] at hstop
    omega
  exact ⟨y, hy, hend ▸ hI.2, hend⟩

/-- A scan starts with an accepting verdict and clears it on a failed test. Each iteration
restores memory, so the verdict checks every visited index against the original memory. -/
theorem ExecWithin.loop_check_all {B : Basis} {r w count ticks : ℕ} {index limit verdict : Fin r}
    {body : Code B r} (fixed : Data r → Prop)
    (test : (ℕ → ℕ) → ℕ → Prop) [∀ m i, Decidable (test m i)]
    (x : Data r) (init : fixed x) (start : x.regs index = 0) (accept : x.regs verdict = 1)
    (size : ∀ s, fixed s → s.regs limit = count)
    (keep : ∀ {s t}, fixed s → ExecWithin w body s t ticks → fixed t)
    (advance : ∀ s, fixed s → s.regs index < count →
      ∃ t, ExecWithin w body s t ticks ∧ t.mem = s.mem ∧ t.regs index = s.regs index + 1 ∧
        t.regs verdict = if test s.mem (s.regs index)
          then s.regs verdict else 0) :
    ∃ y, ExecWithin w (.loop (.lt index limit) body) x y ((ticks + 2) * count + 2) ∧
      fixed y ∧ y.mem = x.mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ ∀ i < count, test x.mem i) := by
  let P (j : ℕ) (y : Data r) := fixed y ∧ y.mem = x.mem ∧ y.regs verdict ≤ 1 ∧
    (y.regs verdict = 1 ↔ ∀ k < j, test x.mem k)
  obtain ⟨y, run, post, _⟩ := ExecWithin.loop_count
    (index := index) (limit := limit) (body := body) (x := x) (T := ticks)
    P (fun s h => size s h.1) (by
      rintro s ⟨hs, hmem, bound, checked⟩ hi
      obtain ⟨t, ht, htm, inc, result⟩ := advance s hs hi
      rw [hmem] at result
      refine ⟨t, ht, ⟨keep hs ht, htm.trans hmem, ?_, ?_⟩, inc⟩
      · rw [result]
        split_ifs
        · exact bound
        · exact Nat.zero_le _
      · rw [result, Nat.forall_lt_succ_right]
        split_ifs with bit <;> simp [bit, checked])
    (by simp [start]) ⟨init, rfl, accept.le, by simp [start, accept]⟩
  rw [start, Nat.sub_zero, Nat.mul_comm count] at run
  exact ⟨y, run, post⟩

/-- Advance a loop's written-prefix and outside-prefix memory invariants across a single store
at `d + j`. -/
theorem prefix_write_step {α : Type*} {m₀ m z : ℕ → α} {d j : ℕ} {e : ℕ → α}
    (hm : ∀ i < j, m (d + i) = e i)
    (hf : ∀ a, ¬(d ≤ a ∧ a < d + j) → m a = m₀ a)
    (hz : z = Function.update m (d + j) (e j)) :
    (∀ i < j + 1, z (d + i) = e i) ∧
      ∀ a, ¬(d ≤ a ∧ a < d + (j + 1)) → z a = m₀ a := by
  subst hz
  refine ⟨fun i hi => ?_, fun a ha => ?_⟩
  · by_cases hij : i = j
    · subst hij
      exact Function.update_self _ _ _
    · update_simp using hm i (by omega)
  · update_simp using hf a (by omega)

end Cslib.WordRAM
