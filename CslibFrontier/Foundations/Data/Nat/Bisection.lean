/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log

/-!
# A change of truth value by bisection

Given a decidable predicate holding at the left endpoint and failing at the right,
find adjacent positions with that property. Monotonicity is unnecessary because every
bisection retains a bracket. The result need not be the first such change.

For example, take `p i := S i ≤ x` for a sequence of prefix sums. The returned position
`i` identifies a block with `S i ≤ x < S (i + 1)`, even when some blocks are empty.

## Main definitions

* `Nat.bisectAux` takes a budget of midpoint tests.
* `Nat.bisect` supplies the base-two ceiling logarithm of the bracket width.

## Main results

* `Nat.bisectAux_spec` proves correctness for any budget covering the width.
* `Nat.bisect_spec` gives the adjacent positions inside the original interval.
-/

public section

namespace Nat

variable (p : ℕ → Prop) [DecidablePred p]

/-- Keep a half-interval whose left endpoint passes the test and whose right endpoint fails.
Return the left endpoint when out of fuel or when no interior points remain. -/
@[expose] def bisectAux : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if p ((lo + hi) / 2) then bisectAux fuel ((lo + hi) / 2) hi
    else bisectAux fuel lo ((lo + hi) / 2)

/-- A bracket of width at most `2 ^ fuel` suffices to locate a change. -/
theorem bisectAux_spec (fuel lo hi : ℕ) (hlt : lo < hi) (hwidth : hi - lo ≤ 2 ^ fuel)
    (hl : p lo) (hh : ¬p hi) :
    let i := bisectAux p fuel lo hi
    lo ≤ i ∧ i < hi ∧ p i ∧ ¬p (i + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    obtain rfl : hi = lo + 1 := by simp at hwidth; omega
    exact ⟨le_rfl, Nat.lt_succ_self _, hl, hh⟩
  | succ fuel ih =>
    rw [Nat.pow_succ] at hwidth
    rw [bisectAux]
    split_ifs with h hp
    · obtain rfl : hi = lo + 1 := by omega
      exact ⟨le_rfl, Nat.lt_succ_self _, hl, hh⟩
    · obtain ⟨hlo, hrest⟩ := ih _ _ (by omega) (by omega) hp hh
      exact ⟨by omega, hrest⟩
    · obtain ⟨hlo, hhi, hrest⟩ := ih _ _ (by omega) (by omega) hl hp
      exact ⟨hlo, by omega, hrest⟩

/-- Search with at most `⌈log₂ (hi - lo)⌉` midpoint tests. -/
@[expose] def bisect (lo hi : ℕ) : ℕ := bisectAux p (clog 2 (hi - lo)) lo hi

/-- Bisection returns the left index of an adjacent true-false pair within the bracket. -/
theorem bisect_spec (lo hi : ℕ) (hlt : lo < hi) (hl : p lo) (hh : ¬p hi) :
    let i := bisect p lo hi
    lo ≤ i ∧ i < hi ∧ p i ∧ ¬p (i + 1) :=
  bisectAux_spec p _ _ _ hlt (le_pow_clog (by decide) _) hl hh

-- The predicate need not be monotone. This bracket has changes at 0 and 2.
private example : bisect (fun i => i % 2 = 0) 0 3 = 0 := by decide

end Nat
