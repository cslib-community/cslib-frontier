/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Meromorphic order from norm bounds

## Main results

`meromorphicOrderAt_eq_neg_of_norm_bounds` determines the order at `z` from bounds on
the norm after multiplication by a power of the displacement from `z`. It suffices to
check the bounds along a single approach to `z`.
-/

public section

open Filter
open scoped Topology

namespace Cslib.ForMathlib.Complex

/-- If multiplying a meromorphic function by the `n`th power of the displacement
from `z` keeps its norm bounded above and away from zero along a nontrivial filter
approaching `z` through other points, the order at `z` is `-n`. -/
theorem meromorphicOrderAt_eq_neg_of_norm_bounds {ι : Type*} {f : Filter ι} [f.NeBot]
    {F : ℂ → ℂ} {z : ℂ} {g : ι → ℂ} {n : ℕ} {c C : ℝ}
    (hF : MeromorphicAt F z) (hg : Tendsto g f (𝓝[≠] z)) (hc : 0 < c)
    (h : ∀ᶠ x in f, c ≤ ‖(g x - z) ^ n * F (g x)‖ ∧ ‖(g x - z) ^ n * F (g x)‖ ≤ C) :
    meromorphicOrderAt F z = ↑(-(n : ℤ)) := by
  let P : ℂ → ℂ := (· - z) ^ n
  have ho : meromorphicOrderAt (P * F) z = 0 := by
    rcases lt_trichotomy (meromorphicOrderAt (P * F) z) 0 with hn | h0 | hp
    · have ht := (tendsto_norm_atTop_iff_cobounded.mpr
        (tendsto_cobounded_of_meromorphicOrderAt_neg hn)).comp hg
      obtain ⟨x, hx, hx'⟩ := ((ht.eventually (eventually_gt_atTop C)).and h).exists
      exact (hx.not_ge hx'.2).elim
    · exact h0
    · have ht := ((tendsto_zero_of_meromorphicOrderAt_pos hp).comp hg).norm
      have hle := ge_of_tendsto ht (h.mono fun _ hx => hx.1)
      exact (hc.not_ge (by simpa using hle)).elim
  rw [meromorphicOrderAt_mul (show MeromorphicAt P z by unfold P; fun_prop) hF,
    show meromorphicOrderAt P z = n from meromorphicOrderAt_pow_id_sub_const] at ho
  cases hx : meromorphicOrderAt F z with
  | top => simp [hx] at ho
  | coe k =>
    rw [hx, ← WithTop.coe_natCast, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_eq_coe] at ho
    exact congrArg (fun j : ℤ => (j : WithTop ℤ)) (show k = -(n : ℤ) by omega)

end Cslib.ForMathlib.Complex
