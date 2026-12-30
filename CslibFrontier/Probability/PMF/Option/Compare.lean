/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Ext

/-!
# Comparing Optional Distributions

Extensionality for `PMF (Option α)` via the successful outcomes `some a`.

## Main results

* `Cslib.Probability.PMF.ext_of_apply_some`: optional distributions agreeing on every `some a`
  are equal.
* `Cslib.Probability.PMF.eq_of_le_of_none_eq_zero`: an optional distribution dominating a
  zero-`none` distribution on every `some a` equals it.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Two optional distributions agreeing on every `some a` are equal. -/
theorem ext_of_apply_some {α : Type*} {p q : PMF (Option α)}
    (h : ∀ a, p (some a) = q (some a)) : p = q :=
  ext_of_forall_ne none fun
    | none, hn => absurd rfl hn
    | some a, _ => h a

/-- If `p : PMF (Option α)` puts zero mass on `none` and is pointwise dominated by `q` on every
`some a`, then `q = p`. -/
theorem eq_of_le_of_none_eq_zero {α : Type*} {p q : PMF (Option α)}
    (hnone : p none = 0) (hle : ∀ a, p (some a) ≤ q (some a)) : q = p := by
  classical
  have hsum : ∀ d : PMF (Option α), d none + ∑' a, d (some a) = 1 := fun d => by
    have h0 := tsum_eq_add_tsum_ite (f := fun x : Option α => d x) none
    have hsome : (∑' a : α, d (some a)) = ∑' x : Option α, if x = none then 0 else d x := by
      simpa only [Option.some_ne_none, ↓reduceIte] using
        (Option.some_injective α).tsum_eq (f := fun x : Option α => if x = none then 0 else d x)
          fun x hx => by
            cases x with
            | none => simp at hx
            | some a => exact ⟨a, rfl⟩
    exact (congrArg (d none + ·) (hsome.trans (tsum_congr fun x => by cases x <;> simp))).trans
      (h0.symm.trans d.tsum_coe)
  have hp : ∑' a, p (some a) = 1 := by simpa only [hnone, zero_add] using hsum p
  have hq : ∑' a, q (some a) ≤ ∑' a, p (some a) :=
    (le_add_self.trans_eq (hsum q)).trans_eq hp.symm
  refine ext_of_apply_some fun a => le_antisymm ?_ (hle a)
  let rest (d : PMF (Option α)) : ℝ≥0∞ := ∑' x, if x = a then 0 else d (some x)
  have hsplit : ∀ d : PMF (Option α), ∑' x, d (some x) = d (some a) + rest d := fun d =>
    tsum_eq_add_tsum_ite a
  have hrest_le : rest p ≤ rest q := tsum_le_tsum fun x => by
    split_ifs <;> first | exact le_rfl | exact hle x
  have hrest_ne_top : rest p ≠ ⊤ := by
    have hle1 : rest p ≤ ∑' x, p (some x) := tsum_le_tsum fun x => by
      split_ifs <;> simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle1.trans_eq hp)
  have hadd : q (some a) + rest p ≤ p (some a) + rest p :=
    (add_le_add le_rfl hrest_le).trans
      ((hsplit q).symm.le.trans (hq.trans_eq (hsplit p)))
  exact (ENNReal.add_le_add_iff_right hrest_ne_top).mp hadd

end Cslib.Probability.PMF
