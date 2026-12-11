/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Option

/-!
# Comparing Optional Distributions

Extensionality for `PMF (Option α)` via the successful outcomes `some a`.

## Main results

* `Cslib.Probability.PMF.ext_of_apply_some`: optional distributions agreeing on every `some a`
  are equal.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Two optional distributions agreeing on every `some a` are equal. -/
theorem ext_of_apply_some {α : Type*} {p q : PMF (Option α)}
    (h : ∀ a, p (some a) = q (some a)) : p = q := by
  have hp1 : p none + ∑' a, p (some a) = 1 := by
    rw [← tsum_option_eq p, p.tsum_coe]
  have hq1 : q none + ∑' a, q (some a) = 1 := by
    rw [← tsum_option_eq q, q.tsum_coe]
  have hsum : (∑' a, p (some a)) = ∑' a, q (some a) := tsum_congr h
  have hne : (∑' a, q (some a)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_add_self.trans_eq hp1)
  have hnone : p none = q none :=
    (ENNReal.add_left_inj hne).mp <| by
      calc p none + ∑' a, q (some a) = p none + ∑' a, p (some a) := by rw [hsum]
        _ = 1 := hp1
        _ = q none + ∑' a, q (some a) := hq1.symm
  ext r
  rcases r with _ | a
  · exact hnone
  · exact h a

end Cslib.Probability.PMF
