/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Modes of discrete distributions

Every probability mass function has a mode, even on an infinite type.
-/

public section

namespace Cslib.Probability.PMF

/-- Some outcome in the support has maximum mass. Above any positive mass threshold
there are only finitely many candidates. -/
theorem exists_mode {α : Type*} (p : PMF α) : ∃ a ∈ p.support, ∀ b, p b ≤ p a := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  have hx' : 0 < p x := pos_of_ne_zero hx
  have h := (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top p.tsum_coe_ne_top).eventually
    (gt_mem_nhds hx')
  have hs : {a | p x ≤ p a}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using h
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image _ p hs ⟨x, le_refl (p x)⟩
  refine ⟨a, (hx'.trans_le ha).ne', fun b => ?_⟩
  rcases le_total (p x) (p b) with hb | hb
  · exact hmax b hb
  · exact hb.trans ha

end Cslib.Probability.PMF
