/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF

/-!
# Discrete Distributions on `Subsingleton` Types

A probability mass function on a `Subsingleton` type has a single possible outcome, so any two
`PMF` distributions on that type are equal (`eq_of_subsingleton`).

## Main results

* `Cslib.Probability.PMF.eq_of_subsingleton`: any two `PMF α` on a `Subsingleton α` are equal.
-/

public section

namespace Cslib.Probability.PMF

/-- Any two probability mass functions on a `Subsingleton` type are equal. -/
theorem eq_of_subsingleton {α : Type*} [Subsingleton α] (p₁ p₂ : PMF α) : p₁ = p₂ :=
  PMF.ext fun a => by
    have h1 := p₁.tsum_coe
    have h2 := p₂.tsum_coe
    rw [tsum_eq_single a fun b hb => (hb (Subsingleton.elim b a)).elim] at h1 h2
    exact h1.trans h2.symm

end Cslib.Probability.PMF
