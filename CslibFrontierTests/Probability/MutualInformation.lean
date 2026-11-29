/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.MutualInformation.KLBridge

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.MutualInformation

open Cslib.Probability.MutualInformation

/-- Disjoint-support PMFs have infinite (`⊤`) KL divergence in bits. -/
example : klDivBits (PMF.pure true) (PMF.pure false) = ⊤ :=
  klDivBits_eq_top_of_not_support_subset (by simp)

/-- Identical PMFs have zero KL divergence in bits. -/
example (p : PMF Bool) : klDivBits p p = 0 :=
  klDivBits_self p

/-- `condMutualInfo_eq_sum_mutualInfo` is defined once in `DirectSum` without ambiguity. -/
example {Ω α β γ : Type*} [Fintype γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    Cslib.Probability.PMF.condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      ∑ c : γ, ((ν.map C) c).toReal *
        Cslib.Probability.PMF.mutualInfo
          ((Cslib.Probability.PMF.conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map
            fun ω ↦ (A ω, B ω)) :=
  condMutualInfo_eq_sum_mutualInfo ν C A B

end CslibFrontierTests.Probability.MutualInformation
