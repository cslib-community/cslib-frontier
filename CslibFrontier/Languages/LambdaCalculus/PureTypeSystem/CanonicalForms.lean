/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Typing
public import Cslib.Foundations.Relation.Defs

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Generation
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion

/-!
# Canonical inhabitants of dependent products

In every pure type system, a closed beta-normal inhabitant of a dependent product is an
annotated abstraction. Closedness is essential: a variable of product type is a normal form
in a nonempty context. The theorem classifies an existing normal form and does not assume or
assert normalization for arbitrary specifications.

## Main results

* `Typing.canonical_lambda`: closed normal inhabitants of dependent products are abstractions.
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

variable {S : Type u} {P : Specification S} {t A B : Term S}

/-- A closed beta-normal term at a dependent-product type must be an annotated abstraction. -/
theorem Typing.canonical_lambda (h : Typing P [] t (.pi A B))
    (hn : Relation.Normal Beta t) : ∃ D b, t = .lam D b := by
  induction t generalizing A B with
  | sort s =>
      cases h.generation with
      | sort _ hc => exact False.elim (not_conv_sort_pi _ A B (.symm _ _ hc))
  | bvar n =>
      cases h.generation with
      | bvar hl _ => cases hl
  | app f a ihf _ =>
      cases h.generation with
      | app hf _ _ =>
          have hnf : Relation.Normal Beta f := by
            rintro ⟨f', hstep⟩
            exact hn ⟨.app f' a, .appLeft hstep⟩
          obtain ⟨D, b, rfl⟩ := ihf hf hnf
          exact False.elim (hn ⟨_, .beta D b a⟩)
  | lam D b _ _ => exact ⟨D, b, rfl⟩
  | pi D E _ _ =>
      cases h.generation with
      | pi _ _ _ hc => exact False.elim (not_conv_sort_pi _ A B (.symm _ _ hc))

end Cslib.LambdaCalculus.PureTypeSystem
