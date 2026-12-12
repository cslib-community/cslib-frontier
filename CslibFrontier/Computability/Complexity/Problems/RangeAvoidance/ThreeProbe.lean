/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IndexedAction
import CslibFrontier.Foundations.Data.BitString.ThreeProbeCover

/-!
# Approximating a three-probe map by indexed actions

A generator with three nonadaptive exclusive-or inputs per bit challenges any small
set of allowed output words. If a continuation only produces allowed words for cheap
actions, the action cost and the number of mistaken output positions must pay for
the available gate budget, up to an explicit repair term. Continuations may depend
on the seed. The gate basis is the Boolean interpretation of CSLib.

## Main results

* `Cslib.Circuits.Boolean.exists_threeProbe_action_bound` gives a finite, original
  tradeoff. It uses an output count and the cheaper of direct and shared address tests.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

/-- A single three-probe generator works against every output family below the count
threshold. For each family, the same seed witnesses the bound for all continuations
whose actions of size at most `s` stay in that family, and all candidate circuits.
The error is counted in output positions. -/
theorem exists_threeProbe_action_bound {α ι : Type} [Fintype α] [Fintype ι]
    (b t : ℕ) (hseed : t * (3 * (2 ^ b - (b + 1))) ≤ Fintype.card α)
    (hspace : Fintype.card α + t * b ≤ Fintype.card ι) :
    ∃ F : (α → Bool) → ι → Bool,
      (∀ i, ∃ p q r : Option α, ∀ x, F x i =
        (p.elim false x ^^ q.elim false x ^^ r.elim false x)) ∧
      ∀ B : Finset (ι → Bool), #B < 2 ^ (Fintype.card α + t * b) →
        ∃ x, ∀ {w m : ℕ} (code : ι ↪ BitString w) (halt value : BitString m)
          (resume : ι → BooleanFunction m → Bool) (s : ℕ), halt ≠ value →
          (∀ g : BooleanFunction (w + m), complexity interpretation (single g) ≤ s →
            runIndexedAction code halt value resume g ∈ B) →
          ∀ f : BooleanFunction (w + m), s < complexity interpretation (single f) +
            indexedRepairCost w
              (hammingDist (runIndexedAction code halt value resume f) (F x) + t) := by
  obtain ⟨F, reads, cover⟩ :=
    BitString.exists_threeProbe_near_missing b t hseed hspace
  refine ⟨F, reads, fun B hB => ?_⟩
  obtain ⟨x, y, hy, hxy⟩ := cover B hB
  refine ⟨x, fun {w m} code halt value resume s hne hB' f => ?_⟩
  obtain ⟨g, hg, hc⟩ := exists_runIndexedAction_eq code halt value resume hne f y
  have hlt : s < complexity interpretation (single g) :=
    lt_of_not_ge fun h => hy (hg ▸ hB' g h)
  have hd := (hammingDist_triangle (runIndexedAction code halt value resume f) (F x) y).trans
    (Nat.add_le_add_left hxy _)
  refine (hlt.trans_le hc).trans_le (Nat.add_le_add_left ?_ _)
  unfold indexedRepairCost
  gcongr

end Cslib.Circuits.Boolean
