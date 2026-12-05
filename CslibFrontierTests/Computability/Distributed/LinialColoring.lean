/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.LocalGraph.LinialColoring

/-! Tests and boundary witnesses for
`CslibFrontier.Computability.Distributed.LocalGraph.LinialColoring`:

* One-round `linialStepProtocol` on `C₅`, `K₃`, and `K₄`, including concrete `linialPrimeOf`
  (`decide`) evaluations and `linialNextPalette_le` bounds.
* Iterated `linialColoring` (`O(log* C)` rounds -> `< max 1 (64 * Δ²)`) on `C₅`, `K₄`, and an
  edgeless graph (`Δ = 0`).
* End-to-end `kwDeltaPlusOneColoring` / `kwDeltaPlusOneGraphColoring` (`O(Δ log Δ + log* C)`
  rounds -> proper `Fin (Δ + 1)`-coloring) on `C₅`, `K₃`, `K₄`, and `Δ = 0`.
* Sharpness counterexample on `K₂` showing that non-injective initial identifiers break properness
  of both `linialColoring` and `kwDeltaPlusOneColoring`. -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.LinialColoring

open Cslib.Distributed.LocalGraph SimpleGraph

private abbrev c5 : SimpleGraph (Fin 5) := cycleGraph 5
private abbrev k3 : SimpleGraph (Fin 3) := completeGraph (Fin 3)
private abbrev k4 : SimpleGraph (Fin 4) := completeGraph (Fin 4)

/-! ### 1. `linialPrimeOf`, `linialStepProtocol`, and `linialColoring` -/

example : linialPrimeOf 2 5 = 11 ∧ linialNextPalette 2 5 = 121 := by decide

-- One round of `linialStepProtocol` compresses `C₅` from `5` to `≤ 121 < 256` colors properly.
example :
    (∀ u v, c5.Adj u v → (linialStepProtocol 2 5).run c5 Fin.val 1 u ≠
      (linialStepProtocol 2 5).run c5 Fin.val 1 v) ∧
      ∀ u, (linialStepProtocol 2 5).run c5 Fin.val 1 u < 256 := by
  have h := linialStepProtocol_run c5 (Δ := 2) (m := 5) (by decide)
    (fun u v huv h => c5.ne_of_adj huv (Fin.val_injective h)) Fin.is_lt
  exact ⟨h.1, fun u => (h.2 u).trans_le ((linialNextPalette_le (by decide)).1 (by decide))⟩

-- Iterated `linialColoring` on `C₅` (`Δ = 2, C = 5`, `linialRounds 5 = 10`).
example :
    linialRounds 5 = 10 ∧
    (∀ u v, c5.Adj u v → (linialColoring 2 5).run c5 Fin.val 10 u ≠
      (linialColoring 2 5).run c5 Fin.val 10 v) ∧
      ∀ u, (linialColoring 2 5).run c5 Fin.val 10 u < 256 := by
  have h := linialColoring_isProperColoring c5 (Δ := 2) (C := 5) (by decide) Fin.val_injective
    Fin.is_lt (r := 10) (by decide)
  exact ⟨by decide, h.1, fun u => h.2 u⟩

-- Iterated `linialColoring` on `K₄` (`Δ = 3, C = 4`, `linialRounds 4 = 8`).
example :
    linialRounds 4 = 8 ∧
    (∀ u v, k4.Adj u v → (linialColoring 3 4).run k4 Fin.val 8 u ≠
      (linialColoring 3 4).run k4 Fin.val 8 v) ∧
      ∀ u, (linialColoring 3 4).run k4 Fin.val 8 u < 576 := by
  have h := linialColoring_isProperColoring k4 (Δ := 3) (C := 4) (by decide) Fin.val_injective
    Fin.is_lt (r := 8) (by decide)
  exact ⟨by decide, h.1, fun u => h.2 u⟩

-- Boundary case `Δ = 0` on an edgeless graph: all colors are `< max 1 0 = 1` (i.e. `0`).
example :
    ∀ u, (linialColoring 0 3).run (⊥ : SimpleGraph (Fin 3)) Fin.val (linialRounds 3) u = 0 := by
  have h := (linialColoring_isProperColoring (⊥ : SimpleGraph (Fin 3)) (Δ := 0) (C := 3)
    (by decide) Fin.val_injective Fin.is_lt le_rfl).2
  intro u
  have hu := h u
  omega

/-! ### 2. End-to-end Kuhn–Wattenhofer `kwDeltaPlusOneColoring` -/

-- `C₅`: `kwDeltaPlusOneRounds 2 5` obeys the `O(Δ log Δ + log* C)` bound & 3-colors `C₅`.
example :
    kwDeltaPlusOneRounds 2 5 ≤
      (2 + 1) * (2 * Nat.clog 2 (2 + 1) + 7) + 2 * Nat.logStar 5 + 4 ∧
    c5.IsProperColoring ((kwDeltaPlusOneColoring 2 5).run c5 Fin.val (kwDeltaPlusOneRounds 2 5)) :=
  ⟨kwDeltaPlusOneRounds_le 2 5,
    kwDeltaPlusOneColoring_isProperColoring c5 (Δ := 2) (C := 5) (by decide) Fin.val_injective
      Fin.is_lt le_rfl⟩

-- Bundled `SimpleGraph.Coloring` for `K₃` and `K₄` after stabilization (`r ≥ rounds`).
noncomputable example : k3.Coloring (Fin 3) :=
  kwDeltaPlusOneGraphColoring k3 (Δ := 2) (C := 3) (by decide) Fin.val_injective Fin.is_lt
    (Nat.le_succ _)

noncomputable example : k4.Coloring (Fin 4) :=
  kwDeltaPlusOneGraphColoring k4 (Δ := 3) (C := 4) (by decide) Fin.val_injective Fin.is_lt le_rfl

-- Boundary case `Δ = 0` yields a proper `Fin 1`-coloring on the edgeless graph `⊥`.
example :
    (⊥ : SimpleGraph (Fin 3)).IsProperColoring
      ((kwDeltaPlusOneColoring 0 3).run (⊥ : SimpleGraph (Fin 3)) Fin.val
        (kwDeltaPlusOneRounds 0 3)) :=
  kwDeltaPlusOneColoring_isProperColoring (⊥ : SimpleGraph (Fin 3)) (Δ := 0) (C := 3)
    (by decide) Fin.val_injective Fin.is_lt le_rfl

/-! ### 3. Sharpness witness: non-injective identifiers break properness -/

-- On `K₂` (`completeGraph (Fin 2)`), identical initial IDs `fun _ => 0` cause adjacent vertices
-- `0` and `1` to receive identical messages and thus identical colors in every round.
example :
    ¬ (completeGraph (Fin 2)).IsProperColoring
      ((kwDeltaPlusOneColoring 1 2).run (completeGraph (Fin 2)) (fun _ => 0)
        (kwDeltaPlusOneRounds 1 2)) := by
  intro hprop
  have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
  have hst : ∀ r,
      (kwDeltaPlusOneColoring 1 2).state (completeGraph (Fin 2)) (fun _ => 0) r 0 =
        (kwDeltaPlusOneColoring 1 2).state (completeGraph (Fin 2)) (fun _ => 0) r 1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ, ih]
      congr 1
      have h0 : (completeGraph (Fin 2)).neighborFinset 0 = {1} := by decide
      have h1 : (completeGraph (Fin 2)).neighborFinset 1 = {0} := by decide
      rw [h0, h1, Finset.singleton_val, Finset.singleton_val,
        Multiset.map_singleton, Multiset.map_singleton, ih]
  exact ((completeGraph (Fin 2)).isProperColoring_iff.1 hprop 0 1 hadj)
    (congrArg (kwDeltaPlusOneColoring 1 2).output (hst (kwDeltaPlusOneRounds 1 2)))

end CslibFrontierTests.Distributed.LinialColoring
