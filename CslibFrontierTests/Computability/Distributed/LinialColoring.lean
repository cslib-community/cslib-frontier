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

* Concrete `decide` evaluations of `linialDeg`, `linialPrimeOf`, `linialNextPalette`,
  `linialEval`, `linialStepColor`, `linialRounds`, `kwCompressRounds`, `kwPhaseRounds`,
  `kwDeltaPlusOneRounds`, and `kwStep`, plus both regimes (`≤ (4 * Δ + 1) ^ 5` and
  `> (4 * Δ + 1) ^ 5`) of `linialNextPalette_le`.
* Concrete 1-round `linialStepProtocol` and iterated `linialColoring` executions on `C₅` and on
  a non-injective proper 2-coloring `fun i : Fin 4 => i.val % 2` of `C₄` (`C = 2 < 4 = |V|`),
  exercising `linialStepProtocol_run` and `linialColoring_isProperColoring` beyond `linialRounds`.
* End-to-end `kwDeltaPlusOneColoring` and `kwDeltaPlusOneGraphColoring` on `C₄` with non-injective
  initial coloring `C = 2 < 4`, verifying `kwDeltaPlusOneRounds_le` and stabilization past
  `kwDeltaPlusOneRounds`.
* Boundary witnesses for `Δ = 0` (`⊥ : SimpleGraph (Fin 3)` with constant `0` coloring) and
  `C = 0` (`Empty`), and a `K₂` symmetry witness showing that an improper initial coloring
  `fun _ => 0` breaks properness of both `linialColoring` and `kwDeltaPlusOneColoring`. -/

namespace CslibFrontierTests.Distributed.LinialColoring

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### 1. Concrete `linialDeg`, `linialPrimeOf`, `linialNextPalette`, `linialEval`, `kwStep` -/

example :
    linialDeg 2 5 = 4 ∧
    linialDeg 1 3126 = 12 ∧
    linialPrimeOf 2 5 = 11 ∧
    linialNextPalette 2 5 = 121 ∧
    linialPrimeOf 1 3126 = 13 ∧
    linialNextPalette 1 3126 = 169 ∧
    linialEval 11 4 3 2 = 3 ∧
    linialStepColor 2 5 11 {0, 1} = 24 ∧
    kwStep false 2 2 6 ({ color := 3, palette := 5 } : KWColoringState) ∅ =
      { color := 3, palette := 5 } := by
  decide

-- Both threshold regimes of `linialNextPalette_le`: below and strictly above `(4 * Δ + 1) ^ 5`.
example :
    linialNextPalette 2 5 ≤ 64 * 2 ^ 2 ∧
    linialNextPalette 1 3126 ≤ (2 * 1 * Nat.clog 2 3126) ^ 2 :=
  ⟨(linialNextPalette_le (by decide)).1 (by decide),
    (linialNextPalette_le (by decide)).2 (by decide)⟩

/-! ### 2. Concrete 1-round `linialStepProtocol` and non-injective `C < |V|` coloring -/

-- Concrete 1-round `linialStepProtocol` output on `C₅` and on non-injective `C₄`.
example :
    (List.finRange 5).map
        ((linialStepProtocol 2 55).run (cycleGraph 5) (fun i : Fin 5 => 11 * i.val) 1) =
      [11, 12, 13, 14, 15] ∧
    (List.finRange 4).map
        ((linialStepProtocol 2 2).run (cycleGraph 4) (fun i : Fin 4 => i.val % 2) 1) =
      [0, 1, 0, 1] := by
  decide

-- Proper non-injective 2-coloring on `C₄` (`C = 2 < 4 = |V|`): exercises `linialStepProtocol_run`
-- and `linialColoring_isProperColoring` past `linialRounds 2 = 6`.
example :
    ¬ Function.Injective (fun i : Fin 4 => i.val % 2) ∧
    (∀ u v, (cycleGraph 4).Adj u v →
      (linialStepProtocol 2 2).run (cycleGraph 4) (fun i : Fin 4 => i.val % 2) 1 u ≠
        (linialStepProtocol 2 2).run (cycleGraph 4) (fun i : Fin 4 => i.val % 2) 1 v) ∧
    ∀ u, (linialStepProtocol 2 2).run (cycleGraph 4) (fun i : Fin 4 => i.val % 2) 1 u <
      linialNextPalette 2 2 := by
  have h := linialStepProtocol_run (cycleGraph 4) (Δ := 2) (m := 2) (by decide)
    (x := fun i : Fin 4 => i.val % 2) (by decide) (by decide)
  exact ⟨fun hinj => absurd (hinj (by decide : ((0 : Fin 4).val % 2) = (2 : Fin 4).val % 2))
    (by decide), h.1, h.2⟩

example :
    linialRounds 2 = 6 ∧
    (List.finRange 4).map
        ((linialColoring 2 2).run (cycleGraph 4) (fun i : Fin 4 => i.val % 2) 6) =
      [0, 1, 0, 1] ∧
    ((linialColoring 2 2).state (cycleGraph 4) (fun i : Fin 4 => i.val % 2) 6 0).palette = 121 ∧
    (∀ u v, (cycleGraph 4).Adj u v →
      (linialColoring 2 2).run (cycleGraph 4) (fun i : Fin 4 => i.val % 2) 8 u ≠
        (linialColoring 2 2).run (cycleGraph 4) (fun i : Fin 4 => i.val % 2) 8 v) ∧
    ∀ u, (linialColoring 2 2).run (cycleGraph 4) (fun i : Fin 4 => i.val % 2) 8 u <
      max 1 (64 * 2 ^ 2) := by
  have h := linialColoring_isProperColoring (cycleGraph 4) (Δ := 2) (C := 2) (by decide)
    (x := fun i : Fin 4 => i.val % 2) (by decide) (by decide) (r := 8) (by decide)
  exact ⟨by decide, by decide, by decide, h.1, h.2⟩

/-! ### 3. Kuhn–Wattenhofer `kwDeltaPlusOneColoring` on non-injective `C₄` and boundary cases -/

example :
    kwCompressRounds 2 256 = 24 ∧
    kwPhaseRounds 2 = 24 ∧
    kwDeltaPlusOneRounds 2 2 = 30 ∧
    kwDeltaPlusOneRounds 2 2 ≤ (2 + 1) * (2 * Nat.clog 2 (2 + 1) + 6) + 2 * Nat.logStar 2 + 4 ∧
    (cycleGraph 4).IsProperColoring
      ((kwDeltaPlusOneColoring 2 2).run (cycleGraph 4) (fun i : Fin 4 => i.val % 2) 35) :=
  ⟨by decide, by decide, by decide, kwDeltaPlusOneRounds_le 2 2,
    kwDeltaPlusOneColoring_isProperColoring (cycleGraph 4) (Δ := 2) (C := 2) (by decide)
      (x := fun i : Fin 4 => i.val % 2) (by decide) (by decide) (r := 35) (by decide)⟩

noncomputable example : (cycleGraph 4).Coloring (Fin 3) :=
  kwDeltaPlusOneGraphColoring (cycleGraph 4) (Δ := 2) (C := 2) (by decide)
    (x := fun i : Fin 4 => i.val % 2) (by decide) (by decide) le_rfl

-- Boundary case `Δ = 0` on edgeless `⊥ : SimpleGraph (Fin 3)` with non-injective `fun _ => 0`
-- (`C = 1 < 3`), and `C = 0` on `Empty`.
example :
    kwDeltaPlusOneRounds 0 1 = 4 ∧
    (∀ u, (linialColoring 0 1).run (⊥ : SimpleGraph (Fin 3)) (fun _ => 0) 4 u = 0) ∧
    (⊥ : SimpleGraph (Fin 3)).IsProperColoring
      ((kwDeltaPlusOneColoring 0 1).run (⊥ : SimpleGraph (Fin 3)) (fun _ => 0) 4) ∧
    (⊥ : SimpleGraph Empty).IsProperColoring
      ((kwDeltaPlusOneColoring 0 0).run (⊥ : SimpleGraph Empty) Empty.elim
        (kwDeltaPlusOneRounds 0 0)) := by
  refine ⟨by decide, fun u => ?_, ?_, ?_⟩
  · have h := (linialColoring_isProperColoring (⊥ : SimpleGraph (Fin 3)) (Δ := 0) (C := 1)
      (by decide) (x := fun _ => 0) (fun _ _ h => False.elim h) (fun _ => by decide)
      (r := 4) (by decide)).2 u
    omega
  · exact kwDeltaPlusOneColoring_isProperColoring (⊥ : SimpleGraph (Fin 3)) (Δ := 0) (C := 1)
      (by decide) (x := fun _ => 0) (fun _ _ h => False.elim h) (fun _ => by decide)
      (r := 4) (by decide)
  · exact kwDeltaPlusOneColoring_isProperColoring (⊥ : SimpleGraph Empty) (Δ := 0) (C := 0)
      (by decide) (x := Empty.elim) (fun u => u.elim) (fun u => u.elim) le_rfl

/-! ### 4. Sharpness witness: improper initial coloring breaks properness -/

-- On `K₂` (`completeGraph (Fin 2)`), identical initial colors `fun _ => 0` break properness and
-- cause adjacent vertices `0` and `1` to receive identical states and colors in every round.
example :
    (∃ u v, (completeGraph (Fin 2)).Adj u v) ∧
    (∀ u v, (completeGraph (Fin 2)).Adj u v →
      (linialColoring 1 2).run (completeGraph (Fin 2)) (fun _ => 0) (linialRounds 2) u =
        (linialColoring 1 2).run (completeGraph (Fin 2)) (fun _ => 0) (linialRounds 2) v) ∧
    ¬ (completeGraph (Fin 2)).IsProperColoring
      ((kwDeltaPlusOneColoring 1 2).run (completeGraph (Fin 2)) (fun _ => 0)
        (kwDeltaPlusOneRounds 1 2)) := by
  have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
  have hst : ∀ (useKW : Bool) (r : ℕ),
      (BroadcastProtocol.fullInfo (fun uid => ({ color := uid, palette := 2 } : KWColoringState))
        (kwStep useKW 1 2) KWColoringState.color).state
          (completeGraph (Fin 2)) (fun _ => 0) r 0 =
      (BroadcastProtocol.fullInfo (fun uid => ({ color := uid, palette := 2 } : KWColoringState))
        (kwStep useKW 1 2) KWColoringState.color).state
          (completeGraph (Fin 2)) (fun _ => 0) r 1 := by
    intro useKW r
    induction r with
    | zero => rfl
    | succ r ih =>
      have h0 : (completeGraph (Fin 2)).neighborFinset 0 = {1} := by decide
      have h1 : (completeGraph (Fin 2)).neighborFinset 1 = {0} := by decide
      simp only [BroadcastProtocol.fullInfo] at ih
      simp only [BroadcastProtocol.state_succ, BroadcastProtocol.fullInfo, h0, h1,
        Finset.singleton_val, Multiset.map_singleton]
      rw [ih]
  refine ⟨⟨0, 1, hadj⟩, fun u v huv => ?_, fun hprop => ?_⟩
  · have hcol : (linialColoring 1 2).run (completeGraph (Fin 2)) (fun _ => 0) (linialRounds 2) 0 =
        (linialColoring 1 2).run (completeGraph (Fin 2)) (fun _ => 0) (linialRounds 2) 1 := by
      rw [linialColoring, BroadcastProtocol.run, BroadcastProtocol.run, hst false (linialRounds 2)]
    fin_cases u <;> fin_cases v
    · exact absurd huv (by decide)
    · exact hcol
    · exact hcol.symm
    · exact absurd huv (by decide)
  · have hrun : (kwDeltaPlusOneColoring 1 2).run (completeGraph (Fin 2)) (fun _ => 0)
        (kwDeltaPlusOneRounds 1 2) 0 =
        (kwDeltaPlusOneColoring 1 2).run (completeGraph (Fin 2)) (fun _ => 0)
          (kwDeltaPlusOneRounds 1 2) 1 := by
      rw [kwDeltaPlusOneColoring, BroadcastProtocol.mapOutput_run, BroadcastProtocol.mapOutput_run,
        BroadcastProtocol.run, BroadcastProtocol.run, hst true (kwDeltaPlusOneRounds 1 2)]
    exact ((completeGraph (Fin 2)).isProperColoring_iff.1 hprop 0 1 hadj) hrun

end CslibFrontierTests.Distributed.LinialColoring
