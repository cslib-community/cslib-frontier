/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.Karger.Contraction
import CslibFrontier.Algorithms.Lean.Karger.FastCut
import CslibFrontier.Algorithms.Lean.Karger.Memory

/-!
# Karger's contraction, FastCut, and memory-refined contraction: concrete checks

Exercises the contraction step and prefix-sum edge sampling on the unit triangle, the zero-weight
graph boundary and recursive cutoff equation of `fastCutLaw`, and concrete memory-layout
invariant, scanning, contraction, and refinement checks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.KargerContraction

open scoped ENNReal
open Cslib Cslib.WeightedCut Cslib.DataStructure Cslib.Algorithms.Lean.Karger
  Cslib.Algorithms.Lean.Karger.Memory

private def triangle : Fin 3 → Fin 3 → ℕ := fun i j => if i = j then 0 else 1

private theorem isMultigraph_triangle : IsMultigraph triangle := ⟨by decide, by decide⟩

-- Abstract step operations and prefix-sum edge sampling on the triangle.
example : (step ⟨3, triangle⟩ .size).2 = 3 ∧ (step ⟨3, triangle⟩ .total).2 = 6 := by decide

example : sampledPair triangle 0 = (0, 1) ∧ sampledPair triangle 1 = (0, 2) :=
  ⟨sampledPair_eq (u := 0) (v := 1) (by decide), sampledPair_eq (u := 0) (v := 2) (by decide)⟩

/-! ### FastCut boundaries -/

-- Zero-weight two-vertex graph still has exact answer law `PMF.pure 0` without `0 < minCut`.
private def zeroTwo : Fin 2 → Fin 2 → ℕ := fun _ _ => 0

example : fastCutLaw 2 ⟨2, zeroTwo⟩ = PMF.pure 0 := by
  rw [fastCutLaw_leaf (by decide), answerLaw_eq]
  change ((PMF.pure ((), (⟨2, zeroTwo⟩ : Graph))).map Prod.snd).map
    (fun G => totalDoubledWeight G.weight / 2) = _
  rw [PMF.pure_map, PMF.pure_map]; rfl

-- At the first recursive size `n = 7`, `fastCutThreshold 7 = 6` splits into two independent
-- branches.
example (G : Graph) :
    fastCutLaw 7 G =
      let branch := (contractLaw (G, 6)).bind fun child => fastCutLaw 6 child
      branch.bind fun a => branch.map (min a) := by
  simpa only [show Cslib.Algorithms.Karger.fastCutThreshold 7 = 6 by decide] using
    fastCutLaw_node (by decide : 7 ≤ 7) G

/-! ### Memory-refined contraction on the triangle -/

private def L : Layout := ⟨0, 3⟩

private def triangleMem : DataStructure.Memory.State :=
  ⟨fun a => [3, 6, 2, 2, 2, 0, 1, 1, 1, 0, 1, 1, 1, 0].getD a 0, 14⟩

private theorem triangleMem_holds : abs L triangleMem = ⟨3, triangle⟩ ∧ Inv L 8 triangleMem :=
  abs_eq_and_inv isMultigraph_triangle (by decide) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide)

-- Memory scanning matches `sampledPair`, contraction updates state/matrix and obeys cost `≤ 28`.
example :
    (DataStructure.Memory.spec 8).clientResult triangleMem (pairAt L 3) = (1, 2) ∧
    sampledPair triangle 3 = (1, 2) ∧
    (let s := (DataStructure.Memory.spec 8).clientState triangleMem (contract L 0 1)
     s.mem 0 = 2 ∧ s.mem 1 = 4 ∧ L.mat s.mem 0 1 = 2 ∧ L.mat s.mem 1 0 = 2 ∧
       L.mat s.mem 0 0 = 0 ∧ s.mem 2 = 2 ∧ s.mem 3 = 2) ∧
    (DataStructure.Memory.spec 8).totalCost DataStructure.Memory.charge triangleMem
      ((DataStructure.Memory.spec 8).clientHistory triangleMem (contract L 0 1)) ≤ 28 :=
  ⟨by decide, sampledPair_eq (u := 1) (v := 2) (by decide), by decide, by decide⟩

private noncomputable def memClient : spec.Client ℕ := do
  let _ ← spec.call (.contract 0 1)
  spec.call .total

private theorem validHistory_memClient :
    spec.ValidHistory ⟨3, triangle⟩ (spec.clientHistory ⟨3, triangle⟩ memClient) := by
  change valid ⟨3, triangle⟩ (.contract 0 1) ∧ valid (contractGraph ⟨3, triangle⟩ 0 1) .total ∧ True
  exact ⟨⟨by decide, by decide, by decide⟩, trivial, trivial⟩

example : (DataStructure.Memory.spec 8).clientResult triangleMem
    (link (refinement L 8).methods memClient) = spec.clientResult ⟨3, triangle⟩ memClient := by
  obtain ⟨-, h, -, -⟩ := (refinement L 8).simulates_client memClient triangleMem_holds.2
    (by rw [refinement_abs, triangleMem_holds.1]; exact validHistory_memClient)
  rwa [refinement_abs, triangleMem_holds.1] at h

end CslibFrontierTests.KargerContraction
