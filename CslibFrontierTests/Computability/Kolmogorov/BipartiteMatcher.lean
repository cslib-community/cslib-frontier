/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.BipartiteMatcher
public import CslibFrontier.Probability.BitString.LinearHash

/-! # Tests for `CslibFrontier.Computability.Kolmogorov.BipartiteMatcher` -/

public section

namespace CslibFrontierTests.Computability.Kolmogorov.BipartiteMatcher

open Cslib Cslib.Kolmogorov

/-- Concrete evaluation of `greedyLayerMatch` and `encodeMatchedLabel`: when two inputs collide on
their first edge `s = 0` (`g 0 0 = g 0 1 = 0`) and separate on `s = 1` (`g 1 1 = 1`), the online
greedy matcher assigns `0` to `(0, 0)` and `1` to `(1, 1)` with empty overflow, and their labels at
layer `0` of a `2`-layer matcher have distinct `5`-bit encodings `1` and `2` in `[0, 32)`. -/
example :
    let g : Fin 2 → Fin 3 → Fin 2 := fun s x => if s = 0 then 0 else ⟨x.val % 2, by omega⟩
    greedyLayerMatch g [0, 1, 2] = ([(0, 0, 0), (1, 1, 1)], [2]) ∧
      encodeMatchedLabel (k := 2) (.atLayer 0 0) = 1 ∧
      encodeMatchedLabel (k := 2) (.atLayer 0 1) = 2 ∧
      encodeMatchedLabel (k := 2) (.atLayer 1 0) = 9 ∧
      encodeMatchedLabel (k := 2) .overflow = 0 := by
  decide

/-- End-to-end online prefix consistency and injective `(k + 3)`-bit labeling for a `2`-layer
online bipartite matcher on `Fin 8` (handling streams of length up to `4` with labels `< 32`). -/
example :
    ∃ G : LayeredMatcher 3 2,
      let out1 := onlineLayeredMatch G [1, 5]
      let out2 := onlineLayeredMatch G [1, 5, 3, 7]
      (∀ e ∈ out1, e ∈ out2) ∧
        (∀ x ∈ ([1, 5, 3, 7] : List (Fin 8)), ∃ hint lbl, (x, hint, lbl) ∈ out2) ∧
        (out2.map fun (_, _, lbl) => encodeMatchedLabel lbl).Nodup ∧
        (∀ x hint lbl, (x, hint, lbl) ∈ out2 → encodeMatchedLabel lbl < 32) := by
  obtain ⟨G⟩ := exists_layeredMatcher 3 2
  have hnd : ([1, 5, 3, 7] : List (Fin 8)).Nodup := by decide
  have hlen : ([1, 5, 3, 7] : List (Fin 8)).length ≤ 2 ^ 2 := by decide
  have hpre : ([1, 5] : List (Fin 8)) <+: [1, 5, 3, 7] := ⟨[3, 7], rfl⟩
  obtain ⟨hcov, _, hnodup⟩ := onlineLayeredMatch_spec G hnd hlen
  refine ⟨G, onlineLayeredMatch_mem_of_prefix G hpre, hcov, ?_,
    fun _ _ lbl _ => encodeMatchedLabel_lt lbl⟩
  simpa only [List.map_map, Function.comp_def] using hnodup.map encodeMatchedLabel_injective

/-- End-to-end collision avoidance and two-universal linear-hash target-set isolation on `4`-bit
strings. -/
example (T : Finset (BitString 4)) (hT : T.Nonempty) (hcard : T.card ≤ 4) :
    (∃ h : Fin 16 → BitString 4 → Fin 32, HasUniqueWitness h T) ∧
      ∀ x ∈ T, ∃ rows : Fin 2 → BitString 4,
        IsIsolatedIn Cslib.BitString.LinearHash.hash T x rows := by
  obtain ⟨h, hh⟩ := exists_isCollisionAvoiding 4 2
  refine ⟨⟨h, hh T hT hcard⟩, fun x hx =>
    IsTwoUniversal.exists_isolatedIn (Cslib.BitString.LinearHash.isTwoUniversal 4 2) hx ?_⟩
  simpa using hcard

end CslibFrontierTests.Computability.Kolmogorov.BipartiteMatcher
