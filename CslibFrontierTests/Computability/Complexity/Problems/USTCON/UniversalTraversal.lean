/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.USTCON.UniversalTraversal

/-!
# Tests for Universal Traversal Sequences (AKLLR 1979)

Concrete boundary and polarity witnesses exercising:
* `Cslib.Complexity.IsUniversalTraversalSequence` on a concrete `(2, 1)`-UTS (`[0]`);
* `Cslib.Complexity.exists_componentUniversalTraversalSequence` and
  `Cslib.Complexity.exists_universalTraversalSequence` on degenerate (`n = 0`, `n = 1`, `d = 0`)
  and non-trivial (`(n, d) = (3, 2)`) regimes;
* `Cslib.Complexity.USTCONInstance.toRotationMap`, `toRotationMap_toSimpleGraph`, and
  `mem_USTCON_iff_exists_walkAt_of_componentUTS` on `USTCONInstance.edgeTwo` (positive) and
  `USTCONInstance.emptyTwo` (negative).
-/

namespace CslibFrontierTests.USTCON.UniversalTraversal

open Cslib.Complexity Cslib.RotationMap

/-- `[0]` is a concrete `(2, 1)`-universal traversal sequence: in any connected `1`-regular
`RotationMap (Fin 2) (Fin 1)`, port `0` swaps the two vertices. -/
example : IsUniversalTraversalSequence 2 1 [(0 : Fin 1)] := by
  intro G hconn s t
  by_cases hst : s = t
  · exact ⟨0, Nat.zero_le _, hst⟩
  · refine ⟨1, le_rfl, ?_⟩
    rw [G.walkAt_succ_of_lt _ (by decide), G.walkAt_zero]
    change G.neighbor s 0 = t
    have hne : G.neighbor s 0 ≠ s := by
      intro hself
      obtain ⟨w⟩ := hconn s t
      cases w with
      | nil => exact hst rfl
      | @cons _ y _ hsy _ =>
        obtain ⟨hne', p, hp⟩ := G.toSimpleGraph_adj.mp hsy
        have hp0 : p = 0 := Subsingleton.elim p 0
        rw [hp0, hself] at hp
        exact hne' hp
    refine Fin.ext ?_
    have h1 := (G.neighbor s 0).isLt
    have h2 := s.isLt
    have h3 := t.isLt
    have hne' : (G.neighbor s 0).val ≠ s.val := fun h => hne (Fin.ext h)
    have hst' : s.val ≠ t.val := fun h => hst (Fin.ext h)
    omega

/-- Degenerate boundary checks (`n = 0`, `n = 1`, `d = 0`) require no lower-bound hypotheses. -/
example :
    (∃ σ : List (Fin 2), σ.length ≤ 0 ∧ IsComponentUniversalTraversalSequence 0 2 σ) ∧
    (∃ σ : List (Fin 0), σ.length ≤ 0 ∧ IsUniversalTraversalSequence 3 0 σ) :=
  ⟨exists_componentUniversalTraversalSequence 0 2, exists_universalTraversalSequence 3 0⟩

/-- Non-vacuous instantiation of the AKLLR UTS existence theorem at `(n, d) = (3, 2)`. -/
example :
    ∃ σ : List (Fin 2),
      σ.length ≤ 8 * 2 ^ 2 * 3 ^ 3 * (Nat.clog 2 (3 * 2 + 2) + 1) ∧
      IsUniversalTraversalSequence 3 2 σ :=
  exists_universalTraversalSequence 3 2

/-- Concrete rotation-map transitions and `USTCON` polarity witnesses on `edgeTwo` (connected) and
`emptyTwo` (disconnected). -/
example :
    (USTCONInstance.edgeTwo.toRotationMap 2 le_rfl).neighbor
      USTCONInstance.edgeTwo.s 1 = USTCONInstance.edgeTwo.t ∧
    (USTCONInstance.emptyTwo.toRotationMap 2 le_rfl).neighbor
      USTCONInstance.emptyTwo.s 1 = USTCONInstance.emptyTwo.s ∧
    ∀ {σ : List (Fin 2)}, IsComponentUniversalTraversalSequence 2 2 σ →
      (∃ i ≤ σ.length,
        (USTCONInstance.edgeTwo.toRotationMap 2 le_rfl).walkAt
          (USTCONInstance.edgeTwo.s, fun j : Fin σ.length => σ[j.val]) i =
          USTCONInstance.edgeTwo.t) ∧
      ¬ (∃ i ≤ σ.length,
        (USTCONInstance.emptyTwo.toRotationMap 2 le_rfl).walkAt
          (USTCONInstance.emptyTwo.s, fun j : Fin σ.length => σ[j.val]) i =
          USTCONInstance.emptyTwo.t) := by
  refine ⟨by decide, by decide, fun hσ => ⟨?_, ?_⟩⟩
  · exact (USTCONInstance.edgeTwo.mem_USTCON_iff_exists_walkAt_of_componentUTS le_rfl hσ).mp
      USTCONInstance.edgeTwo_mem_USTCON
  · intro hwalk
    exact USTCONInstance.emptyTwo_notMem_USTCON
      ((USTCONInstance.emptyTwo.mem_USTCON_iff_exists_walkAt_of_componentUTS le_rfl hσ).mpr hwalk)

end CslibFrontierTests.USTCON.UniversalTraversal
