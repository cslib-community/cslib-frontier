/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.ORAM.PathORAM

/-!
# Concrete Non-Vacuity Witnesses for Path ORAM Stash-Overflow Bound

Exercises `Cslib.Crypto.Protocols.ORAM.PathORAM` end-to-end on concrete parameters
`L = 2, Z = 5, N = 4`:

1. **End-to-end non-trivial regime witness (`L = 2, Z = 5, N = 4`):** verifies concrete 3-step
   read/write outputs (`![0, 42, 1]`) together with a strictly non-trivial stash-overflow
   probability bound (`Pr[stash.length > 8] ≤ 42 * (3 / 5)^8 = 275562 / 390625 < 1`).
2. **Outer-boundary geometry check (`L = 2`, singleton root subtree):** evaluates
   `(subtreeLeaves T).card = 0` and `(outerBoundary T).card = 2`, matching `outerBoundary_card_le`
   with equality (`0 + 2 = 1 + 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PathORAM

open Cslib.Crypto.Protocols.ORAM.PathORAM

private def sampleOps : Fin 3 → ORAMOp 4 ℕ :=
  ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩]

private def sampleMem : Fin 4 → ℕ :=
  fun a => a.val

/-- Concrete 3-step witness on `L = 2, Z = 5, N = 4` verifying concrete read/write outputs
and a non-trivial stash-overflow tail bound (`42 * (3 / 5 : ℝ) ^ 8 < 1`). -/
example :
    (oramRun (some 5) (initPathORAMState (L := 2) 5 (fun a : Fin 4 => a) sampleMem)
      sampleOps ![2, 1, 3]).outputs = ![0, 42, 1] ∧
    ((pathORAMRunDist (L := 2) (N := 4) 5 sampleMem sampleOps).toOuterMeasure
      {st | st.stash.length > 8}).toReal < 1 := by
  refine ⟨?_, ?_⟩
  · have hcor := pathORAM_correct (initPathORAMState_invariant (L := 2) 5
      (fun a : Fin 4 => (a : Fin (2 ^ 2))) sampleMem) sampleOps ![2, 1, 3]
    rw [hcor.1]
    decide
  · exact (pathORAM_stash_overflow_bound (L := 2) (N := 4) (Z := 5) (by norm_num) (by norm_num)
      sampleMem sampleOps 8).trans_lt (by norm_num)

private def rootOnlySubtree (L : ℕ) : RootSubtree L where
  nodes := {rootNode L}
  nonempty := Finset.singleton_nonempty _
  closed_parent := fun v hv => by
    rw [Finset.mem_singleton.mp hv]
    simp [parentNode, rootNode]

/-- Tightness check for `outerBoundary_card_le` on the singleton root subtree at `L = 2`:
`0` leaves in `T`, `2` outer-boundary children, achieving equality `0 + 2 = T.card + 1`. -/
example :
    (subtreeLeaves (rootOnlySubtree 2)).card = 0 ∧
      (outerBoundary (rootOnlySubtree 2)).card = 2 := by
  have hleaves : subtreeLeaves (rootOnlySubtree 2) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun y _ => by simp [rootOnlySubtree, leafNode, rootNode]
  let c0 : PathNode 2 := leftChild (rootNode 2) (by decide)
  let c1 : PathNode 2 := rightChild (rootNode 2) (by decide)
  have hbound : outerBoundary (rootOnlySubtree 2) = {c0, c1} := Finset.ext fun w => by
    simp only [outerBoundary, rootOnlySubtree, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨_, hpos, hpar⟩
      have hlev : (parentNode w).level.val = 0 := by
        rw [hpar]
        rfl
      rw [parentNode_level_val] at hlev
      rcases w with ⟨⟨ℓ, hℓ⟩, ⟨j, hj⟩⟩
      dsimp only at hpos hlev
      have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      have hj2 : j = 0 ∨ j = 1 := by
        have : j < 2 ^ 1 := hj
        omega
      rcases hj2 with rfl | rfl
      · exact Or.inl (PathNode.ext rfl rfl)
      · exact Or.inr (PathNode.ext rfl rfl)
    · rintro (rfl | rfl)
      · exact ⟨fun h => by simpa [c0, leftChild, rootNode] using congrArg (·.level.val) h,
          by decide, parentNode_leftChild _ _⟩
      · exact ⟨fun h => by simpa [c1, rightChild, rootNode] using congrArg (·.level.val) h,
          by decide, parentNode_rightChild _ _⟩
  have hne : c0 ≠ c1 := fun h => by
    simpa [c0, c1, leftChild, rightChild, rootNode] using congrArg (·.index.val) h
  rw [hleaves, hbound, Finset.card_empty, Finset.card_pair hne]
  exact ⟨rfl, rfl⟩

end CslibFrontierTests.Crypto.PathORAM
