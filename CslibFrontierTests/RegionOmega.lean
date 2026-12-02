/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of the region_omega tactic)

public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Tests for `region_omega`
-/

public section

namespace CslibFrontierTests.RegionOmega

open Cslib.DataStructure.Memory Cslib.WordRAM

/-- An output region written as a plain definition, unfolded by `region_omega` through
`region_simps`. -/
@[region_simps] def outRegion (dst len : ℕ) : Set ℕ := Set.Ico dst (dst + len)

/-- A region built from another region definition. -/
@[region_simps] def twoRegions (dst len : ℕ) : Set ℕ := outRegion dst len ∪ {dst + len}

example (dst len i : ℕ) (hi : i < len) : dst + i ∈ outRegion dst len := by
  region_omega

example (src dst len i : ℕ) (h : src + len ≤ dst) (hi : i < len) :
    src + i ∉ outRegion dst len := by
  region_omega

example (dst len : ℕ) : outRegion dst len ⊆ outRegion dst (len + 1) := by
  region_omega

example (dst len : ℕ) : outRegion dst len ⊆ twoRegions dst len := by
  region_omega

example (dst len : ℕ) : dst + len ∈ twoRegions dst len := by
  region_omega

/-! A region written in set-builder notation. -/

example (b N P : ℕ) (hN : N ≠ 0) :
    b + 12 * N + 9 ∈ {a | (N ≠ 0 ∧ a = b + 12 * N + 9) ∨ (P ≠ 0 ∧ a = b + 12 * P + 10)} := by
  region_omega

/-! A region named by a local definition. -/

example (dst len i : ℕ) (hi : i < len) : True := by
  let S := Set.Ico dst (dst + len)
  have : dst + i ∈ S := by region_omega
  trivial

/-! A memory state named by `set` stays folded; the facts about its frontier are about the name. -/

example (s : State) (a n : ℕ) (f : State → State) (hf : s.frontier ≤ (f s).frontier)
    (ha : a + n ≤ s.frontier) : True := by
  set t := f s with ht
  have : a ∉ ({t.frontier + 1} : Set ℕ) := by
    region_prune
    region_simp
    guard_target =ₛ ¬a = t.frontier + 1
    guard_hyp hf :ₛ s.frontier ≤ t.frontier
    omega
  trivial

/-! A memory state named by `let` whose value is a structure instance is unfolded. -/

example (s : State) (a : ℕ) (ha : a < s.frontier) : True := by
  let t : State := { s with frontier := s.frontier + 4 }
  have : a + 4 < t.frontier := by region_omega
  trivial

/-! A memory state named by `let` whose value is written out elsewhere is unfolded. -/

example (s : State) (a : ℕ) (f : State → State) (ha : a < (f s).frontier) : True := by
  let t := f s
  have : a < t.frontier := by region_omega
  trivial

/-! Power-of-two bounds in hypotheses stay intact for `fits` (no `Nat.reducePow` simproc). -/

example (w a : ℕ) (hw : 64 ≤ w) (ha : a < 2 ^ 64) : Fits w a := by
  region_omega

end CslibFrontierTests.RegionOmega
