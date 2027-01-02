/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Y. R. Pei, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.WilliamsLowDepth

/-!
# A delayed padding guard for nonuniform NC¹

The guard consults only reports about strictly shorter payloads. A single positive report
for each degree eventually limits all longer payloads. Conversely, no report at a higher
degree can disqualify the first hard length at the current degree.

## Main results

* `eventually_pow_le_of_delayedPaddingGuard` needs only eventual positive reports.
* `exists_hardSlice_delayedPaddingGuard` needs only soundness of reports.

## References

* Y. R. Pei, *NSUBEXP ⊄ nonuniform NC¹ in Lean*, `PeaBrane/nsubexp-nc1-lean`,
  revision `bf0c051b9846a73c44347ded245cbba829d8864d`, `Delay.guard_slow` and
  `Delay.first_slice`. Here hardness uses Frontier's De Morgan circuits. These statements
  concern a relation of reports. Constructing its machine is still open in #26405.
-/

public section

namespace Cslib.Circuits.Boolean

open Filter

/-- A slice of length at least two defeating both bounds together at degree `i`. -/
@[expose] def HardSlice (L : Language Bool) (i m : ℕ) : Prop :=
  2 ≤ m ∧ ¬ ∃ C : Circuit signature m 1,
    C.Computes interpretation (single (L.slice m)) ∧ C.size ≤ m ^ (i * i) ∧
    C.depth ≤ i * i * Nat.log 2 m

/-- At time `n`, apply the degree-`i` constraint only when a positive report has
already been seen at a length strictly below `m`. -/
@[expose] def delayedPaddingGuard (seen : ℕ → ℕ → ℕ → Prop) (n m : ℕ) : Prop :=
  ∀ i ≤ n, ∀ j < m, seen n i j → m ^ i ≤ n

private theorem exists_hardSlice {L : Language Bool} (h : L ∉ NC 1) (i : ℕ) :
    ∃ m, HardSlice L i m := by
  obtain ⟨m, hm, hbad⟩ := frequently_atTop.1
    (frequently_no_small_circuit_of_notMem_NC h (i * i)) 2
  exact ⟨m, hm, by simpa only [pow_one] using hbad⟩

/-- Given eventual detection of hard slices, every admitted payload eventually meets
each fixed power bound. The threshold may depend on the degree, never on the payload. -/
theorem eventually_pow_le_of_delayedPaddingGuard {L : Language Bool} (h : L ∉ NC 1)
    {seen : ℕ → ℕ → ℕ → Prop}
    (detect : ∀ i j, HardSlice L i j → ∀ᶠ n in atTop, seen n i j) (i : ℕ) :
    ∀ᶠ n in atTop, ∀ m, delayedPaddingGuard seen n m → m ^ i ≤ n := by
  obtain ⟨j, hj⟩ := exists_hardSlice h i
  filter_upwards [detect i j hj, eventually_ge_atTop i, eventually_ge_atTop (j ^ i)]
    with n found hi hjn
  intro m admit
  rcases le_or_gt m j with hm | hm
  · exact (Nat.pow_le_pow_left hm i).trans hjn
  · exact admit i hi j hm found

/-- Given sound reports, there is a hard slice admitted at its own power length.
The reporter need never have completed the search for this particular slice. -/
theorem exists_hardSlice_delayedPaddingGuard {L : Language Bool} (h : L ∉ NC 1)
    {seen : ℕ → ℕ → ℕ → Prop} (sound : ∀ n i j, seen n i j → HardSlice L i j) (k : ℕ) :
    ∃ m, HardSlice L k m ∧ delayedPaddingGuard seen (m ^ k) m := by
  classical
  have hex := exists_hardSlice h k
  have hfirst := Nat.find_spec hex
  refine ⟨Nat.find hex, hfirst, ?_⟩
  intro i _ j hj report
  rcases le_or_gt i k with hi | hi
  · exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) hfirst.1) hi
  obtain ⟨hj₂, hjbad⟩ := sound _ i j report
  have hsq := Nat.mul_self_le_mul_self hi.le
  exfalso
  apply Nat.find_min hex hj
  refine ⟨hj₂, ?_⟩
  rintro ⟨C, hC, hs, hd⟩
  exact hjbad ⟨C, hC, hs.trans (Nat.pow_le_pow_right (by omega) hsq),
    hd.trans (Nat.mul_le_mul_right _ hsq)⟩

-- Reporting the current length cannot block it. A shorter report can.
example : delayedPaddingGuard (fun _ _ j => j = 2) 1 2 := by
  intro _ _ j hj he
  omega

example : ¬delayedPaddingGuard (fun _ _ j => j = 1) 1 2 := by
  intro h
  exact (by decide : ¬ (2 : ℕ) ^ 1 ≤ 1) (h 1 le_rfl 1 (by decide) rfl)

end Cslib.Circuits.Boolean
