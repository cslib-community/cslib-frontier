/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.Space
import Cslib.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Computability.Complexity.Classes.Constructible.Space
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space

/-!
# Polylogarithmic space (`PolyL`) and separation from linear space and `PSPACE`

`Cslib.Complexity.PolyL enc` is the class of decision problems decidable in deterministic
polylogarithmic space, `⋃ k, DSPACE enc (fun n => Nat.log2 n ^ k)` [AroraBarak09]. It contains
`L = DSPACE (log₂ n)` (`L_subset_PolyL`) and is strictly contained in linear space `DSPACE id`
(`PolyL_ssubset_DSPACE_id`) and therefore in `PSPACE` (`PolyL_ssubset_PSPACE`).

The separation is witnessed by a single language: the space diagonal
`spaceDiagonal (fun n => 4 * (n + 1))` of
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space` lies in `DSPACE encBits id` and
outside `DSPACE encBits (fun n => Nat.log2 n ^ k)` for every `k`, since every polylogarithmic
bound `c * Nat.log2 n ^ k + c` is eventually dominated by `n + 1`.

## Main definitions

* `Cslib.Complexity.PolyL`: deterministic polylogarithmic space `⋃ k, DSPACE (log₂ n ^ k)`.

## Main results

* `Cslib.Complexity.mem_PolyL`: membership characterization.
* `Cslib.Complexity.DSPACE_log2_pow_subset_PolyL`, `Cslib.Complexity.L_subset_PolyL`:
  inclusions of `DSPACE (log₂ n ^ k)` and `L` into `PolyL`.
* `Cslib.Complexity.PolyL_subset_DSPACE_id`, `Cslib.Complexity.PolyL_subset_PSPACE`:
  `PolyL ⊆ DSPACE (n) ⊆ PSPACE`.
* `Cslib.Complexity.PolyL_ssubset_DSPACE_id`, `Cslib.Complexity.PolyL_ssubset_PSPACE`:
  strict inclusions `PolyL ⊂ DSPACE (n)` and `PolyL ⊂ PSPACE` on bit strings.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Filter Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- **Polylogarithmic deterministic space (`PolyL`)**: the union of `DSPACE enc (log₂ n ^ k)` over
all exponents `k : ℕ` [AroraBarak09]. -/
def PolyL (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, DSPACE enc fun n => Nat.log2 n ^ k

/-- Membership in `PolyL`: decidable in deterministic space `O(log₂ n ^ k)` for some `k`. -/
theorem mem_PolyL {A : Set α} :
    A ∈ PolyL enc ↔ ∃ k : ℕ, A ∈ DSPACE enc fun n => Nat.log2 n ^ k :=
  Set.mem_iUnion

/-- Every polylogarithmic space class `DSPACE (log₂ n ^ k)` lies in `PolyL`. -/
theorem DSPACE_log2_pow_subset_PolyL (k : ℕ) :
    DSPACE enc (fun n => Nat.log2 n ^ k) ⊆ PolyL enc :=
  Set.subset_iUnion (fun k => DSPACE enc fun n => Nat.log2 n ^ k) k

/-- **`L ⊆ PolyL`**: deterministic logarithmic space is the `k = 1` level of `PolyL`. -/
theorem L_subset_PolyL : L enc ⊆ PolyL enc := fun _ hA =>
  DSPACE_log2_pow_subset_PolyL 1 (by simpa only [pow_one] using mem_L_iff_mem_DSPACE.mp hA)

/-- Every polylogarithmic function `c * Nat.log2 n ^ k + c` is eventually at most `n + 1`. -/
private theorem eventually_mul_log2_pow_add_le_succ (k c : ℕ) :
    ∀ᶠ n in atTop, c * Nat.log2 n ^ k + c ≤ n + 1 := by
  rcases k with _ | k
  · filter_upwards [eventually_ge_atTop (2 * c)] with n hn
    simp only [pow_zero, mul_one]
    omega
  · obtain ⟨M, hM⟩ := eventually_atTop.mp (Nat.eventually_mul_pow_le_pow (2 * c + 1) (k + 1)
      one_lt_two)
    filter_upwards [eventually_ge_atTop (max (2 ^ M) (2 * c + 1))] with n hn
    have hpowM : 2 ^ M ≤ n := (le_max_left _ _).trans hn
    have hnc : 2 * c + 1 ≤ n := (le_max_right _ _).trans hn
    have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := M); omega
    have hMn : M ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le one_lt_two hn0).mpr hpowM
    have hmul : (2 * c + 1) * Nat.log 2 n ^ (k + 1) ≤ n :=
      (hM (Nat.log 2 n) hMn).trans (Nat.pow_log_le_self 2 hn0)
    rw [Nat.log2_eq_log_two]
    nlinarith [Nat.zero_le (Nat.log 2 n ^ (k + 1))]

/-- **`PolyL ⊆ DSPACE (n)`**: every polylogarithmic space bound is eventually linear. -/
theorem PolyL_subset_DSPACE_id : PolyL enc ⊆ DSPACE enc id := by
  rintro A hA
  obtain ⟨k, hk⟩ := mem_PolyL.mp hA
  refine DSPACE_mono_of_eventually_le (s₁ := fun n => Nat.log2 n ^ k) (s₂ := id) ?_ hk
  filter_upwards [eventually_mul_log2_pow_add_le_succ k 1, eventually_ge_atTop 1] with n hn _
  simp only [id_eq, one_mul] at hn ⊢
  omega

/-- **`PolyL ⊆ PSPACE`**: polylogarithmic space is contained in polynomial space. -/
theorem PolyL_subset_PSPACE : PolyL enc ⊆ PSPACE enc :=
  PolyL_subset_DSPACE_id.trans (DSPACE_subset_PSPACE (by fun_prop))

/-- **`PolyL ⊂ DSPACE (n)`**: the linear-space diagonal language
`spaceDiagonal (fun n => 4 * (n + 1))` lies in linear space `DSPACE id` and outside
`DSPACE (log₂ n ^ k)` for every `k`. -/
theorem PolyL_ssubset_DSPACE_id : PolyL encBits ⊂ DSPACE encBits id := by
  refine (Set.ssubset_iff_of_subset PolyL_subset_DSPACE_id).mpr ?_
  let G : ℕ → ℕ := fun n => 4 * (n + 1)
  have hG1 : SpaceConstructible (fun n => n + 1) := by
    simpa only [pow_one] using spaceConstructible_succ_pow 1
  have hG : SpaceConstructible G := SpaceConstructible.const_mul hG1 4
  refine ⟨{x | spaceDiagonal G x = true}, ?_, ?_⟩
  · have hmem : {x | spaceDiagonal G x = true} ∈ DSPACE encBits G :=
      setOf_spaceDiagonal_mem_DSPACE hG fun n =>
        (Nat.log2_le_self n).trans (by dsimp only [G]; omega)
    exact DSPACE_mono_of_le_mul_add (C := 4) (fun n => by dsimp only [G, id_eq]; omega) hmem
  · intro hPoly
    obtain ⟨k, hk⟩ := mem_PolyL.mp hPoly
    exact setOf_spaceDiagonal_notMem_DSPACE
      (fun n => by dsimp only [G]; have := Nat.log2_le_self n; omega)
      (fun c => (eventually_mul_log2_pow_add_le_succ k c).mono fun n hn => by
        dsimp only [G]; omega)
      hk

/-- **`PolyL ⊂ PSPACE`**: deterministic polylogarithmic space is strictly contained in
polynomial space. -/
theorem PolyL_ssubset_PSPACE : PolyL encBits ⊂ PSPACE encBits :=
  PolyL_ssubset_DSPACE_id.trans_subset (DSPACE_subset_PSPACE (by fun_prop))

end Cslib.Complexity
