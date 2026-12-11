/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Strategic.PotentialCharacterization
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximate potentials from bounded rectangle errors

An approximate potential controls the difference between each player's unilateral cost change
and the change of one common function. This is the deviation metric underlying near-potential
games [CandoganOzdaglarParrilo2013, Definition 3.1, p. 11:8], with a separate error for each player.

This module gives a quantitative version of the coordinate-sweep construction already used for
exact potential games. If the cost circulation around every rectangle on players `i` and `j`
has absolute value at most `δ i j`, sweeping a complete player ordering produces an approximate
potential. Player `i` pays only the sum of `δ i j` over players `j` after it in that ordering.
The strategy domains may be infinite, and the rectangle bounds may depend on the ordered pair.
The proof transports the deviation of `i` along the suffix, adding one rectangle error per step.

The weighted, order-dependent construction is an original development here; no claim of novelty
relative to the research literature is made. The result is an existence and approximation theorem,
with no running-time claim.

## Main definitions

* `Cslib.GameTheory.CostGame.IsApproxPotential`: player-wise error in unilateral deviations.
* `Cslib.GameTheory.CostGame.HasFourCycleBound`: pairwise bounds on rectangle circulations.

## Main results

* `Cslib.GameTheory.CostGame.HasFourCycleBound.isApproxPotential_sweepCost`: the ordered
  coordinate-sweep construction with the sum of the suffix errors.
* `Cslib.GameTheory.CostGame.IsApproxPotential.exists_approxPureNash`: minimizing an approximate
  potential gives a pure profile with the corresponding player-wise deviation guarantees.
* `Cslib.GameTheory.CostGame.HasFourCycleBound.exists_approxPureNash`: the resulting existence
  theorem for finite nonempty profile spaces.

## References

* [CandoganOzdaglarParrilo2013]
* [MondererShapley1996]
-/

public section

namespace Cslib.GameTheory.CostGame

open Function

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι] {G : CostGame ι S}

/-- A potential approximation with a separate error for each player. The error concerns
unilateral cost differences, so adding a cost depending only on opponents does not affect it.
This is the player-wise version of the maximum pairwise difference in
[CandoganOzdaglarParrilo2013, Definition 3.1, p. 11:8]. -/
@[expose] def IsApproxPotential (G : CostGame ι S) (ε : ι → ℝ)
    (Φ : (∀ i, S i) → ℝ) : Prop :=
  ∀ s i (a : S i),
    |Φ (update s i a) - Φ s - (G.cost i (update s i a) - G.cost i s)| ≤ ε i

/-- The absolute cost circulation around every rectangle on distinct players `i` and `j` is
at most `δ i j`. The rectangle first changes `i`, then `j`, then restores `i`, then restores `j`.
No symmetry or diagonal condition is imposed on the supplied bounds. -/
@[expose] def HasFourCycleBound (G : CostGame ι S) (δ : ι → ι → ℝ) : Prop :=
  ∀ s ⦃i j : ι⦄, i ≠ j → ∀ (a : S i) (b : S j),
    |(G.cost i (update s i a) - G.cost i s) +
      (G.cost j (update (update s i a) j b) - G.cost j (update s i a)) -
      (G.cost i (update (update s i a) j b) - G.cost i (update s j b)) -
      (G.cost j (update s j b) - G.cost j s)| ≤ δ i j

/-- A minimum of an approximate potential is a pure approximate equilibrium. -/
theorem IsApproxPotential.exists_approxPureNash [Finite (∀ i, S i)]
    [Nonempty (∀ i, S i)] {ε : ι → ℝ} {Φ : (∀ i, S i) → ℝ}
    (hΦ : G.IsApproxPotential ε Φ) :
    ∃ s, ∀ i (a : S i), G.cost i s ≤ G.cost i (update s i a) + ε i := by
  obtain ⟨s, hs⟩ := Finite.exists_min Φ
  refine ⟨s, fun i a => ?_⟩
  have herror := (abs_le.1 (hΦ s i a)).2
  linarith [hs (update s i a)]

private theorem abs_sweepCost_parallel_sub_le {δ : ι → ι → ℝ}
    (hG : G.HasFourCycleBound δ) (i : ι) (L : List ι) (hi : i ∉ L)
    (cur s : ∀ k, S k) (a : S i) :
    |sweepCost G L (update cur i a) s - sweepCost G L cur s -
      ((G.cost i (update (sweepProfile L cur s) i a) - G.cost i (sweepProfile L cur s)) -
        (G.cost i (update cur i a) - G.cost i cur))| ≤ (L.map (δ i)).sum := by
  induction L generalizing cur with
  | nil => simp [sweepCost, sweepProfile]
  | cons j L ih =>
      have hij : i ≠ j := fun h => hi (List.mem_cons.2 (.inl h))
      have hiL : i ∉ L := fun h => hi (List.mem_cons.2 (.inr h))
      let u := update cur j (s j)
      let e := (G.cost i (update cur i a) - G.cost i cur) +
        (G.cost j (update (update cur i a) j (s j)) - G.cost j (update cur i a)) -
        (G.cost i (update (update cur i a) j (s j)) - G.cost i u) -
        (G.cost j u - G.cost j cur)
      let r := sweepCost G L (update u i a) s - sweepCost G L u s -
        ((G.cost i (update (sweepProfile L u s) i a) - G.cost i (sweepProfile L u s)) -
          (G.cost i (update u i a) - G.cost i u))
      have he : |e| ≤ δ i j := hG cur hij a (s j)
      have hr : |r| ≤ (L.map (δ i)).sum := ih hiL u
      change _ ≤ δ i j + (L.map (δ i)).sum
      calc
        _ = |e + r| := by
          dsimp only [e, r, u]
          simp only [sweepCost, sweepProfile, update_comm hij a (s j) cur]
          congr 1
          ring
        _ ≤ |e| + |r| := abs_add_le e r
        _ ≤ δ i j + (L.map (δ i)).sum := add_le_add he hr

private theorem abs_sweepCost_deviation_le {δ : ι → ι → ℝ}
    (hG : G.HasFourCycleBound δ) (L : List ι) (hL : L.Nodup) (i : ι) (hi : i ∈ L)
    (cur s : ∀ k, S k) (a : S i) :
    |sweepCost G L cur (update s i a) - sweepCost G L cur s -
      (G.cost i (sweepProfile L cur (update s i a)) - G.cost i (sweepProfile L cur s))| ≤
      ((L.drop (L.idxOf i + 1)).map (δ i)).sum := by
  induction L generalizing cur with
  | nil => simp at hi
  | cons j L ih =>
      obtain ⟨hjL, hnd⟩ := List.nodup_cons.1 hL
      by_cases hji : j = i
      · subst j
        have ht (v : ∀ k, S k) :
            sweepCost G L v (update s i a) = sweepCost G L v s :=
          sweepCost_congr_of_notMem G hjL v s a
        have hlast :
            sweepProfile L (update cur i a) (update s i a) =
              update (sweepProfile L (update cur i (s i)) s) i a := by
          funext k
          by_cases hki : k = i
          · subst k
            simp [sweepProfile_apply, hjL]
          · simp [sweepProfile_apply, update_of_ne hki]
        have hp := abs_sweepCost_parallel_sub_le hG i L hjL (update cur i (s i)) s a
        simp only [update_idem] at hp
        simp only [sweepCost, update_self, ht, sweepProfile, hlast,
          List.idxOf_cons_self, Nat.zero_add, List.drop_succ_cons, List.drop_zero]
        convert hp using 1
        congr 1
        ring
      · have hiL : i ∈ L :=
          (List.mem_cons.1 hi).resolve_left (Ne.symm hji)
        have hp := ih hnd hiL (update cur j (s j))
        simp only [sweepCost, update_of_ne hji, sweepProfile, List.idxOf_cons,
          beq_iff_eq, hji, ↓reduceIte, List.drop_succ_cons]
        convert hp using 1
        congr 1
        ring

/-- An explicit coordinate sweep has deviation error bounded by the rectangle errors with
players later in the supplied order. The order contains every player exactly once; the strategy
sets need not be finite. In particular, the last player has zero error. -/
theorem HasFourCycleBound.isApproxPotential_sweepCost {δ : ι → ι → ℝ}
    (hG : G.HasFourCycleBound δ) (order : List ι) (hnd : order.Nodup)
    (hcover : ∀ i, i ∈ order) (z : ∀ i, S i) :
    G.IsApproxPotential (fun i => ((order.drop (order.idxOf i + 1)).map (δ i)).sum)
      (sweepCost G order z) := by
  have hlast (t : ∀ i, S i) : sweepProfile order z t = t := by
    funext i
    simp [sweepProfile_apply, hcover i]
  intro s i a
  simpa only [hlast] using
    abs_sweepCost_deviation_le hG order hnd i (hcover i) z s a

/-- In a finite nonempty game, pairwise rectangle-error bounds give one pure profile whose
deviation gain for each player is at most its sum of suffix errors. Choosing an order with small
weighted suffixes gives the corresponding uniform or player-wise approximation guarantee. -/
theorem HasFourCycleBound.exists_approxPureNash [Finite (∀ i, S i)]
    [Nonempty (∀ i, S i)] {δ : ι → ι → ℝ} (hG : G.HasFourCycleBound δ)
    (order : List ι) (hnd : order.Nodup) (hcover : ∀ i, i ∈ order) :
    ∃ s, ∀ i (a : S i), G.cost i s ≤ G.cost i (update s i a) +
      ((order.drop (order.idxOf i + 1)).map (δ i)).sum :=
  (hG.isApproxPotential_sweepCost order hnd hcover
    (Classical.choice inferInstance)).exists_approxPureNash

end Cslib.GameTheory.CostGame
