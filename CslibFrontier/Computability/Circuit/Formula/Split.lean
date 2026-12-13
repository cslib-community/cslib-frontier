/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Ring

/-!
# Balanced splits of formulas

Over a basis of fan-in at most two, a formula `F` with `L ≥ 2` leaves has a subformula `G` with
between `L / 3` and `2 L / 3` leaves, found by walking from the root towards the argument with the
most leaves (`Cslib.Circuits.Formula.exists_split`) [Spira1971], [Jukna, Chapter 6][Jukna2012].
Splitting again and again reaches formulas with at most one leaf after `2 ⌈log₂ L⌉` levels
(`Cslib.Circuits.Formula.split_induction`). This is the recursion that balances formulas, for De
Morgan formulas (`Cslib.Circuits.Boolean.exists_formula_depthWith_le_four_mul_clog`) and for
monotone ones (`Cslib.Circuits.Monotone.exists_formula_depthWith_le_four_mul_clog`).

## Main results

* `Cslib.Circuits.Formula.exists_split`: for `L ≥ 2`, a formula with more than `2 L / 3` leaves
  has a subformula with more than `L / 3` and at most `2 L / 3` of them, with its context.
* `Cslib.Circuits.Formula.split_induction`: induction along these splits, `2 ⌈log₂ L⌉` levels deep.

## References

* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Formula

open Finset

variable {σ : Signature} {n : ℕ}

/-- **A balanced split.** In a formula over a basis of fan-in at most two with more than `2 L / 3`
leaves, for `L ≥ 2`, walking towards the argument with the most leaves reaches a subformula `G`
with more than `L / 3` and at most `2 L / 3` leaves. The rest of the formula is a context `C`
with one hole, its last input: plugging `G` into `C` gives back the formula, and plugging a
formula `K` into `C` replaces the leaves of `G` by those of `K`. -/
theorem exists_split (hσ : ∀ op, σ.Arity op ≤ 2) {L : ℕ} (hL : 2 ≤ L) (H : Formula σ n)
    (hH : 2 * L < 3 * H.leafSize) :
    ∃ (G : Formula σ n) (C : Formula σ (n + 1)), C.substLast G = H ∧
      L < 3 * G.leafSize ∧ 3 * G.leafSize ≤ 2 * L ∧
      ∀ K, (C.substLast K).leafSize + G.leafSize = H.leafSize + K.leafSize := by
  induction H with
  | input i =>
    simp only [leafSize_input] at hH
    omega
  | gate op args ih =>
    rw [leafSize_gate] at hH
    have : Nonempty (Fin (σ.Arity op)) := not_isEmpty_iff.1 fun _ => by simp at hH
    -- the argument with the most leaves has at least half of them
    obtain ⟨a, ha⟩ := Finite.exists_max (fun j => (args j).leafSize)
    have hhalf : ∑ j, (args j).leafSize ≤ 2 * (args a).leafSize :=
      (sum_le_card_nsmul univ _ _ fun j _ => ha j).trans <| by
        rw [card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hσ op)
    -- stop at it, or keep walking
    obtain ⟨G, C, hC, h₁, h₂, hls⟩ : ∃ (G : Formula σ n) (C : Formula σ (n + 1)),
        C.substLast G = args a ∧ L < 3 * G.leafSize ∧ 3 * G.leafSize ≤ 2 * L ∧
        ∀ K, (C.substLast K).leafSize + G.leafSize = (args a).leafSize + K.leafSize := by
      by_cases hA : 2 * L < 3 * (args a).leafSize
      · exact ih a hA
      · exact ⟨args a, input (Fin.last n), input_last_substLast _, by omega, by omega,
          fun K => by rw [input_last_substLast, add_comm]⟩
    refine ⟨G, gate op (Function.update (fun j => (args j).lift) a C), ?_, h₁, h₂, fun K => ?_⟩
    · rw [gate_substLast]
      congr 1 with j : 1
      by_cases hj : j = a
      · subst hj
        simpa using hC
      · simp [Function.update_of_ne hj]
    · have hsum : (fun j => ((Function.update (fun j => (args j).lift) a C j).substLast
            K).leafSize) =
          Function.update (fun j => (args j).leafSize) a (C.substLast K).leafSize := by
        funext j
        simpa using Function.apply_update
          (fun _ (F : Formula σ (n + 1)) => (F.substLast K).leafSize) (fun j => (args j).lift) a C j
      rw [gate_substLast, leafSize_gate, leafSize_gate, hsum, sum_update_of_mem (mem_univ a),
        sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ a) fun j => (args j).leafSize]
      have := hls K
      omega

/-- **Induction along balanced splits**, over a basis of fan-in at most two. Suppose that `p k F`
holds whenever `F` has at most one leaf, and that `p (k + 1) (C.substLast G)` follows from `p k G`
and from `p k (C.substLast K)` for all formulas `K` without leaves. Then `p (2 ⌈log₂ L⌉) F` holds
for every formula `F` with `L` leaves: at each split (`exists_split`) the formulas that the step
asks about have at most two thirds of the leaves. -/
theorem split_induction (hσ : ∀ op, σ.Arity op ≤ 2) {p : ℕ → Formula σ n → Prop}
    (small : ∀ k (F : Formula σ n), F.leafSize ≤ 1 → p k F)
    (step : ∀ k (G : Formula σ n) (C : Formula σ (n + 1)), p k G →
      (∀ K : Formula σ n, K.leafSize = 0 → p k (C.substLast K)) → p (k + 1) (C.substLast G))
    (F : Formula σ n) : p (2 * Nat.clog 2 F.leafSize) F := by
  -- `k` levels of splits suffice for `(3 / 2) ^ k` leaves
  have levels (k : ℕ) (F : Formula σ n) (hF : 2 ^ k * F.leafSize ≤ 3 ^ k) : p k F := by
    induction k generalizing F with
    | zero => exact small 0 F (by simpa using hF)
    | succ k ih =>
      by_cases hL : F.leafSize ≤ 1
      · exact small _ F hL
      obtain ⟨G, C, hC, h₁, h₂, hls⟩ := exists_split hσ (L := F.leafSize) (by omega) F (by omega)
      -- a third of the leaves less is small enough for `k`
      have shrink (m : ℕ) (hm : 3 * m ≤ 2 * F.leafSize) : 2 ^ k * m ≤ 3 ^ k := by
        refine Nat.le_of_mul_le_mul_left (c := 3) ?_ (by decide)
        calc 3 * (2 ^ k * m) = 2 ^ k * (3 * m) := by ring
          _ ≤ 2 ^ k * (2 * F.leafSize) := Nat.mul_le_mul_left _ hm
          _ ≤ 3 * 3 ^ k := by simpa only [pow_succ', mul_assoc, mul_left_comm] using hF
      rw [← hC]
      refine step k G C (ih G (shrink _ h₂)) fun K hK => ih _ (shrink _ ?_)
      have := hls K
      omega
  refine levels _ F ?_
  set j := Nat.clog 2 F.leafSize
  calc 2 ^ (2 * j) * F.leafSize ≤ 2 ^ (2 * j) * 2 ^ j :=
        Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _ = 8 ^ j := by rw [← pow_add, show 2 * j + j = 3 * j by ring, pow_mul]; rfl
    _ ≤ 9 ^ j := Nat.pow_le_pow_left (by decide) j
    _ = 3 ^ (2 * j) := by rw [pow_mul]; rfl

end Cslib.Circuits.Formula
