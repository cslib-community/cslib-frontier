/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WalkExpansionBisection
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.SimpleGraph.WalkExpansionBisection`

1. **Concrete closed witnesses (zero unbound variables):**
   * The hexagonal prism `hexPrismGraph` (`C₆ □ K₂` on `Fin 6 × Fin 2`, `12` vertices): a closed
     3-regular **bipartite** cubic Ramanujan graph with minimum eigenvalue `-3` (so two-sided
     `d - max_{i ≥ 2} |λ_i| = 0` is trivial) and nontrivial spectral upper bound `lam = 2`.
     `SimpleGraph.walk2_oneSided_le_card_interedges` proves `4 ≤ #(hexPrismGraph.interedges S₀ S₀ᶜ)`
     on the balanced cut `S₀` (strictly beating 1-step Alon–Milman's `(3 - 2) * 36 / 12 = 3`, and
     attained at `#(hexPrismGraph.interedges S₀ S₀ᶜ) = 4`), while
     `SimpleGraph.walk_two_le_mul_card_interedges`,
     `SimpleGraph.walk_three_sub_mul_le_card_interedges`,
     `SimpleGraph.walk3_oneSided_le_card_interedges`,
     `SimpleGraph.ramanujan_walk3_le_card_interedges`, and
     `SimpleGraph.cubic_ramanujan_bisection_le_card_interedges` are all checked on `hexPrismGraph`.
   * Closed `Cslib.Ramanujan.IsRamanujanBipartite` witnesses `K_{4, 4}` (`Fin 8`) and `K_{5, 5}`
     (`Fin 10`) exercising `Cslib.Ramanujan.IsRamanujanBipartite.rayleigh_le`,
     `SimpleGraph.quartic_ramanujan_bisection_le_card_interedges` (`> 0.17607 |V|`), and
     `SimpleGraph.quintic_ramanujan_bisection_le_card_interedges` (`(5 / 18) |V| = (50 / 180) |V|`).
2. **Dominance and regime-reversal checks:**
   * Strict numerical corollaries `> (7598 / 100000) |V|` (`d = 3`) and `> (17607 / 100000) |V|`
     (`d = 4`) for `1 ≤ |V|`, compared against 2-step `> (6169 / 100000) |V|` at `d = 3`.
   * Exact regime boundaries: 2-step strictly beats 1-step iff `d - 2 < lam < d`, **loses to
     1-step whenever `lam < d - 2`** (hence for all `d ≥ 7` on Ramanujan graphs), and
     `ramanujan_walk3_le_card_interedges` **loses to 1-step for every `d ≥ 6`**.
3. **Standard-axiom audits (`#guard_msgs in #print axioms`)** on every public theorem.
-/

public section

namespace CslibFrontierTests.WalkExpansionBisection

open Finset Matrix SimpleGraph
open scoped BigOperators

/-! ### 1. Concrete closed witnesses (zero unbound variables) -/

/-- The hexagonal prism `C₆ □ K₂` on `Fin 6 × Fin 2` (`12` vertices, `3`-regular, bipartite). -/
@[expose]
def hexPrismGraph : SimpleGraph (Fin 6 × Fin 2) where
  Adj u v := (u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h2, h1 | h1⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2.symm, Or.inr h1⟩
    · exact Or.inl ⟨h2.symm, Or.inl h1⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, h1 | h1⟩ | ⟨_, h2⟩
    · revert u; decide
    · revert u; decide
    · exact h2 rfl⟩

instance : DecidableRel hexPrismGraph.Adj := fun u v => by
  unfold hexPrismGraph
  infer_instance

theorem hexPrismGraph_regular : hexPrismGraph.IsRegularOfDegree 3 := by
  intro u; revert u; decide

theorem hexPrismGraph_neighborFinset (i : Fin 6) (b : Fin 2) :
    hexPrismGraph.neighborFinset (i, b) = {(i + 1, b), (i - 1, b), (i, b + 1)} := by
  revert i b; decide

theorem hexPrismGraph_mulVec_apply (z : Fin 6 × Fin 2 → ℝ) (i : Fin 6) (b : Fin 2) :
    (hexPrismGraph.adjMatrix ℝ *ᵥ z) (i, b) =
      z (i + 1, b) + z (i - 1, b) + z (i, b + 1) := by
  have h12 : (i + 1, b) ∉ ({(i - 1, b), (i, b + 1)} : Finset (Fin 6 × Fin 2)) := by
    revert i b; decide
  have h23 : (i - 1, b) ≠ (i, b + 1) := by revert i b; decide
  rw [adjMatrix_mulVec_apply, hexPrismGraph_neighborFinset, sum_insert h12,
    sum_pair h23, add_assoc]

/-- Concrete witness that `hexPrismGraph` is bipartite with minimum Rayleigh quotient `-3 = -d`
on mean-zero vectors, so two-sided `d - max_{i ≥ 2} |λ_i|` gives the trivial bound `0`. -/
theorem hexPrismGraph_bipartite_eigenvalue_neg_three :
    let zBip : Fin 6 × Fin 2 → ℝ := fun u => if (u.1.val + u.2.val) % 2 = 0 then 1 else -1
    (∑ v, zBip v = 0) ∧ (zBip ⬝ᵥ zBip = 12) ∧
      (zBip ⬝ᵥ (hexPrismGraph.adjMatrix ℝ *ᵥ zBip) = -36) := by
  intro zBip
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_six, Fin.sum_univ_two, zBip]
    norm_num
  · change ∑ v, zBip v * zBip v = 12
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_six, Fin.sum_univ_two, zBip]
    norm_num
  · change ∑ u, zBip u * (hexPrismGraph.adjMatrix ℝ *ᵥ zBip) u = -36
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_six, Fin.sum_univ_two, hexPrismGraph_mulVec_apply, zBip]
    norm_num

/-- Integer sum-of-squares proof that every mean-zero vector on `hexPrismGraph` has Rayleigh
quotient `≤ 2`. -/
theorem hexPrismGraph_spec_two (z : Fin 6 × Fin 2 → ℝ) (hz : ∑ v, z v = 0) :
    z ⬝ᵥ (hexPrismGraph.adjMatrix ℝ *ᵥ z) ≤ 2 * (z ⬝ᵥ z) := by
  change ∑ u, z u * (hexPrismGraph.adjMatrix ℝ *ᵥ z) u ≤ 2 * ∑ v, z v * z v
  rw [Fintype.sum_prod_type] at hz ⊢
  simp only [Fin.sum_univ_six, Fin.sum_univ_two, hexPrismGraph_mulVec_apply] at hz ⊢
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_six, Fin.sum_univ_two]
  have h01 : (0 : Fin 6) + 1 = 1 := rfl
  have h0m : (0 : Fin 6) - 1 = 5 := rfl
  have h11 : (1 : Fin 6) + 1 = 2 := rfl
  have h1m : (1 : Fin 6) - 1 = 0 := rfl
  have h21 : (2 : Fin 6) + 1 = 3 := rfl
  have h2m : (2 : Fin 6) - 1 = 1 := rfl
  have h31 : (3 : Fin 6) + 1 = 4 := rfl
  have h3m : (3 : Fin 6) - 1 = 2 := rfl
  have h41 : (4 : Fin 6) + 1 = 5 := rfl
  have h4m : (4 : Fin 6) - 1 = 3 := rfl
  have h51 : (5 : Fin 6) + 1 = 0 := rfl
  have h5m : (5 : Fin 6) - 1 = 4 := rfl
  have hb0 : (0 : Fin 2) + 1 = 1 := rfl
  have hb1 : (1 : Fin 2) + 1 = 0 := rfl
  rw [h01, h0m, h11, h1m, h21, h2m, h31, h3m, h41, h4m, h51, h5m, hb0, hb1]
  set x0 : ℝ := z (0, 0) + z (0, 1)
  set x1 : ℝ := z (1, 0) + z (1, 1)
  set x2 : ℝ := z (2, 0) + z (2, 1)
  set x3 : ℝ := z (3, 0) + z (3, 1)
  set x4 : ℝ := z (4, 0) + z (4, 1)
  set x5 : ℝ := z (5, 0) + z (5, 1)
  set y0 : ℝ := z (0, 0) - z (0, 1)
  set y1 : ℝ := z (1, 0) - z (1, 1)
  set y2 : ℝ := z (2, 0) - z (2, 1)
  set y3 : ℝ := z (3, 0) - z (3, 1)
  set y4 : ℝ := z (4, 0) - z (4, 1)
  set y5 : ℝ := z (5, 0) - z (5, 1)
  have hsos :
      12 * (2 * ((z (0, 0) * z (0, 0) + z (0, 1) * z (0, 1)) +
          (z (1, 0) * z (1, 0) + z (1, 1) * z (1, 1)) +
          (z (2, 0) * z (2, 0) + z (2, 1) * z (2, 1)) +
          (z (3, 0) * z (3, 0) + z (3, 1) * z (3, 1)) +
          (z (4, 0) * z (4, 0) + z (4, 1) * z (4, 1)) +
          (z (5, 0) * z (5, 0) + z (5, 1) * z (5, 1))) -
        ((z (0, 0) * (z (1, 0) + z (5, 0) + z (0, 1)) +
            z (0, 1) * (z (1, 1) + z (5, 1) + z (0, 0))) +
          (z (1, 0) * (z (2, 0) + z (0, 0) + z (1, 1)) +
            z (1, 1) * (z (2, 1) + z (0, 1) + z (1, 0))) +
          (z (2, 0) * (z (3, 0) + z (1, 0) + z (2, 1)) +
            z (2, 1) * (z (3, 1) + z (1, 1) + z (2, 0))) +
          (z (3, 0) * (z (4, 0) + z (2, 0) + z (3, 1)) +
            z (3, 1) * (z (4, 1) + z (2, 1) + z (3, 0))) +
          (z (4, 0) * (z (5, 0) + z (3, 0) + z (4, 1)) +
            z (4, 1) * (z (5, 1) + z (3, 1) + z (4, 0))) +
          (z (5, 0) * (z (0, 0) + z (4, 0) + z (5, 1)) +
            z (5, 1) * (z (0, 1) + z (4, 1) + z (5, 0))))) +
        (x0 + x1 + x2 + x3 + x4 + x5) ^ 2 =
      3 * (x0 - x1 + x2 - x3 + x4 - x5) ^ 2 +
        (2 * x0 - x1 - x2 + 2 * x3 - x4 - x5) ^ 2 +
        3 * (x1 - x2 + x4 - x5) ^ 2 +
        6 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 + y5 ^ 2 +
          (y0 - y1) ^ 2 + (y1 - y2) ^ 2 + (y2 - y3) ^ 2 +
          (y3 - y4) ^ 2 + (y4 - y5) ^ 2 + (y5 - y0) ^ 2) := by
    simp only [x0, x1, x2, x3, x4, x5, y0, y1, y2, y3, y4, y5]
    ring
  have hsum_x : x0 + x1 + x2 + x3 + x4 + x5 = 0 := by
    simp only [x0, x1, x2, x3, x4, x5]; linarith
  have hnonneg :
      0 ≤ 3 * (x0 - x1 + x2 - x3 + x4 - x5) ^ 2 +
        (2 * x0 - x1 - x2 + 2 * x3 - x4 - x5) ^ 2 +
        3 * (x1 - x2 + x4 - x5) ^ 2 +
        6 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 + y5 ^ 2 +
          (y0 - y1) ^ 2 + (y1 - y2) ^ 2 + (y2 - y3) ^ 2 +
          (y3 - y4) ^ 2 + (y4 - y5) ^ 2 + (y5 - y0) ^ 2) := by positivity
  rw [hsum_x] at hsos
  linarith

theorem hexPrismGraph_spec_ramanujan (z : Fin 6 × Fin 2 → ℝ) (hz : ∑ v, z v = 0) :
    z ⬝ᵥ (hexPrismGraph.adjMatrix ℝ *ᵥ z) ≤ 2 * Real.sqrt 2 * (z ⬝ᵥ z) := by
  have h2 := hexPrismGraph_spec_two z hz
  have hsq : 0 ≤ z ⬝ᵥ z := sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) hsq)

/-- Closed witness bundle on `hexPrismGraph`: on `S₀ = {u | u.1.val < 3}` (`2 * #S₀ = 12`),
`walk2_oneSided_le_card_interedges` gives `(18 / 5 : ℝ) ≤ #E = 4` and `walk3_oneSided` at
`lam = 2` gives `(24 / 7 : ℝ) ≤ #E = 4` (both rounding up to `4 ≤ #E = 4` in `ℕ`, strictly
beating 1-step's `3`), while `walk_two_le_mul_card_interedges`,
`walk_three_sub_mul_le_card_interedges`, `ramanujan_walk3_le_card_interedges`, and
`cubic_ramanujan_bisection_le_card_interedges` all hold on the same closed instance. -/
example :
    let S₀ : Finset (Fin 6 × Fin 2) := univ.filter fun u => u.1.val < 3
    #(hexPrismGraph.interedges S₀ S₀ᶜ) = 4 ∧
      (18 / 5 : ℝ) ≤ (#(hexPrismGraph.interedges S₀ S₀ᶜ) : ℝ) ∧
      (24 / 7 : ℝ) ≤ (#(hexPrismGraph.interedges S₀ S₀ᶜ) : ℝ) ∧
      4 ≤ #(hexPrismGraph.interedges S₀ S₀ᶜ) ∧
      ((9 - 4 * Real.sqrt 2) / 44) * 12 ≤ (#(hexPrismGraph.interedges S₀ S₀ᶜ) : ℝ) ∧
      (fun v => if v ∈ S₀ then (1 : ℝ) else 0) ⬝ᵥ
          ((((3 : ℝ) ^ 2) • (1 : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℝ) -
              (hexPrismGraph.adjMatrix ℝ) ^ 2) *ᵥ
            fun v => if v ∈ S₀ then (1 : ℝ) else 0) ≤ 16 ∧
      (fun v => if v ∈ S₀ then (1 : ℝ) else 0) ⬝ᵥ
          (((((3 : ℝ) ^ 3) • (1 : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℝ) -
                (hexPrismGraph.adjMatrix ℝ) ^ 3) -
              (3 * ((3 : ℝ) - 1)) •
                ((3 : ℝ) • (1 : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℝ) -
                  hexPrismGraph.adjMatrix ℝ)) *ᵥ
            fun v => if v ∈ S₀ then (1 : ℝ) else 0) ≤ 44 := by
  intro S₀
  have hcardV : Fintype.card (Fin 6 × Fin 2) = 12 := by decide
  have hcardS : #S₀ = 6 := by decide
  have hcardSc : #S₀ᶜ = 6 := by decide
  have hcardC : #(hexPrismGraph.interedges S₀ S₀ᶜ) = 4 := by decide
  have hw2 := walk2_oneSided_le_card_interedges hexPrismGraph hexPrismGraph_regular
    (lam := 2) hexPrismGraph_spec_two S₀
  have hw3 := walk3_oneSided_le_card_interedges hexPrismGraph hexPrismGraph_regular
    (lam := 2) hexPrismGraph_spec_two S₀
  rw [hcardV, hcardS, hcardSc] at hw2 hw3
  have h18_5 : (18 / 5 : ℝ) ≤ (#(hexPrismGraph.interedges S₀ S₀ᶜ) : ℝ) := by
    norm_num at hw2 ⊢; linarith
  have h24_7 : (24 / 7 : ℝ) ≤ (#(hexPrismGraph.interedges S₀ S₀ᶜ) : ℝ) := by
    norm_num at hw3 ⊢; linarith
  have hge4 : 4 ≤ #(hexPrismGraph.interedges S₀ S₀ᶜ) := by
    have hlt : (3 : ℝ) < (#(hexPrismGraph.interedges S₀ S₀ᶜ) : ℝ) := by linarith
    exact_mod_cast hlt
  have hbis := cubic_ramanujan_bisection_le_card_interedges hexPrismGraph hexPrismGraph_regular
    hexPrismGraph_spec_ramanujan (S := S₀) (by rw [hcardS, hcardV])
  rw [hcardV] at hbis
  have hw2_comb := walk_two_le_mul_card_interedges hexPrismGraph hexPrismGraph_regular S₀
  have hw3_comb := walk_three_sub_mul_le_card_interedges hexPrismGraph hexPrismGraph_regular S₀
  rw [hcardC] at hw2_comb hw3_comb
  exact ⟨hcardC, h18_5, h24_7, hge4, by simpa only [Nat.cast_ofNat] using hbis,
    by norm_num at hw2_comb ⊢; exact hw2_comb,
    by norm_num at hw3_comb ⊢; exact hw3_comb⟩

/-- Complete balanced bipartite graph `K_{d, d}` on `Fin (2 * d)` as a closed `IsRamanujanBipartite`
instance. -/
@[expose]
def completeBipReg (d : ℕ) : SimpleGraph (Fin (2 * d)) where
  Adj u v := (u.val < d ∧ d ≤ v.val) ∨ (d ≤ u.val ∧ v.val < d)
  symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance (d : ℕ) : DecidableRel (completeBipReg d).Adj := fun u v => by
  unfold completeBipReg; infer_instance

theorem isRamanujanBipartite_completeBipReg {d : ℕ}
    (hreg : (completeBipReg d).IsRegularOfDegree d) :
    Cslib.Ramanujan.IsRamanujanBipartite (completeBipReg d) d := by
  let c : (completeBipReg d).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun u => decide (u.val < d)) fun {u v} hadj => by
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hnv : ¬ v.val < d := by omega
        simp only [h1, hnv, decide_true, decide_false, ne_eq, Bool.true_eq_false, not_false_eq_true]
      · have hnu : ¬ u.val < d := by omega
        simp only [hnu, h2, decide_false, decide_true, ne_eq, Bool.false_eq_true, not_false_eq_true]
  refine ⟨hreg, c, fun f hf1 hf2 => ?_⟩
  let sL : ℝ := ∑ v : Fin (2 * d), if v.val < d then f v else 0
  let sR : ℝ := ∑ v : Fin (2 * d), if d ≤ v.val then f v else 0
  have hsum : sL + sR = 0 := by
    have hpt : ∀ v : Fin (2 * d),
        (if v.val < d then f v else 0) + (if d ≤ v.val then f v else 0) = f v := fun v => by
      by_cases hv : v.val < d
      · have hnv : ¬ d ≤ v.val := by omega
        simp only [hv, hnv, ↓reduceIte, add_zero]
      · have hge : d ≤ v.val := by omega
        simp only [hv, hge, ↓reduceIte, zero_add]
    simpa only [sL, sR, ← sum_add_distrib, hpt] using hf1
  have hdiff : sL - sR = 0 := by
    have hpt : ∀ v : Fin (2 * d),
        (if c v then (1 : ℝ) else -1) * f v =
          (if v.val < d then f v else 0) - (if d ≤ v.val then f v else 0) := fun v => by
      change (if decide (v.val < d) = true then (1 : ℝ) else -1) * f v = _
      by_cases hv : v.val < d
      · have hnv : ¬ d ≤ v.val := by omega
        simp only [hv, hnv, decide_true, ↓reduceIte, one_mul, sub_zero]
      · have hge : d ≤ v.val := by omega
        simp only [hv, hge, decide_false, Bool.false_eq_true, ↓reduceIte, neg_one_mul, zero_sub]
    simpa only [sL, sR, ← sum_sub_distrib, hpt] using hf2
  have hsL : sL = 0 := by linarith
  have hsR : sR = 0 := by linarith
  have hAz : (completeBipReg d).adjMatrix ℝ *ᵥ f = 0 := by
    ext u
    rw [adjMatrix_mulVec_apply, Pi.zero_apply]
    by_cases hu : u.val < d
    · have hnb : (completeBipReg d).neighborFinset u = univ.filter (fun v => d ≤ v.val) := by
        ext v; rw [mem_neighborFinset, mem_filter]
        simp only [completeBipReg, mem_univ, true_and]; omega
      rw [hnb, sum_filter]; exact hsR
    · have hnb : (completeBipReg d).neighborFinset u = univ.filter (fun v => v.val < d) := by
        ext v; rw [mem_neighborFinset, mem_filter]
        simp only [completeBipReg, mem_univ, true_and]; omega
      rw [hnb, sum_filter]; exact hsL
  rw [hAz, dotProduct_zero, abs_zero]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => mul_self_nonneg _)

/-- Closed `IsRamanujanBipartite` checks for `d = 4` (`K_{4, 4}`) and `d = 5` (`K_{5, 5}`),
exercising `IsRamanujanBipartite.rayleigh_le`, `quartic_ramanujan_bisection_le_card_interedges`,
and `quintic_ramanujan_bisection_le_card_interedges` (`5 / 18 = 50 / 180`). -/
example :
    ((28 - 6 * Real.sqrt 3) / 100) * 8 ≤
      (#((completeBipReg 4).interedges (univ.filter fun v : Fin 8 => v.val < 4)
        (univ.filter fun v : Fin 8 => v.val < 4)ᶜ) : ℝ) ∧
    (5 / 18 : ℝ) * 10 ≤
      (#((completeBipReg 5).interedges (univ.filter fun v : Fin 10 => v.val < 5)
        (univ.filter fun v : Fin 10 => v.val < 5)ᶜ) : ℝ) := by
  have hBip4 := isRamanujanBipartite_completeBipReg (d := 4) (by intro u; revert u; decide)
  have hBip5 := isRamanujanBipartite_completeBipReg (d := 5) (by intro u; revert u; decide)
  have h4sub : Real.sqrt (((4 : ℕ) : ℝ) - 1) = Real.sqrt 3 := by norm_num
  have h5sub : 2 * Real.sqrt (((5 : ℕ) : ℝ) - 1) = 4 := by
    rw [show ((5 : ℕ) : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨?_, ?_⟩
  · have h4 := quartic_ramanujan_bisection_le_card_interedges (completeBipReg 4) hBip4.1
      (fun z hz => by simpa only [h4sub] using hBip4.rayleigh_le hz)
      (S := univ.filter fun v : Fin 8 => v.val < 4) (by decide)
    rw [Fintype.card_fin] at h4
    norm_num at h4 ⊢
    exact h4
  · have h5 := quintic_ramanujan_bisection_le_card_interedges (completeBipReg 5) hBip5.1
      (fun z hz => by simpa only [h5sub] using hBip5.rayleigh_le hz)
      (S := univ.filter fun v : Fin 10 => v.val < 5) (by decide)
    rw [Fintype.card_fin] at h5
    norm_num at h5 ⊢
    exact h5

/-! ### 2. Numerical corollaries, dominance regimes, and `d ≥ 6` / `d ≥ 7` regime reversals -/

/-- Numerical rational lower bounds `> (7598 / 100000) |V|` (`d = 3`) and `> (17607 / 100000) |V|`
(`d = 4`) for nonempty balanced cuts (`1 ≤ |V|`). -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 1 ≤ Fintype.card V) {S : Finset V} (hS : 2 * #S = Fintype.card V) :
    (G.IsRegularOfDegree 3 →
      (∀ z : V → ℝ, ∑ v, z v = 0 → z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 2 * Real.sqrt 2 * (z ⬝ᵥ z)) →
        (7598 / 100000 : ℝ) * (Fintype.card V : ℝ) < (#(G.interedges S Sᶜ) : ℝ)) ∧
    (G.IsRegularOfDegree 4 →
      (∀ z : V → ℝ, ∑ v, z v = 0 → z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 2 * Real.sqrt 3 * (z ⬝ᵥ z)) →
        (17607 / 100000 : ℝ) * (Fintype.card V : ℝ) < (#(G.interedges S Sᶜ) : ℝ)) := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.2 hpos
  refine ⟨fun hreg hspec => ?_, fun hreg hspec => ?_⟩
  · have hle := cubic_ramanujan_bisection_le_card_interedges G hreg hspec hS
    have hsqrt2 : Real.sqrt 2 < 70711 / 50000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact (mul_lt_mul_of_pos_right (by linarith) hn_pos).trans_le hle
  · have hle := quartic_ramanujan_bisection_le_card_interedges G hreg hspec hS
    have hsqrt3 : Real.sqrt 3 < 10393 / 6000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact (mul_lt_mul_of_pos_right (by linarith) hn_pos).trans_le hle

/-- Exact 2-step vs. 1-step regime dichotomy (`2 ≤ d`, `lam < d`): 2-step strictly beats 1-step
when `d - 2 < lam`, and **is strictly weaker than 1-step whenever `lam < d - 2`** (in particular
for all `d ≥ 7` at `lam = 2 √(d - 1)`). -/
example {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hhi : lam < (d : ℝ)) :
    ((d : ℝ) - 2 < lam →
      (d : ℝ) - lam < 2 * (d : ℝ) * ((d : ℝ) - lam) / (3 * (d : ℝ) - 2 - lam)) ∧
    (lam < (d : ℝ) - 2 →
      2 * (d : ℝ) * ((d : ℝ) - lam) / (3 * (d : ℝ) - 2 - lam) < (d : ℝ) - lam) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < 3 * (d : ℝ) - 2 - lam := by linarith
  have hpos : 0 < (d : ℝ) - lam := by linarith
  refine ⟨fun hlo => (lt_div_iff₀ hden).2 (by nlinarith),
    fun hlo => (div_lt_iff₀ hden).2 (by nlinarith)⟩

/-- Regime reversal of `ramanujan_walk3_le_card_interedges` for **every `d ≥ 6`**: the 3-step SOS
Ramanujan coefficient is strictly smaller than the 1-step coefficient `d - 2 √(d - 1)` via the
exact factorization `-2 s (s - 1)² (s³ - s² - 2 s - 1) < 0` (`s = √(d - 1) ≥ √5`). -/
example {d : ℕ} (hd : 6 ≤ d) :
    ((d : ℝ) * ((d : ℝ) ^ 2 - 3 * (d : ℝ) + 3) -
        2 * ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) - 1)) /
      (3 * (d : ℝ) ^ 2 - 7 * (d : ℝ) + 5) <
      (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1) := by
  have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
  set s : ℝ := Real.sqrt ((d : ℝ) - 1)
  have hs_sq : s ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs2 : 2 < s := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hden : 0 < 3 * (d : ℝ) ^ 2 - 7 * (d : ℝ) + 5 := by nlinarith
  rw [div_lt_iff₀ hden]
  have hd_eq : (d : ℝ) = s ^ 2 + 1 := by linarith
  have hgap : ((d : ℝ) * ((d : ℝ) ^ 2 - 3 * (d : ℝ) + 3) - 2 * ((d : ℝ) - 1) * s) -
      ((d : ℝ) - 2 * s) * (3 * (d : ℝ) ^ 2 - 7 * (d : ℝ) + 5) =
      -2 * s * (s - 1) ^ 2 * (s ^ 3 - s ^ 2 - 2 * s - 1) := by
    rw [hd_eq]; ring
  have hcub : 0 < s ^ 3 - s ^ 2 - 2 * s - 1 := by
    have h1 : s ^ 3 - s ^ 2 - 2 * s - 1 = (s - 2) * (s ^ 2 + s) - 1 := by ring
    have h2 : 6 < s ^ 2 + s := by linarith
    have h3 : 5 ≤ s ^ 2 := by linarith
    -- For `s = √(d - 1) ≥ √5 > 11 / 5 = 2.2`, `(s - 2)(s² + s) > 0.2 * 7.2 = 1.44 > 1`.
    have hs11 : (11 / 5 : ℝ) < s := by
      rw [show (11 / 5 : ℝ) = Real.sqrt (121 / 25) by
        rw [Real.sqrt_div (by norm_num), show (121 : ℝ) = 11 ^ 2 by norm_num,
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    nlinarith
  have hsq1 : 0 < (s - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hprod : 0 < 2 * s * (s - 1) ^ 2 * (s ^ 3 - s ^ 2 - 2 * s - 1) := by positivity
  linarith

/-! ### 3. Axiom audits on all public theorems -/

/--
info: 'Cslib.Ramanujan.IsRamanujanBipartite.rayleigh_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Ramanujan.IsRamanujanBipartite.rayleigh_le

/--
info: 'Cslib.RotationMap.IsSimple.secondEigenvalue_le_of_isRamanujanBipartite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RotationMap.IsSimple.secondEigenvalue_le_of_isRamanujanBipartite

/--
info: 'SimpleGraph.walk_two_le_mul_card_interedges' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.walk_two_le_mul_card_interedges

/--
info: 'SimpleGraph.walk_three_sub_mul_le_card_interedges' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.walk_three_sub_mul_le_card_interedges

/--
info: 'SimpleGraph.walk2_oneSided_le_card_interedges' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.walk2_oneSided_le_card_interedges

/--
info: 'SimpleGraph.walk3_oneSided_le_card_interedges' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.walk3_oneSided_le_card_interedges

/--
info: 'SimpleGraph.ramanujan_walk3_le_card_interedges' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.ramanujan_walk3_le_card_interedges

/--
info: 'SimpleGraph.cubic_ramanujan_bisection_le_card_interedges' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.cubic_ramanujan_bisection_le_card_interedges

/--
info: 'SimpleGraph.quartic_ramanujan_bisection_le_card_interedges' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.quartic_ramanujan_bisection_le_card_interedges

/--
info: 'SimpleGraph.quintic_ramanujan_bisection_le_card_interedges' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.quintic_ramanujan_bisection_le_card_interedges

/--
info: 'SimpleGraph.exists_connected_bipartite_cubic_bisection' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.exists_connected_bipartite_cubic_bisection

/--
info: 'SimpleGraph.exists_connected_bipartite_quartic_bisection' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.exists_connected_bipartite_quartic_bisection

/--
info: 'SimpleGraph.exists_connected_bipartite_quintic_bisection' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.exists_connected_bipartite_quintic_bisection

/--
info: 'SimpleGraph.exists_connected_bipartite_ramanujan_walk3_family' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.exists_connected_bipartite_ramanujan_walk3_family

end CslibFrontierTests.WalkExpansionBisection
