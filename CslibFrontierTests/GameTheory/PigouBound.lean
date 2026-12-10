/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Congestion.InhomogeneousPigou
import CslibFrontier.GameTheory.Congestion.PigouBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Pigou bound

Checked instances of the Pigou bound for nonatomic selfish routing:

* Pigou's ratio for `c(x) = x`, rate `1` and `1/2` unit of traffic on the first link is `4/3`.
* The Pigou bound of constant latencies is `1` and that of affine latencies (`d = 1`) is `4/3`.
* With quadratic latencies the Wardrop equilibrium of Pigou's `x ^ 2` network costs `8/5` times a
  feasible flow, more than the affine bound `4/3`, and the polynomial theorem bounds it.
* Allowing polynomials of every degree makes the Pigou bound infinite, so the finiteness hypothesis
  of the general theorem is not automatic.
* The tightness theorem applies to polynomial latencies, and both directions of
  `pigouBound_le_ofReal_iff` hold for affine latencies: `4/3` bounds every game and no `β < 4/3`
  does.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.PigouBound

open Cslib.GameTheory NonatomicCongestionGame

/-- Pigou's original ratio: `c(x) = x`, `r = 1`, `x = 1/2`. -/
example : pigouRatio (fun x => x) 1 (1 / 2) = ENNReal.ofReal (4 / 3) := by
  norm_num [pigouRatio]

/-- Constant latencies (`d = 0`) have Pigou bound `1`: selfish routing is optimal. -/
example : pigouBound (polynomialLatencies 0) = 1 :=
  pigouBound_polynomialLatencies_zero

/-- Affine latencies (`d = 1`) have Pigou bound `4/3`. -/
example : pigouBound (polynomialLatencies 1) = ENNReal.ofReal (4 / 3) :=
  pigouBound_polynomialLatencies_one

/-- Boundary check at `d = 1`: the guarded polynomial theorems (`1 ≤ d`) apply directly at `1`. -/
example :
    0 < 1 - ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ (-((((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ))) ∧
      pigouBound (polynomialLatencies 1) =
        ENNReal.ofReal
          (1 - ((1 : ℕ) : ℝ) *
            (((1 : ℕ) : ℝ) + 1) ^ (-((((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ))))⁻¹ ∧
      ∃ (G : NonatomicCongestionGame Unit (Fin 2) (Fin 2)) (f g : Fin 2 → ℝ),
        (∀ e, G.latency e ∈ polynomialLatencies 1) ∧ G.IsWardrop f ∧ G.IsFeasible g ∧
          0 < G.cost g ∧
          G.cost f =
            (1 - ((1 : ℕ) : ℝ) *
              (((1 : ℕ) : ℝ) + 1) ^ (-((((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ))))⁻¹ * G.cost g :=
  ⟨one_sub_pigouConst_pos le_rfl, pigouBound_polynomialLatencies le_rfl,
    exists_cost_eq_mul_of_mem_polynomialLatencies le_rfl⟩

/-- Pigou's quadratic network: latency `x ^ 2` and `1`, one unit of traffic. -/
noncomputable abbrev quadratic : NonatomicCongestionGame Unit (Fin 2) (Fin 2) :=
  pigouNetwork (fun x => x ^ 2) 1

theorem quadratic_latency_mem (e : Fin 2) : quadratic.latency e ∈ polynomialLatencies 2 := by
  fin_cases e
  · exact pow_mem_polynomialLatencies 2
  · exact const_mem_polynomialLatencies _ (pow_nonneg zero_le_one 2)

/-- In the quadratic network the equilibrium costs `8/5` times the even split, which exceeds the
affine bound `4/3`. -/
example : quadratic.cost ![1, 0] = 8 / 5 * quadratic.cost ![1 / 2, 1 / 2] ∧
    ¬ quadratic.cost ![1, 0] ≤ 4 / 3 * quadratic.cost ![1 / 2, 1 / 2] := by
  rw [pigouNetwork_cost, pigouNetwork_cost]
  norm_num

/-- The polynomial theorem bounds every feasible flow of the quadratic network. -/
example (g : Fin 2 → ℝ) (hg : quadratic.IsFeasible g) :
    quadratic.cost ![1, 0] ≤
      (1 - ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1) ^ (-((((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ))))⁻¹ *
        quadratic.cost g :=
  (pigouNetwork_isWardrop _ zero_le_one).cost_le_of_mem_polynomialLatencies (by decide)
    quadratic_latency_mem hg

/-- Polynomials of unbounded degree have infinite Pigou bound: with `x ^ n` for large `n` and
`1 - 1/k` units on the first link, the ratio exceeds `k / 2`. -/
example : pigouBound (⋃ d, polynomialLatencies d) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  set k : ℝ := 2 * M + 2 with hk
  have hk0 : 0 < k := by positivity
  have hk1 : 1 / k < 1 := by rw [div_lt_one hk0]; linarith [M.coe_nonneg]
  have hk1' : 0 < 1 / k := one_div_pos.2 hk0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hk1' (by linarith : 1 - 1 / k < 1)
  have hx : 0 ≤ 1 - 1 / k := by linarith
  have hD : 0 < (1 - 1 / k) * (1 - 1 / k) ^ n + 1 / k := by positivity
  have hDlt : (1 - 1 / k) * (1 - 1 / k) ^ n + 1 / k < 2 / k := by
    have : (1 - 1 / k) * (1 - 1 / k) ^ n ≤ (1 - 1 / k) ^ n :=
      mul_le_of_le_one_left (pow_nonneg hx _) (by linarith)
    rw [show 2 / k = 1 / k + 1 / k by ring]
    linarith
  have hmem : (fun x : ℝ => x ^ n) ∈ ⋃ d, polynomialLatencies d :=
    Set.mem_iUnion.2 ⟨n, pow_mem_polynomialLatencies n⟩
  refine le_trans ?_ (pigouRatio_le_pigouBound hmem zero_le_one hx)
  rw [← ENNReal.ofReal_coe_nnreal, pigouRatio]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [one_pow, mul_one, sub_sub_cancel]
  rw [le_div_iff₀ hD]
  have h2k : (M : ℝ) * (2 / k) < 1 := by
    rw [mul_div_assoc', div_lt_one hk0]; linarith
  nlinarith [M.coe_nonneg]

/-- The tightness theorem: for affine latencies, some Pigou-like network beats every ratio below
`4/3`. -/
example : ∃ (G : NonatomicCongestionGame Unit (Fin 2) (Fin 2)) (f g : Fin 2 → ℝ),
    (∀ e, G.latency e ∈ polynomialLatencies 1) ∧ G.IsWardrop f ∧ G.IsFeasible g ∧
      0 < G.cost g ∧ 13 / 10 * G.cost g < G.cost f := by
  refine exists_lt_cost_of_lt_pigouBound (C := polynomialLatencies 1)
    (fun c hc x hx => nonneg_of_mem_polynomialLatencies hc hx)
    (fun c hc => monotoneOn_of_mem_polynomialLatencies hc) const_mem_polynomialLatencies ?_
  rw [pigouBound_polynomialLatencies_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-- The exact worst case, `→`: since the Pigou bound of affine latencies is `4/3`, every game with
latencies in `polynomialLatencies 1`, of any topology, has price of anarchy at most `4/3`. -/
example (K P E : Type) [Fintype P] [Finite E] [DecidableEq K] [DecidableEq E]
    (G : NonatomicCongestionGame K P E) (f g : P → ℝ)
    (hG : ∀ e, G.latency e ∈ polynomialLatencies 1)
    (hf : G.IsWardrop f) (hg : G.IsFeasible g) : G.cost f ≤ 4 / 3 * G.cost g :=
  (pigouBound_le_ofReal_iff (fun _ hc _ hx => nonneg_of_mem_polynomialLatencies hc hx)
    (fun _ hc => monotoneOn_of_mem_polynomialLatencies hc) const_mem_polynomialLatencies).1
    pigouBound_polynomialLatencies_one.le K P E G f g hG hf hg

/-- The exact worst case, `←`: no ratio `β < 4/3` bounds the price of anarchy of all games with
affine latencies. -/
example {β : ℝ} (hβ : β < 4 / 3) : ¬ ∀ (K P E : Type) [Fintype P] [Finite E] [DecidableEq K]
    [DecidableEq E] (G : NonatomicCongestionGame K P E) (f g : P → ℝ),
      (∀ e, G.latency e ∈ polynomialLatencies 1) → G.IsWardrop f → G.IsFeasible g →
        G.cost f ≤ β * G.cost g := by
  rw [← pigouBound_le_ofReal_iff (fun _ hc _ hx => nonneg_of_mem_polynomialLatencies hc hx)
    (fun _ hc => monotoneOn_of_mem_polynomialLatencies hc) const_mem_polynomialLatencies,
    pigouBound_polynomialLatencies_one, not_le]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hβ

end CslibFrontierTests.GameTheory.PigouBound

/-!
# Inhomogeneous Pigou tightness

Checked witnesses and boundary cases for
`CslibFrontier.GameTheory.Congestion.InhomogeneousPigou`:

* **No constant functions required**: for the constant-free inhomogeneous class
  `C = {x ↦ x + 1, x ↦ x ^ 2}`, `IsInhomogeneous C` holds via `x ↦ x + 1`, `pigouBound C` exceeds
  `3 / 2` (since `pigouRatio (· ^ 2) 1 (1 / 2) = 8 / 5`), and
  `exists_lt_cost_of_lt_pigouBound_of_inhomogeneous` produces a single-commodity `unionOfPaths`
  network using only latencies from `C` with price of anarchy strictly greater than `3 / 2`.
* **Necessity of inhomogeneity**: the homogeneous singleton class `{fun x => x}` fails
  `IsInhomogeneous`, has `pigouBound = 4 / 3`, yet every nonatomic congestion game whose latencies
  all equal `id` has price of anarchy at most `1 < 4 / 3`.
-/


namespace CslibFrontierTests.GameTheory.InhomogeneousPigou

open Cslib.GameTheory NonatomicCongestionGame Set
open scoped ENNReal

/-- A constant-free inhomogeneous class: `{x ↦ x + 1, x ↦ x ^ 2}`. -/
def shiftedLinearAndQuadratic : Set (ℝ → ℝ) :=
  {fun x => x + 1, fun x => x ^ 2}

theorem shiftedLinearAndQuadratic_no_const (a : ℝ) :
    (fun _ : ℝ => a) ∉ shiftedLinearAndQuadratic := by
  rintro (h | h)
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    linarith
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    norm_num at h0 h1
    linarith

theorem isInhomogeneous_shiftedLinearAndQuadratic :
    IsInhomogeneous shiftedLinearAndQuadratic :=
  ⟨fun x => x + 1, Or.inl rfl, by norm_num⟩

/-- Even with no constant functions in `shiftedLinearAndQuadratic`, some `unionOfPaths` network
with all latencies in `shiftedLinearAndQuadratic` has price of anarchy strictly above `3 / 2`. -/
example :
    ∃ (q n p : ℕ) (c c₀ : ℝ → ℝ) (r : ℝ) (f g : Fin (n + 1) → ℝ),
      c ∈ shiftedLinearAndQuadratic ∧ c₀ ∈ shiftedLinearAndQuadratic ∧
      (unionOfPaths q n p c c₀ r).IsWardrop f ∧
      (unionOfPaths q n p c c₀ r).IsFeasible g ∧
      0 < (unionOfPaths q n p c c₀ r).cost g ∧
      3 / 2 * (unionOfPaths q n p c c₀ r).cost g < (unionOfPaths q n p c c₀ r).cost f := by
  refine exists_lt_cost_of_lt_pigouBound_of_inhomogeneous
    (C := shiftedLinearAndQuadratic) ?_ ?_ ?_ isInhomogeneous_shiftedLinearAndQuadratic ?_
  · rintro c (rfl | rfl) x hx
    · linarith
    · exact sq_nonneg x
  · rintro c (rfl | rfl) x hx y hy hxy
    · linarith
    · nlinarith [mem_Ici.1 hx, mem_Ici.1 hy]
  · rintro c (rfl | rfl)
    · exact (continuous_id.add continuous_const).continuousOn
    · exact (continuous_pow 2).continuousOn
  · have hratio : ENNReal.ofReal (3 / 2) < pigouRatio (fun x : ℝ => x ^ 2) 1 (1 / 2) := by
      rw [pigouRatio, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num
    exact lt_of_lt_of_le hratio
      (pigouRatio_le_pigouBound (Or.inr rfl) zero_le_one (by norm_num))

/-- Boundary witness showing `IsInhomogeneous` is necessary: the homogeneous singleton class
`{fun x => x}` has `¬ IsInhomogeneous` and `pigouBound = 4 / 3`, yet every Wardrop equilibrium of
every game with latencies in `{fun x => x}` is already socially optimal (`cost f ≤ cost g`). -/
example :
    ¬ IsInhomogeneous ({fun x : ℝ => x} : Set (ℝ → ℝ)) ∧
      ENNReal.ofReal (4 / 3) ≤ pigouBound ({fun x : ℝ => x} : Set (ℝ → ℝ)) ∧
      ∀ (K P E : Type) [Fintype P] [Finite E] [DecidableEq K] [DecidableEq E]
        (G : NonatomicCongestionGame K P E) (f g : P → ℝ),
        (∀ e, G.latency e ∈ ({fun x : ℝ => x} : Set (ℝ → ℝ))) →
        G.IsWardrop f → G.IsFeasible g → G.cost f ≤ G.cost g := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hc, hpos⟩
    rw [Set.mem_singleton_iff] at hc
    subst hc
    exact lt_irrefl 0 hpos
  · refine le_of_eq_of_le ?_
      (pigouRatio_le_pigouBound (C := {fun x : ℝ => x}) (x := 1 / 2) rfl zero_le_one (by norm_num))
    norm_num [pigouRatio]
  · intro K P E _ _ _ _ G f g hG hf hg
    have := Fintype.ofFinite E
    have hl : ∀ e x, G.latency e x = x := fun e x => by
      have h := Set.mem_singleton_iff.1 (hG e)
      exact congrFun h x
    have hvi := hf.cost_le_sum_mul_pathLatency hg
    simp only [pathLatency] at hvi
    rw [G.sum_mul_sum_resources g, G.cost_eq_sum_edgeFlow] at hvi
    rw [G.cost_eq_sum_edgeFlow, G.cost_eq_sum_edgeFlow]
    simp_rw [hl] at hvi ⊢
    have hsq : 0 ≤ ∑ e : E, (G.edgeFlow f e - G.edgeFlow g e) ^ 2 :=
      Finset.sum_nonneg fun e _ => sq_nonneg _
    have hexpand : ∑ e : E, (G.edgeFlow f e - G.edgeFlow g e) ^ 2 =
        (∑ e : E, G.edgeFlow f e * G.edgeFlow f e) -
          2 * (∑ e : E, G.edgeFlow g e * G.edgeFlow f e) +
          ∑ e : E, G.edgeFlow g e * G.edgeFlow g e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith

end CslibFrontierTests.GameTheory.InhomogeneousPigou
