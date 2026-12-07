/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Algebra.Polynomial.ThreeTermOrthogonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete test instance for `Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily`

Instantiates `DiscreteThreeTermFamily 2` with the degree-2 binary Krawtchouk family
(`K₀ = 1`, `K₁ = 2 - 2X`, `K₂ = 2X² - 4X + 1`) and exercises root counts/simplicity,
interlacing, sign between consecutive smallest roots, `1 ≤ r₁(1)`, and `rayleigh_bound`.
-/

public section

namespace CslibFrontierTests.ThreeTermOrthogonal

open Cslib.ThreeTermOrthogonal Finset Polynomial

/-- Degree-2 binary Krawtchouk family as a concrete `DiscreteThreeTermFamily 2`. -/
@[expose] noncomputable def krawtchouk2 : DiscreteThreeTermFamily 2 where
  poly k :=
    if k = 0 then 1 else if k = 1 then C (-2) * X + C 2 else C 2 * X ^ 2 + C (-4) * X + C 1
  a k := if k = 0 then -1 / 2 else -1
  b _ := 1
  c k := if k = 1 then -1 else -1 / 2
  weight i := if i = 1 then 2 else 1
  dualWeight k := if k = 1 then 1 / 2 else 1
  poly_zero := rfl
  natDegree_poly k hk := by
    rcases k with _ | _ | _ | k
    · exact natDegree_one
    · simp only [Nat.zero_add, one_ne_zero, ↓reduceIte]
      rw [natDegree_add_C, natDegree_C_mul_X (-2) (by norm_num)]
    · simp only [Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
      rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_C_mul_X_pow 2 2 (by norm_num)
      · exact (natDegree_C_mul_le _ _).trans_lt
          (by rw [natDegree_C_mul_X_pow 2 2 (by norm_num)]; simp)
    · omega
  eval_zero_pos k hk := by rcases k with _ | _ | _ | k <;> [norm_num; norm_num; norm_num; omega]
  weight_nonneg i hi := by rcases i with _ | _ | _ | i <;> [norm_num; norm_num; norm_num; omega]
  weight_zero_pos := by norm_num
  orth_poly {k Q} hk hQ := by
    have hdeg : ∀ x : ℝ, Q.eval x = Q.coeff 0 + Q.coeff 1 * x := fun x => by
      rw [eval_eq_sum_range]
      rcases h0 : Q.natDegree with _ | d
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < 1)]
      · have hd : d = 0 := by have := hQ.trans_le hk; omega
        subst hd; simp [sum_range_succ]
    rcases k with _ | _ | _ | k
    · omega
    · simp only [sum_range_succ, sum_range_zero, zero_add, hdeg,
        coeff_eq_zero_of_natDegree_lt hQ]; norm_num
    · simp only [sum_range_succ, sum_range_zero, zero_add, hdeg]; norm_num; ring
    · omega
  dualWeight_zero := rfl
  dualWeight_pos k hk := by rcases k with _ | _ | _ | k <;> [norm_num; norm_num; norm_num; omega]
  a_neg k hk := by rcases k with _ | _ | k <;> [norm_num; norm_num; omega]
  c_neg k hk1 hk := by rcases k with _ | _ | _ | k <;> [omega; norm_num; norm_num; omega]
  three_term_zero _ := by
    have h2 : C (2 : ℝ) = 2 := map_ofNat C 2
    have h2n : C (-2 : ℝ) = -2 := by rw [C_neg, h2]
    have ha : C (-1 / 2 : ℝ) * 2 = -1 := by rw [← h2, ← C_mul]; norm_num
    simp only [↓reduceIte, one_ne_zero, C_1, h2n, h2]
    linear_combination (X - 1) * ha
  three_term k hk1 hk := by
    rcases k with _ | _ | k
    · omega
    · have h2 : C (2 : ℝ) = 2 := map_ofNat C 2
      have h2n : C (-2 : ℝ) = -2 := by rw [C_neg, h2]
      have h4n : C (-4 : ℝ) = -4 := by rw [C_neg, map_ofNat C 4]
      simp only [Nat.zero_add, one_ne_zero, ↓reduceIte, Nat.reduceAdd, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, Nat.sub_self, C_neg, C_1, h2, h2n, h4n]
      ring
    · omega
  dualWeight_mul_c k hk := by rcases k with _ | _ | k <;> [norm_num; norm_num; omega]

example :
    (krawtchouk2.poly 2).roots.card = 2 ∧ (krawtchouk2.poly 2).roots.Nodup ∧
      smallestRoot krawtchouk2.poly 2 < smallestRoot krawtchouk2.poly 1 :=
  ⟨(krawtchouk2.roots_card_and_Ioo le_rfl).1, krawtchouk2.nodup_roots le_rfl,
    krawtchouk2.smallestRoot_succ_lt le_rfl (by omega)⟩

example :
    (krawtchouk2.poly 2).eval (1 / 2) < 0 ∧
      smallestRoot krawtchouk2.poly 2 * 2 ≤
        2 - 2 * Real.sqrt (krawtchouk2.a 0 * krawtchouk2.c 1) := by
  have hr1 : smallestRoot krawtchouk2.poly 1 = 1 :=
    le_antisymm
      (krawtchouk2.smallestRoot_le_of_isRoot le_rfl (by omega) (by dsimp [krawtchouk2]; norm_num))
      (krawtchouk2.one_le_smallestRoot_of_eval_one_nonneg le_rfl (by omega) fun j _ hj => by
        obtain rfl : j = 1 := by omega
        dsimp [krawtchouk2]; norm_num)
  have hr2 : smallestRoot krawtchouk2.poly 2 < 1 / 2 := by
    by_contra hle
    have hpos := krawtchouk2.eval_pos_of_lt_smallestRoot (by omega) le_rfl
      (lt_of_lt_of_le (by norm_num : (2 / 5 : ℝ) < 1 / 2) (not_lt.mp hle))
    have hval : (krawtchouk2.poly 2).eval (2 / 5 : ℝ) = -7 / 25 := by
      dsimp [krawtchouk2]; norm_num
    linarith
  have hneg := krawtchouk2.eval_neg_of_mem_Ioo_smallestRoot le_rfl (by omega)
    ⟨hr2, by rw [hr1]; norm_num⟩
  have hray := krawtchouk2.rayleigh_bound (t := 2) (by omega) le_rfl (fun _ => 1)
  have hb0 : krawtchouk2.b 0 = 1 := rfl
  have hb1 : krawtchouk2.b 1 = 1 := rfl
  simp only [sum_range_succ, sum_range_zero, zero_add, one_pow, mul_one, hb0, hb1] at hray
  exact ⟨hneg, by linarith⟩

end CslibFrontierTests.ThreeTermOrthogonal
