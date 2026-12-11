/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Contraction
public import CslibFrontier.Foundations.Combinatorics.Expander.MetricPoincare
public import CslibFrontier.Foundations.Combinatorics.Expander.Replacement
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Metric Poincaré bounds for balanced replacement and bounded-fiber contraction

Replace each vertex of a graph by a copy of its label graph. Within each copy, choose a vertex
whose mean squared distance to the others is at most their all-pairs mean. Going through these
representatives compares distances in the replacement graph to the two original bounds
(`Cslib.RotationMap.expect_dist_sq_balancedReplacement`).

For a bounded-fiber contraction `RotationMap.contract`, surjectivity onto `W` gives a section to
compare the pair sums, yielding a factor of at most `|Q|²` uniformly in the target pseudometric
space and graph order (`Cslib.RotationMap.hasPoincareBound_contract`), a bounded-slot variant of
the quotient in [OpenAI2026HamiltonianPermanent, Section 6].

## Main results

* `Cslib.RotationMap.expect_dist_sq_balancedReplacement`: metric Poincaré comparison for the
  balanced replacement product.
* `Cslib.RotationMap.hasPoincareBound_contract`: metric Poincaré comparison for bounded-fiber
  contraction.
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

private theorem dist_sq_le_three_steps {X : Type*} [PseudoMetricSpace X] (x y z t : X) :
    dist x t ^ 2 ≤ 3 * (dist x y ^ 2 + dist y z ^ 2 + dist z t ^ 2) := by
  have h := ((sq_le_sq₀ dist_nonneg (by positivity)).mpr (dist_triangle4 x y z t))
  nlinarith only [h, sq_nonneg (dist x y - dist y z), sq_nonneg (dist y z - dist z t),
    sq_nonneg (dist x y - dist z t)]

private theorem expect_sum_self {D : Type*} [Fintype D] [Nonempty D] (f : D ⊕ D → ℝ) :
    2 * (𝔼 d, f d) = (𝔼 d, f (.inl d)) + 𝔼 d, f (.inr d) := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add]
  field_simp
  ring

/-- Squared-distance comparisons with constants `a` and `b` on the outer and inner graphs
give a comparison on the balanced replacement product. The bound holds for the same target
pseudometric space. -/
theorem expect_dist_sq_balancedReplacement {V D E X : Type*} [Fintype V] [Fintype D] [Fintype E]
    [Nonempty V] [Nonempty D] [Nonempty E] [PseudoMetricSpace X]
    (G : RotationMap V D) (H : RotationMap D E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : G.HasPoincareBound X a) (hH : H.HasPoincareBound X b) (f : V × D → X) :
    (𝔼 p, 𝔼 q, dist (f p) (f q) ^ 2) ≤ 36 * (1 + a) * (1 + b) *
      𝔼 p : (V × D) × (E ⊕ E), dist (f p.1) (f ((G.balancedReplacement H).rot p).1) ^ 2 := by
  let inside (u : V) := 𝔼 p : D × E, dist (f (u, p.1)) (f (u, (H.rot p).1)) ^ 2
  let matching := 𝔼 p : V × D, dist (f p) (f (G.rot p)) ^ 2
  have ex (u : V) : ∃ d : D, (𝔼 k, dist (f (u, d)) (f (u, k)) ^ 2) ≤ b * inside u := by
    obtain ⟨d, _, hd⟩ := exists_le_of_expect_le univ_nonempty (hH (fun k => f (u, k)))
    exact ⟨d, hd⟩
  choose pick hpick using ex
  let z (u : V) := f (u, pick u)
  let err (p : V × D) := dist (f p) (z p.1) ^ 2
  have herr : (𝔼 p, err p) ≤ b * 𝔼 u, inside u := by
    rw [Fintype.expect_prod_type, mul_expect]
    exact expect_le_expect fun u _ => by simpa [err, z, dist_comm] using hpick u
  have hedge : (𝔼 p : V × D, dist (z p.1) (z (G.rot p).1) ^ 2) ≤
      3 * (2 * (𝔼 p, err p) + matching) := by
    calc
      _ ≤ 𝔼 p : V × D, 3 * (err p + dist (f p) (f (G.rot p)) ^ 2 + err (G.rot p)) := by
        refine expect_le_expect fun p _ => ?_
        simpa only [err, dist_comm (z p.1) (f p)] using
          dist_sq_le_three_steps (z p.1) (f p) (f (G.rot p)) (z (G.rot p).1)
      _ = _ := by rw [← mul_expect, expect_add_distrib, expect_add_distrib, G.expect_comp_rot]; ring
  have hvar : (𝔼 p, 𝔼 q, dist (f p) (f q) ^ 2) ≤
      3 * (2 * (𝔼 p, err p) + (𝔼 u, 𝔼 v, dist (z u) (z v) ^ 2)) := by
    calc
      _ ≤ 𝔼 p : V × D, 𝔼 q : V × D,
          3 * (err p + dist (z p.1) (z q.1) ^ 2 + err q) := by
        refine expect_le_expect fun p _ => expect_le_expect fun q _ => ?_
        simpa only [err, dist_comm (z q.1) (f q)] using
          dist_sq_le_three_steps (f p) (z p.1) (z q.1) (f q)
      _ = _ := by
        have hbase : (𝔼 p : V × D, 𝔼 q : V × D, dist (z p.1) (z q.1) ^ 2) =
            𝔼 u, 𝔼 v, dist (z u) (z v) ^ 2 := by
          simp only [Fintype.expect_prod_type, Fintype.expect_const]
        simp only [← mul_expect, expect_add_distrib, Fintype.expect_const, hbase]
        ring
  have hsplit : 2 * (𝔼 p : (V × D) × (E ⊕ E),
      dist (f p.1) (f ((G.balancedReplacement H).rot p).1) ^ 2) =
      (𝔼 u, inside u) + matching := by
    rw [Fintype.expect_prod_type, mul_expect]
    simp_rw [expect_sum_self, rot_balancedReplacement_inl, rot_balancedReplacement_inr,
      Fintype.expect_const]
    rw [expect_add_distrib]
    congr 1
    simp only [inside, Fintype.expect_prod_type]
  have hi : 0 ≤ 𝔼 u, inside u := expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ matching := expect_nonneg fun _ _ => sq_nonneg _
  have hg := (hG z).trans (mul_le_mul_of_nonneg_left hedge ha)
  have hconst : 6 + 18 * a ≤ 18 * (1 + a) := by linarith
  have hinside := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 6 + 18 * a)
  have hfirst : (𝔼 p, 𝔼 q, dist (f p) (f q) ^ 2) ≤
      (6 + 18 * a) * b * (𝔼 u, inside u) + 9 * a * matching := by
    nlinarith only [hvar, hg, hinside]
  apply hfirst.trans
  rw [show 36 * (1 + a) * (1 + b) = (18 * (1 + a) * (1 + b)) * 2 by ring,
    mul_assoc (18 * (1 + a) * (1 + b)) 2, hsplit, mul_add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ hi
    nlinarith only [mul_le_mul_of_nonneg_right hconst hb, ha]
  · exact mul_le_mul_of_nonneg_right (by nlinarith only [ha, hb, mul_nonneg ha hb]) hm

/-! ### Metric Poincaré bounds for bounded-fiber contraction -/

section QuotientPoincare

open Function

variable {V W Q D : Type*}

variable (encode : V → W × Q) (decode : W × Q → Option V) (hinv : IsPartialInv encode decode)
  (G : RotationMap V D)

/-- A quotient with at most `|Q|` slots per vertex increases the squared-distance comparison
constant by at most `|Q|²`. This bound is uniform in the target space and the graph order. -/
theorem hasPoincareBound_contract [Fintype V] [Fintype W] [Nonempty W] [Fintype Q]
    [Fintype D] [Nonempty D] (hs : Surjective fun v => (encode v).1)
    {X : Type*} [PseudoMetricSpace X] {b : ℝ}
    (hb : 0 ≤ b) (hG : G.HasPoincareBound X b) :
    (contract encode decode hinv G).HasPoincareBound X (b * (Fintype.card Q : ℝ) ^ 2) := by
  classical
  intro f
  let g (v : V) := f (encode v).1
  let s := surjInv hs
  have sec (w : W) : (encode (s w)).1 = w := surjInv_eq hs w
  let pv := ∑ p : V × V, dist (g p.1) (g p.2) ^ 2
  let pw := ∑ p : W × W, dist (f p.1) (f p.2) ^ 2
  let ev := ∑ p : V × D, dist (g p.1) (g (G.rot p).1) ^ 2
  have pair : pw ≤ pv := by
    have hs' := injective_surjInv hs
    refine sum_le_sum_of_injOn (Prod.map s s) (hs'.prodMap hs').injOn
      (fun _ _ => mem_univ _) (fun _ _ => ?_) (fun _ _ _ => sq_nonneg _)
    simp only [g, Prod.map_fst, Prod.map_snd, sec, le_refl]
  let n := (Fintype.card V : ℝ)
  let m := (Fintype.card W : ℝ)
  let q := (Fintype.card Q : ℝ)
  let d := (Fintype.card D : ℝ)
  let v := s (Classical.choice ‹Nonempty W›)
  have : Nonempty V := ⟨v⟩
  have : Nonempty Q := ⟨(encode v).2⟩
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have size : n / m ≤ q := by
    rw [div_le_iff₀ hm, mul_comm]
    have := Fintype.card_le_of_injective _ hinv.injective
    rw [Fintype.card_prod] at this
    dsimp [n, m, q]
    exact_mod_cast this
  have old := hG g
  rw [← Fintype.expect_prod_type (fun p : V × V => dist (g p.1) (g p.2) ^ 2)] at old
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul] at old
  change pv / (n * n) ≤ b * (ev / (n * d)) at old
  rw [← Fintype.expect_prod_type (fun p : W × W => dist (f p.1) (f p.2) ^ 2)]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul]
  rw [sum_edgeCost_contract encode decode hinv G (fun w w' => dist (f w) (f w') ^ 2)
    (by intro w; simp)]
  change pw / (m * m) ≤ b * q ^ 2 * (ev / (m * (q * d)))
  have hev : 0 ≤ ev := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ pv / (m * m) := div_le_div_of_nonneg_right pair (by positivity)
    _ = (n / m) ^ 2 * (pv / (n * n)) := by field_simp
    _ ≤ (n / m) ^ 2 * (b * (ev / (n * d))) := mul_le_mul_of_nonneg_left old (sq_nonneg _)
    _ = (b * (n / m) * q) * (ev / (m * (q * d))) := by field_simp
    _ ≤ _ := by
      rw [mul_assoc b (n / m), sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right size hq.le) hb) (by positivity)

end QuotientPoincare

end Cslib.RotationMap
