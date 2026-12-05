/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Contraction
public import CslibFrontier.Foundations.Combinatorics.Expander.MetricReplacement
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Metric Poincaré bounds for bounded-fiber contraction

`RotationMap.contract` sends vertices to occupied slots in `W × Q`, retains the original darts
and fills the unused slots with loops. Surjectivity onto `W` gives a section to compare the
pair sums. This bounded-slot variant of the quotient in [OpenAI2026HamiltonianPermanent,
Section 6] gives a factor of at most `|Q|²`. The manuscript uses balanced fibers to obtain
`4q` for `q` slots per target vertex. A bound uniform in the graph order for fixed `Q`
suffices to obtain common port orders.
-/

public section

open Finset Function
open scoped BigOperators

namespace Cslib.RotationMap

variable {V W Q D : Type*}

variable (encode : V → W × Q) (decode : W × Q → Option V) (hinv : IsPartialInv encode decode)
  (G : RotationMap V D)

private theorem sum_sq_dist_contract [Fintype V] [Fintype W] [Fintype Q] [Fintype D]
    {X : Type*} [PseudoMetricSpace X] (f : W → X) :
    (∑ p : W × (Q × D), dist (f p.1) (f ((contract encode decode hinv G).rot p).1) ^ 2) =
      ∑ p : V × D, dist (f (encode p.1).1) (f (encode (G.rot p).1).1) ^ 2 := by
  classical
  let i : V × D ↪ W × (Q × D) := ⟨contractDart encode, contractDart_injective encode decode hinv⟩
  let F (p : W × (Q × D)) := dist (f p.1) (f ((contract encode decode hinv G).rot p).1) ^ 2
  calc
    _ = ∑ p ∈ univ.map i, F p := by
      symm
      apply sum_subset (subset_univ _)
      rintro ⟨w, q, d⟩ _ hp
      have hd : decode (w, q) = none := by
        cases h : decode (w, q) with
        | none => rfl
        | some v =>
          have he : encode v = (w, q) := (hinv _ _).mp h
          exact (hp (mem_map.mpr ⟨(v, d), mem_univ _, by simp [i, contractDart, he]⟩)).elim
      change dist (f w) (f ((contract encode decode hinv G).rot (w, (q, d))).1) ^ 2 = 0
      rw [rot_contract, hd]
      simp
    _ = _ := by
      rw [sum_map]
      apply sum_congr rfl
      intro p _
      change dist (f (encode p.1).1)
        (f ((contract encode decode hinv G).rot (contractDart encode p)).1) ^ 2 = _
      rw [rot_contract_contractDart]
      rfl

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
  rw [sum_sq_dist_contract encode decode hinv G]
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

end Cslib.RotationMap
