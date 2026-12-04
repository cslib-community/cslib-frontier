/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MetricReplacement
import Mathlib.GroupTheory.Perm.ViaEmbedding
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Pushing a regular graph onto bounded fibers

Embed the vertices into slots `W × Q` over the target vertices `W`. Every original dart
occupies one slot and keeps its reverse dart. Fill the remaining slots with loops. Surjectivity
onto the target gives a section and hence a comparison of the pair sums. This is the quotient
graph used to obtain common port orders in [OpenAI2026HamiltonianPermanent, Section 6].
-/

public section

open Finset Function
open scoped BigOperators

namespace Cslib.RotationMap

variable {V W Q D : Type*}

private def dartEmbedding (e : V ↪ W × Q) : V × D ↪ W × (Q × D) :=
  (e.prodMap (Embedding.refl D)).trans (Equiv.prodAssoc _ _ _).toEmbedding

/-- Collapse the occupied slots with a shared first coordinate to a vertex, retaining all
dart multiplicities. Unoccupied slots have loops. -/
noncomputable def fiberQuotient (G : RotationMap V D) (e : V ↪ W × Q) : RotationMap W (Q × D) where
  rot := (G.rot_involutive.toPerm _).viaEmbedding (dartEmbedding e)
  rot_involutive z := by
    by_cases hz : z ∈ Set.range (dartEmbedding e : V × D ↪ _)
    · obtain ⟨u, rfl⟩ := hz
      simp only [Equiv.Perm.viaEmbedding_apply, Involutive.coe_toPerm, G.rot_involutive u]
    · simp only [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hz]

private theorem sum_comp_le {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    (F : J → ℝ) (hF : ∀ j, 0 ≤ F j) : ∑ i, F (e i) ≤ ∑ j, F j := by
  rw [← sum_map univ e F]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hF j)

/-- A quotient with at most `|Q|` slots per vertex increases the squared-distance comparison
constant by at most `|Q|²`. This bound is uniform in the target space and the graph order. -/
theorem hasPoincareBound_fiberQuotient [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    [Fintype Q] [Nonempty Q] [Fintype D] [Nonempty D] (G : RotationMap V D) (e : V ↪ W × Q)
    (hs : Surjective fun v => (e v).1) {X : Type*} [PseudoMetricSpace X] {b : ℝ}
    (hb : 0 ≤ b) (hG : G.HasPoincareBound X b) :
    (G.fiberQuotient e).HasPoincareBound X (b * (Fintype.card Q : ℝ) ^ 2) := by
  classical
  intro f
  let g (v : V) := f (e v).1
  let s : W ↪ V := ⟨surjInv hs, injective_surjInv hs⟩
  have sec (w : W) : (e (s w)).1 = w := surjInv_eq hs w
  let U := G.fiberQuotient e
  let pv := ∑ p : V × V, dist (g p.1) (g p.2) ^ 2
  let pw := ∑ p : W × W, dist (f p.1) (f p.2) ^ 2
  let ev := ∑ p : V × D, dist (g p.1) (g (G.rot p).1) ^ 2
  let F (p : W × (Q × D)) := dist (f p.1) (f (U.rot p).1) ^ 2
  have pair : pw ≤ pv := by
    simpa only [pw, pv, g, Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd, sec] using
      sum_comp_le (s.prodMap s) (fun p : V × V => dist (g p.1) (g p.2) ^ 2) (fun _ => sq_nonneg _)
  have arc : (∑ p, F p) = ev := by
    let i := dartEmbedding e (D := D)
    calc
      _ = ∑ p ∈ univ.map i, F p := by
        symm
        apply sum_subset (subset_univ _)
        intro p _ hp
        have hn : p ∉ Set.range i := by simpa [Finset.mem_map] using hp
        change dist (f p.1) (f (((G.rot_involutive.toPerm _).viaEmbedding i) p).1) ^ 2 = 0
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hn, dist_self]
        norm_num
      _ = ev := by
        rw [sum_map]
        apply sum_congr rfl
        intro p _
        change dist (f (i p).1) (f (((G.rot_involutive.toPerm _).viaEmbedding i) (i p)).1) ^ 2 = _
        rw [Equiv.Perm.viaEmbedding_apply]
        rfl
  let n := (Fintype.card V : ℝ)
  let m := (Fintype.card W : ℝ)
  let q := (Fintype.card Q : ℝ)
  let d := (Fintype.card D : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have size : n / m ≤ q := by
    rw [div_le_iff₀ hm, mul_comm]
    have := Fintype.card_le_of_injective _ e.injective
    rw [Fintype.card_prod] at this
    dsimp [n, m, q]
    exact_mod_cast this
  have old := hG g
  rw [← Fintype.expect_prod_type (fun p : V × V => dist (g p.1) (g p.2) ^ 2)] at old
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul] at old
  change pv / (n * n) ≤ b * (ev / (n * d)) at old
  rw [← Fintype.expect_prod_type (fun p : W × W => dist (f p.1) (f p.2) ^ 2)]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul]
  change pw / (m * m) ≤ b * q ^ 2 * ((∑ p, F p) / (m * (q * d)))
  rw [arc]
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
