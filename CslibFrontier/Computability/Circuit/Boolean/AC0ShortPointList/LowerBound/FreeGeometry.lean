/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free-Coordinate Geometry of Merged Random Restrictions

This module analyzes the free-coordinate geometry of the two-stage merged random restriction
`mergePA ρ₁ ρ₂` on `Fin (2 * a)`, where `ρ₁` is drawn uniformly from
`PartialAssignment.withFree (Fin (2 * a)) N` (exact-size restriction leaving `N` coordinates free)
and `ρ₂` is drawn independently from the product distribution `rpWeight p`.

It establishes negative-correlation subset inclusion bounds for `withFree`, first- and
second-moment Chebyshev concentration for the `x`- and `y`-half free sets `freeX` and `freeY`,
and a parity-class disjoint-pair union bound controlling the difference multiplicity
`diffMult (freeY (mergePA ρ₁ ρ₂)) Δ` across all positive shifts `1 ≤ Δ < a`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0ShortPointList.GoodGeom`: `Prop`-valued structure packaging balanced
  `freeX`/`freeY` cardinalities around `m / 2` and bounded difference multiplicity `≤ 2 * D₀`.

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.joint_prob_not_goodGeom_le`:
  under uniform `ρ₁ ∈ withFree (Fin (2 * a)) N` and independent `ρ₂ ~ R_p`, the probability that
  `mergePA ρ₁ ρ₂` fails `GoodGeom (p * N) D₀` is at most `1 / 100`.

## Implementation notes

* `GoodGeom` is a `Prop`-valued `structure` rather than a nested conjunction so callers access
  its three components via named fields (`freeX_close`, `freeY_close`, `diffMult_le`).
* For a fixed shift `Δ ≥ 1`, coordinates `j : Fin a` with `j + Δ < a` are partitioned into two
  parity classes `parityClass a Δ 0` and `parityClass a Δ 1` by `(j / Δ) % 2`, ensuring that the
  associated shifted pairs `shiftPair a Δ j = {a + j, a + j + Δ}` are pairwise disjoint within each
  class so negative correlation applies directly to every `D₀`-subset union.

## References

* [N. Chukhin, X. Li, I. Mihajlin, Y. Zhong, *Breaking the Parity Barrier for Constant-Depth
  Circuits*][Chukhin2026]
* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026]
-/

public section

namespace Cslib.Circuits.Boolean.AC0ShortPointList

open Cslib.BitString Finset

/-- A coordinate is left free by `mergePA ρ₁ ρ₂` iff it is left free by both `ρ₁` and `ρ₂`. -/
private theorem free_mergePA {m : ℕ} (ρ₁ ρ₂ : PartialAssignment (Fin m)) :
    (mergePA ρ₁ ρ₂).free = ρ₁.free ∩ ρ₂.free := by
  ext i
  cases h : ρ₁ i <;> simp [mergePA, h]

/-- Expectation of `g (mergePA ρ₁ ρ₂)` under uniform `ρ₁ ∈ withFree (Fin M) N` and `ρ₂ ~ R_p`. -/
private noncomputable def jointExpect {M : ℕ} (N : ℕ) (p : ℝ)
    (g : PartialAssignment (Fin M) → ℝ) : ℝ :=
  (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N, ∑ ρ₂ : PartialAssignment (Fin M),
    rpWeight p ρ₂ * g (mergePA ρ₁ ρ₂)) / (#(PartialAssignment.withFree (Fin M) N) : ℝ)

/-! ### Negative-correlation subset inclusion and moment concentration -/

section SubsetInclusion

variable {M N : ℕ} {p : ℝ}

private theorem jointExpect_mono (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g h : PartialAssignment (Fin M) → ℝ} (hgh : ∀ ρ, g ρ ≤ h ρ) :
    jointExpect N p g ≤ jointExpect N p h :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun _ _ => sum_le_sum fun ρ₂ _ =>
      mul_le_mul_of_nonneg_left (hgh _) (rpWeight_nonneg hp0 hp1 ρ₂))
    (Nat.cast_nonneg _)

private theorem jointExpect_sum {ι : Type*} (s : Finset ι)
    (g : ι → PartialAssignment (Fin M) → ℝ) :
    jointExpect N p (fun ρ => ∑ i ∈ s, g i ρ) = ∑ i ∈ s, jointExpect N p (g i) := by
  sum_ring [jointExpect]

private theorem jointExpect_add (g h : PartialAssignment (Fin M) → ℝ) :
    jointExpect N p (fun ρ => g ρ + h ρ) = jointExpect N p g + jointExpect N p h := by
  simp only [jointExpect, mul_add, sum_add_distrib, add_div]

/-- Exact joint marginal probability of `S ⊆ (mergePA ρ₁ ρ₂).free`. -/
private theorem jointExpect_ind_subset (S : Finset (Fin M)) :
    jointExpect N p (fun ρ => if S ⊆ ρ.free then (1 : ℝ) else 0) =
      (#{ρ₁ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ₁.free} : ℝ) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) * p ^ #S := by
  have hinner (ρ₁ : PartialAssignment (Fin M)) :
      (∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * if S ⊆ (mergePA ρ₁ ρ₂).free then (1 : ℝ) else 0) =
      if S ⊆ ρ₁.free then p ^ #S else 0 := by
    by_cases h1 : S ⊆ ρ₁.free
    · rw [ite_eq_left h1, ← rpProb_all_free_eq_pow p S, rpProb]
      simp only [mul_boole, ← sum_filter, free_mergePA, subset_inter_iff, h1, true_and]
      simp only [subset_iff, PartialAssignment.mem_free]
    · simp [free_mergePA, h1]
  simp only [jointExpect, hinner, ← sum_filter, sum_const, nsmul_eq_mul, mul_div_right_comm]

/-- Negative-correlation upper bound on subset inclusion probability under `(ρ₁, ρ₂)`. -/
private theorem jointExpect_ind_subset_le (hM : 1 ≤ M) (hNM : N ≤ M) (hp0 : 0 ≤ p)
    (S : Finset (Fin M)) :
    jointExpect N p (fun ρ => if S ⊆ ρ.free then (1 : ℝ) else 0) ≤
      (p * (N : ℝ) / (M : ℝ)) ^ #S := by
  rw [jointExpect_ind_subset, mul_comm _ (p ^ #S), mul_div_assoc, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hSN : #S ≤ N
  · rw [show #{ρ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ.free} =
        (M - #S).choose (N - #S) * 2 ^ (M - N) by
      simpa using PartialAssignment.card_filter_extensions_subset_free .empty N (by simp) hSN,
      PartialAssignment.card_withFree, Fintype.card_fin]
    push_cast
    rw [mul_div_mul_right _ _ (by positivity),
      show ((M - #S).choose (N - #S) : ℝ) / (M.choose N : ℝ) =
          (N.choose #S : ℝ) / (M.choose #S : ℝ) by
        rw [div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hNM).ne')
          (by exact_mod_cast (Nat.choose_pos (by omega)).ne')]
        exact_mod_cast (Nat.mul_comm _ _).trans
          ((Nat.choose_mul (n := M) hSN).symm.trans (Nat.mul_comm _ _))]
    exact Nat.choose_div_choose_le_pow hNM (by omega) #S (by omega)
  · rw [show {ρ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ.free} = ∅ from
        filter_eq_empty_iff.2 fun ρ hρ hsub =>
          hSN (PartialAssignment.mem_withFree.1 hρ ▸ card_le_card hsub),
      card_empty, Nat.cast_zero, zero_div]
    positivity

private theorem card_withFree_ne_zero (hNM : N ≤ M) :
    (#(PartialAssignment.withFree (Fin M) N) : ℝ) ≠ 0 := by
  rw [PartialAssignment.card_withFree, Fintype.card_fin]
  exact Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.choose_pos hNM) (by positivity)).ne'

/-- First moment of `#(A ∩ (mergePA ρ₁ ρ₂).free)`: exact value `#A * (p * N / M)`. -/
private theorem joint_expect_card_inter_eq (hM : 1 ≤ M) (hNM : N ≤ M) (A : Finset (Fin M)) :
    jointExpect N p (fun ρ => (#(A ∩ ρ.free) : ℝ)) = (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) := by
  simp_rw [show ∀ ρ : PartialAssignment (Fin M), (#(A ∩ ρ.free) : ℝ) =
      ∑ i ∈ A, if ({i} : Finset (Fin M)) ⊆ ρ.free then (1 : ℝ) else 0 from fun ρ => by
    simp only [singleton_subset_iff, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul,
      mul_one]]
  rw [jointExpect_sum]
  refine (sum_congr rfl fun i _ => ?_).trans (by rw [sum_const, nsmul_eq_mul])
  rw [jointExpect_ind_subset, card_singleton, pow_one, mul_comm _ p, mul_div_assoc]
  congr 1
  rw [div_eq_div_iff (card_withFree_ne_zero hNM) (by positivity)]
  simpa only [singleton_subset_iff, PartialAssignment.free_empty, card_univ, Fintype.card_fin,
    Nat.cast_mul] using congrArg (Nat.cast (R := ℝ))
      (PartialAssignment.card_filter_extensions_mem_free
        (PartialAssignment.empty : PartialAssignment (Fin M)) N (by simp : i ∈ _))

/-- Chebyshev concentration for `#(A ∩ (mergePA ρ₁ ρ₂).free)` around `μ = #A * (p * N / M)`:
by negative correlation `Var ≤ μ`, so `Pr[|X - μ| ≥ μ / 5] ≤ 25 / μ`. -/
private theorem joint_prob_abs_card_inter_ge_le (hM : 1 ≤ M) (hNM : N ≤ M)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin M))
    (hμ : 0 < (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))) :
    jointExpect N p (fun ρ =>
        if (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) / 5 ≤
            |(#(A ∩ ρ.free) : ℝ) - (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))| then (1 : ℝ) else 0) ≤
      25 / ((#A : ℝ) * (p * (N : ℝ) / (M : ℝ))) := by
  let q : ℝ := p * (N : ℝ) / (M : ℝ)
  let μ : ℝ := (#A : ℝ) * q
  have hEX2 : jointExpect N p (fun ρ => (#(A ∩ ρ.free) : ℝ) ^ 2) ≤ μ + μ ^ 2 := by
    simp_rw [show ∀ ρ : PartialAssignment (Fin M), (#(A ∩ ρ.free) : ℝ) ^ 2 =
        ∑ i ∈ A, ∑ j ∈ A, if ({i, j} : Finset (Fin M)) ⊆ ρ.free then (1 : ℝ) else 0 from fun ρ => by
      simp only [← filter_mem_eq_inter, card_eq_sum_ones, Nat.cast_sum, sum_filter, sq, sum_mul,
        mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        by_cases hi : i ∈ ρ.free <;> by_cases hj : j ∈ ρ.free <;> simp [insert_subset_iff, hi, hj]]
    calc jointExpect N p (fun ρ =>
          ∑ i ∈ A, ∑ j ∈ A, if ({i, j} : Finset (Fin M)) ⊆ ρ.free then (1 : ℝ) else 0)
        = ∑ i ∈ A, ∑ j ∈ A, jointExpect N p
            (fun ρ => if ({i, j} : Finset (Fin M)) ⊆ ρ.free then (1 : ℝ) else 0) := by
          rw [jointExpect_sum, sum_congr rfl fun _ _ => jointExpect_sum A _]
      _ ≤ ∑ i ∈ A, ∑ j ∈ A, ((if i = j then q else 0) + q ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ =>
            (jointExpect_ind_subset_le hM hNM hp0 {i, j}).trans <| by
              by_cases hij : i = j
              · subst hij
                simpa only [pair_eq_singleton, card_singleton, pow_one, ↓reduceIte,
                  le_add_iff_nonneg_right, q] using sq_nonneg q
              · simp [card_pair hij, hij, q]
      _ = μ + μ ^ 2 := by
          simp_rw [sum_add_distrib, sum_ite_eq]
          rw [sum_congr rfl fun i hi => ite_eq_left hi]
          simp only [sum_const, nsmul_eq_mul, μ]
          ring
  have hle := jointExpect_mono (N := N) hp0 hp1 fun ρ =>
    (show (μ / 5) ^ 2 * (if μ / 5 ≤ |(#(A ∩ ρ.free) : ℝ) - μ| then 1 else 0) ≤
        (#(A ∩ ρ.free) : ℝ) ^ 2 - 2 * μ * (#(A ∩ ρ.free) : ℝ) + μ ^ 2 by
      split_ifs with hge
      · nlinarith [(pow_le_pow_left₀ (by positivity) hge 2).trans_eq (sq_abs _)]
      · nlinarith [sq_nonneg ((#(A ∩ ρ.free) : ℝ) - μ)])
  have htot : jointExpect N p (fun _ : PartialAssignment (Fin M) => (1 : ℝ)) = 1 := by
    simp [jointExpect, sum_rpWeight, div_self (card_withFree_ne_zero hNM)]
  rw [show jointExpect N p (fun ρ => (μ / 5) ^ 2 *
          if μ / 5 ≤ |(#(A ∩ ρ.free) : ℝ) - μ| then 1 else 0) =
        (μ / 5) ^ 2 * jointExpect N p
          (fun ρ => if μ / 5 ≤ |(#(A ∩ ρ.free) : ℝ) - μ| then 1 else 0) by
      sum_ring [jointExpect],
    show jointExpect N p (fun ρ => (#(A ∩ ρ.free) : ℝ) ^ 2 - 2 * μ * (#(A ∩ ρ.free) : ℝ) + μ ^ 2) =
        jointExpect N p (fun ρ => (#(A ∩ ρ.free) : ℝ) ^ 2) -
          2 * μ * jointExpect N p (fun ρ => (#(A ∩ ρ.free) : ℝ)) +
          μ ^ 2 * jointExpect N p (fun _ : PartialAssignment (Fin M) => (1 : ℝ)) by
      sum_ring [jointExpect],
    joint_expect_card_inter_eq hM hNM A, htot] at hle
  rw [le_div_iff₀ hμ]
  nlinarith

end SubsetInclusion

/-! ### Difference multiplicity via parity classes and `GoodGeom` -/

section DiffMultAndGoodGeom

variable {a : ℕ}

/-- Indices `j : Fin a` with `j + Δ < a` in parity class `b` of `⌊j / Δ⌋`. -/
private def parityClass (a Δ b : ℕ) : Finset (Fin a) :=
  univ.filter fun j : Fin a => j.val + Δ < a ∧ (j.val / Δ) % 2 = b

/-- The shifted pair `{a + j, a + j + Δ}` inside the `y`-half of `Fin (2 * a)`. -/
private def shiftPair (a Δ : ℕ) (j : Fin a) : Finset (Fin (2 * a)) :=
  if h : j.val + Δ < a then {⟨a + j.val, by omega⟩, ⟨a + (j.val + Δ), by omega⟩} else ∅

private theorem card_shiftPair {Δ b : ℕ} (hΔ1 : 1 ≤ Δ) {j : Fin a} (hj : j ∈ parityClass a Δ b) :
    #(shiftPair a Δ j) = 2 := by
  simp only [shiftPair, dite_eq_left (mem_filter.1 hj).2.1]
  exact card_pair fun hEq => Nat.ne_of_lt (by omega) (Fin.mk.inj hEq)

private theorem disjoint_shiftPair {Δ b : ℕ} (hΔ1 : 1 ≤ Δ) {j₁ j₂ : Fin a}
    (h1 : j₁ ∈ parityClass a Δ b) (h2 : j₂ ∈ parityClass a Δ b) (hne : j₁ ≠ j₂) :
    Disjoint (shiftPair a Δ j₁) (shiftPair a Δ j₂) := by
  obtain ⟨hlt1, hpar1⟩ := (mem_filter.1 h1).2
  obtain ⟨hlt2, hpar2⟩ := (mem_filter.1 h2).2
  simp only [shiftPair, dite_eq_left hlt1, dite_eq_left hlt2, Finset.disjoint_left, mem_insert,
    mem_singleton]
  have hstep {x y : Fin a} (hxy : x.val = y.val + Δ)
      (hp : (x.val / Δ) % 2 = (y.val / Δ) % 2) : False := by
    rw [hxy, Nat.add_div_right _ (by omega)] at hp
    omega
  rintro _ (rfl | rfl) (hEq | hEq) <;> have hv := Fin.mk.inj hEq
  · exact hne (Fin.ext (by omega))
  · exact hstep (x := j₁) (y := j₂) (by omega) (by omega)
  · exact hstep (x := j₂) (y := j₁) (by omega) (by omega)
  · exact hne (Fin.ext (by omega))

/-- If `2 * D₀ ≤ diffMult (freeY ρ) Δ`, then one of the two parity classes contains a `D₀`-subset
whose shifted pairs all lie in `ρ.free`. -/
private theorem exists_parity_subset_of_diffMult_ge {Δ D₀ : ℕ}
    (ρ : PartialAssignment (Fin (2 * a))) (hge : 2 * D₀ ≤ diffMult (freeY ρ) Δ) :
    ∃ b ∈ ({0, 1} : Finset ℕ), ∃ T ∈ (parityClass a Δ b).powersetCard D₀,
      T.biUnion (shiftPair a Δ) ⊆ ρ.free := by
  let G := (freeY ρ).filter fun j : Fin a => ∃ h : j.val + Δ < a, ⟨j.val + Δ, h⟩ ∈ freeY ρ
  have hsum : 2 * D₀ ≤ #(G ∩ parityClass a Δ 0) + #(G ∩ parityClass a Δ 1) :=
    hge.trans <| (card_le_card fun j hj => by
      obtain ⟨hjY, hlt, hjΔ⟩ := mem_filter.1 hj
      rcases Nat.mod_two_eq_zero_or_one (j.val / Δ) with h | h <;>
        simp [G, parityClass, hjY, hlt, hjΔ, h]).trans (card_union_le _ _)
  obtain ⟨b, hb, hGb⟩ : ∃ b ∈ ({0, 1} : Finset ℕ), D₀ ≤ #(G ∩ parityClass a Δ b) :=
    if h0 : D₀ ≤ #(G ∩ parityClass a Δ 0) then ⟨0, by simp, h0⟩ else ⟨1, by simp, by omega⟩
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hGb
  refine ⟨b, hb, T, mem_powersetCard.2 ⟨hTsub.trans inter_subset_right, hTcard⟩, fun k hk => ?_⟩
  obtain ⟨j, hjT, hkj⟩ := mem_biUnion.1 hk
  obtain ⟨hjY, hlt, hjΔY⟩ := mem_filter.1 (mem_inter.1 (hTsub hjT)).1
  simp only [shiftPair, dite_eq_left hlt, mem_insert, mem_singleton] at hkj
  rcases hkj with rfl | rfl
  · exact PartialAssignment.mem_free.2 (mem_filter.1 hjY).2
  · exact PartialAssignment.mem_free.2 (mem_filter.1 hjΔY).2

/-- For a fixed shift `1 ≤ Δ < a`, bounding `Pr[diffMult (freeY (mergePA ρ₁ ρ₂)) Δ ≥ 2 * D₀]`
by partitioning `{j | j + Δ < a}` into two parity classes of pairwise-disjoint pairs `{j, j + Δ}`
and union-bounding over `D₀`-subsets of each class. -/
private theorem joint_prob_diffMult_ge_le {N D₀ : ℕ} {p : ℝ} (ha : 1 ≤ a) (hN : N ≤ 2 * a)
    (hD₀ : 1 ≤ D₀) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmD : 3 * (p * (N : ℝ)) ^ 2 ≤ 2 * (a : ℝ) * (D₀ : ℝ)) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) :
    jointExpect N p (fun ρ : PartialAssignment (Fin (2 * a)) =>
        if 2 * D₀ ≤ diffMult (freeY ρ) Δ then (1 : ℝ) else 0) ≤
      2 * (1 / 2 : ℝ) ^ D₀ := by
  have hbase : (3 * (a : ℝ) / (D₀ : ℝ)) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, ← mul_div_mul_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0 : ℝ) < a from Nat.cast_pos.2 ha]
  calc jointExpect N p (fun ρ : PartialAssignment (Fin (2 * a)) =>
          if 2 * D₀ ≤ diffMult (freeY ρ) Δ then (1 : ℝ) else 0)
      ≤ ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (parityClass a Δ b).powersetCard D₀,
          jointExpect N p (fun ρ => if T.biUnion (shiftPair a Δ) ⊆ ρ.free then (1 : ℝ) else 0) := by
        rw [← sum_congr rfl fun _ _ => jointExpect_sum _ _, ← jointExpect_sum]
        refine jointExpect_mono hp0 hp1 fun ρ => by
          have hnn (T' : Finset (Fin a)) :
              (0 : ℝ) ≤ if T'.biUnion (shiftPair a Δ) ⊆ ρ.free then 1 else 0 := by
            split_ifs <;> norm_num
          split_ifs with hge
          · obtain ⟨b, hb, T, hT, hsub⟩ := exists_parity_subset_of_diffMult_ge ρ hge
            exact (ite_eq_left hsub ▸ single_le_sum (fun T' _ => hnn T') hT).trans
              (single_le_sum (f := fun b' => ∑ T' ∈ (parityClass a Δ b').powersetCard D₀,
                if T'.biUnion (shiftPair a Δ) ⊆ ρ.free then (1 : ℝ) else 0)
                (fun _ _ => sum_nonneg fun T' _ => hnn T') hb)
          · exact sum_nonneg fun _ _ => sum_nonneg fun T' _ => hnn T'
    _ ≤ ∑ b ∈ ({0, 1} : Finset ℕ), ∑ _T ∈ (parityClass a Δ b).powersetCard D₀,
          (p * (N : ℝ) / (2 * (a : ℝ))) ^ (2 * D₀) :=
        sum_le_sum fun b _ => sum_le_sum fun T hT => by
          obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.1 hT
          have hcardU : #(T.biUnion (shiftPair a Δ)) = 2 * D₀ := by
            rw [card_biUnion fun _ h₁ _ h₂ => disjoint_shiftPair hΔ1 (hTsub h₁) (hTsub h₂),
              sum_congr rfl fun j hj => card_shiftPair hΔ1 (hTsub hj), sum_const, smul_eq_mul,
              hTcard, mul_comm]
          simpa only [hcardU, Nat.cast_mul, Nat.cast_ofNat] using
            jointExpect_ind_subset_le (M := 2 * a) (N := N) (by omega) hN hp0
              (T.biUnion (shiftPair a Δ))
    _ ≤ ∑ _b ∈ ({0, 1} : Finset ℕ), (1 / 2 : ℝ) ^ D₀ := sum_le_sum fun b _ => by
        rw [sum_const, card_powersetCard, nsmul_eq_mul, pow_mul]
        exact (mul_le_mul_of_nonneg_right
          ((Nat.cast_le.2 (Nat.choose_le_choose D₀
            ((card_le_univ _).trans_eq (Fintype.card_fin a)))).trans
            (Nat.choose_le_three_mul_div_pow a D₀)) (by positivity)).trans
          ((mul_pow _ _ D₀).symm.trans_le (pow_le_pow_left₀ (by positivity) hbase D₀))
    _ = 2 * (1 / 2 : ℝ) ^ D₀ := by simp [two_mul]

/-- Good free-coordinate geometry for a combined restriction `ρ` on `Fin (2 * a)`: balanced `x`-
and `y`-free sets around `m / 2` and difference multiplicity at most `2 * D₀`. -/
structure GoodGeom (m : ℝ) (D₀ : ℕ) (ρ : PartialAssignment (Fin (2 * a))) : Prop where
  /-- The `x`-half free set has cardinality within `m / 5` of `m / 2`. -/
  freeX_close : |(#(freeX ρ) : ℝ) - m / 2| < m / 5
  /-- The `y`-half free set has cardinality within `m / 5` of `m / 2`. -/
  freeY_close : |(#(freeY ρ) : ℝ) - m / 2| < m / 5
  /-- Every positive shift `Δ < a` has difference multiplicity at most `2 * D₀` in `freeY ρ`. -/
  diffMult_le : ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult (freeY ρ) Δ ≤ 2 * D₀

/-- Deviation bound for the free coordinates in either half (`freeX` or `freeY`) embedded via
`e : Fin a ↪ Fin (2 * a)`. -/
private theorem joint_prob_freeHalf_dev_le {N : ℕ} {p : ℝ} (ha : 1 ≤ a)
    (hN_le : N ≤ 2 * a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm_ge : 20000 ≤ p * (N : ℝ)) (e : Fin a ↪ Fin (2 * a)) :
    jointExpect N p (fun ρ : PartialAssignment (Fin (2 * a)) =>
        if (p * (N : ℝ) / 2) / 5 ≤
            |(#(univ.filter fun i : Fin a => ρ (e i) = none) : ℝ) - p * (N : ℝ) / 2| then
          (1 : ℝ) else 0) ≤ 1 / 400 := by
  let A : Finset (Fin (2 * a)) := univ.map e
  have hcard_eq (ρ : PartialAssignment (Fin (2 * a))) :
      #(univ.filter fun i : Fin a => ρ (e i) = none) = #(A ∩ ρ.free) := by
    rw [← card_map e]
    exact congrArg card (ext fun k => by
      simp only [mem_map, mem_inter, A, mem_filter, mem_univ, true_and, PartialAssignment.mem_free]
      exact ⟨fun ⟨i, hi, heq⟩ => ⟨⟨i, heq⟩, heq ▸ hi⟩, fun ⟨⟨i, heq⟩, hi⟩ => ⟨i, heq ▸ hi, heq⟩⟩)
  have hμA : (#A : ℝ) * (p * (N : ℝ) / ((2 * a : ℕ) : ℝ)) = p * (N : ℝ) / 2 := by
    simp only [A, card_map, card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [show (a : ℝ) ≠ 0 by positivity]
  have h := joint_prob_abs_card_inter_ge_le (M := 2 * a) (N := N)
    (by omega) hN_le hp0 hp1 A (by linarith)
  simp only [hμA, ← hcard_eq] at h
  exact h.trans <| (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)

open scoped Classical in
/-- Event-2 probability bound: under uniform `ρ₁ ∈ withFree (Fin (2 * a)) N` and `ρ₂ ~ R_p`,
`Pr[¬ GoodGeom (p * N) D₀ (mergePA ρ₁ ρ₂)] ≤ 1 / 100`. -/
theorem joint_prob_not_goodGeom_le {N D₀ : ℕ} {p : ℝ} (ha : 1 ≤ a)
    (hN_le : N ≤ 2 * a) (hD₀ : 1 ≤ D₀) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm_ge : 20000 ≤ p * (N : ℝ))
    (hmD : 3 * (p * (N : ℝ)) ^ 2 ≤ 2 * (a : ℝ) * (D₀ : ℝ))
    (hD₀_pow : 400 * a ≤ 2 ^ D₀) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin (2 * a)) N, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if ¬ GoodGeom (p * (N : ℝ)) D₀ (mergePA ρ₁ ρ₂) then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin (2 * a)) N) : ℝ) ≤
      1 / 100 := by
  let m : ℝ := p * (N : ℝ)
  have hbx : jointExpect N p (fun ρ : PartialAssignment (Fin (2 * a)) =>
      if (m / 2) / 5 ≤ |(#(freeX ρ) : ℝ) - m / 2| then (1 : ℝ) else 0) ≤ 1 / 400 :=
    joint_prob_freeHalf_dev_le ha hN_le hp0 hp1 hm_ge
      ⟨fun i : Fin a => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hby : jointExpect N p (fun ρ : PartialAssignment (Fin (2 * a)) =>
      if (m / 2) / 5 ≤ |(#(freeY ρ) : ℝ) - m / 2| then (1 : ℝ) else 0) ≤ 1 / 400 :=
    joint_prob_freeHalf_dev_le ha hN_le hp0 hp1 hm_ge
      ⟨fun j : Fin a => ⟨a + j.val, by omega⟩,
        fun _ _ h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩
  have hΔsum : jointExpect N p (fun ρ : PartialAssignment (Fin (2 * a)) =>
      ∑ Δ ∈ Ico 1 a, if 2 * D₀ ≤ diffMult (freeY ρ) Δ then (1 : ℝ) else 0) ≤ 1 / 200 := by
    rw [jointExpect_sum]
    refine (sum_le_sum fun Δ hΔ =>
      joint_prob_diffMult_ge_le ha hN_le hD₀ hp0 hp1 hmD (mem_Ico.1 hΔ).1).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, one_div_pow, mul_one_div, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have : ((a - 1 : ℕ) : ℝ) ≤ a := Nat.cast_le.2 (Nat.sub_le a 1)
    cast_linarith
  have hpoint (ρ : PartialAssignment (Fin (2 * a))) :
      (if ¬ GoodGeom m D₀ ρ then (1 : ℝ) else 0) ≤
        (if (m / 2) / 5 ≤ |(#(freeX ρ) : ℝ) - m / 2| then 1 else 0) +
        (if (m / 2) / 5 ≤ |(#(freeY ρ) : ℝ) - m / 2| then 1 else 0) +
        ∑ Δ ∈ Ico 1 a, if 2 * D₀ ≤ diffMult (freeY ρ) Δ then 1 else 0 := by
    have hnn (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by split_ifs <;> norm_num
    have h3 : (0 : ℝ) ≤ ∑ Δ ∈ Ico 1 a, if 2 * D₀ ≤ diffMult (freeY ρ) Δ then 1 else 0 :=
      sum_nonneg fun _ _ => hnn _
    split_ifs with hgood hx hy
    all_goals try linarith
    obtain ⟨Δ, hΔ, hgt⟩ : ∃ Δ ∈ Ico 1 a, 2 * D₀ < diffMult (freeY ρ) Δ := by
      by_contra! hD
      exact hgood ⟨by linarith, by linarith, fun Δ h1 h2 => hD Δ (mem_Ico.2 ⟨h1, h2⟩)⟩
    have hle := single_le_sum (s := Ico 1 a)
      (f := fun Δ => if 2 * D₀ ≤ diffMult (freeY ρ) Δ then (1 : ℝ) else 0) (fun _ _ => hnn _) hΔ
    rw [ite_eq_left (by omega)] at hle
    linarith
  have hunion := jointExpect_mono (N := N) hp0 hp1 hpoint
  rw [jointExpect_add, jointExpect_add] at hunion
  simpa only [jointExpect, mul_boole] using hunion.trans (by linarith only [hbx, hby, hΔsum])

end DiffMultAndGoodGeom

end Cslib.Circuits.Boolean.AC0ShortPointList
