/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import CslibFrontier.Foundations.Combinatorics.FiniteCover
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import CslibFrontier.Probability.PairwiseIndependentHash.Retention
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Simultaneous affine isolation of witness fibers

The finite type `X` indexes at most `2 ^ n` ordinary inputs. The verifier may be any
binary function of an ordinary input and an `r`-bit witness. This is an original
simultaneous covering argument for witness projection.

For a fiber of density `δ`, direct evaluations suffice when `2 ^ t * δ ≥ 1 / 2`. Otherwise,
if the fiber is nonempty, choose the largest `d` with `2 ^ d * δ ≤ 1 / 2`. The first two
factorial moments of the number of hits under a random affine map give probability at least
`3 / 16` of a unique hit. The finite covering bound fixes the tests simultaneously for all
inputs at each dimension. The count is over mask inputs, allowing maps with collisions.

## Main results

* `Cslib.Circuits.Boolean.WitnessProjection.exists_isolating_tests` gives a fixed set of
  points and a fixed family of affine masks at each dimension. Every nonempty fiber contains
  a selected point or has a selected mask of odd parity with exactly one accepting input.
-/

namespace Cslib.Circuits.Boolean.WitnessProjection

open Finset Probability
open scoped BigOperators

/-- A nonempty sparse fiber has a dimension at which the mean number of hits lies between
one quarter and one half. -/
private theorem exists_isolation_dimension {r t m : ℕ} (hm : 0 < m)
    (hs : 2 * (2 ^ t * m) < 2 ^ r) :
    ∃ d, t ≤ d ∧ d ≤ r ∧ 2 ^ r ≤ 4 * (2 ^ d * m) ∧ 2 * (2 ^ d * m) ≤ 2 ^ r := by
  let fits (d : ℕ) := 2 * (2 ^ d * m) ≤ 2 ^ r
  have ht : t ≤ r := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
    have := Nat.le_mul_of_pos_right (2 ^ t) hm
    omega
  let d := Nat.findGreatest fits r
  have hd : fits d := Nat.findGreatest_spec (P := fits) ht hs.le
  have hdr : d < r := by
    refine lt_of_le_of_ne (Nat.findGreatest_le r) fun he => ?_
    have hr : fits r := he ▸ hd
    have := Nat.le_mul_of_pos_right (2 ^ r) hm
    have := Nat.two_pow_pos r
    unfold fits at hr
    omega
  refine ⟨d, Nat.le_findGreatest (P := fits) ht hs.le, hdr.le, ?_, hd⟩
  have hnext : ¬ fits (d + 1) := Nat.findGreatest_is_greatest (P := fits) (Nat.lt_succ_self d) hdr
  unfold fits at hnext
  rw [pow_succ, mul_right_comm] at hnext
  omega

/-- At the selected dimension at least three sixteenths of affine seeds have exactly one
input mapping into the target set. -/
private theorem isolation_count {r d : ℕ} (B : Finset (Fin r → ZMod 2))
    (hl : 2 ^ r ≤ 4 * (2 ^ d * #B)) (hu : 2 * (2 ^ d * #B) ≤ 2 ^ r) :
    3 * Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2) × (Fin r → ZMod 2)) ≤
      16 * #{s : Matrix (Fin r) (Fin d) (ZMod 2) × (Fin r → ZMod 2) |
        #{u | affineHash s u ∈ B} = 1} := by
  let Seed := Matrix (Fin r) (Fin d) (ZMod 2) × (Fin r → ZMod 2)
  let Z (s : Seed) := #{u | affineHash s u ∈ B}
  let p : ℚ := #B / (2 : ℚ) ^ r
  have hpos : 0 < (2 : ℚ) ^ r := by positivity
  have hlo : 1 ≤ 4 * ((2 : ℚ) ^ d * p) := by
    unfold p
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hpos, one_mul]
    exact_mod_cast hl
  have hup : 2 * ((2 : ℚ) ^ d * p) ≤ 1 := by
    unfold p
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hpos, one_mul]
    exact_mod_cast hu
  have hh := isPairwiseIndependentHash_affineHash (m := Fin r) (n := Fin d) (F := ZMod 2)
  have hprob : (3 : ℚ) / 16 ≤ (dens {s | Z s = 1} : ℚ) := by
    calc
      _ ≤ 𝔼 s, ((Z s : ℚ) - Z s * (Z s - 1)) := by
        unfold Z
        rw [expect_sub_distrib, hh.expect_card_filter_apply_mem,
          hh.expect_card_filter_apply_mem_mul_sub_one]
        simp only [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
          Nat.cast_ofNat]
        change _ ≤ (2 : ℚ) ^ d * p - 2 ^ d * (2 ^ d - 1) * p ^ 2
        have hnonneg : 0 ≤ (2 : ℚ) ^ d * p ^ 2 := by positivity
        nlinarith only [hlo, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hup), hnonneg]
      _ ≤ _ := by
        rw [← Fintype.expect_boole]
        exact expect_le_expect fun s _ => natCast_sub_mul_sub_one_le (Z s)
  have h := mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg (α := ℚ) (Fintype.card Seed))
  rw [nnratCast_dens_mul_natCast_card] at h
  have hcount : (3 : ℚ) * Fintype.card Seed ≤ 16 * #{s | Z s = 1} := by
    linarith only [h]
  exact_mod_cast hcount

variable {X : Type*} [Fintype X] {n r t : ℕ}

/-- Fix masks at a single dimension simultaneously for every target of suitable density. -/
private theorem exists_isolating_masks (hn : Fintype.card X ≤ 2 ^ n)
    (B : X → Finset (Fin r → ZMod 2)) (d : ℕ) :
    ∃ H : Finset ((Fin d → ZMod 2) →ᵃ[ZMod 2] (Fin r → ZMod 2)), #H ≤ 16 * (n + 1) ∧
      ∀ x, 2 ^ r ≤ 4 * (2 ^ d * #(B x)) → 2 * (2 ^ d * #(B x)) ≤ 2 ^ r →
        ∃ h ∈ H, #{u | h u ∈ B x} = 1 := by
  classical
  let Seed := Matrix (Fin r) (Fin d) (ZMod 2) × (Fin r → ZMod 2)
  let mask (s : Seed) : (Fin d → ZMod 2) →ᵃ[ZMod 2] (Fin r → ZMod 2) :=
    s.1.mulVecLin.toAffineMap + AffineMap.const _ _ s.2
  let level (x : X) := 2 ^ r ≤ 4 * (2 ^ d * #(B x)) ∧ 2 * (2 ^ d * #(B x)) ≤ 2 ^ r
  obtain ⟨seeds, cover⟩ := exists_cover_of_density
    (fun (s : Seed) (x : {x // level x}) => #{u | affineHash s u ∈ B x.val} = 1)
    16 n (by decide) ((Fintype.card_subtype_le _).trans hn) fun x => by
      rw [Fintype.card_subtype]
      obtain ⟨hl, hu⟩ := x.property
      exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (isolation_count (B x) hl hu)
  refine ⟨univ.image (mask ∘ seeds), card_image_le.trans (by simp), fun x hl hu => ?_⟩
  obtain ⟨i, hi⟩ := cover ⟨x, hl, hu⟩
  exact ⟨_, mem_image_of_mem _ (mem_univ i), hi⟩

/-- One fixed family of tests covers all inputs of `F`. Each nonempty fiber contains a selected
point or admits at least one selected mask with a unique accepting input, hence parity one.
For `r < t` the point tests alone suffice. -/
public theorem exists_isolating_tests (hn : Fintype.card X ≤ 2 ^ n)
    (F : X → (Fin r → ZMod 2) → ZMod 2) :
    ∃ (P : Finset (Fin r → ZMod 2))
      (H : (d : ℕ) → Finset ((Fin d → ZMod 2) →ᵃ[ZMod 2] (Fin r → ZMod 2))),
      #P ≤ 8 * (n + 1) * 2 ^ t ∧ (∀ d, #(H d) ≤ 16 * (n + 1)) ∧
      ∀ x, (∃ v, F x v = 1) → (∃ v ∈ P, F x v = 1) ∨
        ∃ d, t ≤ d ∧ d ≤ r ∧ ∃ h ∈ H d, (∑ u, F x (h u)) = 1 ∧ ∃! u, F x (h u) = 1 := by
  classical
  let B (x : X) : Finset (Fin r → ZMod 2) := {v | F x v = 1}
  let dense (x : X) := 2 ^ r ≤ 2 * (2 ^ t * #(B x))
  obtain ⟨points, hit⟩ := exists_cover_of_density
    (fun v (x : {x // dense x}) => v ∈ B x.val) (2 * 2 ^ t) n (by positivity)
    ((Fintype.card_subtype_le _).trans hn) fun x => by
      simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_assoc]
        using x.property
  obtain ⟨H, hH⟩ := Classical.axiom_of_choice (exists_isolating_masks hn B)
  refine ⟨univ.image points, H, card_image_le.trans ?_, fun d => (hH d).1, fun x hx => ?_⟩
  · rw [card_univ, Fintype.card_fin, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8))
  by_cases hd : dense x
  · obtain ⟨i, hi⟩ := hit ⟨x, hd⟩
    exact Or.inl ⟨_, mem_image_of_mem _ (mem_univ i), (mem_filter.mp hi).2⟩
  obtain ⟨v, hv⟩ := hx
  have hb : (B x).Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  obtain ⟨d, ht, hr, hl, hu⟩ := exists_isolation_dimension hb.card_pos (lt_of_not_ge hd)
  obtain ⟨h, hh, h1⟩ := (hH d).2 x hl hu
  have huniq : ∃! u, F x (h u) = 1 := by
    simpa only [B, mem_filter, mem_univ, true_and] using card_eq_one_iff_existsUnique.mp h1
  refine Or.inr ⟨d, ht, hr, h, hh, ?_, huniq⟩
  obtain ⟨u, hu, unique⟩ := huniq
  rw [Fintype.sum_eq_single u fun v hv => ?_]
  · exact hu
  · exact ZMod.ne_one_iff_eq_zero.mp fun h => hv (unique v h)

end Cslib.Circuits.Boolean.WitnessProjection
