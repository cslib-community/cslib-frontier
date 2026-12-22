/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.TagStep
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth moment of averages conditioned on a random tag

Each coordinate group of four bits reveals one bit at a uniformly chosen position.
The fourth moment after averaging the hidden bits is controlled by a weighted sum of
squared Fourier coefficients. The proof tensorizes a scalar fourth-moment inequality.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditional mean after revealing one tagged bit from each of the two groups per index. -/
private noncomputable def tagMeanTuple (f : ((ι × Bool) × Fin 4 → Bool) → ℝ)
    (u : ι → Reveal) : ℝ :=
  𝔼 x : (ι × Bool) × Fin 4 → Bool, f (fun p =>
    let ((i, side), d) := p
    if d = (u i side).position then (u i side).value else x p)

section

variable {τ : Type*} [DecidableEq τ]

private def selectedTags (J : Finset τ) (u : τ → Tag) : Finset (τ × Fin 4) :=
  J.image fun i => (i, (u i).position)

/-- The part of the Fourier polynomial supported on the revealed coordinates. -/
private noncomputable def tagPoly (J : Finset τ) (c : Finset (τ × Fin 4) → ℝ)
    (u : τ → Tag) : ℝ :=
  ∑ S ∈ (selectedTags J u).powerset, c S * chi ℝ S (fun p => (u p.1).value)

private theorem tagPoly_insert {J : Finset τ} {i : τ} (hi : i ∉ J)
    (c : Finset (τ × Fin 4) → ℝ) (u : τ → Tag) (t : Tag) :
    tagPoly (insert i J) c (Function.update u i t) =
      tagPoly J c u + (-1 : ℝ) ^ t.value.toNat *
        tagPoly J (fun S => c (insert (i, t.position) S)) u := by
  have hJ : selectedTags (insert i J) (Function.update u i t) =
      insert (i, t.position) (selectedTags J u) := by
    unfold selectedTags
    rw [image_insert, Function.update_self]
    exact congrArg (insert (i, t.position)) (image_congr fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)])
  have hfresh (p : τ × Fin 4) (hp : p ∈ selectedTags J u) : p.1 ≠ i := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact ne_of_mem_of_not_mem hj hi
  have hn : (i, t.position) ∉ selectedTags J u := fun h => hfresh _ h rfl
  have hc (S) (hS : S ∈ (selectedTags J u).powerset) :
      chi ℝ S (fun p => (Function.update u i t p.1).value) = chi ℝ S (fun p => (u p.1).value) :=
    prod_congr rfl fun p hp => by
      simp only [Function.update_of_ne (hfresh p (mem_powerset.mp hS hp))]
  unfold tagPoly
  rw [hJ, sum_powerset_insert hn, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun S hS => by rw [hc S hS]) ?_
  refine sum_congr rfl fun S hS => ?_
  have hns : (i, t.position) ∉ S := fun h => hn (mem_powerset.mp hS h)
  rw [chi, prod_insert hns]
  simp only [Function.update_self]
  rw [← chi, hc S hS]
  ring

private noncomputable def tagEnergy (J : Finset τ) (c : Finset (τ × Fin 4) → ℝ) : ℝ :=
  ∑ S ∈ (J ×ˢ (univ : Finset (Fin 4))).powerset, (3 / 4 : ℝ) ^ S.card * c S ^ 2

omit [DecidableEq τ] in
private theorem tagEnergy_nonneg (J : Finset τ) (c : Finset (τ × Fin 4) → ℝ) :
    0 ≤ tagEnergy J c := sum_nonneg fun _ _ => by positivity

-- Keep only sets containing zero or one coordinate from the newly added group.
private theorem tagEnergy_insert {J : Finset τ} {i : τ} (hi : i ∉ J)
    (c : Finset (τ × Fin 4) → ℝ) :
    tagEnergy J c + (3 / 4 : ℝ) * ∑ j, tagEnergy J (fun S => c (insert (i, j) S)) ≤
      tagEnergy (insert i J) c := by
  let V : Finset (τ × Fin 4) := J ×ˢ univ
  let D := (univ : Finset (Option (Fin 4))) ×ˢ V.powerset
  let g : Option (Fin 4) × Finset (τ × Fin 4) → Finset (τ × Fin 4)
    | (none, S) => S
    | (some j, S) => insert (i, j) S
  have hn {S : Finset (τ × Fin 4)} (hS : S ∈ V.powerset) (j : Fin 4) : (i, j) ∉ S :=
    fun h => hi (mem_product.mp (mem_powerset.mp hS h)).1
  have hInj : Set.InjOn g ↑D := by
    rintro ⟨a, S⟩ hS ⟨b, T⟩ hT h
    have ns := hn (mem_product.mp hS).2
    have nt := hn (mem_product.mp hT).2
    cases a <;> cases b <;> simp only [g] at h
    · rw [h]
    · exact (ns _ (h.symm ▸ mem_insert_self _ _)).elim
    · exact (nt _ (h ▸ mem_insert_self _ _)).elim
    · rename_i j k
      have he : (i, j) ∈ insert (i, k) T := h ▸ mem_insert_self _ _
      have hjk := (mem_insert.mp he).resolve_right (nt j)
      obtain rfl : j = k := congrArg Prod.snd hjk
      exact Prod.ext rfl ((insert_right_inj (ns j) (nt j)).mp h)
  change _ ≤ ∑ S ∈ ((insert i J) ×ˢ univ).powerset, (3 / 4 : ℝ) ^ S.card * c S ^ 2
  calc
    _ = ∑ p ∈ D, (3 / 4 : ℝ) ^ (g p).card * c (g p) ^ 2 := by
      rw [show D = univ ×ˢ V.powerset from rfl, sum_product, Fintype.sum_option, mul_sum]
      refine congrArg (tagEnergy J c + ·) (sum_congr rfl fun j _ => ?_)
      rw [tagEnergy, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      simp only [g, card_insert_of_notMem (hn hS j), pow_succ]
      ring
    _ ≤ _ := sum_le_sum_of_injOn g hInj (by
      rintro _ h
      obtain ⟨⟨a, S⟩, hp, rfl⟩ := mem_image.mp h
      have hs := (mem_powerset.mp (mem_product.mp hp).2).trans
        (product_subset_product_left (subset_insert i J))
      cases a with
      | none => exact mem_powerset.mpr hs
      | some j => exact mem_powerset.mpr (insert_subset (by simp) hs))
        (fun _ _ => le_rfl) (fun _ _ _ => by positivity)

private theorem tag_scalar_fourth (a : ℝ) (b : Fin 4 → ℝ) :
    (𝔼 t : Tag, (a + (-1 : ℝ) ^ t.value.toNat * b t.position) ^ 4) =
      a ^ 4 + (6 / 4 : ℝ) * ∑ j, a ^ 2 * b j ^ 2 + (1 / 4 : ℝ) * ∑ j, b j ^ 4 := by
  simp only [Tag.expect_eq, Fintype.expect_bool, Bool.toNat_false, Bool.toNat_true]
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_four]
  ring

-- The new tag is independent of the old ones. Cauchy–Schwarz controls the mixed term
-- even though the coefficient functions A and B may depend on the same old tags.
private theorem tag_random_fourth {α : Type*} [Fintype α] (A : α → ℝ) (B : Fin 4 → α → ℝ)
    (U : ℝ) (V : Fin 4 → ℝ) (hU : 0 ≤ U) (hV : ∀ j, 0 ≤ V j)
    (hA : (𝔼 x, A x ^ 4) ≤ U ^ 2) (hB : ∀ j, (𝔼 x, B j x ^ 4) ≤ V j ^ 2) :
    (𝔼 x, 𝔼 t : Tag, (A x + (-1 : ℝ) ^ t.value.toNat * B t.position x) ^ 4) ≤
      (U + (3 / 4 : ℝ) * ∑ j, V j) ^ 2 := by
  have hAB j := ForMathlib.Fintype.expect_sq_mul_sq_le A (B j) hU (hV j) hA (hB j)
  have hbound (x : α) := tag_scalar_fourth (A x) (fun j => B j x)
  simp only [hbound, expect_add_distrib, ← mul_expect, expect_sum_comm]
  refine le_trans (b := U ^ 2 + (6 / 4 : ℝ) * ∑ j, U * V j +
      (1 / 4 : ℝ) * (∑ j, V j) ^ 2) ?_ ?_
  · exact add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => hAB j) (by positivity))) (mul_le_mul_of_nonneg_left
      ((sum_le_sum fun j _ => hB j).trans (sum_sq_le_sq_sum_of_nonneg fun j _ => hV j))
      (by positivity))
  · rw [← mul_sum]
    nlinarith [sq_nonneg (∑ j, V j)]

private theorem tagPoly_fourth [Fintype τ] (J : Finset τ) (c : Finset (τ × Fin 4) → ℝ) :
    (𝔼 u, tagPoly J c u ^ 4) ≤ tagEnergy J c ^ 2 := by
  induction J using Finset.induction_on generalizing c with
  | empty =>
    simp [tagPoly, selectedTags, tagEnergy, chi, ← pow_mul]
  | @insert i J hi ih =>
    rw [← Fintype.expect_expect_update (fun u => tagPoly (insert i J) c u ^ 4) i]
    simp only [tagPoly_insert hi]
    let d (j : Fin 4) (S : Finset (τ × Fin 4)) := c (insert (i, j) S)
    refine (tag_random_fourth (tagPoly J c) (fun j => tagPoly J (d j))
      _ _ (tagEnergy_nonneg _ _) (fun _ => tagEnergy_nonneg _ _) (ih c)
      (fun j => ih (d j))).trans ?_
    exact pow_le_pow_left₀ (add_nonneg (tagEnergy_nonneg _ _)
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => tagEnergy_nonneg _ _)))
      (tagEnergy_insert hi c) _

end

private theorem tagMean_eq_tagPoly (f : ((ι × Bool) × Fin 4 → Bool) → ℝ)
    (u : ι × Bool → Tag) :
    tagMeanTuple f (Equiv.curry ι Bool Tag u) = tagPoly univ (fourierCoeff f) u := by
  let J := selectedTags univ u
  have hmem (p : (ι × Bool) × Fin 4) : p ∈ J ↔ p.2 = (u p.1).position := by
    rcases p with ⟨q, j⟩
    simp [J, selectedTags, eq_comm]
  have hpow : J.powerset = univ.filter (· ⊆ J) := by ext S; simp
  rw [tagPoly, hpow, ← expect_piecewise_eq_sum, tagMeanTuple]
  refine expect_congr rfl fun x _ => congrArg f (funext fun p => ?_)
  simp only [piecewise, hmem]
  rfl

/-- The fourth moment of a conditional mean under independent random reveals is bounded by
the square of the Fourier energy with weight `(3/4) ^ |S|` on set `S`. -/
private theorem tagMeanTuple_fourth (f : ((ι × Bool) × Fin 4 → Bool) → ℝ) :
    (𝔼 u, tagMeanTuple f u ^ 4) ≤ (∑ S, (3 / 4 : ℝ) ^ S.card * fourierCoeff f S ^ 2) ^ 2 := by
  rw [← Fintype.expect_equiv (Equiv.curry ι Bool Tag) _ (fun u => tagMeanTuple f u ^ 4)
    (fun u => congrArg (· ^ 4) (tagMean_eq_tagPoly f u).symm)]
  simpa [tagEnergy] using tagPoly_fourth univ (fourierCoeff f)

/-- Conditional mean after revealing one tagged bit from each group per index. -/
@[expose] noncomputable def tagMean (f : (RowBit ι → Bool) → ℝ) (u : ι → Reveal) : ℝ :=
  𝔼 x : RowBit ι → Bool, f (fun p =>
    if p.position = (u p.coord p.group).position then (u p.coord p.group).value else x p)

/-- The fourth moment of the conditional mean is bounded by the squared discounted Fourier
energy of the row function. -/
theorem tagMean_fourth (f : (RowBit ι → Bool) → ℝ) :
    (𝔼 u, tagMean f u ^ 4) ≤ (∑ S, (3 / 4 : ℝ) ^ S.card * fourierCoeff f S ^ 2) ^ 2 := by
  let e := (RowBit.equivProd (ι := ι)).symm
  let g (x : (ι × Bool) × Fin 4 → Bool) := f (x ∘ e.symm)
  have hm (u : ι → Reveal) : tagMeanTuple g u = tagMean f u := by
    refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun x => ?_
    apply congrArg f
    funext p
    cases p
    rfl
  have hs : (∑ S, (3 / 4 : ℝ) ^ S.card * fourierCoeff g S ^ 2) =
      ∑ S, (3 / 4 : ℝ) ^ S.card * fourierCoeff f S ^ 2 := by
    refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun S => ?_
    change _ = (3 / 4 : ℝ) ^ (S.map e.toEmbedding).card *
      fourierCoeff f (S.map e.toEmbedding) ^ 2
    rw [card_map, show fourierCoeff g S = fourierCoeff f (S.map e.toEmbedding) from
      fourierCoeff_comp_arrowCongr e f S]
  simpa only [hm, hs] using tagMeanTuple_fourth g

end Cslib.Communication.Lifting
