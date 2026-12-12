/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.MaskLocal
public import CslibFrontier.Computability.Communication.Lifting.TagEnergy
import CslibFrontier.Computability.Communication.Lifting.MaskFourth
import CslibFrontier.Computability.Communication.Lifting.TagProduct
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Probability.CoordinateExpectation
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# A one-sided hitting lemma for masked probes

The two tags and a shared mask generate a uniform four-bit address. Resampling both tags
at one coordinate averages out that address block. Applying the fourth moment bound to
the fluctuation around this average gives an error controlled by the smoothed influence
of the block.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def outsideMask (i : ι) : Finset (ι × Fin 4) := {p | p.1 ≠ i}

private theorem expect_maskMean_update (f : (ι × Fin 4 → Bool) → ℝ) (u : ι → Reveal) (i : ι) :
    (𝔼 r, maskMean f (Function.update u i r)) =
      maskMean (fun x => 𝔼 z, f ((outsideMask i).piecewise x z)) u := by
  have h (r : Reveal) : maskMean f (Function.update u i r) =
      𝔼 w, 𝔼 s, f (putBlock i (maskRow r s) (maskFill u w)) := by
    unfold maskMean
    rw [← Fintype.expect_expect_update
      (fun w => f (maskFill (Function.update u i r) w)) i]
    refine expect_congr rfl fun w _ => expect_congr rfl fun s _ => congrArg f ?_
    funext p
    by_cases hp : p.1 = i <;> simp [putBlock, maskFill, hp]
  simp only [h]
  rw [expect_comm]
  refine expect_congr rfl fun w _ => ?_
  rw [expect_maskRow (fun t => f (putBlock i t (maskFill u w))),
    ← expect_pi_eval i (fun t => f (putBlock i t (maskFill u w)))]
  refine Fintype.expect_equiv (Equiv.curry ι (Fin 4) Bool).symm _ _ fun z => congrArg f ?_
  funext p
  by_cases hp : p.1 = i <;> simp [putBlock, piecewise, outsideMask, Function.uncurry, hp]

-- Remove one block at a time by averaging over the reveal and the shared mask.
private theorem expect_maskMean_aux (J : Finset ι) (f : (ι × Fin 4 → Bool) → ℝ)
    (hf : ∀ x y, (∀ p : ι × Fin 4, p.1 ∈ J → x p = y p) → f x = f y) :
    (𝔼 u, maskMean f u) = 𝔼 x, f x := by
  induction J using Finset.induction_on generalizing f with
  | empty =>
    have h (x) : f x = f (fun _ => false) := hf _ _ (by simp)
    simp only [maskMean, h, Fintype.expect_const]
  | @insert i J _ ih =>
    let F (x) := 𝔼 z, f ((outsideMask i).piecewise x z)
    have hF (x y) (hxy : ∀ p : ι × Fin 4, p.1 ∈ J → x p = y p) : F x = F y := by
      refine expect_congr rfl fun z _ => hf _ _ fun p hp => ?_
      by_cases h : p.1 = i
      · simp [outsideMask, piecewise, h]
      · simp [outsideMask, piecewise, h, hxy p ((mem_insert.mp hp).resolve_left h)]
    rw [← Fintype.expect_expect_update (maskMean f) i]
    simp only [expect_maskMean_update]
    refine (ih F hF).trans ?_
    simpa using fourierCoeff_expect_piecewise f (outsideMask i) ∅

private theorem expect_maskMean (f : (ι × Fin 4 → Bool) → ℝ) :
    (𝔼 u, maskMean f u) = 𝔼 x, f x :=
  expect_maskMean_aux univ f fun _ _ h =>
    congrArg f (funext fun p => h p (mem_univ _))

private theorem maskMean_update_fourth (f : (ι × Fin 4 → Bool) → ℝ) (i : ι) :
    (𝔼 u, (maskMean f u - 𝔼 r, maskMean f (Function.update u i r)) ^ 4) ≤
      blockInf Prod.fst ((99 / 100 : ℝ) ^ 2) f i ^ 2 := by
  let F (x) := f x - 𝔼 z, f ((outsideMask i).piecewise x z)
  have h (u : ι → Reveal) :
      maskMean f u - (𝔼 r, maskMean f (Function.update u i r)) = maskMean F u := by
    rw [expect_maskMean_update]
    simp only [maskMean, F, expect_sub_distrib]
  simp only [h]
  refine (maskMean_fourth F).trans_eq ?_
  exact congrArg (· ^ 2) (blockInf_eq_centered_energy Prod.fst ((99 / 100 : ℝ) ^ 2) f i).symm

/-- **One-sided hitting for four-bit addresses.** If the sum of the squared smoothed
influences is below the stated density threshold, then the supports contain a row and
a probe vector for which every masked read agrees with the proposed bit. -/
theorem mask_hit (f : (ι × Fin 4 → Bool) → ℝ) (g : (ι → Probe) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hg : ∀ y, g y ∈ Set.Icc 0 1)
    (h : (2 : ℝ) ^ 256 * ∑ i, blockInf Prod.fst ((99 / 100 : ℝ) ^ 2) f i ^ 2 <
      (𝔼 x, f x) ^ 4 * (𝔼 y, g y) ^ 4) :
    ∃ x y, 0 < f x ∧ 0 < g y ∧ ∀ i,
      let (side, d, bit) := y i
      maskRead (side, d) (fun j => x (i, j)) = bit := by
  have hu (u) : maskMean f u ∈ Set.Icc 0 1 := by
    unfold maskMean
    exact ⟨expect_nonneg fun _ _ => (hf _).1, expect_le univ_nonempty fun _ _ => (hf _).2⟩
  obtain ⟨u, b, hx, hb⟩ := exists_tag_product_pos (maskMean f) g hu hg
    (maskMean_update_fourth f) (by rwa [expect_maskMean])
  unfold maskMean at hx
  obtain ⟨w, _, hx⟩ := exists_lt_of_lt_expect univ_nonempty hx
  refine ⟨maskFill u w, fun i => (b i, u i (b i)), hx, hb, ?_⟩
  exact fun i => maskRead_maskRow (u i) (w i) (b i)

end Cslib.Communication.Lifting
