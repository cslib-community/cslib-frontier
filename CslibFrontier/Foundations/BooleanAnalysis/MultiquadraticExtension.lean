/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Multiquadratic extensions after a bounded number of queries

A polynomial of degree at most two in each variable that extends a Boolean function on the cube can
be queried at a bounded number of points without determining the function: outside a set of at most
as many points of the cube as there are queries, the function can be changed at will, and the
polynomial can be corrected to extend the new function without changing any of the queried values.
This holds simultaneously for a whole family of polynomials over different fields, with the bound
applying to the total number of queries.

## Main results

* `Cslib.BitString.exists_card_le_indicator_mem_restrictDegree_two`: Lemma 4.3 of Aaronson and
  Wigderson, for one field: after `t` queries answered with zero, all but at most `t` points of the
  cube can still be switched on.
* `Cslib.BitString.exists_card_le_forall_exists_mem_restrictDegree_two`: Lemma 4.5 of
  Aaronson and Wigderson, which handles a family of fields and any change of the function outside
  few points.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: a new barrier in complexity theory*]
  [AaronsonWigderson2009], Lemmas 4.3 and 4.5.
-/

public section

open MvPolynomial

namespace Cslib.BitString

variable {σ K : Type*} [Field K]

private theorem mul_mem_restrictDegree_two {p q : MvPolynomial σ K}
    (hp : p ∈ restrictDegree σ K 1) (hq : q ∈ restrictDegree σ K 1) :
    p * q ∈ restrictDegree σ K 2 := by
  classical
  rw [mem_restrictDegree] at hp hq ⊢
  intro s hs i
  exact degreeOf_le_iff.mp ((degreeOf_mul_le i p q).trans <| Nat.add_le_add
    (degreeOf_le_iff.mpr fun a ha => hp a ha i)
    (degreeOf_le_iff.mpr fun b hb => hq b hb i)) s hs

/-- **Aaronson–Wigderson, Lemma 4.3** [AaronsonWigderson2009]: for a finite set `Y` of points over a
field, all but at most `|Y|` points `z` of the cube have a polynomial `u z` of degree at most two in
each variable that vanishes on `Y` and is the indicator of `z` on the cube. The polynomials of the
exceptional points are also of degree at most two and vanish on `Y`. -/
theorem exists_card_le_indicator_mem_restrictDegree_two [Fintype σ] (Y : Finset (σ → K)) :
    ∃ (bad : Finset (σ → Bool)) (u : (σ → Bool) → MvPolynomial σ K), bad.card ≤ Y.card ∧
      (∀ z, u z ∈ restrictDegree σ K 2) ∧ (∀ z, ∀ y ∈ Y, eval y (u z) = 0) ∧
      ∀ z ∉ bad, ∀ x, eval (bitPoint x) (u z) = if x = z then 1 else 0 := by
  classical
  -- The values at the query points of the multilinear extension of a function on the cube.
  let Φ : ((σ → Bool) → K) →ₗ[K] (Y → K) := LinearMap.pi fun y =>
    (aeval y.val).toLinearMap ∘ₗ Fintype.linearCombination K fun a => indicatorPoly a
  have hΦ (g : (σ → Bool) → K) (y : Y) : Φ g y = eval y.val (multilinearExtension g) := by
    simp [Φ, Fintype.linearCombination_apply, multilinearExtension, smul_eq_C_mul]
  -- A point is bad when every function that the queries cannot tell from zero vanishes there.
  let bad : Finset (σ → Bool) := {z | ∀ g, Φ g = 0 → g z = 0}
  have hbad : bad.card ≤ Y.card := by
    let ρ : ((σ → Bool) → K) →ₗ[K] (bad → K) := LinearMap.funLeft K K Subtype.val
    have hρ : LinearMap.range ρ = ⊤ := LinearMap.range_eq_top.mpr
      (LinearMap.funLeft_surjective_of_injective K K _ Subtype.val_injective)
    have hker : LinearMap.ker Φ ≤ LinearMap.ker ρ := fun g hg => by
      ext z
      exact (Finset.mem_filter.mp z.property).2 g hg
    have h₁ := Φ.finrank_range_add_finrank_ker
    have h₂ := ρ.finrank_range_add_finrank_ker
    have h₃ := Submodule.finrank_mono hker
    have h₄ := (LinearMap.range Φ).finrank_le
    rw [hρ, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h₂
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h₄
    omega
  have h (z : σ → Bool) : ∃ u : MvPolynomial σ K, u ∈ restrictDegree σ K 2 ∧
      (∀ y ∈ Y, eval y u = 0) ∧
      (z ∉ bad → ∀ x, eval (bitPoint x) u = if x = z then 1 else 0) := by
    by_cases hz : z ∈ bad
    · exact ⟨0, zero_mem _, by simp, fun h => absurd hz h⟩
    obtain ⟨g, hg, hgz⟩ : ∃ g, Φ g = 0 ∧ g z ≠ 0 := by simpa [bad] using hz
    refine ⟨C (g z)⁻¹ * (multilinearExtension g * indicatorPoly z), ?_, fun y hy => ?_,
      fun _ x => ?_⟩
    · rw [C_mul']
      exact Submodule.smul_mem _ _ <| mul_mem_restrictDegree_two
        (multilinearExtension_mem_restrictDegree g) (indicatorPoly_mem_restrictDegree z)
    · rw [map_mul, map_mul, ← hΦ g ⟨y, hy⟩, hg]
      simp
    · rw [map_mul, map_mul, eval_C, eval_multilinearExtension, eval_indicatorPoly]
      rcases eq_or_ne x z with rfl | hxz
      · simp [hgz]
      · simp [hxz, hxz.symm]
  choose u hdeg hvanish hcube using h
  exact ⟨bad, u, hbad, hdeg, hvanish, hcube⟩

/-- **Aaronson–Wigderson, Lemma 4.5.** Let `p i` be polynomials over fields `F i`, one for each
index `i` (the index type is arbitrary and fields may repeat), each of degree at most two in each
variable and each extending the same Boolean function `f` on the cube. Let `Y i` be finite sets of
query points whose sizes sum to at most `t` over every finite set of indices. Then there is a set
`B` of at most `t` points of the cube such that, for every Boolean function `f'` that agrees with
`f` on `B`, there are polynomials `p' i` of degree at most two in each variable that extend `f'`
and agree with `p i` on `Y i`. -/
theorem exists_card_le_forall_exists_mem_restrictDegree_two [Finite σ] {ι : Type*}
    {F : ι → Type*} [∀ i, Field (F i)] (f : (σ → Bool) → Bool) (p : ∀ i, MvPolynomial σ (F i))
    (hp : ∀ i, p i ∈ restrictDegree σ (F i) 2)
    (hf : ∀ i x, eval (bitPoint x) (p i) = bitVal (F i) (f x))
    (Y : ∀ i, Finset (σ → F i)) (t : ℕ) (hY : ∀ s : Finset ι, ∑ i ∈ s, (Y i).card ≤ t) :
    ∃ B : Finset (σ → Bool), B.card ≤ t ∧ ∀ f' : (σ → Bool) → Bool, (∀ x ∈ B, f' x = f x) →
      ∃ p' : ∀ i, MvPolynomial σ (F i), ∀ i, p' i ∈ restrictDegree σ (F i) 2 ∧
        (∀ x, eval (bitPoint x) (p' i) = bitVal (F i) (f' x)) ∧
        ∀ y ∈ Y i, eval y (p' i) = eval y (p i) := by
  classical
  have := Fintype.ofFinite σ
  choose bad u hbad hdeg hvanish hcube using
    fun i => exists_card_le_indicator_mem_restrictDegree_two (Y i)
  -- The points that are bad for some field.
  let B : Finset (σ → Bool) := {z | ∃ i, z ∈ bad i}
  refine ⟨B, ?_, fun f' hf' => ⟨fun i => p i +
    ∑ z, C (bitVal (F i) (f' z) - bitVal (F i) (f z)) * u i z, fun i => ⟨?_, fun x => ?_,
      fun y hy => ?_⟩⟩⟩
  · have h (z : B) : ∃ i, z.val ∈ bad i := (Finset.mem_filter.mp z.property).2
    choose index hindex using h
    calc B.card ≤ ((Finset.univ.image index).biUnion bad).card :=
          Finset.card_le_card fun z hz => Finset.mem_biUnion.mpr
            ⟨index ⟨z, hz⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hindex ⟨z, hz⟩⟩
      _ ≤ ∑ i ∈ Finset.univ.image index, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.univ.image index, (Y i).card := Finset.sum_le_sum fun i _ => hbad i
      _ ≤ t := hY _
  · refine add_mem (hp i) (sum_mem fun z _ => ?_)
    rw [C_mul']
    exact Submodule.smul_mem _ _ (hdeg i z)
  · -- At a point of the cube only the term of that point survives.
    have hterm (z : σ → Bool) :
        (bitVal (F i) (f' z) - bitVal (F i) (f z)) * eval (bitPoint x) (u i z) =
          if x = z then bitVal (F i) (f' z) - bitVal (F i) (f z) else 0 := by
      by_cases hz : z ∈ B
      · simp [hf' z hz]
      rw [hcube i z fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, h⟩)]
      split_ifs <;> simp
    simp [hf, hterm]
  · simp [hvanish i _ y hy]

end Cslib.BitString
