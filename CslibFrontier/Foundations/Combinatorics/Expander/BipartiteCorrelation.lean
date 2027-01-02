/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteRotation
import CslibFrontier.Foundations.Data.Finset.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Correlation across the edges of a bipartite expander

For functions `f` on the left and `g` on the right vertices of a regular bipartite multigraph, the
average of `f u * g v` over the edges differs from the product of the averages by at most the
nontrivial singular value times the product of the two standard deviations. This module derives
the consequences used to analyse codes on bipartite graphs: a bound for the average degree of an
induced subgraph, and a bound for the number of right vertices whose neighbours carry a large
average weight.

The singular value may be replaced by any upper bound `lam`. In [Roth2006] it is the second
eigenvalue of the adjacency matrix divided by the degree.

## Main results

* `Cslib.BipartiteRotationMap.abs_expect_mul_walkLeft_sub_le`: [Roth2006], Problem 13.20, part 1.
* `Cslib.BipartiteRotationMap.card_interedges_le_add_sqrt`,
  `Cslib.BipartiteRotationMap.card_interedges_le_mul_add_mul_sqrt` and
  `Cslib.BipartiteRotationMap.two_mul_card_interedges_div_le`: the three upper bounds of
  [Roth2006], Lemma 13.20.
* `Cslib.BipartiteRotationMap.mul_dens_le_of_forall_le_walkRight`: the density of the right
  vertices at which the neighbours have average weight at least `a`.
* `Cslib.BipartiteRotationMap.sub_div_le_sqrt_div_of_forall_le`: [Roth2006], Lemma 13.21.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.BipartiteRotationMap

variable {L R D : Type*} [Fintype L] [Fintype R] [Fintype D] [Nonempty D]

/-- **[Roth2006], Problem 13.20, part 1**: the average of `f u * g v` over the edges of a regular
bipartite multigraph differs from the product of the averages by at most the nontrivial singular
value times the product of the standard deviations. -/
theorem abs_expect_mul_walkLeft_sub_le (B : BipartiteRotationMap L R D) (f : L → ℝ) (g : R → ℝ) :
    |(𝔼 u, f u * B.walkLeft g u) - (𝔼 u, f u) * 𝔼 v, g v| ≤
      B.nontrivialSingularValue *
        √((𝔼 u, f u ^ 2 - (𝔼 u, f u) ^ 2) * (𝔼 v, g v ^ 2 - (𝔼 v, g v) ^ 2)) := by
  have hbd := expect_mul_walkLeft_sq_le (B := B) (f := fun u => f u - 𝔼 u', f u')
    (g := fun v => g v - 𝔼 v', g v') (Fintype.expect_balance f) (Fintype.expect_balance g)
  have hf : 0 ≤ 𝔼 u, (f u - 𝔼 u', f u') ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ 𝔼 v, (g v - 𝔼 v', g v') ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  rw [B.walkLeft_sub_expect, ← B.expect_walkLeft g, Fintype.expect_sub_expect_mul_sub_expect,
    B.expect_walkLeft g] at hbd
  rw [Fintype.expect_sub_expect_sq] at hbd hf
  rw [Fintype.expect_sub_expect_sq] at hbd hg
  have := B.nontrivialSingularValue_nonneg
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt (mul_nonneg hf hg), ← mul_assoc]

/-- For numbers `s` and `t` in the unit interval, `√(s (1 - s) t (1 - t)) ≤ √(s t) - s t`. -/
private theorem sqrt_mul_one_sub_le {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : √(s * (1 - s) * t * (1 - t)) ≤ √(s * t) - s * t := by
  have h₁ : √(s * t) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have h₂ : √(s * t) * √(s * t) = s * t := Real.mul_self_sqrt (mul_nonneg hs₀ ht₀)
  have h₃ : 2 * √(s * t) ≤ s + t := by
    nlinarith [Real.sq_sqrt (mul_nonneg hs₀ ht₀), sq_nonneg (s - t), Real.sqrt_nonneg (s * t),
      add_nonneg hs₀ ht₀]
  have h₀ := Real.sqrt_nonneg (s * t)
  refine Real.sqrt_le_iff.2 ⟨by nlinarith, ?_⟩
  have h₄ : (√(s * t) - s * t) ^ 2 = s * t * (1 - √(s * t)) ^ 2 := by
    have key (r p : ℝ) (h : r * r = p) : (r - p) ^ 2 = p * (1 - r) ^ 2 := by rw [← h]; ring
    exact key _ _ h₂
  have h₅ : (1 - s) * (1 - t) ≤ (1 - √(s * t)) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₅ (mul_nonneg hs₀ ht₀)]

/-- A weight `f` on the left vertices with values in the unit interval and average `s`, and a set
`T` of right vertices of density `t`: if the neighbours of every vertex of `T` have average weight
at least `a`, then `a t ≤ (1 - lam) s t + lam √(s t)`. -/
theorem mul_dens_le_of_forall_le_walkRight (B : BipartiteRotationMap L R D) {lam a : ℝ}
    (hlam : B.nontrivialSingularValue ≤ lam) {f : L → ℝ} (hf₀ : ∀ u, 0 ≤ f u) (hf₁ : ∀ u, f u ≤ 1)
    {T : Finset R} (hT : ∀ v ∈ T, a ≤ B.walkRight f v) :
    a * (#T / Fintype.card R) ≤ (1 - lam) * ((𝔼 u, f u) * (#T / Fintype.card R)) +
      lam * √((𝔼 u, f u) * (#T / Fintype.card R)) := by
  classical
  rcases isEmpty_or_nonempty R with hR | hR
  · simp [Finset.eq_empty_of_isEmpty T]
  have hL : Nonempty L := Fintype.card_pos_iff.1 (B.card_left_eq_card_right ▸ Fintype.card_pos)
  have hR' : (0 : ℝ) < Fintype.card R := mod_cast Fintype.card_pos
  have hg : 𝔼 v, (if v ∈ T then (1 : ℝ) else 0) = #T / Fintype.card R := by
    simp [Fintype.expect_eq_sum_div_card]
  have hg2 : 𝔼 v, (if v ∈ T then (1 : ℝ) else 0) ^ 2 = #T / Fintype.card R := by
    simp [Fintype.expect_eq_sum_div_card]
  have hs₀ : 0 ≤ 𝔼 u, f u := expect_nonneg fun _ _ => hf₀ _
  have hs₁ : 𝔼 u, f u ≤ 1 :=
    (expect_le_expect fun u _ => hf₁ u).trans_eq (Fintype.expect_const 1)
  have hf2 : 𝔼 u, f u ^ 2 ≤ 𝔼 u, f u := expect_le_expect fun u _ => by
    nlinarith [hf₀ u, hf₁ u]
  have ht₁ : (#T / Fintype.card R : ℝ) ≤ 1 := (div_le_one hR').2 (mod_cast card_le_univ T)
  have ht₀ : (0 : ℝ) ≤ #T / Fintype.card R := by positivity
  have hlow : a * (#T / Fintype.card R) ≤
      𝔼 u, f u * B.walkLeft (fun v => if v ∈ T then 1 else 0) u := by
    rw [B.expect_mul_walkLeft, ← hg, mul_expect]
    refine expect_le_expect fun v _ => ?_
    split_ifs with h
    · simpa using hT v h
    · simp
  have h := (abs_le.1 (B.abs_expect_mul_walkLeft_sub_le f fun v => if v ∈ T then 1 else 0)).2
  rw [hg, hg2] at h
  generalize (#T / Fintype.card R : ℝ) = t at *
  generalize 𝔼 u, f u = s at *
  have hsq := sqrt_mul_one_sub_le hs₀ hs₁ ht₀ ht₁
  have hmono : √((𝔼 u, f u ^ 2 - s ^ 2) * (t - t ^ 2)) ≤ √(s * (1 - s) * t * (1 - t)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [show s * (1 - s) * t * (1 - t) = (s - s ^ 2) * (t - t ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  have h0 := Real.sqrt_nonneg ((𝔼 u, f u ^ 2 - s ^ 2) * (t - t ^ 2))
  have := mul_le_mul hlam (hmono.trans hsq) h0 (B.nontrivialSingularValue_nonneg.trans hlam)
  linarith

section Interedges

variable [DecidableEq R] (B : BipartiteRotationMap L R D) (S : Finset L) (T : Finset R)

/-- **[Roth2006], Lemma 13.20, first bound**, in the form of a bound for the number of edges
between `S` and `T`: with `σ` and `τ` the densities of `S` and `T`, it is at most
`(σ τ + lam √(σ (1 - σ) τ (1 - τ))) n |L|`. -/
theorem card_interedges_le_add_sqrt {σ τ : ℝ} (hσ : #S = σ * Fintype.card L)
    (hτ : #T = τ * Fintype.card L) :
    (#(B.interedges S T) : ℝ) ≤
      (σ * τ + B.nontrivialSingularValue * √(σ * (1 - σ) * τ * (1 - τ))) *
        (Fintype.card D * Fintype.card L) := by
  classical
  rcases isEmpty_or_nonempty L with hL | hL
  · simp [eq_empty_of_isEmpty (B.interedges S T)]
  have hL : (0 : ℝ) < Fintype.card L := mod_cast Fintype.card_pos
  have h := (abs_le.1 (B.abs_card_interedges_sub_le S T)).2
  rw [card_compl, card_compl, Nat.cast_sub (card_le_univ S), Nat.cast_sub (card_le_univ T),
    ← B.card_left_eq_card_right, hσ, hτ, show σ * Fintype.card L *
      (Fintype.card L - σ * Fintype.card L) * (τ * Fintype.card L) *
      (Fintype.card L - τ * Fintype.card L) = (Fintype.card L ^ 2 : ℝ) ^ 2 *
        (σ * (1 - σ) * τ * (1 - τ)) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)] at h
  field_simp at h ⊢
  linarith

/-- **[Roth2006], Lemma 13.20, second bound**: the number of edges between `S` and `T` is at most
`((1 - lam) σ τ + lam √(σ τ)) n |L|`, for every upper bound `lam` of the nontrivial singular
value. -/
theorem card_interedges_le_mul_add_mul_sqrt {lam σ τ : ℝ}
    (hlam : B.nontrivialSingularValue ≤ lam) (hσ : #S = σ * Fintype.card L)
    (hτ : #T = τ * Fintype.card L) :
    (#(B.interedges S T) : ℝ) ≤
      ((1 - lam) * (σ * τ) + lam * √(σ * τ)) * (Fintype.card D * Fintype.card L) := by
  rcases isEmpty_or_nonempty L with hL | hL
  · simp [eq_empty_of_isEmpty (B.interedges S T)]
  have hL : (0 : ℝ) < Fintype.card L := mod_cast Fintype.card_pos
  have hσ' : σ = #S / Fintype.card L := by rw [hσ]; field_simp
  have hτ' : τ = #T / Fintype.card L := by rw [hτ]; field_simp
  have hσ₀ : 0 ≤ σ := by rw [hσ']; positivity
  have hτ₀ : 0 ≤ τ := by rw [hτ']; positivity
  have hσ₁ : σ ≤ 1 := by rw [hσ', div_le_one hL]; exact mod_cast card_le_univ S
  have hτ₁ : τ ≤ 1 := by
    rw [hτ', div_le_one hL, B.card_left_eq_card_right]; exact mod_cast card_le_univ T
  refine (B.card_interedges_le_add_sqrt S T hσ hτ).trans ?_
  have h := mul_le_mul hlam (sqrt_mul_one_sub_le hσ₀ hσ₁ hτ₀ hτ₁) (Real.sqrt_nonneg _)
    (B.nontrivialSingularValue_nonneg.trans hlam)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **[Roth2006], Lemma 13.20, last bound**: the average degree of the subgraph induced on
`S ∪ T` is at most `((1 - lam) (2 σ τ / (σ + τ)) + lam) n`.

Here `lam` is an upper bound for the nontrivial singular value and so is nonnegative. With the
second adjacency eigenvalue in place of it, the bound fails for the complete graph on two vertices,
whose second eigenvalue is `-1`, when `T` is empty. -/
theorem two_mul_card_interedges_div_le [Nonempty L] {lam σ τ : ℝ}
    (hlam : B.nontrivialSingularValue ≤ lam) (hσ : #S = σ * Fintype.card L)
    (hτ : #T = τ * Fintype.card L) (hpos : 0 < σ + τ) :
    2 * (#(B.interedges S T) : ℝ) / (#S + #T) ≤
      ((1 - lam) * (2 * (σ * τ) / (σ + τ)) + lam) * Fintype.card D := by
  have hL : (0 : ℝ) < Fintype.card L := mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Fintype.card D := mod_cast Fintype.card_pos
  have hσ' : σ = #S / Fintype.card L := by rw [hσ]; field_simp
  have hτ' : τ = #T / Fintype.card L := by rw [hτ]; field_simp
  have hσ₀ : 0 ≤ σ := by rw [hσ']; positivity
  have hτ₀ : 0 ≤ τ := by rw [hτ']; positivity
  have hsqrt : 2 * √(σ * τ) ≤ σ + τ := by
    nlinarith [Real.sq_sqrt (mul_nonneg hσ₀ hτ₀), sq_nonneg (σ - τ), Real.sqrt_nonneg (σ * τ)]
  have h := B.card_interedges_le_mul_add_mul_sqrt S T hlam hσ hτ
  have hlam₀ := B.nontrivialSingularValue_nonneg.trans hlam
  rw [hσ, hτ, ← add_mul, div_le_iff₀ (by positivity)]
  calc 2 * (#(B.interedges S T) : ℝ)
      ≤ 2 * (((1 - lam) * (σ * τ) + lam * √(σ * τ)) * (Fintype.card D * Fintype.card L)) := by
        linarith
    _ ≤ ((1 - lam) * (2 * (σ * τ)) + lam * (σ + τ)) * (Fintype.card D * Fintype.card L) := by
        have := mul_le_mul_of_nonneg_left hsqrt hlam₀
        nlinarith [mul_pos hD hL]
    _ = _ := by field_simp

end Interedges

/-- **[Roth2006], Lemma 13.21**: let `S` and `T` be sets of left and right vertices of densities
`σ` and `τ`, with `T` nonempty. If every vertex of `T` has at least `θ n / 2` neighbours in `S`,
counted with multiplicity, then `(θ / 2 - (1 - lam) σ) / lam ≤ √(σ / τ)`. -/
theorem sub_div_le_sqrt_div_of_forall_le [DecidableEq L] (B : BipartiteRotationMap L R D)
    {lam σ τ θ : ℝ} (hlam : B.nontrivialSingularValue ≤ lam) (hlam₀ : 0 < lam)
    {S : Finset L} {T : Finset R} (hTne : T.Nonempty)
    (hσ : #S = σ * Fintype.card L) (hτ : #T = τ * Fintype.card L)
    (hdeg : ∀ v ∈ T, θ * Fintype.card D / 2 ≤ #{j | B.neighborLeft v j ∈ S}) :
    (θ / 2 - (1 - lam) * σ) / lam ≤ √(σ / τ) := by
  have hD : (0 : ℝ) < Fintype.card D := mod_cast Fintype.card_pos
  have hL : (0 : ℝ) < Fintype.card L := by
    rw [B.card_left_eq_card_right]; exact mod_cast Fintype.card_pos_iff.2 ⟨hTne.choose⟩
  have hτ₀ : 0 < τ := by
    have : (0 : ℝ) < #T := mod_cast hTne.card_pos
    rw [hτ] at this; exact pos_of_mul_pos_left this hL.le
  have hσ₀ : 0 ≤ σ := by
    have : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
    rw [hσ] at this; exact nonneg_of_mul_nonneg_left this hL
  have h := B.mul_dens_le_of_forall_le_walkRight hlam (a := θ / 2)
    (f := fun u => if u ∈ S then 1 else 0) (fun u => by split_ifs <;> norm_num)
    (fun u => by split_ifs <;> norm_num) (T := T) fun v hv => by
      rw [walkRight_apply, Fintype.expect_eq_sum_div_card, sum_boole, le_div_iff₀ hD]
      have := hdeg v hv
      linarith
  have hs : 𝔼 u, (if u ∈ S then (1 : ℝ) else 0) = σ := by
    simp [Fintype.expect_eq_sum_div_card, hσ, hL.ne']
  have ht : (#T / Fintype.card R : ℝ) = τ := by
    rw [← B.card_left_eq_card_right, hτ]; field_simp
  rw [hs, ht] at h
  rw [div_le_iff₀ hlam₀]
  refine le_of_mul_le_mul_right ?_ hτ₀
  have hroot : √(σ * τ) = √(σ / τ) * τ := by
    rw [show σ * τ = σ / τ * τ ^ 2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hτ₀.le]
  rw [hroot] at h
  linarith

end Cslib.BipartiteRotationMap
