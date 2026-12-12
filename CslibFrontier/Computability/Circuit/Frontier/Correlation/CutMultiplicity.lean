/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.Rectangle
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
import CslibFrontier.Computability.Circuit.Frontier.Correlation.RealRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EntrywisePolynomial
import CslibFrontier.Foundations.LinearAlgebra.Matrix.WeightedMarginal
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.NormNum

/-!
# Quadratic correlation from distinct cut multiplicities and witness sums

Across a cut with `w` crossing wires, count how many **different assignments to the cut**
extend to a satisfying assignment on each input. Witnesses inducing the same cut assignment
count only once. Suppose the positive counts take at most `d` distinct values, with no
restriction on their magnitudes. For a quadratic form with polar rank `ρ` across the input
partition, the squared correlation with nondeterministic acceptance is at most
`(2^w + d).choose d / 2^ρ`.

Splicing gives a factorization of the count matrix through all cut assignments. Interpolating
the acceptance sign on the attained counts costs degree `d`. Applying the real-rank bound to
the resulting matrix gives an average-case obstruction even with many accepting witnesses.

One can also keep every witness, even if several induce the same crossing assignment.
Before projection each full input has a unique trace, so the full-input count matrix
is the acceptance matrix. Summing out the hidden inputs with a product of real weights
preserves the rank upper bound. Interpolate on the distinct nonzero sums to recognize
nonvanishing. With all weights one, this recognizes existential acceptance and charges
the number of distinct positive witness counts. Signed weights allow cancellation.

For approximate rather than exact interpolation, a low-degree polynomial in the feasible-state
count gives an `L¹` approximation penalty plus a rank/Frobenius term controlled by its `L²` mass.
Choosing roots at an arbitrary finite spectrum charges only the first two moments of the explicit
off-spectrum product tail.

## Main definitions

* `Cslib.Circuits.Frontier.Network.feasibleCutStates`: crossing-wire assignments extending to a
  satisfying assignment on a given input.
* `Cslib.Circuits.Frontier.weightedWitnessCount` sums products of bit weights over witnesses.

## Main results

* `Cslib.Circuits.Frontier.Network.abs_correlation_quadForm_le_of_countPolynomial`:
  rank/Frobenius correlation bound for a low-degree polynomial in the feasible-state count.
* `Cslib.Circuits.Frontier.Network.abs_correlation_quadForm_le_of_countPolynomialSecondMoment`:
  distribution-sensitive bound for a low-degree polynomial in the feasible-state count.
* `Cslib.Circuits.Frontier.Network.abs_correlation_quadForm_le_of_countSpectrumSecondMoment`:
  arbitrary-spectrum specialization with an explicit product tail.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_hiddenCountSpectrumSecondMoment`:
  direct multi-output circuit specialization after hiding witness inputs.
* `Cslib.Circuits.Frontier.Network.sq_correlation_quadForm_mul_le_of_cutMultiplicity`: squared
  correlation bound for Boolean constraint networks by distinct positive cut multiplicities.
* `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_of_hiddenCutMultiplicity`: specialization
  to a multi-output circuit with existentially quantified witness inputs.
* `Cslib.Circuits.Frontier.rank_weightedWitnessCount_le` bounds the rank by two to the
  number of crossing wires, independently of the number of hidden variables.
* `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_of_weightedWitnesses` charges
  distinct nonzero witness sums for nonvanishing acceptance.
* `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_of_witnessCounts` charges
  distinct positive witness counts for ordinary existential acceptance.

The circuit criteria combine the polynomial method with the frontier compiler. The approximation
and arbitrary-spectrum criteria are original to this library.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

namespace Network

variable {ι V E : Type*}

/-- Assignments to the crossing edges that extend to a satisfying edge assignment on `x`. -/
@[expose] def feasibleCutStates {U : Type*} (N : Network U ι V E) (L : Set V) (x : ι → U) :
    Set (N.edgeCut L → U) :=
  {s | ∃ α, N.Satisfies x α ∧ (N.edgeCut L).domRestrict α = s}

/-- An input is accepted if and only if some crossing-edge assignment is feasible on it. -/
theorem nonempty_feasibleCutStates_iff {U : Type*} (N : Network U ι V E) (L : Set V)
    (x : ι → U) : (N.feasibleCutStates L x).Nonempty ↔ x ∈ N.accepted :=
  ⟨fun ⟨_, α, hα, _⟩ => ⟨α, hα⟩, fun ⟨α, hα⟩ => ⟨_, α, hα, rfl⟩⟩

/-- Each possible cut assignment is feasible on a rectangle, even in an ambiguous network. -/
theorem mem_feasibleCutStates_iff {U : Type*} (N : Network U ι V E) (L : Set V)
    (s : N.edgeCut L → U) (z : ι → U) :
    s ∈ N.feasibleCutStates L z ↔
      (∃ x, (N.readIn L).domRestrict x = (N.readIn L).domRestrict z ∧
        s ∈ N.feasibleCutStates L x) ∧
      (∃ y, (N.readIn L)ᶜ.domRestrict y = (N.readIn L)ᶜ.domRestrict z ∧
        s ∈ N.feasibleCutStates L y) := by
  refine ⟨fun h => ⟨⟨z, rfl, h⟩, ⟨z, rfl, h⟩⟩, ?_⟩
  rintro ⟨⟨x, hx, α, hα, ha⟩, y, hy, β, hβ, hb⟩
  obtain ⟨γ, hγ, hγα, -⟩ := hα.splice hβ
    (domRestrict_eq_domRestrict_iff.mp (ha.trans hb.symm))
    (domRestrict_eq_domRestrict_iff.mp hx.symm) (domRestrict_eq_domRestrict_iff.mp hy.symm)
  exact ⟨γ, hγ, (domRestrict_eq_domRestrict_iff.mpr
    (hγα.mono (N.edgeCut_subset_touching L))).trans ha⟩

variable (N : Network Bool ι V E) (L : Set V)

variable [Finite E]

open Classical in
/-- The cut multiplicity factors through one index per assignment of the crossing wires. -/
private theorem rank_cutMultiplicity [Finite ι] :
    let X := N.readIn L
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ((N.feasibleCutStates L (e.symm (p, q))).ncard : ℝ)).rank ≤ 2 ^ (N.edgeCut L).ncard := by
  let X := N.readIn L
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let A : Matrix (X → Bool) (N.edgeCut L → Bool) ℝ := Matrix.of fun p s =>
    if ∃ x, X.domRestrict x = p ∧ s ∈ N.feasibleCutStates L x then 1 else 0
  let B : Matrix (N.edgeCut L → Bool) (↥Xᶜ → Bool) ℝ := Matrix.of fun s q =>
    if ∃ y, Xᶜ.domRestrict y = q ∧ s ∈ N.feasibleCutStates L y then 1 else 0
  have h : (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ((N.feasibleCutStates L (e.symm (p, q))).ncard : ℝ)) = A * B := by
    ext p q
    let z := e.symm (p, q)
    have hp : (N.readIn L).domRestrict z = p := congrArg Prod.fst (e.apply_symm_apply (p, q))
    have hq : (N.readIn L)ᶜ.domRestrict z = q := congrArg Prod.snd (e.apply_symm_apply (p, q))
    have hc : (N.feasibleCutStates L z).toFinset =
        Finset.univ.filter fun s => s ∈ N.feasibleCutStates L z := by ext s; simp
    change ((N.feasibleCutStates L z).ncard : ℝ) = _
    rw [ncard_eq_toFinset_card', hc, ← Finset.sum_boole, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs := N.mem_feasibleCutStates_iff L s z
    rw [hp, hq] at hs
    simp only [A, B, X, Matrix.of_apply, hs, ite_mul, one_mul, zero_mul, ite_and]
  dsimp only
  rw [h]
  refine (rank_mul_le_left A B).trans ((rank_le_card_width A).trans ?_)
  simp only [Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard, le_refl]

/-- **Polynomial approximation of cut multiplicity.** Let `p` approximate the acceptance sign
`1` on positive feasible-state counts and `-1` at zero. Its entrywise evaluation has rank at
most the number of degree-at-most-`d` monomials on the cut-state space. The correlation error is
the `L¹` approximation error, while the rank/Frobenius term uses the exact `L²` mass of `p`.

This applies to interpolation on an arbitrary sparse spectrum of feasible-state counts, not only
the consecutive counts used by truncated inclusion--exclusion. -/
theorem abs_correlation_quadForm_le_of_countPolynomial [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι (ZMod 2)) (p : Polynomial ℝ) {d : ℕ} (hp : p.natDegree ≤ d) :
    let X := N.readIn L
    let a := fun x => (N.feasibleCutStates L x).ncard
    let E₁ := ∑ x, |(if a x = 0 then (-1 : ℝ) else 1) - p.eval (a x : ℝ)|
    let P := ∑ x, (p.eval (a x : ℝ)) ^ 2
    let K : ℝ := ((2 ^ (N.edgeCut L).ncard + d).choose d : ℕ)
    let C : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
      E₁ + √(K * P * C / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro X a E₁ P K C
  let F : (ι → Bool) → ℝ := fun x => p.eval (a x : ℝ)
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let M : Matrix (X → Bool) (↥Xᶜ → Bool) ℝ :=
    Matrix.of fun u v => (a (e.symm (u, v)) : ℝ)
  let W : ℝ := ∑ x, (if BitString.quadForm Q x then (1 : ℝ) else -1) * F x
  have hmatrix : (Matrix.of fun (u : X → Bool) (v : ↥Xᶜ → Bool) =>
      F (e.symm (u, v))) = M.map fun z => p.eval z := by
    rfl
  have hrank : (M.map fun z => p.eval z).rank ≤
      (2 ^ (N.edgeCut L).ncard + d).choose d :=
    (M.rank_map_eval_le_choose p hp).trans
      (Nat.choose_le_choose _ (Nat.add_le_add_right (N.rank_cutMultiplicity L) _))
  have H := sq_weightedSum_quadForm_mul_le_rank Q X F
  change W ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
    ((Matrix.of fun (u : X → Bool) (v : ↥Xᶜ → Bool) =>
      F (e.symm (u, v))).rank : ℝ) * (∑ x, F x ^ 2) * 2 ^ Fintype.card ι at H
  rw [hmatrix] at H
  rw [show (2 : ℝ) ^ Fintype.card ι = C by simp [C],
    show (∑ x, F x ^ 2) = P from rfl] at H
  have hpow : 0 < (2 : ℝ) ^ (Q + Qᵀ).cutRank X := by positivity
  have hW : |W| ≤ √(K * P * C / 2 ^ (Q + Qᵀ).cutRank X) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ hpow]
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrank) (by positivity)) (by positivity))
  have herr : |correlation {x | BitString.quadForm Q x} N.accepted * C - W| ≤ E₁ := by
    change |correlation {x | BitString.quadForm Q x} N.accepted *
      Fintype.card (ι → Bool) - W| ≤ E₁
    rw [correlation_mul_card_eq_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hsign : (if x ∈ N.accepted then (1 : ℝ) else -1) =
        if a x = 0 then -1 else 1 := by
      have hacc : x ∈ N.accepted ↔ a x ≠ 0 := by
        rw [← Nat.pos_iff_ne_zero, Set.ncard_pos, N.nonempty_feasibleCutStates_iff]
      by_cases ha : a x = 0
      · have hn : x ∉ N.accepted := fun hx => ((hacc).mp hx) ha
        simp [ha, hn]
      · simp [ha, hacc.mpr ha]
    have hsigned : (if x ∈ {x | BitString.quadForm Q x} ↔ x ∈ N.accepted then
        (1 : ℝ) else -1) =
        (if BitString.quadForm Q x then (1 : ℝ) else -1) *
          (if a x = 0 then -1 else 1) := by
      rw [← hsign]
      by_cases hx : x ∈ N.accepted <;> by_cases hq' : BitString.quadForm Q x = true <;>
        simp [hq', hx]
    rw [hsigned, ← mul_sub, abs_mul]
    have hqabs : |if BitString.quadForm Q x then (1 : ℝ) else -1| = 1 := by
      split_ifs <;> norm_num
    rw [hqabs, one_mul]
  have hC0 : 0 ≤ C := by unfold C; positivity
  calc
    |correlation {x | BitString.quadForm Q x} N.accepted| * C =
        |correlation {x | BitString.quadForm Q x} N.accepted * C| := by
      rw [abs_mul, abs_of_nonneg hC0]
    _ ≤ |correlation {x | BitString.quadForm Q x} N.accepted * C - W| + |W| := by
      simpa only [sub_add_cancel] using
        abs_add_le (correlation {x | BitString.quadForm Q x} N.accepted * C - W) W
    _ ≤ _ := add_le_add herr hW

/-- First and second approximation-error moments control the Frobenius term in
`abs_correlation_quadForm_le_of_countPolynomial`. This form is convenient when the interpolating
polynomial is exact on a common sparse spectrum and exceptional multiplicities have a tail bound. -/
theorem abs_correlation_quadForm_le_of_countPolynomialSecondMoment [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι (ZMod 2)) (p : Polynomial ℝ) {d : ℕ} (hp : p.natDegree ≤ d) :
    let X := N.readIn L
    let a := fun x => (N.feasibleCutStates L x).ncard
    let E₁ := ∑ x, |(if a x = 0 then (-1 : ℝ) else 1) - p.eval (a x : ℝ)|
    let E₂ := ∑ x, |(if a x = 0 then (-1 : ℝ) else 1) - p.eval (a x : ℝ)| ^ 2
    let K : ℝ := ((2 ^ (N.edgeCut L).ncard + d).choose d : ℕ)
    let C : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
      E₁ + √(K * (C + 2 * E₁ + E₂) * C / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro X a E₁ E₂ K C
  let P : ℝ := ∑ x, (p.eval (a x : ℝ)) ^ 2
  have hP : P ≤ C + 2 * E₁ + E₂ := by
    calc
      P ≤ ∑ x, (1 + 2 * |(if a x = 0 then (-1 : ℝ) else 1) - p.eval (a x : ℝ)| +
          |(if a x = 0 then (-1 : ℝ) else 1) - p.eval (a x : ℝ)| ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        let s : ℝ := if a x = 0 then -1 else 1
        have hs : |s| = 1 := by unfold s; split <;> norm_num
        have hpa : |p.eval (a x : ℝ)| ≤ 1 + |s - p.eval (a x : ℝ)| := by
          calc
            |p.eval (a x : ℝ)| = |s - (s - p.eval (a x : ℝ))| := by congr 1; ring
            _ ≤ |s| + |s - p.eval (a x : ℝ)| := abs_sub _ _
            _ = _ := by rw [hs]
        calc
          p.eval (a x : ℝ) ^ 2 = |p.eval (a x : ℝ)| ^ 2 := (sq_abs _).symm
          _ ≤ (1 + |s - p.eval (a x : ℝ)|) ^ 2 :=
            (sq_le_sq₀ (by positivity) (by positivity)).mpr hpa
          _ = _ := by unfold s; ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
        rfl
  have H := N.abs_correlation_quadForm_le_of_countPolynomial L Q p hp
  change |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
    E₁ + √(K * P * C / 2 ^ (Q + Qᵀ).cutRank X) at H
  refine H.trans (add_le_add (le_refl _) (Real.sqrt_le_sqrt ?_))
  gcongr

private noncomputable def countSpectrumPolynomial (D : Finset ℕ) : Polynomial ℝ :=
  1 - Polynomial.C 2 * ∏ k ∈ D,
    (1 - Polynomial.C (k : ℝ)⁻¹ * Polynomial.X)

private theorem countSpectrumPolynomial_natDegree_le (D : Finset ℕ) :
    (countSpectrumPolynomial D).natDegree ≤ D.card := by
  unfold countSpectrumPolynomial
  nat_degree

private theorem abs_countSpectrumPolynomial_error (D : Finset ℕ) (m : ℕ) :
    |(if m = 0 then (-1 : ℝ) else 1) -
      (countSpectrumPolynomial D).eval (m : ℝ)| =
      if m = 0 then 0 else
        2 * |∏ k ∈ D, (1 - (k : ℝ)⁻¹ * (m : ℝ))| := by
  by_cases hm : m = 0
  · subst m
    norm_num [countSpectrumPolynomial, Polynomial.eval_prod]
  · simp [countSpectrumPolynomial, Polynomial.eval_prod, hm, abs_mul]

/-- **Arbitrary-spectrum second-moment cut bound.** Interpolate the acceptance sign on a chosen
finite set `D` of positive feasible-state counts. The two error moments are exactly the moments
of the Lagrange product tail off `D`; unlike bounded ambiguity, the exceptional counts may be
arbitrarily large. -/
theorem abs_correlation_quadForm_le_of_countSpectrumSecondMoment [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι (ZMod 2)) (D : Finset ℕ) :
    let a := fun x => (N.feasibleCutStates L x).ncard
    let e : (ι → Bool) → ℝ := fun x =>
      if a x = 0 then 0 else
        |∏ k ∈ D, (1 - (k : ℝ)⁻¹ * (a x : ℝ))|
    let E₁ := ∑ x, e x
    let E₂ := ∑ x, (e x) ^ 2
    let K : ℝ := ((2 ^ (N.edgeCut L).ncard + D.card).choose D.card : ℕ)
    let C : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
      2 * E₁ + √(K * (C + 4 * E₁ + 4 * E₂) * C /
        2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  classical
  intro a e E₁ E₂ K C
  let p := countSpectrumPolynomial D
  have herr (x : ι → Bool) :
      |(if a x = 0 then (-1 : ℝ) else 1) - p.eval (a x : ℝ)| = 2 * e x := by
    rw [show p = countSpectrumPolynomial D from rfl, abs_countSpectrumPolynomial_error]
    simp [e]
  have H := N.abs_correlation_quadForm_le_of_countPolynomialSecondMoment L Q p
    (countSpectrumPolynomial_natDegree_le D)
  change |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
    (∑ x, |(if a x = 0 then (-1 : ℝ) else 1) - p.eval (a x : ℝ)|) +
      √(K * (C +
        2 * (∑ x, |(if a x = 0 then (-1 : ℝ) else 1) - p.eval (a x : ℝ)|) +
        (∑ x, |(if a x = 0 then (-1 : ℝ) else 1) - p.eval (a x : ℝ)| ^ 2)) * C /
        2 ^ (Q + Qᵀ).cutRank (N.readIn L)) at H
  simp_rw [herr] at H
  have hE₁ : (∑ x, 2 * e x) = 2 * E₁ := by
    rw [← Finset.mul_sum]
  have hE₂ : (∑ x, (2 * e x) ^ 2) = 4 * E₂ := by
    simp_rw [mul_pow]
    norm_num
    rw [← Finset.mul_sum]
  rw [hE₁, hE₂] at H
  have hfour : 2 * (2 * E₁) = 4 * E₁ := by ring
  rw [hfour] at H
  exact H

open Polynomial in
/-- Interpolate the sign of nonvanishing directly to avoid a rank-one correction. -/
private theorem exists_count_sign_polynomial (D : Finset ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ D.card ∧ p.eval 0 = 1 ∧
      ∀ k ∈ D, k ≠ 0 → p.eval k = -1 := by
  let g : ℝ → Polynomial ℝ := fun k => 1 - C k⁻¹ * X
  refine ⟨C (2 : ℝ) * (∏ k ∈ D, g k) - 1, ?_, ?_, ?_⟩
  · nat_degree [g]
  · norm_num [eval_prod, g]
  · intro k hk hk₀
    have h : (∏ i ∈ D, (g i).eval k) = 0 :=
      Finset.prod_eq_zero hk (by simp [g, inv_mul_cancel₀ hk₀])
    rw [eval_sub, eval_mul, eval_prod, h, mul_zero, eval_one, zero_sub]

end Network

open Classical in
private theorem sq_correlation_of_values {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) (a : (ι → Bool) → ℝ)
    (T : Set (ι → Bool)) (ha : ∀ x, x ∈ T ↔ a x ≠ 0)
    (D : Finset ℝ) (hD : ∀ x ∈ T, a x ∈ D) {r : ℕ}
    (hr : let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
          (Matrix.of fun (u : X → Bool) (v : ↥Xᶜ → Bool) => a (e.symm (u, v))).rank ≤ r) :
    correlation {x | BitString.quadForm Q x} T ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
      ((r + D.card).choose D.card : ℕ) := by
  obtain ⟨p, hp, hzero, hpos⟩ := Network.exists_count_sign_polynomial D
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let M := Matrix.of fun (u : X → Bool) (v : ↥Xᶜ → Bool) => a (e.symm (u, v))
  have he : Communication.signMatrix ℝ (cutFun T X) = M.map fun x => p.eval x := by
    ext u v
    let x := e.symm (u, v)
    simp only [Communication.signMatrix_apply, cutFun_eq_true_iff, Matrix.map_apply]
    change (if x ∈ T then (-1 : ℝ) else 1) = p.eval (a x)
    by_cases hx : x ∈ T
    · rw [ite_eq_left hx, hpos _ (hD x hx) ((ha x).mp hx)]
    · rw [ite_eq_right hx, not_ne_iff.mp (mt (ha x).mpr hx), hzero]
  refine (sq_correlation_quadForm_mul_le_rank_signMatrix Q T X).trans ?_
  rw [he]
  exact Nat.cast_le.mpr ((M.rank_map_eval_le_choose p hp).trans
    (Nat.choose_le_choose _ (Nat.add_le_add_right hr _)))

namespace Network

variable {ι V E : Type*} (N : Network Bool ι V E) (L : Set V) [Finite E]

/-- **Distinct cut multiplicities.** Suppose every accepted input has a number of feasible
cut assignments belonging to `D`. Squared correlation times `2^ρ` is at most the number of
monomials of degree at most `D.card` on the space indexed by cut assignments. There is no
bound on the number of ways a fixed cut assignment can be extended. -/
theorem sq_correlation_quadForm_mul_le_of_cutMultiplicity [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (D : Finset ℕ)
    (hD : ∀ x ∈ N.accepted, (N.feasibleCutStates L x).ncard ∈ D) :
    correlation {x | BitString.quadForm Q x} N.accepted ^ 2 *
        2 ^ (Q + Qᵀ).cutRank (N.readIn L) ≤
      ((2 ^ (N.edgeCut L).ncard + D.card).choose D.card : ℕ) := by
  classical
  let a (x : ι → Bool) := ((N.feasibleCutStates L x).ncard : ℝ)
  have ha (x) : x ∈ N.accepted ↔ a x ≠ 0 := by
    unfold a
    rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Set.ncard_pos, N.nonempty_feasibleCutStates_iff]
  have h := sq_correlation_of_values Q (N.readIn L) a N.accepted ha (D.image Nat.cast)
    (fun x hx => Finset.mem_image_of_mem _ (hD x hx)) (N.rank_cutMultiplicity L)
  rw [Finset.card_image_of_injective D Nat.cast_injective] at h
  exact h

end Network

/-- **Nondeterministic circuits.** Hide the witness inputs. At a vertex cut `L`, it suffices
to control the set of possible positive counts of feasible crossing-wire assignments. The
correlation is measured over the visible inputs alone. -/
theorem sq_correlation_quadForm_mul_le_of_hiddenCutMultiplicity
    {σ : Signature} {n k m : ℕ} (c : Circuit σ (n + k) m) (I : Interpretation σ Bool)
    (Acc : Fin m → Set Bool) (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (D : Finset ℕ) (hD : ∀ x, (∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o) →
      ((Compiler.hiddenNetwork c I Acc).feasibleCutStates L x).ncard ∈ D) :
    correlation {x | BitString.quadForm Q x}
        {x | ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o} ^ 2 *
        2 ^ (Q + Qᵀ).cutRank ((Compiler.hiddenNetwork c I Acc).readIn L) ≤
      ((2 ^ ((Compiler.graph c).edgeCut L).ncard + D.card).choose D.card : ℕ) := by
  rw [← Compiler.accepted_hiddenNetwork c I Acc]
  apply Network.sq_correlation_quadForm_mul_le_of_cutMultiplicity
  rw [Compiler.accepted_hiddenNetwork]
  exact hD

/-- **Circuit-level arbitrary-spectrum tail bound.** Hide the witness inputs of a circuit and
apply the second-moment interpolation bound directly to the feasible crossing-state counts.
The chosen spectrum `D` may be nonconsecutive; all off-spectrum multiplicities are charged by
the explicit product tail. -/
theorem abs_correlation_quadForm_le_of_hiddenCountSpectrumSecondMoment
    {σ : Signature} {n k m : ℕ} (c : Circuit σ (n + k) m) (I : Interpretation σ Bool)
    (Acc : Fin m → Set Bool) (L : Set (Compiler.Vertex c))
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (D : Finset ℕ) :
    let N := Compiler.hiddenNetwork c I Acc
    let a := fun x => (N.feasibleCutStates L x).ncard
    let e : (Fin n → Bool) → ℝ := fun x =>
      if a x = 0 then 0 else
        |∏ j ∈ D, (1 - (j : ℝ)⁻¹ * (a x : ℝ))|
    let E₁ := ∑ x, e x
    let E₂ := ∑ x, (e x) ^ 2
    let K : ℝ := ((2 ^ (N.edgeCut L).ncard + D.card).choose D.card : ℕ)
    let C : ℝ := 2 ^ n
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o}| * C ≤
      2 * E₁ + √(K * (C + 4 * E₁ + 4 * E₂) * C /
        2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  dsimp only
  rw [← Compiler.accepted_hiddenNetwork c I Acc]
  have H :=
    (Compiler.hiddenNetwork c I Acc).abs_correlation_quadForm_le_of_countSpectrumSecondMoment
      L Q D
  classical
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat] using H

section Witnesses

variable {σ : Signature} {n k m : ℕ} (c : Circuit σ (n + k) m)
    (I : Interpretation σ Bool) (Acc : Fin m → Set Bool)

open Classical in
/-- Sum of the weights of all accepting witnesses, with an independent scalar weight for
each bit value at each position. Unit weights give the usual count. Giving the two values
of one bit opposite signs instead gives the difference of the two counts. -/
@[expose] noncomputable def weightedWitnessCount (w : Fin k → Bool → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin k → Bool, if ∀ o, c.eval I (Fin.append x y) o ∈ Acc o then ∏ i, w i (y i) else 0

open Classical in
private theorem weightedWitnessCount_eq (L : Set (Compiler.Vertex c))
    (w : Fin k → Bool → ℝ) (x : Fin n → Bool) :
    let N := (Compiler.network c I Acc).reindex (finSumFinEquiv (m := n) (n := k)).symm
    let F := fun z => ((N.feasibleCutStates L z).ncard : ℝ)
    weightedWitnessCount c I Acc w x = ∑ y, F (Sum.elim x y) * ∏ i, w i (y i) := by
  intro N F
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := by
    rw [← Fin.append_comp_sumElim, Function.comp_assoc]
    exact congrArg (Fin.append x y ∘ ·) finSumFinEquiv.self_comp_symm
  let z := Sum.elim x y
  have hα (α) : N.Satisfies z α ↔
      (∀ o, c.eval I (Fin.append x y) o ∈ Acc o) ∧
      α = fun e => c.program.trace I (Fin.append x y) e.signal.val := by
    unfold N z
    rw [Network.satisfies_reindex_iff, he, Compiler.satisfies_iff]
  split
  next hy =>
    let t := (N.edgeCut L).domRestrict
      (fun e => c.program.trace I (Fin.append x y) e.signal.val)
    have hs : N.feasibleCutStates L z = {t} := by
      ext s
      rw [Set.mem_singleton_iff]
      simp [Network.feasibleCutStates, hα, hy, t, eq_comm]
    unfold F
    rw [hs, ncard_singleton, Nat.cast_one, one_mul]
  next hy =>
    have hs : N.feasibleCutStates L z = ∅ := by
      ext s
      simp [Network.feasibleCutStates, hα, hy]
    unfold F
    rw [hs, ncard_empty, Nat.cast_zero, zero_mul]

open Classical in
private theorem Network.rank_weightedStates {ι κ V E : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] [Finite E]
    (N : Network Bool (ι ⊕ κ) V E) (L : Set V) (w : κ → Bool → ℝ) :
    let X := N.hide.readIn L
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    let F := fun z => ((N.feasibleCutStates L z).ncard : ℝ)
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ∑ y, F (Sum.elim (e.symm (p, q)) y) * ∏ i, w i (y i)).rank ≤ 2 ^ (N.edgeCut L).ncard := by
  intro X e F
  exact (Matrix.rank_weightedMarginal_le (N.readIn L) F w).trans (N.rank_cutMultiplicity L)

open Classical in
/-- The rank bound for the full circuit survives summing out *all* witnesses, including
ones that agree on the entire crossing assignment. -/
theorem rank_weightedWitnessCount_le (L : Set (Compiler.Vertex c)) (w : Fin k → Bool → ℝ) :
    let X := (Compiler.hiddenNetwork c I Acc).readIn L
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      weightedWitnessCount c I Acc w (e.symm (p, q))).rank ≤
        2 ^ ((Compiler.graph c).edgeCut L).ncard := by
  let N := (Compiler.network c I Acc).reindex (finSumFinEquiv (m := n) (n := k)).symm
  simp_rw [weightedWitnessCount_eq c I Acc L w]
  exact N.rank_weightedStates L w

/-- **Weighted witnesses.** Test whether the sum of accepting witness weights is nonzero.
Its nonzero values need only belong to a small set. Negative weights and exact cancellation
are allowed. No restriction on the number of witnesses or crossing states is required. -/
theorem sq_correlation_quadForm_mul_le_of_weightedWitnesses
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (w : Fin k → Bool → ℝ) (D : Finset ℝ)
    (hD : ∀ x, weightedWitnessCount c I Acc w x ≠ 0 → weightedWitnessCount c I Acc w x ∈ D) :
    correlation {x | BitString.quadForm Q x} {x | weightedWitnessCount c I Acc w x ≠ 0} ^ 2 *
        2 ^ (Q + Qᵀ).cutRank ((Compiler.hiddenNetwork c I Acc).readIn L) ≤
      ((2 ^ ((Compiler.graph c).edgeCut L).ncard + D.card).choose D.card : ℕ) :=
  sq_correlation_of_values Q _ _ _ (fun _ => Iff.rfl) D hD
    (rank_weightedWitnessCount_le c I Acc L w)

/-- **Distinct witness counts.** At most `D.card` distinct positive numbers of accepting
witnesses suffice. Their magnitudes and the numbers of distinct crossing states are free. -/
theorem sq_correlation_quadForm_mul_le_of_witnessCounts
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (D : Finset ℕ) (hD : ∀ x, (∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o) →
      {y : Fin k → Bool | ∀ o, c.eval I (Fin.append x y) o ∈ Acc o}.ncard ∈ D) :
    correlation {x | BitString.quadForm Q x}
        {x | ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o} ^ 2 *
        2 ^ (Q + Qᵀ).cutRank ((Compiler.hiddenNetwork c I Acc).readIn L) ≤
      ((2 ^ ((Compiler.graph c).edgeCut L).ncard + D.card).choose D.card : ℕ) := by
  classical
  let w := fun (_ : Fin k) (_ : Bool) => (1 : ℝ)
  have he (x) : weightedWitnessCount c I Acc w x =
      ({y : Fin k → Bool | ∀ o, c.eval I (Fin.append x y) o ∈ Acc o}.ncard : ℝ) := by
    simp [weightedWitnessCount, w, ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hs (x) : weightedWitnessCount c I Acc w x ≠ 0 ↔
      ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o := by
    rw [he, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Set.ncard_pos]
    rfl
  have h := sq_correlation_quadForm_mul_le_of_weightedWitnesses c I Acc L Q w
    (D.image Nat.cast) (fun x hx => (he x).symm ▸ Finset.mem_image_of_mem _ (hD x ((hs x).mp hx)))
  simp_rw [hs, Finset.card_image_of_injective D Nat.cast_injective] at h
  exact h

end Witnesses

end Cslib.Circuits.Frontier
