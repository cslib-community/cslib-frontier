/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularRationality
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tier 2 Strongly Regular Graph Obstructions: Scott's Krein Inequalities

Pure-`ℚ`/`ℤ` (`assert_not_exists Real`) proof of Scott's (1973) Krein inequalities for strongly
regular graphs with square discriminant `srgDiscriminant k lam mu = d ^ 2`.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.scott_krein_bounds`: when
  `srgDiscriminant k lam mu = d ^ 2`, the restricted integer eigenvalues
  `r = (λ - μ + d) / 2` and `s = (λ - μ - d) / 2` are exact integers and satisfy both Krein
  inequalities
  `(r + 1) * (k + r + 2 * r * s) ≤ (k + r) * (s + 1) ^ 2` and
  `(s + 1) * (k + s + 2 * r * s) ≤ (k + s) * (r + 1) ^ 2`.

## Implementation notes

* For any symmetric rational idempotent `E` (`Eᵀ = E`, `E * E = E`), the Hadamard-cube entry sum
  `∑ i, ∑ j, (E i j) ^ 3` equals `∑ a, ∑ b, ∑ c, (∑ i, E a i * E b i * E c i) ^ 2 ≥ 0`
  (`sum_cube_nonneg_of_symm_idem`).
* Applying this identity to the two Bose–Mesner primitive idempotents
  `E = (θ₁ - θ₂)⁻¹ • (A - θ₂ I - ((k - θ₂) / v) J)` for `(θ₁, θ₂) = (r, s)` and `(s, r)` yields
  both Krein inequalities without ever invoking real square roots or spectral diagonalization.

## References

* L. L. Scott Jr., *A condition on Higman's parameters* (1973).
* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators Matrix

universe u

section KreinBounds

variable {V : Type u} [Fintype V]

/-- For every symmetric rational idempotent matrix `E`, the sum of entry cubes is a sum of squares
and hence nonnegative. -/
private theorem sum_cube_nonneg_of_symm_idem
    (E : Matrix V V ℚ) (hSymm : Eᵀ = E) (hIdem : E * E = E) :
    0 ≤ ∑ i : V, ∑ j : V, (E i j) ^ 3 := by
  have hstep : ∀ i j : V, ∑ a : V, E a i * E a j = E i j := fun i j => by
    have h1 : (Eᵀ * E) i j = E i j := by rw [hSymm, hIdem]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h1
  have h1 : ∀ a b : V, ∑ c : V, (∑ i : V, E a i * E b i * E c i) ^ 2 =
      ∑ i : V, ∑ j : V, (E a i * E a j) * (E b i * E b j) * E i j := by
    intro a b
    have hexp : ∀ c : V, (∑ i : V, E a i * E b i * E c i) ^ 2 =
        ∑ i : V, ∑ j : V, ((E a i * E a j) * (E b i * E b j)) * (E c i * E c j) := fun c => by
      sum_ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hstep i j]
  have h2 : ∀ a : V, ∑ b : V, ∑ c : V, (∑ i : V, E a i * E b i * E c i) ^ 2 =
      ∑ i : V, ∑ j : V, (E a i * E a j) * (E i j * E i j) := by
    intro a
    simp_rw [h1 a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc (E a i * E a j), ← Finset.mul_sum, ← Finset.sum_mul, hstep i j]
  have heq : ∑ a : V, ∑ b : V, ∑ c : V, (∑ i : V, E a i * E b i * E c i) ^ 2 =
      ∑ i : V, ∑ j : V, (E i j) ^ 3 := by
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hstep i j]
    ring
  rw [← heq]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => sq_nonneg _

/-- Row cube-sum of the unnormalized Bose–Mesner idempotent `X = A - θ₂ I - c J` for a `k`-regular
graph on `v` vertices. -/
private theorem srg_krein_row_cube_sum [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (hcard : Fintype.card V = v) (hreg : G.IsRegularOfDegree k)
    (θ₂ c : ℚ) (u : V) :
    ∑ w : V,
        ((G.adjMatrix ℚ - θ₂ • 1 - c • (Matrix.of fun _ _ : V => (1 : ℚ))) u w) ^ 3 =
      (-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 + ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3 := by
  let X : Matrix V V ℚ := G.adjMatrix ℚ - θ₂ • 1 - c • (Matrix.of fun _ _ : V => (1 : ℚ))
  change ∑ w : V, (X u w) ^ 3 = _
  let N : Finset V := G.neighborFinset u
  let M : Finset V := (insert u N)ᶜ
  have hpart : (Finset.univ : Finset V) = insert u (N ∪ M) := by
    ext w
    simp only [M, Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_compl]
    tauto
  have hdisjNM : Disjoint N M := by
    rw [Finset.disjoint_left]
    intro w hwN hwM
    simp only [M, Finset.mem_compl, Finset.mem_insert] at hwM
    exact hwM (Or.inr hwN)
  have huNM : u ∉ N ∪ M := by
    rw [Finset.mem_union, not_or]
    refine ⟨G.notMem_neighborFinset_self u, ?_⟩
    simp [M]
  have hNcard : N.card = k := (G.card_neighborFinset_eq_degree u).trans (hreg u)
  have hMcard : (M.card : ℚ) = (v : ℚ) - 1 - (k : ℚ) := by
    have hself : u ∉ N := G.notMem_neighborFinset_self u
    have hle : k + 1 ≤ v := by finset_card
    have hMnat : M.card = v - (k + 1) := by
      dsimp only [M]
      finset_card
    rw [hMnat, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    ring
  rw [hpart, Finset.sum_insert huNM, Finset.sum_union hdisjNM]
  have hdiag : (X u u) ^ 3 = (-θ₂ - c) ^ 3 := by
    congr 1
    simp [X, SimpleGraph.adjMatrix_apply]
  have hNval : ∀ w ∈ N, (X u w) ^ 3 = (1 - c) ^ 3 := fun w hw => by
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    congr 1
    simp [X, SimpleGraph.adjMatrix_apply, hadj, hadj.ne]
  have hMval : ∀ w ∈ M, (X u w) ^ 3 = (-c) ^ 3 := fun w hw => by
    simp only [M, N, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
      not_or] at hw
    congr 1
    simp [X, SimpleGraph.adjMatrix_apply, hw.right, Ne.symm hw.left]
  rw [hdiag, Finset.sum_congr rfl hNval, Finset.sum_congr rfl hMval, Finset.sum_const,
    Finset.sum_const, hNcard, nsmul_eq_mul, nsmul_eq_mul, hMcard]
  ring

private theorem srg_krein_poly_nonneg
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hv_pos : 1 ≤ v)
    (θ₁ θ₂ : ℚ) (hθ_ne : θ₁ ≠ θ₂)
    (hsum : θ₁ + θ₂ = (lam : ℚ) - (mu : ℚ))
    (hprod : θ₁ * θ₂ = (mu : ℚ) - (k : ℚ))
    (hvmu : ((k : ℚ) - θ₁) * ((k : ℚ) - θ₂) = (v : ℚ) * (mu : ℚ)) :
    0 ≤ (θ₁ - θ₂) * (k : ℚ) * ((k : ℚ) - θ₂) ^ 2 * (-θ₂ - 1) *
      (((k : ℚ) + θ₁) * (θ₂ + 1) ^ 2 - (θ₁ + 1) * ((k : ℚ) + θ₁ + 2 * θ₁ * θ₂)) := by
  classical
  have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff0 : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hθ_ne
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  let J : Matrix V V ℚ := Matrix.of fun _ _ : V => (1 : ℚ)
  let c : ℚ := ((k : ℚ) - θ₂) / (v : ℚ)
  let X : Matrix V V ℚ := A - θ₂ • 1 - c • J
  let E : Matrix V V ℚ := (θ₁ - θ₂)⁻¹ • X
  -- Verify symmetry and idempotency of the Bose–Mesner primitive projection `E`.
  have hAJ : A * J = (k : ℚ) • J := MooreAndFriendship.adjMatrix_mul_ones hG.regular
  have hJA : J * A = (k : ℚ) • J := MooreAndFriendship.ones_mul_adjMatrix hG.regular
  have hJJ : J * J = (v : ℚ) • J := MooreAndFriendship.ones_mul_ones hG.card_eq
  have hJT : Jᵀ = J := rfl
  have hESymm : Eᵀ = E := by
    simp only [E, X, A, Matrix.transpose_smul, Matrix.transpose_sub,
      SimpleGraph.transpose_adjMatrix, hJT, Matrix.transpose_one]
  have hXX : X * X = (θ₁ - θ₂) • X := by
    have hAsq := hG.adjMatrix_sq_eq ℚ
    have hc_rel : (mu : ℚ) - (2 * c * ((k : ℚ) - θ₂) - c ^ 2 * (v : ℚ)) = -(θ₁ - θ₂) * c := by
      dsimp only [c]
      field_simp [hv0]
      have hvm : (mu : ℚ) * (v : ℚ) = ((k : ℚ) - θ₁) * ((k : ℚ) - θ₂) := by
        rw [mul_comm, hvmu]
      linear_combination hvm
    have hexp : X * X = A * A - (2 * θ₂) • A + (θ₂ ^ 2) • 1 -
        (2 * c * ((k : ℚ) - θ₂) - c ^ 2 * (v : ℚ)) • J := by
      have hA1 : A * (θ₂ • (1 : Matrix V V ℚ)) = θ₂ • A := by rw [mul_smul_comm, mul_one]
      have h1A : (θ₂ • (1 : Matrix V V ℚ)) * A = θ₂ • A := by rw [smul_mul_assoc, one_mul]
      have h11 : (θ₂ • (1 : Matrix V V ℚ)) * (θ₂ • 1) = (θ₂ ^ 2) • 1 := by
        rw [smul_mul_smul_comm, one_mul, sq]
      have h1J : (θ₂ • (1 : Matrix V V ℚ)) * (c • J) = (θ₂ * c) • J := by
        rw [smul_mul_smul_comm, one_mul]
      have hJ1 : (c • J) * (θ₂ • (1 : Matrix V V ℚ)) = (c * θ₂) • J := by
        rw [smul_mul_smul_comm, mul_one]
      have hAcJ : A * (c • J) = (c * (k : ℚ)) • J := by
        rw [mul_smul_comm, hAJ, smul_smul]
      have hcJA : (c • J) * A = (c * (k : ℚ)) • J := by
        rw [smul_mul_assoc, hJA, smul_smul]
      have hcJJ : (c • J) * (c • J) = (c ^ 2 * (v : ℚ)) • J := by
        rw [smul_mul_smul_comm, hJJ, smul_smul, ← sq]
      have hXY : X * X =
          (A - θ₂ • 1) * (A - θ₂ • 1) - (A - θ₂ • 1) * (c • J) -
            ((c • J) * (A - θ₂ • 1) - (c • J) * (c • J)) := by
        dsimp only [X]
        generalize A - θ₂ • (1 : Matrix V V ℚ) = Y
        rw [sub_mul, mul_sub, mul_sub]
      have hpart1 : (A - θ₂ • 1) * (A - θ₂ • 1) = A * A - θ₂ • A - (θ₂ • A - (θ₂ ^ 2) • 1) := by
        rw [sub_mul, mul_sub, mul_sub, hA1, h1A, h11]
      have hpart2 : (A - θ₂ • 1) * (c • J) = (c * (k : ℚ)) • J - (θ₂ * c) • J := by
        rw [sub_mul, hAcJ, h1J]
      have hpart3 : (c • J) * (A - θ₂ • 1) = (c * (k : ℚ)) • J - (c * θ₂) • J := by
        rw [mul_sub, hcJA, hJ1]
      rw [hXY, hpart1, hpart2, hpart3, hcJJ]
      ext u w
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hAsq]
    ext u w
    dsimp only [X, A, J]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one]
    linear_combination
      ((G.adjMatrix ℚ u w) * (-hsum) + (1 : Matrix V V ℚ) u w * hprod + hc_rel)
  have hEIdem : E * E = E := by
    simp only [E, smul_mul_smul_comm, hXX, smul_smul]
    congr 1
    field_simp [hdiff0]
  -- Evaluate `∑ u, ∑ w, (E u w) ^ 3 ≥ 0` and factor out the Krein polynomial.
  have hnn := sum_cube_nonneg_of_symm_idem E hESymm hEIdem
  have hXsum : ∑ u : V, ∑ w : V, (X u w) ^ 3 =
      (v : ℚ) * ((-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 + ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3) := by
    dsimp only [X, A, J]
    simp_rw [srg_krein_row_cube_sum hG.card_eq hG.regular θ₂ c]
    rw [Finset.sum_const, Finset.card_univ, hG.card_eq, nsmul_eq_mul]
  have hEsum : ∑ u : V, ∑ w : V, (E u w) ^ 3 =
      ((θ₁ - θ₂)⁻¹) ^ 3 * ∑ u : V, ∑ w : V, (X u w) ^ 3 := by
    simp only [E, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hscale : 0 ≤ (v : ℚ) * (mu : ℚ) ^ 2 * (θ₁ - θ₂) ^ 4 * ∑ u : V, ∑ w : V, (E u w) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg v) (sq_nonneg _)) (by positivity)) hnn
  have hid : (v : ℚ) * (mu : ℚ) ^ 2 * (θ₁ - θ₂) ^ 4 * ∑ u : V, ∑ w : V, (E u w) ^ 3 =
      (θ₁ - θ₂) * (k : ℚ) * ((k : ℚ) - θ₂) ^ 2 * (-θ₂ - 1) *
        (((k : ℚ) + θ₁) * (θ₂ + 1) ^ 2 - (θ₁ + 1) * ((k : ℚ) + θ₁ + 2 * θ₁ * θ₂)) := by
    have hV2 : (v : ℚ) ^ 2 *
        ((-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 + ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3) =
        (v : ℚ) ^ 2 * ((k : ℚ) - θ₂ ^ 3) -
          3 * (v : ℚ) * ((k : ℚ) + θ₂ ^ 2) * ((k : ℚ) - θ₂) +
          2 * ((k : ℚ) - θ₂) ^ 3 := by
      dsimp only [c]
      field_simp [hv0]
      ring
    have hE4 : (θ₁ - θ₂) ^ 4 * (((θ₁ - θ₂)⁻¹) ^ 3) = θ₁ - θ₂ := by
      field_simp [hdiff0]
    have hstep1 : (v : ℚ) * (mu : ℚ) ^ 2 * (θ₁ - θ₂) ^ 4 * ∑ u : V, ∑ w : V, (E u w) ^ 3 =
        (θ₁ - θ₂) *
          (((v : ℚ) * (mu : ℚ)) ^ 2 * ((k : ℚ) - θ₂ ^ 3) -
            3 * ((v : ℚ) * (mu : ℚ)) * (mu : ℚ) * ((k : ℚ) + θ₂ ^ 2) * ((k : ℚ) - θ₂) +
            2 * (mu : ℚ) ^ 2 * ((k : ℚ) - θ₂) ^ 3) := by
      rw [hEsum, hXsum]
      calc
        (v : ℚ) * (mu : ℚ) ^ 2 * (θ₁ - θ₂) ^ 4 *
            (((θ₁ - θ₂)⁻¹) ^ 3 * ((v : ℚ) * ((-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 +
              ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3)))
          = ((θ₁ - θ₂) ^ 4 * ((θ₁ - θ₂)⁻¹) ^ 3) * (mu : ℚ) ^ 2 *
              ((v : ℚ) ^ 2 * ((-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 +
                ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3)) := by ring
        _ = (θ₁ - θ₂) * (mu : ℚ) ^ 2 *
              ((v : ℚ) ^ 2 * ((k : ℚ) - θ₂ ^ 3) -
                3 * (v : ℚ) * ((k : ℚ) + θ₂ ^ 2) * ((k : ℚ) - θ₂) +
                2 * ((k : ℚ) - θ₂) ^ 3) := by rw [hE4, hV2]
        _ = _ := by ring
    have hmu_k : (mu : ℚ) = (k : ℚ) + θ₁ * θ₂ := by linarith
    rw [hstep1, ← hvmu, hmu_k]
    ring
  exact hid ▸ hscale

/-- **Tier 2 — Scott's (1973) Krein inequalities via pure-`ℚ` Bose–Mesner cubic SOS:** when
`srgDiscriminant k lam mu = d ^ 2`, both Krein bounds hold for the restricted integer
eigenvalues `r = (λ - μ + d) / 2` and `s = (λ - μ - d) / 2`. -/
theorem IsStronglyRegular.scott_krein_bounds
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu d : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) (hmu : 1 ≤ mu)
    (hsq : (d : ℤ) ^ 2 = srgDiscriminant k lam mu) :
    let r : ℤ := ((lam : ℤ) - (mu : ℤ) + (d : ℤ)) / 2
    let s : ℤ := ((lam : ℤ) - (mu : ℤ) - (d : ℤ)) / 2
    2 * r = (lam : ℤ) - (mu : ℤ) + (d : ℤ) ∧
      2 * s = (lam : ℤ) - (mu : ℤ) - (d : ℤ) ∧
      (r + 1) * ((k : ℤ) + r + 2 * r * s) ≤ ((k : ℤ) + r) * (s + 1) ^ 2 ∧
      (s + 1) * ((k : ℤ) + s + 2 * r * s) ≤ ((k : ℤ) + s) * (r + 1) ^ 2 := by
  classical
  intro r s
  obtain ⟨hlam_lt, hrect, _, _, _⟩ := hG.degree_mul_eq_and_compl hk hkv
  obtain ⟨_, _, hmu_le_k⟩ := hG.exists_adj_and_nonadj hk hkv
  -- Establish parity so `r` and `s` are exact integers.
  have h2r_raw : 2 * (((lam : ℤ) - (mu : ℤ) + (d : ℤ)) / 2) =
      (lam : ℤ) - (mu : ℤ) + (d : ℤ) := by
    let q := ((lam : ℤ) - (mu : ℤ) + (d : ℤ)) / 2
    have hpar : (lam : ℤ) - (mu : ℤ) + (d : ℤ) = 2 * q ∨
        (lam : ℤ) - (mu : ℤ) + (d : ℤ) = 2 * q + 1 := by omega
    rcases hpar with h0 | h1
    · exact h0.symm
    · exfalso
      have hd_eq : (d : ℤ) = 2 * q + 1 - ((lam : ℤ) - (mu : ℤ)) := by omega
      have hsq' : (2 * q + 1 - ((lam : ℤ) - (mu : ℤ))) ^ 2 =
          ((lam : ℤ) - (mu : ℤ)) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ)) := by
        rw [← hd_eq, hsq, srgDiscriminant]
      have hpar' : 4 * (q ^ 2 + q - q * ((lam : ℤ) - (mu : ℤ)) - ((k : ℤ) - (mu : ℤ))) -
          2 * ((lam : ℤ) - (mu : ℤ)) + 1 = 0 := by linear_combination hsq'
      omega
  have h2s_raw : 2 * (((lam : ℤ) - (mu : ℤ) - (d : ℤ)) / 2) =
      (lam : ℤ) - (mu : ℤ) - (d : ℤ) := by omega
  suffices ∀ r₀ s₀ : ℤ,
      2 * r₀ = (lam : ℤ) - (mu : ℤ) + (d : ℤ) →
      2 * s₀ = (lam : ℤ) - (mu : ℤ) - (d : ℤ) →
      2 * r₀ = (lam : ℤ) - (mu : ℤ) + (d : ℤ) ∧
        2 * s₀ = (lam : ℤ) - (mu : ℤ) - (d : ℤ) ∧
        (r₀ + 1) * ((k : ℤ) + r₀ + 2 * r₀ * s₀) ≤ ((k : ℤ) + r₀) * (s₀ + 1) ^ 2 ∧
        (s₀ + 1) * ((k : ℤ) + s₀ + 2 * r₀ * s₀) ≤ ((k : ℤ) + s₀) * (r₀ + 1) ^ 2 from
    this r s h2r_raw h2s_raw
  clear r s h2r_raw h2s_raw
  intro r s h2r h2s
  -- Derive Vieta relations and sign bounds `0 ≤ r < k` and `s ≤ -2`.
  have hrs_sum : r + s = (lam : ℤ) - (mu : ℤ) := by linarith
  have hrs_diff : r - s = (d : ℤ) := by linarith
  have hrs_prod : r * s = (mu : ℤ) - (k : ℤ) := by
    have h4 : 4 * (r * s) = (2 * r) * (2 * s) := by ring
    rw [h2r, h2s] at h4
    have hsq' := hsq
    unfold srgDiscriminant at hsq'
    nlinarith
  have hvmu_int : ((k : ℤ) - r) * ((k : ℤ) - s) = (v : ℤ) * (mu : ℤ) := by
    have hr_int : (k : ℤ) * ((k : ℤ) - (lam : ℤ) - 1) =
        ((v : ℤ) - (k : ℤ) - 1) * (mu : ℤ) := by
      have hr' := hrect
      rw [Nat.sub_sub, Nat.sub_sub] at hr'
      zify [hlam_lt, show k + 1 ≤ v by omega] at hr'
      linear_combination hr'
    linear_combination -(k : ℤ) * hrs_sum + hrs_prod + hr_int
  have hd1_int : (1 : ℤ) ≤ (d : ℤ) := by
    have hΔ_pos : 1 ≤ srgDiscriminant k lam mu :=
      (hG.rationality_and_multiplicity_integrality hk hkv hmu).1
    by_contra hd0
    have hd_eq0 : (d : ℤ) = 0 := by omega
    rw [hd_eq0] at hsq
    norm_num at hsq
    omega
  have hk1_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hmu1_int : (1 : ℤ) ≤ (mu : ℤ) := by exact_mod_cast hmu
  have hkv_int : (k : ℤ) + 1 < (v : ℤ) := by exact_mod_cast hkv
  have hmk_int : (mu : ℤ) ≤ (k : ℤ) := by exact_mod_cast hmu_le_k
  have hd2 : ((lam : ℤ) - (mu : ℤ)) ^ 2 ≤ (d : ℤ) ^ 2 := by
    rw [hsq, srgDiscriminant]
    omega
  have hr_nn : 0 ≤ r := by nlinarith
  have hs_le_neg2 : s ≤ -2 := by
    have hs_nonpos : s ≤ 0 := by nlinarith
    by_contra hs_gt
    have hs01 : s = 0 ∨ s = -1 := by omega
    rcases hs01 with hs0 | hs1
    · rw [hs0, mul_zero] at hrs_prod
      rw [hs0, sub_zero] at hvmu_int
      nlinarith
    · rw [hs1] at hrs_prod hvmu_int
      have hkm : (k : ℤ) - r = (mu : ℤ) := by linarith
      rw [hkm] at hvmu_int
      nlinarith
  have hkr_pos : 1 ≤ (k : ℤ) - r := by
    have hks_pos : 1 ≤ (k : ℤ) - s := by omega
    have hvmu_pos : 1 ≤ (v : ℤ) * (mu : ℤ) := by nlinarith
    nlinarith
  -- Apply the cubic SOS polynomial inequality to `(r, s)` and `(s, r)`.
  have hk1 : (r + 1) * ((k : ℤ) + r + 2 * r * s) ≤ ((k : ℤ) + r) * (s + 1) ^ 2 := by
    have hq := srg_krein_poly_nonneg hG (by omega) (r : ℚ) (s : ℚ)
      (by exact_mod_cast (show r ≠ s by omega))
      (by exact_mod_cast hrs_sum)
      (by exact_mod_cast hrs_prod)
      (by exact_mod_cast hvmu_int)
    have hq_int : 0 ≤ (r - s) * (k : ℤ) * ((k : ℤ) - s) ^ 2 * (-s - 1) *
        (((k : ℤ) + r) * (s + 1) ^ 2 - (r + 1) * ((k : ℤ) + r + 2 * r * s)) := by
      exact_mod_cast hq
    have hpre_pos : 0 < (r - s) * (k : ℤ) * ((k : ℤ) - s) ^ 2 * (-s - 1) :=
      mul_pos (mul_pos (mul_pos (by omega) (by omega)) (pow_pos (by omega) 2)) (by omega)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hq_int hpre_pos)
  have hk2 : (s + 1) * ((k : ℤ) + s + 2 * r * s) ≤ ((k : ℤ) + s) * (r + 1) ^ 2 := by
    have hvmu_swap : ((k : ℤ) - s) * ((k : ℤ) - r) = (v : ℤ) * (mu : ℤ) := by
      rw [mul_comm]
      exact hvmu_int
    have hsr_prod : s * r = (mu : ℤ) - (k : ℤ) := by
      rw [mul_comm]
      exact hrs_prod
    have hq := srg_krein_poly_nonneg hG (by omega) (s : ℚ) (r : ℚ)
      (by exact_mod_cast (show s ≠ r by omega))
      (by exact_mod_cast (by linarith : s + r = (lam : ℤ) - (mu : ℤ)))
      (by exact_mod_cast hsr_prod)
      (by exact_mod_cast hvmu_swap)
    have hq_int : 0 ≤ (s - r) * (k : ℤ) * ((k : ℤ) - r) ^ 2 * (-r - 1) *
        (((k : ℤ) + s) * (r + 1) ^ 2 - (s + 1) * ((k : ℤ) + s + 2 * s * r)) := by
      exact_mod_cast hq
    have hpre_pos : 0 < (s - r) * (k : ℤ) * ((k : ℤ) - r) ^ 2 * (-r - 1) := by
      have hsr : (s - r) * (-r - 1) = (d : ℤ) * (r + 1) := by
        linear_combination (r + 1) * hrs_diff
      have hprod_eq : (s - r) * (k : ℤ) * ((k : ℤ) - r) ^ 2 * (-r - 1) =
          (d : ℤ) * (r + 1) * (k : ℤ) * ((k : ℤ) - r) ^ 2 := by
        linear_combination ((k : ℤ) * ((k : ℤ) - r) ^ 2) * hsr
      rw [hprod_eq]
      exact mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (pow_pos (by omega) 2)
    have hdiff_nn := nonneg_of_mul_nonneg_right hq_int hpre_pos
    have hrs_comm : 2 * s * r = 2 * r * s := by ring
    rw [hrs_comm] at hdiff_nn
    linarith
  exact ⟨h2r, h2s, hk1, hk2⟩

end KreinBounds

end Cslib.Combinatorics.MooreAndFriendship
