/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Bipartite-Expander Rank Ceiling for Linear Codes

This module formalizes the universal bipartite-expander rank ceiling for linear codes
over an arbitrary field `F` (specialized in particular to any finite field `𝔽_q` on `Fin N`).

Let `(S_u)_{u ∈ U}` be a `(Δ, D_R)`-bi-regular family of subsets `S_u ⊆ V` of a finite nonempty
coordinate set `V` of size `N = |V|`, with normalized bipartite averaging operator
`B : (V → ℝ) → (U → ℝ)`, `(B ψ) u = (1 / Δ) ∑_{v ∈ S_u} ψ v`, and second singular value
`σ₂(B) ≤ λ`. If a linear code `C ⊆ (V → F)` satisfies locally on every block `S_u`:
* `dim_F (C|_{S_u}) ≤ r` (`r ≥ 1`), and
* every nonzero `w ∈ C|_{S_u}` has Hamming weight `≥ (1 - δ_loc) Δ`,

with `δ_loc ∈ [0, 1/4)` and `λ ∈ [0, 1/5]`, then:
* **`expander_code_dim_le_of_alpha` (parametric form):** for every
  `α₀ ∈ [max (2 δ_loc) (9 λ²), 1/2]` with `α₀ > 0`,
  `dim_F C ≤ ⌈2 α₀ N / Δ⌉₊ · r + (324 / 25) · (λ⁴ / α₀) · N`.
* **`expander_code_dim_le` (optimized form):** if additionally
  `(9 √2 / 5) · λ² · √(Δ / r) ≤ 1/2`, then
  `dim_F C ≤ r + (4 r δ_loc / Δ + 18 r λ² / Δ + (36 √2 / 5) · λ² · √(r / Δ)) · N`.

## Main definitions

* `Cslib.PCP.BipartiteFamily`: a `(Δ, D_R)`-bi-regular family of block subsets `blocks u ⊆ V`.
* `Cslib.PCP.normInner`, `Cslib.PCP.normL2Sq`, `Cslib.PCP.normL2`: normalized `L₂` inner
  product and norm on a finite nonempty domain.
* `Cslib.PCP.BipartiteFamily.avgOp`, `avgAdj`, `secondSingularValue`: the normalized averaging
  operator `B`, its adjoint `B*`, and its second singular value `σ₂(B)`.
* `Cslib.PCP.codeRestrictMap`, `Cslib.PCP.codeRestrict`, `Cslib.PCP.hammingWeight`: coordinate
  restriction of a linear code `C ≤ (V → F)` to a subset `S : Finset V`.

## Main results

* `Cslib.PCP.BipartiteFamily.expander_code_dim_le_of_alpha`: parametric rank ceiling.
* `Cslib.PCP.BipartiteFamily.expander_code_dim_le`: optimized rank ceiling.
* `Cslib.PCP.BipartiteFamily.expander_code_dim_le_fin`: specialization to `V = Fin N`.
-/

@[expose] public section

namespace Cslib.PCP

open Finset BigOperators

/-! ### Normalized `L₂` inner product and norm -/

section NormalizedL2

variable {X : Type*} [Fintype X]

/-- Normalized `L₂` inner product `⟨f, g⟩_{L₂(X)} = (1 / |X|) ∑_{x ∈ X} f x * g x`. -/
noncomputable def normInner (f g : X → ℝ) : ℝ :=
  (∑ x : X, f x * g x) / (Fintype.card X : ℝ)

/-- Squared normalized `L₂` norm `‖f‖²_{L₂(X)} = (1 / |X|) ∑_{x ∈ X} f x ^ 2`. -/
noncomputable def normL2Sq (f : X → ℝ) : ℝ :=
  (∑ x : X, f x ^ 2) / (Fintype.card X : ℝ)

/-- Normalized `L₂` norm `‖f‖_{L₂(X)} = √(‖f‖²_{L₂(X)})`. -/
noncomputable def normL2 (f : X → ℝ) : ℝ :=
  Real.sqrt (normL2Sq f)

theorem normL2Sq_nonneg (f : X → ℝ) : 0 ≤ normL2Sq f := by
  unfold normL2Sq
  positivity

theorem normL2_nonneg (f : X → ℝ) : 0 ≤ normL2 f :=
  Real.sqrt_nonneg _

theorem normL2_sq (f : X → ℝ) : normL2 f ^ 2 = normL2Sq f :=
  Real.sq_sqrt (normL2Sq_nonneg f)

theorem normInner_self (f : X → ℝ) : normInner f f = normL2Sq f := by
  unfold normInner normL2Sq
  congr 1
  refine Finset.sum_congr rfl fun x _ => (sq (f x)).symm

theorem normInner_comm (f g : X → ℝ) : normInner f g = normInner g f := by
  unfold normInner
  congr 1
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem normInner_smul_left (c : ℝ) (f g : X → ℝ) :
    normInner (fun x => c * f x) g = c * normInner f g := by
  unfold normInner
  have h : ∑ x : X, c * f x * g x = c * ∑ x : X, f x * g x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => mul_assoc c (f x) (g x)
  rw [h, mul_div_assoc]

theorem normInner_add_left (f₁ f₂ g : X → ℝ) :
    normInner (fun x => f₁ x + f₂ x) g = normInner f₁ g + normInner f₂ g := by
  unfold normInner
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => add_mul _ _ _

theorem normInner_add_right (f g₁ g₂ : X → ℝ) :
    normInner f (fun x => g₁ x + g₂ x) = normInner f g₁ + normInner f g₂ := by
  rw [normInner_comm, normInner_add_left, normInner_comm g₁ f, normInner_comm g₂ f]

theorem normL2Sq_smul (c : ℝ) (f : X → ℝ) : normL2Sq (fun x => c * f x) = c ^ 2 * normL2Sq f := by
  unfold normL2Sq
  have h : ∑ x : X, (c * f x) ^ 2 = c ^ 2 * ∑ x : X, f x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => mul_pow c (f x) 2
  rw [h, mul_div_assoc]

theorem normL2_smul (c : ℝ) (f : X → ℝ) : normL2 (fun x => c * f x) = |c| * normL2 f := by
  unfold normL2
  rw [normL2Sq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem normInner_sq_le_mul_normL2Sq [Nonempty X] (f g : X → ℝ) :
    normInner f g ^ 2 ≤ normL2Sq f * normL2Sq g := by
  unfold normInner normL2Sq
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq univ f g) (sq_nonneg _)

theorem normInner_le_mul_normL2 [Nonempty X] (f g : X → ℝ) :
    normInner f g ≤ normL2 f * normL2 g := by
  have hsq : normInner f g ^ 2 ≤ (normL2 f * normL2 g) ^ 2 := by
    rw [mul_pow, normL2_sq, normL2_sq]
    exact normInner_sq_le_mul_normL2Sq f g
  exact le_of_sq_le_sq hsq (mul_nonneg (normL2_nonneg f) (normL2_nonneg g))

theorem normL2Sq_const [Nonempty X] (c : ℝ) : normL2Sq (fun _ : X => c) = c ^ 2 := by
  unfold normL2Sq
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]

theorem normInner_const_one_iff [Nonempty X] (f : X → ℝ) :
    normInner f (fun _ => 1) = 0 ↔ ∑ x : X, f x = 0 := by
  unfold normInner
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mul_one, div_eq_zero_iff, hcard, or_false]

/-- Orthogonal centered indicator `1_A - (|A|/|X|) 1_X`. -/
theorem normInner_indicator_centered [DecidableEq X] [Nonempty X] (A : Finset X) :
    let α : ℝ := (A.card : ℝ) / (Fintype.card X : ℝ)
    normInner (fun x => (if x ∈ A then (1 : ℝ) else 0) - α) (fun _ => 1) = 0 := by
  intro α
  rw [normInner_const_one_iff]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change ((Finset.univ.filter fun x => x ∈ A).card : ℝ) -
    (Fintype.card X : ℝ) * ((A.card : ℝ) / (Fintype.card X : ℝ)) = 0
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  field_simp [hcard]
  ring

theorem normL2Sq_indicator_centered [DecidableEq X] [Nonempty X] (A : Finset X) :
    let α : ℝ := (A.card : ℝ) / (Fintype.card X : ℝ)
    normL2Sq (fun x => (if x ∈ A then (1 : ℝ) else 0) - α) = α * (1 - α) := by
  intro α
  unfold normL2Sq
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ x : X, ((if x ∈ A then (1 : ℝ) else 0) - α) ^ 2 =
      (A.card : ℝ) - 2 * α * (A.card : ℝ) + α ^ 2 * (Fintype.card X : ℝ) := by
    have hpt : ∀ x : X, ((if x ∈ A then (1 : ℝ) else 0) - α) ^ 2 =
        (if x ∈ A then (1 : ℝ) else 0) - 2 * α * (if x ∈ A then (1 : ℝ) else 0) + α ^ 2 := by
      intro x; by_cases hx : x ∈ A <;> simp only [hx, ↓reduceIte] <;> ring
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  change ((A.card : ℝ) - 2 * ((A.card : ℝ) / (Fintype.card X : ℝ)) * (A.card : ℝ) +
    ((A.card : ℝ) / (Fintype.card X : ℝ)) ^ 2 * (Fintype.card X : ℝ)) / (Fintype.card X : ℝ) =
    ((A.card : ℝ) / (Fintype.card X : ℝ)) * (1 - (A.card : ℝ) / (Fintype.card X : ℝ))
  field_simp [hcard]
  ring

/-- Homogeneous operator-norm scaling for maps preserving scalar multiplication on `1⊥`. -/
theorem normL2_op_le_of_orth_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (op : (X → ℝ) → (Y → ℝ)) (hsmul : ∀ (c : ℝ) (f : X → ℝ), op (fun x => c * f x) =
      fun y => c * op f y)
    (hzero : ∀ f : X → ℝ, normL2 f = 0 → normL2 (op f) ≤ 0)
    {M : ℝ} (hunit : ∀ f : X → ℝ, normInner f (fun _ => 1) = 0 → normL2 f = 1 →
      normL2 (op f) ≤ M)
    (f : X → ℝ) (horth : normInner f (fun _ => 1) = 0) :
    normL2 (op f) ≤ M * normL2 f := by
  by_cases h0 : normL2 f = 0
  · have hle := hzero f h0
    rw [h0, mul_zero]; exact hle
  · have hpos : 0 < normL2 f := lt_of_le_of_ne (normL2_nonneg f) (Ne.symm h0)
    set c := (normL2 f)⁻¹
    have hfor : normInner (fun x => c * f x) (fun _ => 1) = 0 := by
      rw [normInner_smul_left, horth, mul_zero]
    have hfn : normL2 (fun x => c * f x) = 1 := by
      rw [normL2_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hmem := hunit (fun x => c * f x) hfor hfn
    rw [hsmul c f, normL2_smul, abs_of_pos (inv_pos.mpr hpos)] at hmem
    have hmul := mul_le_mul_of_nonneg_right hmem hpos.le
    rwa [mul_comm c, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul

end NormalizedL2

/-! ### Bi-regular bipartite subset families and averaging operator -/

/-- A `(leftDeg, rightDeg)`-bi-regular family of subsets `blocks u ⊆ V` indexed by `u : U`. -/
structure BipartiteFamily (U V : Type*) [Fintype U] [DecidableEq V] where
  /-- The subset `S_u ⊆ V` assigned to each left vertex `u ∈ U`. -/
  blocks : U → Finset V
  /-- Uniform size `Δ = |S_u| ≥ 1` of each block. -/
  leftDeg : ℕ
  /-- Uniform degree `D_R = |{u ∈ U : v ∈ S_u}| ≥ 1` of each right vertex `v ∈ V`. -/
  rightDeg : ℕ
  /-- Positivity of `Δ`. -/
  leftDeg_pos : 0 < leftDeg
  /-- Positivity of `D_R`. -/
  rightDeg_pos : 0 < rightDeg
  /-- Every block `S_u` has size `leftDeg`. -/
  card_blocks : ∀ u : U, (blocks u).card = leftDeg
  /-- Every right vertex `v ∈ V` lies in exactly `rightDeg` blocks. -/
  card_inc : ∀ v : V, (Finset.univ.filter fun u : U => v ∈ blocks u).card = rightDeg

namespace BipartiteFamily

variable {U V : Type*} [Fintype U] [DecidableEq V]

/-- Double-counting incidence pairs `{(u, v) : v ∈ S_u}` gives `|U| * Δ = |V| * D_R`. -/
theorem double_count [Fintype V] (B : BipartiteFamily U V) :
    Fintype.card U * B.leftDeg = Fintype.card V * B.rightDeg := by
  have h1 : ∑ u : U, ∑ v : V, (if v ∈ B.blocks u then (1 : ℕ) else 0) =
      Fintype.card U * B.leftDeg := by
    calc ∑ u : U, ∑ v : V, (if v ∈ B.blocks u then (1 : ℕ) else 0)
        = ∑ u : U, (B.blocks u).card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, univ_inter]
      _ = ∑ _ : U, B.leftDeg := Finset.sum_congr rfl fun u _ => B.card_blocks u
      _ = Fintype.card U * B.leftDeg := by rw [Finset.sum_const, card_univ, smul_eq_mul]
  have h2 : ∑ v : V, ∑ u : U, (if v ∈ B.blocks u then (1 : ℕ) else 0) =
      Fintype.card V * B.rightDeg := by
    calc ∑ v : V, ∑ u : U, (if v ∈ B.blocks u then (1 : ℕ) else 0)
        = ∑ v : V, (univ.filter fun u : U => v ∈ B.blocks u).card := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ _ : V, B.rightDeg := Finset.sum_congr rfl fun v _ => B.card_inc v
      _ = Fintype.card V * B.rightDeg := by rw [Finset.sum_const, card_univ, smul_eq_mul]
  rw [← h1, ← h2, Finset.sum_comm]

theorem leftDeg_le_card [Fintype V] [Nonempty U] (B : BipartiteFamily U V) :
    B.leftDeg ≤ Fintype.card V := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  rw [← B.card_blocks u₀]
  exact Finset.card_le_univ _

theorem rightDeg_le_card [Nonempty V] (B : BipartiteFamily U V) :
    B.rightDeg ≤ Fintype.card U := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [← B.card_inc v₀]
  exact Finset.card_filter_le (univ : Finset U) fun u => v₀ ∈ B.blocks u

/-- Normalized bipartite averaging operator `(B ψ) u = (1 / Δ) ∑_{v ∈ S_u} ψ v`. -/
noncomputable def avgOp (B : BipartiteFamily U V) (ψ : V → ℝ) (u : U) : ℝ :=
  (∑ v ∈ B.blocks u, ψ v) / (B.leftDeg : ℝ)

/-- Adjoint averaging operator `(B* φ) v = (1 / D_R) ∑_{u : v ∈ S_u} φ u`. -/
noncomputable def avgAdj (B : BipartiteFamily U V) (φ : U → ℝ) (v : V) : ℝ :=
  (∑ u ∈ univ.filter (fun u : U => v ∈ B.blocks u), φ u) / (B.rightDeg : ℝ)

theorem avgOp_const (B : BipartiteFamily U V) (c : ℝ) (u : U) :
    B.avgOp (fun _ => c) u = c := by
  unfold avgOp
  have hpos : (B.leftDeg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr B.leftDeg_pos.ne'
  rw [Finset.sum_const, B.card_blocks u, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

theorem avgAdj_const (B : BipartiteFamily U V) (c : ℝ) (v : V) :
    B.avgAdj (fun _ => c) v = c := by
  unfold avgAdj
  have hpos : (B.rightDeg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr B.rightDeg_pos.ne'
  rw [Finset.sum_const, B.card_inc v, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

theorem avgOp_sub (B : BipartiteFamily U V) (ψ₁ ψ₂ : V → ℝ) (u : U) :
    B.avgOp (fun v => ψ₁ v - ψ₂ v) u = B.avgOp ψ₁ u - B.avgOp ψ₂ u := by
  unfold avgOp
  rw [Finset.sum_sub_distrib, sub_div]

theorem avgOp_smul (B : BipartiteFamily U V) (c : ℝ) (ψ : V → ℝ) (u : U) :
    B.avgOp (fun v => c * ψ v) u = c * B.avgOp ψ u := by
  unfold avgOp
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avgOp_add (B : BipartiteFamily U V) (ψ₁ ψ₂ : V → ℝ) (u : U) :
    B.avgOp (fun v => ψ₁ v + ψ₂ v) u = B.avgOp ψ₁ u + B.avgOp ψ₂ u := by
  unfold avgOp
  rw [Finset.sum_add_distrib, add_div]

theorem normInner_avgOp_eq_avgAdj [Fintype V] [Nonempty U] [Nonempty V] (B : BipartiteFamily U V)
    (φ : U → ℝ) (ψ : V → ℝ) :
    normInner φ (B.avgOp ψ) = normInner (B.avgAdj φ) ψ := by
  unfold normInner avgOp avgAdj
  have hU : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL : (B.leftDeg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr B.leftDeg_pos.ne'
  have hR : (B.rightDeg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr B.rightDeg_pos.ne'
  have hdc : (Fintype.card U : ℝ) * B.leftDeg = (Fintype.card V : ℝ) * B.rightDeg := by
    exact_mod_cast B.double_count
  have hLsum : ∑ u : U, φ u * ((∑ v ∈ B.blocks u, ψ v) / B.leftDeg) =
      (∑ u : U, ∑ v : V, if v ∈ B.blocks u then φ u * ψ v else 0) / B.leftDeg := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_div_assoc', Finset.mul_sum, ← Finset.sum_filter,
      show univ.filter (fun v => v ∈ B.blocks u) = B.blocks u by
        ext v; simp only [mem_filter, mem_univ, true_and]]
  have hRsum : ∑ v : V, ((∑ u ∈ univ.filter (fun u : U => v ∈ B.blocks u), φ u) / B.rightDeg) *
      ψ v = (∑ v : V, ∑ u : U, if v ∈ B.blocks u then φ u * ψ v else 0) / B.rightDeg := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_filter]
  rw [hLsum, hRsum, div_div, div_div, mul_comm (B.leftDeg : ℝ), mul_comm (B.rightDeg : ℝ),
    hdc, Finset.sum_comm]

/-- Contraction: `‖B ψ‖²_{L₂(U)} ≤ ‖ψ‖²_{L₂(V)}`. -/
theorem normL2Sq_avgOp_le [Fintype V] [Nonempty U] [Nonempty V] (B : BipartiteFamily U V)
    (ψ : V → ℝ) :
    normL2Sq (B.avgOp ψ) ≤ normL2Sq ψ := by
  have hpt : ∀ u : U, B.avgOp ψ u ^ 2 ≤ B.avgOp (fun v => ψ v ^ 2) u := by
    intro u
    unfold avgOp
    have hL : (0 : ℝ) < B.leftDeg := Nat.cast_pos.mpr B.leftDeg_pos
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B.blocks u) (fun _ => (1 : ℝ)) ψ
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, B.card_blocks u] at hcs
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hL) hL]
    nlinarith
  calc normL2Sq (B.avgOp ψ)
      ≤ (∑ u : U, B.avgOp (fun v => ψ v ^ 2) u) / Fintype.card U :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hpt u) (Nat.cast_nonneg _)
    _ = normInner (fun _ => 1) (B.avgOp (fun v => ψ v ^ 2)) := by
        unfold normInner; simp only [one_mul]
    _ = normInner (B.avgAdj (fun _ => 1)) (fun v => ψ v ^ 2) := B.normInner_avgOp_eq_avgAdj _ _
    _ = normL2Sq ψ := by
        unfold normInner normL2Sq
        congr 1; refine Finset.sum_congr rfl fun v _ => by rw [B.avgAdj_const 1 v, one_mul]

/-- The second singular value `σ₂(B) = sup {‖B ψ‖_{L₂(U)} : ⟨ψ, 1⟩ = 0, ‖ψ‖_{L₂(V)} ≤ 1}`. -/
noncomputable def secondSingularValue [Fintype V] (B : BipartiteFamily U V) : ℝ :=
  sSup {r : ℝ | ∃ ψ : V → ℝ,
    normInner ψ (fun _ => 1) = 0 ∧ normL2 ψ ≤ 1 ∧ r = normL2 (B.avgOp ψ)}

theorem secondSingularValue_set_nonempty [Fintype V] (B : BipartiteFamily U V) :
    {r : ℝ | ∃ ψ : V → ℝ,
      normInner ψ (fun _ => 1) = 0 ∧ normL2 ψ ≤ 1 ∧ r = normL2 (B.avgOp ψ)}.Nonempty := by
  refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
  · unfold normInner; simp only [zero_mul, Finset.sum_const_zero, zero_div]
  · unfold normL2 normL2Sq; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_div, Real.sqrt_zero, zero_le_one]
  · unfold normL2 normL2Sq avgOp
    simp only [Finset.sum_const_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Real.sqrt_zero]

theorem secondSingularValue_set_bddAbove [Fintype V] [Nonempty U] [Nonempty V]
    (B : BipartiteFamily U V) :
    BddAbove {r : ℝ | ∃ ψ : V → ℝ,
      normInner ψ (fun _ => 1) = 0 ∧ normL2 ψ ≤ 1 ∧ r = normL2 (B.avgOp ψ)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨ψ, _, hψ, rfl⟩
  have hsq : normL2 (B.avgOp ψ) ≤ normL2 ψ := Real.sqrt_le_sqrt (B.normL2Sq_avgOp_le ψ)
  exact hsq.trans hψ

theorem secondSingularValue_nonneg [Fintype V] [Nonempty U] [Nonempty V] (B : BipartiteFamily U V) :
    0 ≤ B.secondSingularValue := by
  refine le_csSup B.secondSingularValue_set_bddAbove ?_
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩
  · unfold normInner; simp only [zero_mul, Finset.sum_const_zero, zero_div]
  · unfold normL2 normL2Sq; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_div, Real.sqrt_zero, zero_le_one]
  · unfold normL2 normL2Sq avgOp
    simp only [Finset.sum_const_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Real.sqrt_zero]

theorem normL2_avgOp_le_secondSingularValue [Fintype V] [Nonempty U] [Nonempty V]
    (B : BipartiteFamily U V) (ψ : V → ℝ) (horth : normInner ψ (fun _ => 1) = 0) :
    normL2 (B.avgOp ψ) ≤ B.secondSingularValue * normL2 ψ :=
  normL2_op_le_of_orth_bound B.avgOp (fun c f => funext fun u => B.avgOp_smul c f u)
    (fun f hf0 => by
      have hsq : normL2Sq f = 0 := by rw [← normL2_sq, hf0, zero_pow two_ne_zero]
      exact (Real.sqrt_eq_zero_of_nonpos ((B.normL2Sq_avgOp_le f).trans hsq.le)).le)
    (fun f hfo hfn => le_csSup B.secondSingularValue_set_bddAbove ⟨f, hfo, hfn.le, rfl⟩)
    ψ horth

theorem normL2Sq_avgOp_le_mul [Fintype V] [Nonempty U] [Nonempty V] (B : BipartiteFamily U V)
    {lam : ℝ} (hlam : B.secondSingularValue ≤ lam)
    (ψ : V → ℝ) (horth : normInner ψ (fun _ => 1) = 0) :
    normL2Sq (B.avgOp ψ) ≤ lam ^ 2 * normL2Sq ψ := by
  have h := (B.normL2_avgOp_le_secondSingularValue ψ horth).trans
    (mul_le_mul_of_nonneg_right hlam (normL2_nonneg ψ))
  have hsq : normL2 (B.avgOp ψ) ^ 2 ≤ (lam * normL2 ψ) ^ 2 :=
    pow_le_pow_left₀ (normL2_nonneg _) h 2
  rw [normL2_sq, mul_pow, normL2_sq] at hsq
  exact hsq

theorem secondSingularValue_le_iff [Fintype V] [Nonempty U] [Nonempty V] (B : BipartiteFamily U V)
    {lam : ℝ} (hlam0 : 0 ≤ lam) :
    B.secondSingularValue ≤ lam ↔
      ∀ ψ : V → ℝ, normInner ψ (fun _ => 1) = 0 →
        normL2Sq (B.avgOp ψ) ≤ lam ^ 2 * normL2Sq ψ := by
  constructor
  · intro h ψ horth; exact B.normL2Sq_avgOp_le_mul h ψ horth
  · intro h
    refine csSup_le B.secondSingularValue_set_nonempty ?_
    rintro r ⟨ψ, horth, hnorm, rfl⟩
    have h1 : normL2Sq (B.avgOp ψ) ≤ lam ^ 2 * normL2Sq ψ := h ψ horth
    have h2 : normL2Sq ψ ≤ 1 := by
      have := pow_le_pow_left₀ (normL2_nonneg ψ) hnorm 2
      rwa [normL2_sq, one_pow] at this
    have h3 : normL2Sq (B.avgOp ψ) ≤ lam ^ 2 :=
      h1.trans (by nlinarith [sq_nonneg lam])
    exact (Real.sqrt_le_sqrt h3).trans (by rw [Real.sqrt_sq hlam0])

end BipartiteFamily

/-! ### Linear code restrictions and coordinate-evaluation duality -/

section LinearCodeDuality

variable {F V : Type*} [Field F]

/-- Restriction linear map `c ↦ (c_v)_{v ∈ S}` from a linear code `C ≤ (V → F)` to `S → F`. -/
def codeRestrictMap (C : Submodule F (V → F)) (S : Finset V) : C →ₗ[F] (S → F) where
  toFun c v := c.val v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restricted code `C|_S := {(c_v)_{v ∈ S} : c ∈ C} ≤ (S → F)`. -/
def codeRestrict (C : Submodule F (V → F)) (S : Finset V) : Submodule F (S → F) :=
  LinearMap.range (codeRestrictMap C S)

/-- Coordinate evaluation linear functional `ev_v : C →ₗ[F] F` given by `c ↦ c v`. -/
def codeEval (C : Submodule F (V → F)) (v : V) : Module.Dual F C where
  toFun c := c.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Span of coordinate evaluation functionals `{ev_v : v ∈ S}` in `C*`. -/
def codeEvalSpan (C : Submodule F (V → F)) (S : Finset V) : Submodule F (Module.Dual F C) :=
  Submodule.span F (codeEval C '' (S : Set V))

/-- Hamming weight `|{i : w i ≠ 0}|` of a vector `w : I → F`. -/
noncomputable def hammingWeight {I : Type*} [Fintype I] (w : I → F) : ℕ :=
  letI := Classical.decEq F
  (Finset.univ.filter fun i : I => w i ≠ 0).card

private theorem codeEvalSpan_mono (C : Submodule F (V → F)) {S T : Finset V} (h : S ⊆ T) :
    codeEvalSpan C S ≤ codeEvalSpan C T :=
  Submodule.span_mono (Set.image_mono h)

private theorem codeEval_mem_span (C : Submodule F (V → F)) {S : Finset V} {v : V} (hv : v ∈ S) :
    codeEval C v ∈ codeEvalSpan C S :=
  Submodule.subset_span ⟨v, hv, rfl⟩

private theorem codeEvalSpan_biUnion (C : Submodule F (V → F)) {ι : Type*} [DecidableEq V]
    (I : Finset ι) (f : ι → Finset V) :
    codeEvalSpan C (I.biUnion f) = ⨆ i ∈ I, codeEvalSpan C (f i) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    exact le_iSup₂ (f := fun i _ => codeEvalSpan C (f i)) i hi (codeEval_mem_span C hvi)
  · refine iSup₂_le fun i hi => codeEvalSpan_mono C (Finset.subset_biUnion_of_mem f hi)

private theorem finrank_sup_le_add {R M : Type*} [DivisionRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (p q : Submodule R M) :
    Module.finrank R (p ⊔ q : Submodule R M) ≤ Module.finrank R p + Module.finrank R q := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq p q
  omega

private theorem finrank_codeRestrict_eq_finrank_evalSpan (C : Submodule F (V → F)) (S : Finset V) :
    Module.finrank F (codeRestrict C S) = Module.finrank F (codeEvalSpan C S) := by
  classical
  let q : C →ₗ[F] codeRestrict C S := LinearMap.rangeRestrict (codeRestrictMap C S)
  let Φ : Module.Dual F (codeRestrict C S) →ₗ[F] Module.Dual F C :=
    { toFun := fun ℓ => ℓ.comp q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ_inj : Function.Injective Φ := by
    intro ℓ₁ ℓ₂ h
    ext y
    obtain ⟨c, hc⟩ := y.property
    have hy : q c = y := Subtype.ext hc
    rw [← hy]
    exact LinearMap.congr_fun h c
  have hΦ_range : LinearMap.range Φ = codeEvalSpan C S := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨ℓ, rfl⟩
      obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := codeRestrict C S) ℓ
      have hdecomp : ∀ x : S → F, L x = ∑ v : S, L (Pi.single v 1) * x v := fun x => by
        have hx : x = ∑ v : S, x v • (Pi.single v (1 : F)) := by
          ext w
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        conv_lhs => rw [hx, map_sum]
        refine Finset.sum_congr rfl fun v _ => by
          rw [map_smul, smul_eq_mul, mul_comm]
      have heq : Φ ℓ = ∑ v : S, L (Pi.single v 1) • codeEval C v.val := by
        ext c
        rw [LinearMap.sum_apply]
        have hlhs : Φ ℓ c = L (codeRestrictMap C S c) :=
          (LinearMap.congr_fun hL (q c)).symm
        rw [hlhs, hdecomp (codeRestrictMap C S c)]
        refine Finset.sum_congr rfl fun v _ => rfl
      rw [heq]
      exact Submodule.sum_mem _ fun v _ =>
        Submodule.smul_mem _ _ (codeEval_mem_span C v.property)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨{ toFun := fun w => w.val ⟨v, hv⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }, ?_⟩
      ext c; rfl
  have hdual : Module.finrank F (codeRestrict C S) =
      Module.finrank F (Module.Dual F (codeRestrict C S)) :=
    (Subspace.dual_finrank_eq).symm
  rw [hdual, ← hΦ_range]
  exact (LinearEquiv.ofInjective Φ hΦ_inj).finrank_eq

private theorem finrank_codeEvalSpan_univ [Fintype V] (C : Submodule F (V → F)) :
    Module.finrank F (codeEvalSpan C Finset.univ) = Module.finrank F C := by
  rw [← finrank_codeRestrict_eq_finrank_evalSpan]
  refine (LinearEquiv.ofBijective (LinearMap.rangeRestrict (codeRestrictMap C univ)) ⟨?_, ?_⟩)
    |>.finrank_eq.symm
  · intro c₁ c₂ h
    ext v
    exact congrArg (fun x => x.val ⟨v, Finset.mem_univ v⟩) h
  · intro y
    obtain ⟨c, hc⟩ := y.property
    exact ⟨c, Subtype.ext hc⟩

private theorem finrank_codeEvalSpan_le_card (C : Submodule F (V → F)) (S : Finset V) :
    Module.finrank F (codeEvalSpan C S) ≤ S.card := by
  classical
  have hle : Module.finrank F (codeRestrict C S) ≤ Module.finrank F (S → F) :=
    Submodule.finrank_le _
  rw [finrank_codeRestrict_eq_finrank_evalSpan, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hle
  exact hle

/-- Local-distance spanning lemma: if every nonzero codeword in `C|_S` has Hamming weight at least
`(1 - δ_loc) * |S|`, then every subset `T ⊆ S` with `|T| > δ_loc * |S|` already spans the entire
coordinate-evaluation space `codeEvalSpan C S`. -/
theorem codeEvalSpan_eq_of_localDist [Finite V] (C : Submodule F (V → F)) {S T : Finset V}
    (hTS : T ⊆ S) {δ_loc : ℝ}
    (hdist : ∀ w ∈ codeRestrict C S, w ≠ 0 →
      (1 - δ_loc) * (S.card : ℝ) ≤ (hammingWeight w : ℝ))
    (hTbig : δ_loc * (S.card : ℝ) < (T.card : ℝ)) :
    codeEvalSpan C T = codeEvalSpan C S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm (codeEvalSpan_mono C hTS) ?_
  by_contra hnot
  obtain ⟨ℓ₀, hℓ₀S, hℓ₀T⟩ : ∃ v ∈ S, codeEval C v ∉ codeEvalSpan C T := by
    by_contra hall; push Not at hall
    exact hnot (Submodule.span_le.mpr fun x ⟨v, hv, hxv⟩ => hxv ▸ hall v hv)
  let q : Module.Dual F C →ₗ[F] (Module.Dual F C ⧸ codeEvalSpan C T) :=
    Submodule.mkQ (codeEvalSpan C T)
  have hqne : q (codeEval C ℓ₀) ≠ 0 := by
    intro h0; exact hℓ₀T ((Submodule.Quotient.mk_eq_zero _).mp h0)
  let b := Module.finBasis F (Module.Dual F C ⧸ codeEvalSpan C T)
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.coord i (q (codeEval C ℓ₀)) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hqne (b.ext_elem fun i => by
      change b.coord i (q (codeEval C ℓ₀)) = b.coord i 0
      rw [hall i, map_zero])
  let L : Module.Dual F (Module.Dual F C) := (b.coord i₀).comp q
  let c : C := (Module.evalEquiv F C).symm L
  have hc_eval : ∀ ℓ : Module.Dual F C, ℓ c = L ℓ := fun ℓ =>
    LinearMap.congr_fun ((Module.evalEquiv F C).apply_symm_apply L) ℓ
  have hzeroT : ∀ v ∈ T, c.val v = 0 := fun v hv => by
    change codeEval C v c = 0
    rw [hc_eval]
    change b.coord i₀ (Submodule.mkQ (codeEvalSpan C T) (codeEval C v)) = 0
    have hq0 : Submodule.mkQ (codeEvalSpan C T) (codeEval C v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (codeEval_mem_span C hv)
    rw [hq0, map_zero]
  have hneℓ : c.val ℓ₀ ≠ 0 := by
    change codeEval C ℓ₀ c ≠ 0
    rw [hc_eval]; exact hi₀
  let w : S → F := codeRestrictMap C S c
  have hw_mem : w ∈ codeRestrict C S := ⟨c, rfl⟩
  have hw_ne : w ≠ 0 := fun hw0 => hneℓ (congrFun hw0 ⟨ℓ₀, hℓ₀S⟩)
  have hwt_lb := hdist w hw_mem hw_ne
  have hwt_ub : hammingWeight w ≤ S.card - T.card := by
    rw [← Finset.card_sdiff_of_subset hTS]
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter] at hx
      exact mem_coe.mpr (mem_sdiff.mpr ⟨x.property, fun hxT => hx.2 (hzeroT x.val hxT)⟩)
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
  have hwt_cast : (hammingWeight w : ℝ) ≤ (S.card : ℝ) - (T.card : ℝ) := by
    calc (hammingWeight w : ℝ) ≤ ((S.card - T.card : ℕ) : ℝ) := by exact_mod_cast hwt_ub
      _ = (S.card : ℝ) - (T.card : ℝ) := Nat.cast_sub (Finset.card_le_card hTS)
  linarith

end LinearCodeDuality

/-! ### Auxiliary exponential concavity and random-union covering -/

private theorem exp_neg_two_mul_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) :
    Real.exp (-(2 * α)) ≤ 1 - α := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (show 0 ≤ 1 - 2 * α by linarith) (show 0 ≤ 2 * α by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexpm : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp1
  have hmid : (1 - 2 * α) * 1 + 2 * α * Real.exp (-1) ≤ 1 - α := by
    nlinarith [hexpm, h0]
  linarith [hconv, hmid]

private theorem union_miss_prob_le {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] [Nonempty U] [Nonempty V] (B : BipartiteFamily U V)
    {α₀ : ℝ} (t : ℕ)
    (ht : 2 * α₀ * (Fintype.card V : ℝ) ≤ (t : ℝ) * (B.leftDeg : ℝ)) :
    ((Fintype.card U - B.rightDeg : ℕ) : ℝ) ^ t / (Fintype.card U : ℝ) ^ t ≤
      Real.exp (-(2 * α₀)) := by
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdc : (B.rightDeg : ℝ) / Fintype.card U = (B.leftDeg : ℝ) / Fintype.card V := by
    have : (Fintype.card U : ℝ) * B.leftDeg = (Fintype.card V : ℝ) * B.rightDeg := by
      exact_mod_cast B.double_count
    field_simp [hUpos.ne', hVpos.ne']; linarith
  have hbase : ((Fintype.card U - B.rightDeg : ℕ) : ℝ) / (Fintype.card U : ℝ) =
      1 - (B.leftDeg : ℝ) / Fintype.card V := by
    rw [Nat.cast_sub B.rightDeg_le_card, sub_div, div_self hUpos.ne', hdc]
  have hnonneg : 0 ≤ 1 - (B.leftDeg : ℝ) / Fintype.card V := by
    have : (B.leftDeg : ℝ) ≤ Fintype.card V := by exact_mod_cast B.leftDeg_le_card
    rw [sub_nonneg, div_le_one hVpos]; exact this
  rw [← div_pow, hbase]
  have hstep : 1 - (B.leftDeg : ℝ) / Fintype.card V ≤
      Real.exp (-((B.leftDeg : ℝ) / Fintype.card V)) := by
    linarith [Real.add_one_le_exp (-((B.leftDeg : ℝ) / Fintype.card V))]
  calc (1 - (B.leftDeg : ℝ) / Fintype.card V) ^ t
      ≤ (Real.exp (-((B.leftDeg : ℝ) / Fintype.card V))) ^ t :=
        pow_le_pow_left₀ hnonneg hstep t
    _ = Real.exp ((t : ℝ) * (-((B.leftDeg : ℝ) / Fintype.card V))) := by
        rw [mul_comm (t : ℝ), Real.exp_mul, Real.rpow_natCast]
    _ ≤ Real.exp (-(2 * α₀)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ hVpos]
        linarith

private theorem card_union_hit_eq {U V : Type*} [Fintype U] [DecidableEq V]
    (B : BipartiteFamily U V) (t : ℕ) (v : V) :
    letI := Classical.decEq U
    (univ.filter fun u : Fin t → U => ∃ i, v ∈ B.blocks (u i)).card =
      Fintype.card U ^ t - (Fintype.card U - B.rightDeg) ^ t := by
  classical
  let bad := univ.filter fun u : Fin t → U => ∀ i : Fin t, v ∉ B.blocks (u i)
  have hcomp : univ.filter (fun u : Fin t → U => ∃ i, v ∈ B.blocks (u i)) = univ \ bad := by
    ext u; simp only [bad, mem_filter, mem_univ, true_and, mem_sdiff, not_forall, not_not]
  have hmiss : (univ.filter fun x : U => v ∉ B.blocks x).card =
      Fintype.card U - B.rightDeg := by
    rw [← B.card_inc v]
    have := Finset.card_filter_add_card_filter_not (fun x : U => v ∈ B.blocks x)
      (s := (univ : Finset U))
    rw [Finset.card_univ] at this; omega
  have hbad_eq : bad = Fintype.piFinset (fun _ : Fin t =>
      univ.filter fun x : U => v ∉ B.blocks x) := by
    ext u; simp only [bad, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  have hbad_card : bad.card = (Fintype.card U - B.rightDeg) ^ t := by
    rw [hbad_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hmiss]
  rw [hcomp, card_sdiff_of_subset (subset_univ bad), card_univ, Fintype.card_fun,
    Fintype.card_fin, hbad_card]

private theorem exists_union_blocks_dense {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] [Nonempty U] [Nonempty V] (B : BipartiteFamily U V)
    {α₀ : ℝ} (hα0 : 0 ≤ α₀) (hα1 : α₀ ≤ 1 / 2) (t : ℕ)
    (ht : 2 * α₀ * (Fintype.card V : ℝ) ≤ (t : ℝ) * (B.leftDeg : ℝ)) :
    ∃ u : Fin t → U,
      α₀ * (Fintype.card V : ℝ) ≤
        (((Finset.univ : Finset (Fin t)).biUnion fun i => B.blocks (u i)).card : ℝ) := by
  classical
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hswap : ∑ u : Fin t → U, ((univ.biUnion fun i => B.blocks (u i)).card : ℝ) =
      ∑ v : V, ((univ.filter fun u : Fin t → U => ∃ i, v ∈ B.blocks (u i)).card : ℝ) := by
    trans (∑ u : Fin t → U, ∑ v : V,
        if ∃ i : Fin t, v ∈ B.blocks (u i) then (1 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_boole]
      congr 2; ext v; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole]
  have hterm : ∀ v : V, (Fintype.card U : ℝ) ^ t * α₀ ≤
      ((univ.filter fun u : Fin t → U => ∃ i, v ∈ B.blocks (u i)).card : ℝ) := fun v => by
    have hcnt := card_union_hit_eq B t v
    rw [show (univ.filter fun u : Fin t → U => ∃ i, v ∈ B.blocks (u i)).card =
        Fintype.card U ^ t - (Fintype.card U - B.rightDeg) ^ t by convert hcnt,
      Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) t), Nat.cast_pow, Nat.cast_pow]
    have h1 := (union_miss_prob_le B t ht).trans (exp_neg_two_mul_le hα0 hα1)
    rw [div_le_iff₀ (pow_pos hUpos t)] at h1
    linarith
  have hsum_lb : (Fintype.card U : ℝ) ^ t * (α₀ * Fintype.card V) ≤
      ∑ u : Fin t → U, ((univ.biUnion fun i => B.blocks (u i)).card : ℝ) := by
    rw [hswap]
    calc (Fintype.card U : ℝ) ^ t * (α₀ * Fintype.card V)
        = ∑ _ : V, (Fintype.card U : ℝ) ^ t * α₀ := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => hterm v
  by_contra hall
  push Not at hall
  have hlt : ∑ u : Fin t → U, ((univ.biUnion fun i => B.blocks (u i)).card : ℝ) <
      ∑ _ : Fin t → U, (α₀ * Fintype.card V) :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty fun u _ => hall u
  rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow] at hlt
  linarith

/-! ### Main rank ceiling theorem -/

namespace BipartiteFamily

variable {U V F : Type*} [Fintype U] [Fintype V] [DecidableEq V] [Nonempty U] [Nonempty V] [Field F]

/-- Chebyshev bound on the density `β` of bad blocks `{u ∈ U : |S_u ∩ A₀| / Δ ≤ δ_loc}`. -/
private theorem badBlocks_density_le (B : BipartiteFamily U V) (A₀ : Finset V)
    {lam δ_loc α₀ : ℝ} (hlam : B.secondSingularValue ≤ lam) (hα₀_pos : 0 < α₀)
    (hδ_le : 2 * δ_loc ≤ α₀) (hA₀ : α₀ * (Fintype.card V : ℝ) ≤ (A₀.card : ℝ)) :
    let bad := univ.filter fun u : U =>
      ((B.blocks u ∩ A₀).card : ℝ) ≤ δ_loc * (B.leftDeg : ℝ)
    (bad.card : ℝ) / (Fintype.card U : ℝ) ≤ 4 * lam ^ 2 / α₀ := by
  intro bad
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hLpos : (0 : ℝ) < B.leftDeg := Nat.cast_pos.mpr B.leftDeg_pos
  set αtilde : ℝ := (A₀.card : ℝ) / Fintype.card V
  have hαtilde_ge : α₀ ≤ αtilde := (le_div_iff₀ hVpos).mpr hA₀
  have hαtilde_pos : 0 < αtilde := hα₀_pos.trans_le hαtilde_ge
  have hαtilde_le1 : αtilde ≤ 1 := by
    rw [div_le_one hVpos]; exact_mod_cast Finset.card_le_univ A₀
  let ψ : V → ℝ := fun v => (if v ∈ A₀ then (1 : ℝ) else 0) - αtilde
  have horth : normInner ψ (fun _ => 1) = 0 := normInner_indicator_centered A₀
  have hnorm_ψ : normL2Sq ψ = αtilde * (1 - αtilde) := normL2Sq_indicator_centered A₀
  have hBψ_eq : ∀ u : U, B.avgOp ψ u =
      ((B.blocks u ∩ A₀).card : ℝ) / B.leftDeg - αtilde := fun u => by
    change B.avgOp (fun v => (if v ∈ A₀ then (1 : ℝ) else 0) - αtilde) u = _
    rw [B.avgOp_sub, B.avgOp_const]
    unfold avgOp
    congr 2
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  have hvar : normL2Sq (B.avgOp ψ) ≤ lam ^ 2 * αtilde := by
    have := B.normL2Sq_avgOp_le_mul hlam ψ horth
    rw [hnorm_ψ] at this
    have hle : αtilde * (1 - αtilde) ≤ αtilde := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg lam))
  have hbad_sum : (bad.card : ℝ) * (αtilde / 2) ^ 2 ≤ ∑ u : U, B.avgOp ψ u ^ 2 := by
    calc (bad.card : ℝ) * (αtilde / 2) ^ 2
        = ∑ _ ∈ bad, (αtilde / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ bad, B.avgOp ψ u ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hmem : ((B.blocks u ∩ A₀).card : ℝ) ≤ δ_loc * B.leftDeg := (mem_filter.mp hu).2
          have hαu : ((B.blocks u ∩ A₀).card : ℝ) / B.leftDeg ≤ δ_loc :=
            (div_le_iff₀ hLpos).mpr hmem
          have hdiff : αtilde / 2 ≤ αtilde - ((B.blocks u ∩ A₀).card : ℝ) / B.leftDeg := by
            linarith
          rw [hBψ_eq u]
          nlinarith
      _ ≤ ∑ u : U, B.avgOp ψ u ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ bad) fun _ _ _ => sq_nonneg _
  have hbeta_sq : ((bad.card : ℝ) / Fintype.card U) * (αtilde ^ 2 / 4) ≤ lam ^ 2 * αtilde := by
    have h := (div_le_div_of_nonneg_right hbad_sum hUpos.le).trans hvar
    linarith [show (bad.card : ℝ) * (αtilde / 2) ^ 2 / Fintype.card U =
      (bad.card : ℝ) / Fintype.card U * (αtilde ^ 2 / 4) by ring]
  have hstep : (bad.card : ℝ) / Fintype.card U ≤ 4 * lam ^ 2 / αtilde := by
    rw [le_div_iff₀ hαtilde_pos]; nlinarith
  exact hstep.trans (div_le_div_of_nonneg_left (by positivity) hα₀_pos hαtilde_ge)

private theorem rem_inner_decomp (B : BipartiteFamily U V) [DecidableEq U]
    (bad : Finset U) (R : Finset V)
    (hcov : ∀ v ∈ R, ∀ u : U, v ∈ B.blocks u → u ∈ bad) :
    let β : ℝ := (bad.card : ℝ) / (Fintype.card U : ℝ)
    let γ : ℝ := (R.card : ℝ) / (Fintype.card V : ℝ)
    γ = β * γ + normInner (fun u => (if u ∈ bad then (1 : ℝ) else 0) - β)
      (B.avgOp fun v => (if v ∈ R then (1 : ℝ) else 0) - γ) := by
  intro β γ
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hRpos : (0 : ℝ) < B.rightDeg := Nat.cast_pos.mpr B.rightDeg_pos
  let indU : U → ℝ := fun u => if u ∈ bad then 1 else 0
  let indV : V → ℝ := fun v => if v ∈ R then 1 else 0
  have hγ_eq : γ = normInner indU (B.avgOp indV) := by
    rw [B.normInner_avgOp_eq_avgAdj]
    unfold normInner avgAdj
    have hterm : ∀ v : V,
        ((∑ u ∈ univ.filter (fun u : U => v ∈ B.blocks u), indU u) / B.rightDeg) * indV v =
          if v ∈ R then 1 else 0 := fun v => by
      by_cases hv : v ∈ R
      · have heq : ∑ u ∈ univ.filter (fun u : U => v ∈ B.blocks u), indU u = B.rightDeg := by
          trans ∑ _ ∈ univ.filter (fun u : U => v ∈ B.blocks u), (1 : ℝ)
          · refine Finset.sum_congr rfl fun u hu => by
              have hub : u ∈ bad := hcov v hv u (mem_filter.mp hu).2
              simp only [indU, hub, ↓reduceIte]
          · rw [Finset.sum_const, B.card_inc v, nsmul_eq_mul, mul_one]
        simp only [indV, hv, ↓reduceIte, heq, div_self hRpos.ne', mul_one]
      · simp only [indV, hv, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  let φp : U → ℝ := fun u => indU u - β
  let ψp : V → ℝ := fun v => indV v - γ
  have hφ_orth : normInner φp (fun _ => 1) = 0 := normInner_indicator_centered bad
  have hψ_orth : normInner ψp (fun _ => 1) = 0 := normInner_indicator_centered R
  have hU : indU = fun u => β + φp u := funext fun u => by simp only [φp]; ring
  have hV : B.avgOp indV = fun u => γ + B.avgOp ψp u := funext fun u => by
    change B.avgOp (fun v => indV v) u = γ + B.avgOp (fun v => indV v - γ) u
    rw [B.avgOp_sub, B.avgOp_const]; ring
  have hcalc : normInner indU (B.avgOp indV) = β * γ + normInner φp (B.avgOp ψp) := by
    rw [hU, hV, normInner_add_left, normInner_add_right, normInner_add_right]
    have h1 : normInner (fun _ : U => β) (fun _ => γ) = β * γ := by
      unfold normInner; rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _
        hUpos.ne']
    have h2 : normInner (fun _ : U => β) (B.avgOp ψp) = 0 := by
      calc normInner (fun _ : U => β) (B.avgOp ψp)
          = β * normInner (fun _ : U => 1) (B.avgOp ψp) := by
            rw [← normInner_smul_left]; congr 1; ext u; ring
        _ = β * normInner (B.avgAdj (fun _ : U => 1)) ψp := by rw [B.normInner_avgOp_eq_avgAdj]
        _ = β * normInner ψp (fun _ => 1) := by
            rw [normInner_comm]; congr 2; ext v; exact B.avgAdj_const 1 v
        _ = 0 := by rw [hψ_orth, mul_zero]
    have h3 : normInner φp (fun _ : U => γ) = 0 := by
      rw [normInner_comm, show (fun _ : U => γ) = fun u => γ * (1 : ℝ) by ext; ring,
        normInner_smul_left, normInner_comm, hφ_orth, mul_zero]
    rw [h1, h2, h3, add_zero, zero_add]
  exact hγ_eq.trans hcalc

/-- Bipartite mixing bound on a right subset `R` all of whose incidences hit `bad ⊆ U`. -/
private theorem rem_density_le (B : BipartiteFamily U V) (bad : Finset U) (R : Finset V)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : B.secondSingularValue ≤ lam)
    (hcov : ∀ v ∈ R, ∀ u : U, v ∈ B.blocks u → u ∈ bad)
    (hbeta_le : (bad.card : ℝ) / (Fintype.card U : ℝ) ≤ 4 / 9) :
    (R.card : ℝ) / (Fintype.card V : ℝ) ≤
      (81 / 25 : ℝ) * lam ^ 2 * ((bad.card : ℝ) / (Fintype.card U : ℝ)) := by
  classical
  set β : ℝ := (bad.card : ℝ) / (Fintype.card U : ℝ)
  set γ : ℝ := (R.card : ℝ) / Fintype.card V
  have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hγ0 : 0 ≤ γ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let φp : U → ℝ := fun u => (if u ∈ bad then (1 : ℝ) else 0) - β
  let ψp : V → ℝ := fun v => (if v ∈ R then (1 : ℝ) else 0) - γ
  have hψ_orth : normInner ψp (fun _ => 1) = 0 := normInner_indicator_centered R
  have hdecomp := B.rem_inner_decomp bad R hcov
  have hφ_norm : normL2Sq φp ≤ β := by
    rw [show normL2Sq φp = β * (1 - β) from normL2Sq_indicator_centered bad]; nlinarith [hβ0]
  have hψ_norm : normL2Sq ψp ≤ γ := by
    rw [show normL2Sq ψp = γ * (1 - γ) from normL2Sq_indicator_centered R]; nlinarith [hγ0]
  have hcs : normInner φp (B.avgOp ψp) ≤ lam * Real.sqrt (β * γ) := by
    have h1 := normInner_le_mul_normL2 φp (B.avgOp ψp)
    have h2 : normL2 (B.avgOp ψp) ≤ lam * normL2 ψp :=
      (B.normL2_avgOp_le_secondSingularValue ψp hψ_orth).trans
        (mul_le_mul_of_nonneg_right hlam (normL2_nonneg _))
    calc normInner φp (B.avgOp ψp)
        ≤ normL2 φp * (lam * normL2 ψp) := h1.trans (mul_le_mul_of_nonneg_left h2 (normL2_nonneg _))
      _ = lam * (normL2 φp * normL2 ψp) := by ring
      _ ≤ lam * (Real.sqrt β * Real.sqrt γ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt hφ_norm) (Real.sqrt_le_sqrt hψ_norm)
              (normL2_nonneg _) (Real.sqrt_nonneg _)) hlam0
      _ = lam * Real.sqrt (β * γ) := by rw [← Real.sqrt_mul hβ0]
  have hineq : (1 - β) * γ ≤ lam * Real.sqrt (β * γ) := by linarith [hdecomp, hcs]
  have h59 : (5 / 9 : ℝ) * γ ≤ lam * Real.sqrt (β * γ) := by nlinarith [hγ0, hbeta_le]
  have hsq : ((5 / 9 : ℝ) * γ) ^ 2 ≤ (lam * Real.sqrt (β * γ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hγ0) h59 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hβ0 hγ0)] at hsq
  by_cases hγz : γ = 0
  · rw [hγz]; exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg lam)) hβ0
  · have hlin : (25 / 81 : ℝ) * γ ≤ lam ^ 2 * β :=
      le_of_mul_le_mul_left (by linarith) (lt_of_le_of_ne hγ0 (Ne.symm hγz))
    linarith

omit [Fintype V] [Nonempty U] [Nonempty V] in
private theorem finrank_biUnion_blocks_le [Finite V] (B : BipartiteFamily U V)
    (C : Submodule F (V → F)) {t r : ℕ} (u : Fin t → U)
    (hdim : ∀ w : U, Module.finrank F (codeRestrict C (B.blocks w)) ≤ r) :
    Module.finrank F (codeEvalSpan C (univ.biUnion fun i => B.blocks (u i))) ≤ t * r := by
  let _ : Fintype V := Fintype.ofFinite V
  have hbi := codeEvalSpan_biUnion C (univ : Finset (Fin t)) (fun i => B.blocks (u i))
  have hle_iSup : ∀ s : Finset (Fin t),
      Module.finrank F (⨆ i ∈ s, codeEvalSpan C (B.blocks (u i)) :
        Submodule F (Module.Dual F C)) ≤
        ∑ i ∈ s, Module.finrank F (codeEvalSpan C (B.blocks (u i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ i ∈ (∅ : Finset (Fin t)), codeEvalSpan C (B.blocks (u i))) = ⊥ :=
        le_bot_iff.mp (iSup₂_le fun i hi => (Finset.notMem_empty i hi).elim)
      rw [hbot, finrank_bot, Finset.sum_empty]
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      exact (finrank_sup_le_add _ _).trans (Nat.add_le_add_left ih _)
  have hsum := hle_iSup univ
  rw [← hbi] at hsum
  calc Module.finrank F (codeEvalSpan C (univ.biUnion fun i => B.blocks (u i)))
      ≤ ∑ i : Fin t, Module.finrank F (codeEvalSpan C (B.blocks (u i))) := hsum
    _ ≤ ∑ _ : Fin t, r := Finset.sum_le_sum fun i _ => by
        rw [← finrank_codeRestrict_eq_finrank_evalSpan]; exact hdim (u i)
    _ = t * r := by rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Universal Bipartite-Expander Rank Ceiling, parametric form.**
For any field `F`, bi-regular subset family `B` with second singular value `σ₂(B) ≤ λ`,
and linear code `C ≤ (V → F)` whose restrictions `C|_{S_u}` all have dimension `≤ r` and minimum
Hamming weight `≥ (1 - δ_loc) Δ`, for every `α₀ ∈ [max (2 δ_loc) (9 λ²), 1/2]` with `α₀ > 0`,
`dim_F C ≤ ⌈2 α₀ |V| / Δ⌉₊ · r + (324 / 25) · (λ⁴ / α₀) · |V|`. -/
theorem expander_code_dim_le_of_alpha (B : BipartiteFamily U V)
    (C : Submodule F (V → F)) (r : ℕ) (δ_loc lam α₀ : ℝ)
    (hlam0 : 0 ≤ lam) (hlam : B.secondSingularValue ≤ lam)
    (hdim : ∀ u : U, Module.finrank F (codeRestrict C (B.blocks u)) ≤ r)
    (hdist : ∀ u : U, ∀ w ∈ codeRestrict C (B.blocks u), w ≠ 0 →
      (1 - δ_loc) * (B.leftDeg : ℝ) ≤ (hammingWeight w : ℝ))
    (hα₀_pos : 0 < α₀) (hδ_le : 2 * δ_loc ≤ α₀) (hlam_le : 9 * lam ^ 2 ≤ α₀)
    (hα₀_le : α₀ ≤ 1 / 2) :
    (Module.finrank F C : ℝ) ≤
      (Nat.ceil (2 * α₀ * (Fintype.card V : ℝ) / (B.leftDeg : ℝ)) : ℝ) * (r : ℝ) +
        (324 / 25 : ℝ) * lam ^ 4 / α₀ * (Fintype.card V : ℝ) := by
  classical
  set t : ℕ := Nat.ceil (2 * α₀ * (Fintype.card V : ℝ) / (B.leftDeg : ℝ))
  have hLpos : (0 : ℝ) < B.leftDeg := Nat.cast_pos.mpr B.leftDeg_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have ht_ge : 2 * α₀ * (Fintype.card V : ℝ) ≤ (t : ℝ) * B.leftDeg :=
    (div_le_iff₀ hLpos).mp (Nat.le_ceil _)
  obtain ⟨u, hu⟩ := exists_union_blocks_dense B hα₀_pos.le hα₀_le t ht_ge
  let A₀ : Finset V := (univ : Finset (Fin t)).biUnion fun i => B.blocks (u i)
  let Z : Submodule F (Module.Dual F C) := codeEvalSpan C A₀
  have hZ_dim : Module.finrank F Z ≤ t * r := B.finrank_biUnion_blocks_le C u hdim
  let bad : Finset U := univ.filter fun w : U =>
    ((B.blocks w ∩ A₀).card : ℝ) ≤ δ_loc * B.leftDeg
  have hβ_le : (bad.card : ℝ) / Fintype.card U ≤ 4 * lam ^ 2 / α₀ :=
    B.badBlocks_density_le A₀ hlam hα₀_pos hδ_le hu
  have hβ_49 : (bad.card : ℝ) / Fintype.card U ≤ 4 / 9 :=
    hβ_le.trans ((div_le_iff₀ hα₀_pos).mpr (by linarith))
  let Brem : Finset V := univ.filter fun v : V => codeEval C v ∉ Z
  have hcov : ∀ v ∈ Brem, ∀ w : U, v ∈ B.blocks w → w ∈ bad := fun v hv w hvw => by
    rw [mem_filter] at hv
    by_contra hnot
    have hgt : δ_loc * (B.blocks w).card < ((B.blocks w ∩ A₀).card : ℝ) := by
      rw [B.card_blocks w]
      have : ¬ ((B.blocks w ∩ A₀).card : ℝ) ≤ δ_loc * B.leftDeg := fun h =>
        hnot (mem_filter.mpr ⟨mem_univ w, h⟩)
      linarith
    have hspan_eq := codeEvalSpan_eq_of_localDist C Finset.inter_subset_left
      (by rw [B.card_blocks w]; exact hdist w) hgt
    exact hv.2 (codeEvalSpan_mono C Finset.inter_subset_right
      (hspan_eq ▸ codeEval_mem_span C hvw))
  have hrem_le := B.rem_density_le bad Brem hlam0 hlam hcov hβ_49
  have hrem_bound : (Brem.card : ℝ) ≤ (324 / 25 : ℝ) * lam ^ 4 / α₀ * Fintype.card V := by
    have hprod := hrem_le.trans (mul_le_mul_of_nonneg_left hβ_le (by positivity))
    rw [div_le_iff₀ hVpos] at hprod
    linarith [show (81 / 25 : ℝ) * lam ^ 2 * (4 * lam ^ 2 / α₀) * Fintype.card V =
      (324 / 25 : ℝ) * lam ^ 4 / α₀ * Fintype.card V by ring]
  have htop : codeEvalSpan C univ ≤ Z ⊔ codeEvalSpan C Brem := by
    refine Submodule.span_le.mpr fun _ ⟨v, _, hv_eq⟩ => hv_eq ▸ ?_
    by_cases hv : codeEval C v ∈ Z
    · exact Submodule.mem_sup_left hv
    · exact Submodule.mem_sup_right (codeEval_mem_span C (mem_filter.mpr ⟨mem_univ v, hv⟩))
  have hdim_nat : Module.finrank F C ≤ t * r + Brem.card := by
    rw [← finrank_codeEvalSpan_univ C]
    exact (Submodule.finrank_mono htop).trans
      ((finrank_sup_le_add _ _).trans (Nat.add_le_add hZ_dim (finrank_codeEvalSpan_le_card C Brem)))
  have hdim_real : (Module.finrank F C : ℝ) ≤ (t : ℝ) * r + Brem.card := by exact_mod_cast hdim_nat
  linarith

/-- If `σ₂(B) = 0`, every single block `S_u` must equal `V`. -/
private theorem blocks_eq_univ_of_secondSingularValue_eq_zero (B : BipartiteFamily U V)
    (h0 : B.secondSingularValue ≤ 0) (u₀ : U) : B.blocks u₀ = univ := by
  ext v
  refine ⟨fun _ => mem_univ v, fun _ => ?_⟩
  let A : Finset V := {v}
  have hcardA : (A.card : ℝ) = 1 := by simp only [A, card_singleton, Nat.cast_one]
  set p : ℝ := (1 : ℝ) / Fintype.card V
  let ψ : V → ℝ := fun w => (if w ∈ A then (1 : ℝ) else 0) - p
  have horth : normInner ψ (fun _ => 1) = 0 := by
    have := normInner_indicator_centered A
    rwa [hcardA] at this
  have hsq_le : normL2Sq (B.avgOp ψ) ≤ 0 := by
    have := B.normL2Sq_avgOp_le_mul h0 ψ horth
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using this
  have hsq_zero : normL2Sq (B.avgOp ψ) = 0 := le_antisymm hsq_le (normL2Sq_nonneg _)
  have hsum_zero : ∑ u : U, B.avgOp ψ u ^ 2 = 0 := by
    unfold normL2Sq at hsq_zero
    have hU : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (div_eq_zero_iff.mp hsq_zero).resolve_right hU
  have hu0 : B.avgOp ψ u₀ = 0 := by
    have hle : B.avgOp ψ u₀ ^ 2 ≤ ∑ u : U, B.avgOp ψ u ^ 2 :=
      Finset.single_le_sum (fun u _ => sq_nonneg (B.avgOp ψ u)) (mem_univ u₀)
    have : B.avgOp ψ u₀ ^ 2 = 0 := le_antisymm (hle.trans hsum_zero.le) (sq_nonneg _)
    exact sq_eq_zero_iff.mp this
  change B.avgOp (fun w => (if w ∈ A then (1 : ℝ) else 0) - p) u₀ = 0 at hu0
  rw [B.avgOp_sub, B.avgOp_const] at hu0
  have hval : B.avgOp (fun w => if w ∈ A then (1 : ℝ) else 0) u₀ = p := by linarith
  by_contra hnot
  have hzero : B.avgOp (fun w => if w ∈ A then (1 : ℝ) else 0) u₀ = 0 := by
    unfold avgOp
    have hsum : ∑ w ∈ B.blocks u₀, (if w ∈ A then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have hne : w ≠ v := fun h => hnot (h ▸ hw)
        simp only [A, mem_singleton, hne, ↓reduceIte]
    rw [hsum, zero_div]
  have hp_pos : 0 < p := by
    change 0 < (1 : ℝ) / Fintype.card V
    exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  linarith

private theorem expander_tradeoff_bound {Δ r δ_loc lam : ℝ} (hΔ : 0 < Δ) (hr : 0 < r)
    (hδ0 : 0 ≤ δ_loc) (hlam0 : 0 ≤ lam) :
    let α₀ : ℝ := max (2 * δ_loc) (max (9 * lam ^ 2)
      ((9 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt (Δ / r)))
    2 * α₀ * r / Δ + (324 / 25 : ℝ) * lam ^ 4 / α₀ ≤
      4 * r * δ_loc / Δ + 18 * r * lam ^ 2 / Δ +
        (36 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt (r / Δ) := by
  intro α₀
  set c : ℝ := (9 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt (Δ / r)
  have hc0 : 0 ≤ c := by positivity
  have hα_sum : α₀ ≤ 2 * δ_loc + 9 * lam ^ 2 + c := by
    change max (2 * δ_loc) (max (9 * lam ^ 2) c) ≤ _
    exact max_le (by linarith [sq_nonneg lam]) (max_le (by linarith) (by linarith [sq_nonneg lam]))
  have hsqrt_id : Real.sqrt (Δ / r) * (r / Δ) = Real.sqrt (r / Δ) := by
    rw [Real.sqrt_div hΔ.le, Real.sqrt_div hr.le]
    field_simp [hΔ.ne', hr.ne']
    rw [Real.sq_sqrt hΔ.le, Real.sq_sqrt hr.le]; ring
  have hterm1 : 2 * α₀ * r / Δ ≤
      4 * r * δ_loc / Δ + 18 * r * lam ^ 2 / Δ +
        (18 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt (r / Δ) := by
    have h1 : 2 * α₀ * r / Δ ≤ 2 * (2 * δ_loc + 9 * lam ^ 2 + c) * r / Δ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα_sum (by norm_num)) hr.le) hΔ.le
    calc 2 * α₀ * r / Δ ≤ 2 * (2 * δ_loc + 9 * lam ^ 2 + c) * r / Δ := h1
      _ = 4 * r * δ_loc / Δ + 18 * r * lam ^ 2 / Δ +
            (18 * Real.sqrt 2 / 5) * lam ^ 2 * (Real.sqrt (Δ / r) * (r / Δ)) := by
          simp only [c]; ring
      _ = _ := by rw [hsqrt_id]
  have hterm2 : (324 / 25 : ℝ) * lam ^ 4 / α₀ ≤
      (18 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt (r / Δ) := by
    by_cases hl0 : lam = 0
    · rw [hl0]; norm_num
    · have hlp : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hl0)
      have hcp : 0 < c := by positivity
      have hc_le : c ≤ α₀ := (le_max_right _ _).trans (le_max_right _ _)
      have hstep := div_le_div_of_nonneg_left
        (show 0 ≤ (324 / 25 : ℝ) * lam ^ 4 by positivity) hcp hc_le
      refine hstep.trans_eq ?_
      simp only [c]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsdr : Real.sqrt (Δ / r) * Real.sqrt (r / Δ) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm Δ,
          div_self (mul_pos hr hΔ).ne', Real.sqrt_one]
      field_simp [hlp.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        (Real.sqrt_pos.mpr (div_pos hΔ hr)).ne']
      nlinarith [hs2, hsdr]
  linarith

/-- **Universal Bipartite-Expander Rank Ceiling, optimized form.**
If `δ_loc ∈ [0, 1/4)`, `λ ∈ [0, 1/5]`, `r ≥ 1`, and `(9 √2 / 5) · λ² · √(Δ / r) ≤ 1/2`, then
`dim_F C ≤ r + (4 r δ_loc / Δ + 18 r λ² / Δ + (36 √2 / 5) · λ² · √(r / Δ)) · |V|`. -/
theorem expander_code_dim_le (B : BipartiteFamily U V)
    (C : Submodule F (V → F)) {r : ℕ} (hr : 1 ≤ r) {δ_loc lam : ℝ}
    (hδ0 : 0 ≤ δ_loc) (hδlt : δ_loc < 1 / 4) (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ 1 / 5)
    (hlam : B.secondSingularValue ≤ lam)
    (hdim : ∀ u : U, Module.finrank F (codeRestrict C (B.blocks u)) ≤ r)
    (hdist : ∀ u : U, ∀ w ∈ codeRestrict C (B.blocks u), w ≠ 0 →
      (1 - δ_loc) * (B.leftDeg : ℝ) ≤ (hammingWeight w : ℝ))
    (htrade : (9 * Real.sqrt 2 / 5) * lam ^ 2 *
      Real.sqrt ((B.leftDeg : ℝ) / (r : ℝ)) ≤ 1 / 2) :
    (Module.finrank F C : ℝ) ≤
      (r : ℝ) + (4 * (r : ℝ) * δ_loc / (B.leftDeg : ℝ) +
        18 * (r : ℝ) * lam ^ 2 / (B.leftDeg : ℝ) +
        (36 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt ((r : ℝ) / (B.leftDeg : ℝ))) *
          (Fintype.card V : ℝ) := by
  have hLpos : (0 : ℝ) < B.leftDeg := Nat.cast_pos.mpr B.leftDeg_pos
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  by_cases htriv : δ_loc = 0 ∧ lam = 0
  · obtain ⟨rfl, rfl⟩ := htriv
    obtain ⟨u₀⟩ := ‹Nonempty U›
    have hfull : B.blocks u₀ = univ := B.blocks_eq_univ_of_secondSingularValue_eq_zero hlam u₀
    have hfin : Module.finrank F C ≤ r := by
      rw [← finrank_codeEvalSpan_univ C, ← hfull, ← finrank_codeRestrict_eq_finrank_evalSpan]
      exact hdim u₀
    have hrc : (Module.finrank F C : ℝ) ≤ r := by exact_mod_cast hfin
    have hnonneg : (0 : ℝ) ≤ (4 * (r : ℝ) * 0 / B.leftDeg + 18 * r * 0 ^ 2 / B.leftDeg +
        36 * Real.sqrt 2 / 5 * 0 ^ 2 * Real.sqrt (r / B.leftDeg)) * Fintype.card V := by positivity
    linarith
  · set c : ℝ := (9 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt ((B.leftDeg : ℝ) / r)
    set α₀ : ℝ := max (2 * δ_loc) (max (9 * lam ^ 2) c)
    have hα₀_pos : 0 < α₀ := by
      by_cases hδp : 0 < δ_loc
      · exact (by linarith : (0 : ℝ) < 2 * δ_loc).trans_le (le_max_left _ _)
      · have hlp : 0 < lam := lt_of_le_of_ne hlam0 fun h =>
          htriv ⟨le_antisymm (not_lt.mp hδp) hδ0, h.symm⟩
        exact (by positivity : (0 : ℝ) < 9 * lam ^ 2).trans_le
          ((le_max_left _ _).trans (le_max_right _ _))
    have hα₀_le : α₀ ≤ 1 / 2 := max_le (by linarith) (max_le (by nlinarith) htrade)
    have hbase := B.expander_code_dim_le_of_alpha C r δ_loc lam α₀ hlam0 hlam hdim hdist
      hα₀_pos (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hα₀_le
    have hceil : (Nat.ceil (2 * α₀ * (Fintype.card V : ℝ) / B.leftDeg) : ℝ) <
        2 * α₀ * (Fintype.card V : ℝ) / B.leftDeg + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpart1 : (Nat.ceil (2 * α₀ * (Fintype.card V : ℝ) / B.leftDeg) : ℝ) * r ≤
        r + (2 * α₀ * r / B.leftDeg) * Fintype.card V := by
      have := mul_le_mul_of_nonneg_right hceil.le hrpos.le
      linarith [show (2 * α₀ * (Fintype.card V : ℝ) / B.leftDeg + 1) * r =
        r + (2 * α₀ * r / B.leftDeg) * Fintype.card V by ring]
    have hcomb := expander_tradeoff_bound hLpos hrpos hδ0 hlam0
    linarith [mul_le_mul_of_nonneg_right hcomb hVpos.le]

/-- Specialization of `expander_code_dim_le_of_alpha` to `V = Fin N` (`N ≥ 1`). -/
theorem expander_code_dim_le_of_alpha_fin {N : ℕ} [NeZero N] (B : BipartiteFamily U (Fin N))
    (C : Submodule F (Fin N → F)) (r : ℕ) (δ_loc lam α₀ : ℝ)
    (hlam0 : 0 ≤ lam) (hlam : B.secondSingularValue ≤ lam)
    (hdim : ∀ u : U, Module.finrank F (codeRestrict C (B.blocks u)) ≤ r)
    (hdist : ∀ u : U, ∀ w ∈ codeRestrict C (B.blocks u), w ≠ 0 →
      (1 - δ_loc) * (B.leftDeg : ℝ) ≤ (hammingWeight w : ℝ))
    (hα₀_pos : 0 < α₀) (hδ_le : 2 * δ_loc ≤ α₀) (hlam_le : 9 * lam ^ 2 ≤ α₀)
    (hα₀_le : α₀ ≤ 1 / 2) :
    (Module.finrank F C : ℝ) ≤
      (Nat.ceil (2 * α₀ * (N : ℝ) / (B.leftDeg : ℝ)) : ℝ) * (r : ℝ) +
        (324 / 25 : ℝ) * lam ^ 4 / α₀ * (N : ℝ) := by
  simpa only [Fintype.card_fin] using
    B.expander_code_dim_le_of_alpha C r δ_loc lam α₀ hlam0 hlam hdim hdist
      hα₀_pos hδ_le hlam_le hα₀_le

/-- Specialization of `expander_code_dim_le` to `V = Fin N` (`N ≥ 1`). -/
theorem expander_code_dim_le_fin {N : ℕ} [NeZero N] (B : BipartiteFamily U (Fin N))
    (C : Submodule F (Fin N → F)) {r : ℕ} (hr : 1 ≤ r) {δ_loc lam : ℝ}
    (hδ0 : 0 ≤ δ_loc) (hδlt : δ_loc < 1 / 4) (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ 1 / 5)
    (hlam : B.secondSingularValue ≤ lam)
    (hdim : ∀ u : U, Module.finrank F (codeRestrict C (B.blocks u)) ≤ r)
    (hdist : ∀ u : U, ∀ w ∈ codeRestrict C (B.blocks u), w ≠ 0 →
      (1 - δ_loc) * (B.leftDeg : ℝ) ≤ (hammingWeight w : ℝ))
    (htrade : (9 * Real.sqrt 2 / 5) * lam ^ 2 *
      Real.sqrt ((B.leftDeg : ℝ) / (r : ℝ)) ≤ 1 / 2) :
    (Module.finrank F C : ℝ) ≤
      (r : ℝ) + (4 * (r : ℝ) * δ_loc / (B.leftDeg : ℝ) +
        18 * (r : ℝ) * lam ^ 2 / (B.leftDeg : ℝ) +
        (36 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt ((r : ℝ) / (B.leftDeg : ℝ))) * (N : ℝ) := by
  simpa only [Fintype.card_fin] using
    B.expander_code_dim_le C hr hδ0 hδlt hlam0 hlam_le hlam hdim hdist htrade

end BipartiteFamily

end Cslib.PCP
