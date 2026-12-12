/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized `L₂` norms and second singular value of bi-regular bipartite families

Normalized `L₂` inner products and norms on finite domains, bi-regular bipartite subset families
`BipartiteFamily`, their averaging operators `avgOp`/`avgAdj`, and their second singular value
`secondSingularValue`.

## Main definitions

* `Cslib.PCP.normInner`, `Cslib.PCP.normL2Sq`, `Cslib.PCP.normL2`: normalized `L₂` inner
  product and norm on a finite nonempty domain.
* `Cslib.PCP.BipartiteFamily`: a `(leftDeg, rightDeg)`-bi-regular family of subsets `blocks u ⊆ V`.
* `Cslib.PCP.BipartiteFamily.avgOp`, `avgAdj`, `secondSingularValue`: the averaging operator,
  its adjoint, and its second singular value.

## Main results

* `Cslib.PCP.BipartiteFamily.normL2_avgOp_le_secondSingularValue`: orthogonal `L₂` contraction.
* `Cslib.PCP.BipartiteFamily.blocks_eq_univ_of_secondSingularValue_eq_zero`: zero spectral bound
  forces full blocks.
-/

public section

namespace Cslib.PCP

open Finset BigOperators

/-! ### Normalized `L₂` inner product and norm -/

section NormalizedL2

variable {X : Type*} [Fintype X]

/-- Normalized `L₂` inner product `⟨f, g⟩_{L₂(X)} = (1 / |X|) ∑_{x ∈ X} f x * g x`. -/
@[expose]
noncomputable def normInner (f g : X → ℝ) : ℝ :=
  (∑ x : X, f x * g x) / (Fintype.card X : ℝ)

/-- Squared normalized `L₂` norm `‖f‖²_{L₂(X)} = (1 / |X|) ∑_{x ∈ X} f x ^ 2`. -/
@[expose]
noncomputable def normL2Sq (f : X → ℝ) : ℝ :=
  (∑ x : X, f x ^ 2) / (Fintype.card X : ℝ)

/-- Normalized `L₂` norm `‖f‖_{L₂(X)} = √(‖f‖²_{L₂(X)})`. -/
@[expose]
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
    normInner (fun x => c * f x) g = c * normInner f g := by sum_ring [normInner]

theorem normInner_add_left (f₁ f₂ g : X → ℝ) :
    normInner (fun x => f₁ x + f₂ x) g = normInner f₁ g + normInner f₂ g := by sum_ring [normInner]

theorem normInner_add_right (f g₁ g₂ : X → ℝ) :
    normInner f (fun x => g₁ x + g₂ x) = normInner f g₁ + normInner f g₂ := by
  rw [normInner_comm, normInner_add_left, normInner_comm g₁ f, normInner_comm g₂ f]

theorem normL2Sq_smul (c : ℝ) (f : X → ℝ) : normL2Sq (fun x => c * f x) = c ^ 2 * normL2Sq f := by
  sum_ring [normL2Sq]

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
@[expose]
noncomputable def avgOp (B : BipartiteFamily U V) (ψ : V → ℝ) (u : U) : ℝ :=
  (∑ v ∈ B.blocks u, ψ v) / (B.leftDeg : ℝ)

/-- Adjoint averaging operator `(B* φ) v = (1 / D_R) ∑_{u : v ∈ S_u} φ u`. -/
@[expose]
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


private theorem zero_mem_secondSingularValue_set [Fintype V] (B : BipartiteFamily U V) :
    (0 : ℝ) ∈ {r : ℝ | ∃ ψ : V → ℝ,
      normInner ψ (fun _ => 1) = 0 ∧ normL2 ψ ≤ 1 ∧ r = normL2 (B.avgOp ψ)} := by
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩
  · unfold normInner; simp only [zero_mul, Finset.sum_const_zero, zero_div]
  · unfold normL2 normL2Sq; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_div, Real.sqrt_zero, zero_le_one]
  · unfold normL2 normL2Sq avgOp
    simp only [Finset.sum_const_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Real.sqrt_zero]

theorem secondSingularValue_set_nonempty [Fintype V] (B : BipartiteFamily U V) :
    {r : ℝ | ∃ ψ : V → ℝ,
      normInner ψ (fun _ => 1) = 0 ∧ normL2 ψ ≤ 1 ∧ r = normL2 (B.avgOp ψ)}.Nonempty :=
  ⟨0, B.zero_mem_secondSingularValue_set⟩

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
  exact B.zero_mem_secondSingularValue_set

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


/-- If `σ₂(B) = 0`, every single block `S_u` must equal `V`. -/
theorem blocks_eq_univ_of_secondSingularValue_eq_zero [Fintype V] [Nonempty U] [Nonempty V]
    (B : BipartiteFamily U V)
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

end BipartiteFamily

end Cslib.PCP
