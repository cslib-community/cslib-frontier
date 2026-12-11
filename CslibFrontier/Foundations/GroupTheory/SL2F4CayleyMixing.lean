/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SL2F4Gowers
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diaconis–Shahshahani Random-Walk Mixing and Product-Set Expansion on `SL₂(𝔽₄)`

This module builds on `CslibFrontier.Foundations.GroupTheory.SL2F4Gowers` to establish:

1. **Iterated finite-group convolution and the Diaconis–Shahshahani `L²` identity:**
   * `Cslib.convPow`: `t`-fold group convolution power defined structurally via `Nat.rec` from the
     identity Dirac mass `Pi.single 1 1` (with rewrite lemmas `Cslib.convPow_zero`,
     `Cslib.convPow_succ`, and `Cslib.convPow_one`),
   * `Cslib.fourierMat_convPow`, `Cslib.sum_convPow`, `Cslib.convPow_nonneg`, and the generic
     Cauchy–Schwarz bound `Cslib.l1_sub_uniform_sq_le` relating `L¹` (equal to twice total variation
     when `p` is a probability distribution on a nonempty finite type) and `L²` distances to the
     uniform distribution,
   * `Cslib.GF4.diaconisShahshahani_sl2GF4`: exact non-Abelian Plancherel `L²` equality specialized
     to the four nontrivial orthogonal real irreducible representations `{ρ₃, ρ₃', ρ₄, ρ₅}` of
     `SL₂(𝔽₄)` (assuming only `∑ x, μ x = 1`, without requiring `0 ≤ μ`), paired with
     `Cslib.l1_sub_uniform_sq_le` to recover the upper-bound lemma of P. Diaconis and
     M. Shahshahani, *Generating a random permutation with random transpositions*, *Z. Wahrsch.
     Verw. Gebiete* **57** (1981), 159–179, Lemma 1
     (`4 ‖Q^{*k} - U‖_TV² ≤ ∑_{ρ ≠ 1} d_ρ Tr(Q̂(ρ)^k (Q̂(ρ)^k)*)`).
2. **Exact diagonalization and rapid mixing of order-class Cayley walks on `SL₂(𝔽₄)`:**
   * `Cslib.GF4.class2A` (`# = 15`, involutions), `Cslib.GF4.class3A` (`# = 20`, 3-cycles), and
     `Cslib.GF4.class5` (`# = 24`, union `5A ∪ 5B` of all order-5 elements).
   * Using the exact diagonal trace-projection defect
     `d * ‖M‖_F² = (tr M)² + d * ‖M - (tr M / d) • 1‖_F²` inside `parseval_sl2GF4`, all four
     matrix Fourier coefficients of `uniformFinsetDist C` are proved scalar simultaneously with
     purely rational eigenvalues:
     - `class2A`: `(-1/3, -1/3, 0, 1/5)`,
     - `class3A`: `(0, 0, 1/4, -1/5)`,
     - `class5`: `(1/6, 1/6, -1/4, 0)` (since `χ₃(5A) + χ₃(5B) = 1`).
   * Exact closed-form `L²` mixing formulas for all `1 ≤ t` (`l2DistSq_convPow_class2A`,
     `l2DistSq_convPow_class3A`, `l2DistSq_convPow_class5`) and rapid-mixing `L¹ < 1/2`
     (total variation `< 1/4`) bounds at `t = 2` for `class3A` and `class5`, and at `t = 3` for
     `class2A`. For `class2A`, `t = 3` is tight only for the `L²` Cauchy–Schwarz threshold
     `60 * L² < 1/4` (at `t = 2`, `60 * L² = 59/225 > 1/4`), not for the true `L¹ < 1/2` /
     `TV < 1/4` mixing time (which is already achieved at `t = 2`, with `L¹ = 11/30 < 1/2` and
     `TV = 11/60 < 1/4`, not proved here).
3. **Quantitative product-set expansion from centered Gowers mixing:**
   * `Cslib.GF4.mul_card_expansion_sl2GF4`: applying `card_mul_le_of_disjoint_mul_sl2GF4` to
     `C = (A * B)ᶜ` gives `180 * #A * #B ≤ #(A * B) * (3 * #A * #B + (60 - #A) * (60 - #B))`,
   * Tight integer consequences of `mul_card_expansion_sl2GF4` (not the exact minimum product-set
     cardinalities over subsets of `SL₂(𝔽₄) ≅ A₅`):
     `Cslib.GF4.twentySix_le_card_mul_of_twenty_le_sl2GF4` (`#A, #B ≥ 20 ⇒ #(A * B) ≥ 26`,
     `⌈72000 / 2800⌉ = ⌈180 / 7⌉ = 26`) and `Cslib.GF4.fortyFive_le_card_mul_of_thirty_le_sl2GF4`
     (`#A, #B ≥ 30 ⇒ #(A * B) ≥ 45`, `162000 / 3600 = 45`; the true minimum for `#A, #B ≥ 30` in
     `A₅` is strictly larger, `50`, not proved here).

## Main definitions

* `Cslib.convPow`: `t`-fold non-Abelian group convolution power (`convPow μ 0 = Pi.single 1 1`,
  `convPow μ (t + 1) = groupConv (convPow μ t) μ`, with interface lemmas `Cslib.convPow_zero`,
  `Cslib.convPow_succ`, and `Cslib.convPow_one`).
* `Cslib.uniformFinsetDist`: uniform weight `1 / #C` on a finite set `C`, zero outside (with
  `uniformFinsetDist ∅ = 0` and interface lemmas `Cslib.sum_uniformFinsetDist` and
  `Cslib.uniformFinsetDist_nonneg`).
* `Cslib.GF4.class2A`, `Cslib.GF4.class3A`, `Cslib.GF4.class5`: the order-`2` (`15`), order-`3`
  (`20`), and order-`5` (`24`) subsets of `SL₂(𝔽₄)`.

## Main results

* `Cslib.fourierMat_convPow`, `Cslib.sum_convPow`, `Cslib.convPow_nonneg`,
  `Cslib.l1_sub_uniform_sq_le`: generic iterated-convolution and `L¹`/`L²` mixing inequalities.
* `Cslib.GF4.diaconisShahshahani_sl2GF4`: exact Diaconis–Shahshahani Plancherel `L²` mixing
  identity on `SL₂(𝔽₄)`.
* `Cslib.GF4.card_class2A`, `Cslib.GF4.card_class3A`, `Cslib.GF4.card_class5`: exact order-class
  cardinalities `15`, `20`, and `24` (`1 + 15 + 20 + 24 = 60`).
* `Cslib.GF4.fourierMat_uniformFinsetDist_class2A`,
  `Cslib.GF4.fourierMat_uniformFinsetDist_class3A`,
  `Cslib.GF4.fourierMat_uniformFinsetDist_class5`: exact rational scalar Fourier diagonalization of
  the three order-class Cayley walks.
* `Cslib.GF4.l2DistSq_convPow_class2A`, `Cslib.GF4.l2DistSq_convPow_class3A`,
  `Cslib.GF4.l2DistSq_convPow_class5`: exact exponential `L²` mixing formulas for `1 ≤ t`.
* `Cslib.GF4.l1Dist_convPow_class2A_three_lt_half`,
  `Cslib.GF4.l1Dist_convPow_class3A_two_lt_half`,
  `Cslib.GF4.l1Dist_convPow_class5_two_lt_half`: rapid-mixing `L¹ < 1/2` (total variation `< 1/4`)
  bounds in `3`, `2`, and `2` steps respectively.
* `Cslib.GF4.mul_card_expansion_sl2GF4`,
  `Cslib.GF4.twentySix_le_card_mul_of_twenty_le_sl2GF4`,
  `Cslib.GF4.fortyFive_le_card_mul_of_thirty_le_sl2GF4`: quantitative product-set expansion on
  `SL₂(𝔽₄)`.
-/

public section

namespace Cslib

open Matrix Finset
open scoped Pointwise

/-! ### Section 1: Iterated group convolution and generic `L¹`/`L²` distance bounds -/

/-- `t`-fold non-Abelian group convolution power of `μ : G → K`, with `convPow μ 0 = Pi.single 1 1`
and `convPow μ (t + 1) = groupConv (convPow μ t) μ`. -/
@[expose] def convPow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) (t : ℕ) : G → K :=
  Nat.rec (Pi.single 1 1) (fun _ acc => groupConv acc μ) t

/-- Base case of `convPow`: `convPow μ 0 = Pi.single 1 1`. -/
@[simp] theorem convPow_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) :
    convPow μ 0 = Pi.single 1 1 := rfl

/-- Successor step of `convPow`: `convPow μ (t + 1) = groupConv (convPow μ t) μ`. -/
@[simp] theorem convPow_succ {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) (t : ℕ) :
    convPow μ (t + 1) = groupConv (convPow μ t) μ := rfl

/-- First convolution power: `convPow μ 1 = μ`. -/
theorem convPow_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) :
    convPow μ 1 = μ := by
  funext x
  rw [convPow_succ, convPow_zero]
  simp only [groupConv]
  rw [Finset.sum_eq_single (1 : G)]
  · simp only [Pi.single_eq_same, one_mul, inv_one]
  · intro y _ hy
    simp only [Pi.single_eq_of_ne hy, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- The matrix Fourier transform sends `t`-fold group convolution to the `t`-th matrix power. -/
theorem fourierMat_convPow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} {K : Type*} [CommSemiring K]
    (ρ : G →* Matrix (Fin d) (Fin d) K) (μ : G → K) (t : ℕ) :
    fourierMat ρ (convPow μ t) = fourierMat ρ μ ^ t := by
  induction t with
  | zero =>
    rw [convPow_zero, pow_zero]
    simp only [fourierMat]
    rw [Finset.sum_eq_single (1 : G)]
    · simp only [Pi.single_eq_same, one_smul, map_one]
    · intro g _ hg
      simp only [Pi.single_eq_of_ne hg, zero_smul]
    · intro h; exact absurd (mem_univ _) h
  | succ t ih =>
    rw [convPow_succ, fourierMat_groupConv, ih, pow_succ]

/-- The total mass of `convPow μ t` equals `(∑ x, μ x) ^ t`. -/
theorem sum_convPow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] (μ : G → K) (t : ℕ) :
    (∑ x : G, convPow μ t x) = (∑ x : G, μ x) ^ t := by
  induction t with
  | zero =>
    rw [convPow_zero, pow_zero]
    simp only [Finset.sum_pi_single', mem_univ, ↓reduceIte]
  | succ t ih =>
    rw [convPow_succ]
    have hstep : (∑ x : G, groupConv (convPow μ t) μ x) =
        (∑ y : G, convPow μ t y) * ∑ z : G, μ z := by
      simp only [groupConv]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun _ => rfl
    rw [hstep, ih, pow_succ]

/-- Iterated convolution preserves pointwise nonnegativity. -/
theorem convPow_nonneg {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Type*} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {μ : G → K} (hμ : ∀ x : G, 0 ≤ μ x) (t : ℕ) (x : G) :
    0 ≤ convPow μ t x := by
  induction t generalizing x with
  | zero =>
    rw [convPow_zero]
    by_cases hx : x = 1
    · subst hx; simp only [Pi.single_eq_same, zero_le_one]
    · simp only [Pi.single_eq_of_ne hx, le_refl]
  | succ t ih =>
    rw [convPow_succ]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (ih y) (hμ _)

/-- Cauchy–Schwarz bound relating `L¹` and `L²` distances to the uniform weight `1 / |G|` on any
finite type `G` (including empty `G`, where both sides are `0`). When `G` is nonempty and `p` is a
probability distribution (`0 ≤ p`, `∑ x, p x = 1`), the left-hand sum equals twice the total
variation distance `2 * ‖p - U‖_TV`. -/
theorem l1_sub_uniform_sq_le {G : Type*} [Fintype G] (p : G → ℝ) :
    (∑ x : G, |p x - (1 : ℝ) / Fintype.card G|) ^ 2 ≤
      (Fintype.card G : ℝ) * ∑ x : G, (p x - (1 : ℝ) / Fintype.card G) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
    (fun _ => (1 : ℝ)) (fun x => |p x - (1 : ℝ) / Fintype.card G|)
  simpa only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] using h

/-- Uniform real weight `1 / C.card` supported on a finite set `C`, and `0` outside `C`
(in particular, `uniformFinsetDist ∅ = 0`). -/
@[expose] noncomputable def uniformFinsetDist {α : Type*} [DecidableEq α]
    (C : Finset α) (x : α) : ℝ :=
  if x ∈ C then (1 : ℝ) / C.card else 0

/-- Every nonempty finite set's uniform distribution sums to `1`. -/
theorem sum_uniformFinsetDist {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset α} (hC : C.Nonempty) :
    ∑ x : α, uniformFinsetDist C x = 1 := by
  have hne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  simp only [uniformFinsetDist, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  field_simp

/-- `uniformFinsetDist C` is pointwise nonnegative. -/
theorem uniformFinsetDist_nonneg {α : Type*} [DecidableEq α] (C : Finset α) (x : α) :
    0 ≤ uniformFinsetDist C x := by
  dsimp only [uniformFinsetDist]
  split_ifs <;> positivity

namespace GF4

/-- **Diaconis–Shahshahani Plancherel `L²` mixing identity on `SL₂(𝔽₄)`:** for any real function
`μ : GF4.SL2 → ℝ` with total mass `∑ x, μ x = 1` (without requiring `0 ≤ μ`) and any step count
`t : ℕ`, the normalized `L²` distance of `convPow μ t` to the uniform distribution decomposes over
the four nontrivial orthogonal real irreducible representations `{ρ₃, ρ₃', ρ₄, ρ₅}`. Combined with
`Cslib.l1_sub_uniform_sq_le`, this specializes the upper-bound lemma of P. Diaconis and
M. Shahshahani, *Generating a random permutation with random transpositions*, *Z. Wahrsch. Verw.
Gebiete* **57** (1981), 159–179, Lemma 1
(`4 ‖Q^{*k} - U‖_TV² ≤ ∑_{ρ ≠ 1} d_ρ Tr(Q̂(ρ)^k (Q̂(ρ)^k)*)`) to `SL₂(𝔽₄)` as an exact `L²`
equality. -/
theorem diaconisShahshahani_sl2GF4 {μ : GF4.SL2 → ℝ} (hμ : ∑ x : GF4.SL2, μ x = 1) (t : ℕ) :
    60 * ∑ x : GF4.SL2, (convPow μ t x - 1 / 60) ^ 2 =
      3 * frobNormSq
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) μ ^ t) +
      3 * frobNormSq
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) μ ^ t) +
      4 * frobNormSq (fourierMat stdPermRep4OrthSL2 μ ^ t) +
      5 * frobNormSq (fourierMat symTracelessRep5OrthSL2 μ ^ t) := by
  have hp_sum : ∑ x : GF4.SL2, convPow μ t x = 1 := by
    rw [sum_convPow, hμ, one_pow]
  have hcard : (∑ _x : GF4.SL2, (1 : ℝ)) = 60 := by
    simp only [Finset.sum_const, Finset.card_univ, card_SL2, nsmul_eq_mul, mul_one,
      Nat.cast_ofNat]
  have hexp :
      60 * ∑ x : GF4.SL2, (convPow μ t x - 1 / 60) ^ 2 =
        60 * (∑ x : GF4.SL2, convPow μ t x ^ 2) - 1 := by
    have hpt : ∀ x : GF4.SL2,
        (convPow μ t x - 1 / 60) ^ 2 =
          convPow μ t x ^ 2 - (1 / 30 : ℝ) * convPow μ t x + (1 / 3600 : ℝ) * 1 :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, hcard]
    ring
  have hpar := parseval_sl2GF4 (convPow μ t)
  rw [hp_sum, fourierMat_convPow, fourierMat_convPow, fourierMat_convPow, fourierMat_convPow]
    at hpar
  linarith

/-! ### Section 2: Order classes of `SL₂(𝔽₄)` and exact scalar Fourier diagonalization -/

open Classical in
/-- The set of all order-`2` elements (involutions) of `SL₂(𝔽₄)` (forming conjugacy class `2A`;
conjugacy transitivity is not proved here). -/
@[expose] noncomputable def class2A : Finset GF4.SL2 :=
  Finset.univ.filter fun g : GF4.SL2 => orderOf g = 2

open Classical in
/-- The set of all order-`3` elements of `SL₂(𝔽₄)` (forming conjugacy class `3A`; conjugacy
transitivity is not proved here). -/
@[expose] noncomputable def class3A : Finset GF4.SL2 :=
  Finset.univ.filter fun g : GF4.SL2 => orderOf g = 3

open Classical in
/-- The union `5A ∪ 5B` of all order-`5` elements of `SL₂(𝔽₄)`. -/
@[expose] noncomputable def class5 : Finset GF4.SL2 :=
  Finset.univ.filter fun g : GF4.SL2 => orderOf g = 5

/-- Equivalence between `SL₂(𝔽₄)` and determinant-1 quadruples over `GF4`. -/
private def sl2EquivQuad :
    GF4.SL2 ≃ { q : GF4 × GF4 × GF4 × GF4 //
      match q with | (a, b, c, d) => a * d - b * c = 1 } where
  toFun M := ⟨(M.val 0 0, M.val 0 1, M.val 1 0, M.val 1 1), by
    simpa only [Matrix.det_fin_two] using M.property⟩
  invFun := fun ⟨(a, b, c, d), h⟩ => ⟨!![a, b; c, d], by
    simpa only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] using h⟩
  left_inv M := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  right_inv := fun ⟨(_, _, _, _), _⟩ => Subtype.ext rfl

private theorem sl2_trace_pow_props (a b c d : GF4) (hdet : a * d - b * c = 1) :
    let M : Matrix (Fin 2) (Fin 2) GF4 := !![a, b; c, d]
    let t : GF4 := a + d
    (t = 0 → M ^ 2 = 1) ∧
    (t = 1 → M ≠ 1 ∧ M ^ 3 = 1) ∧
    ((t = omega ∨ t = omegaSq) → M ≠ 1 ∧ M ^ 5 = 1) := by
  revert a b c d hdet
  decide

private theorem orderOf_sl2_by_trace (g : GF4.SL2) :
    (orderOf g = 2 ↔ g ≠ 1 ∧ g.val 0 0 + g.val 1 1 = 0) ∧
    (orderOf g = 3 ↔ g.val 0 0 + g.val 1 1 = 1) ∧
    (orderOf g = 5 ↔ g.val 0 0 + g.val 1 1 = omega ∨ g.val 0 0 + g.val 1 1 = omegaSq) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hM : g.val = !![g.val 0 0, g.val 0 1; g.val 1 0, g.val 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  obtain ⟨h0, h1, h5⟩ := sl2_trace_pow_props (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) hdet
  have hord0 : g ≠ 1 → g.val 0 0 + g.val 1 1 = 0 → orderOf g = 2 := fun hne ht =>
    orderOf_eq_prime (Subtype.ext (by
      rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, hM]
      exact h0 ht)) hne
  have hord1 : g.val 0 0 + g.val 1 1 = 1 → orderOf g = 3 := fun ht => by
    obtain ⟨hne, hp⟩ := h1 ht
    exact orderOf_eq_prime
      (Subtype.ext (by
        rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, hM]; exact hp))
      (fun hg1 => hne (by rw [← hM, hg1, Matrix.SpecialLinearGroup.coe_one]))
  have hord5 : g.val 0 0 + g.val 1 1 = omega ∨ g.val 0 0 + g.val 1 1 = omegaSq → orderOf g = 5 :=
    fun ht => by
      obtain ⟨hne, hp⟩ := h5 ht
      exact orderOf_eq_prime
        (Subtype.ext (by
          rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, hM]; exact hp))
        (fun hg1 => hne (by rw [← hM, hg1, Matrix.SpecialLinearGroup.coe_one]))
  have hzero : zero = (0 : GF4) := rfl
  have hone : one = (1 : GF4) := rfl
  cases ht : g.val 0 0 + g.val 1 1
  · rw [hzero] at ht
    by_cases hg1 : g = 1
    · subst hg1; simp [orderOf_one]
    · have ho := hord0 hg1 ht
      simp [ho, hg1, hzero, show (0 : GF4) ≠ 1 by decide, show (0 : GF4) ≠ omega by decide,
        show (0 : GF4) ≠ omegaSq by decide]
  · rw [hone] at ht
    have ho := hord1 ht
    simp [ho, hone, show (1 : GF4) ≠ 0 by decide, show (1 : GF4) ≠ omega by decide,
      show (1 : GF4) ≠ omegaSq by decide]
  · have ho := hord5 (Or.inl ht)
    simp [ho, show omega ≠ 0 by decide, show omega ≠ 1 by decide]
  · have ho := hord5 (Or.inr ht)
    simp [ho, show omegaSq ≠ 0 by decide, show omegaSq ≠ 1 by decide]

private theorem card_filter_sl2_via_quad
    (P : GF4 → GF4 → GF4 → GF4 → Prop) [DecidablePred fun q : GF4 × GF4 × GF4 × GF4 =>
      match q with | (a, b, c, d) => P a b c d]
    (Q : GF4.SL2 → Prop) [DecidablePred Q]
    (hPQ : ∀ g : GF4.SL2, Q g ↔ P (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)) :
    (Finset.univ.filter Q).card =
      (Finset.univ.filter fun q : { q : GF4 × GF4 × GF4 × GF4 //
        match q with | (a, b, c, d) => a * d - b * c = 1 } =>
        match q.val with | (a, b, c, d) => P a b c d).card := by
  refine Finset.card_bij (fun g _ => sl2EquivQuad g) ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    exact (hPQ g).mp hg
  · intro g₁ _ g₂ _ h
    exact sl2EquivQuad.injective h
  · rintro ⟨⟨a, b, c, d⟩, hd⟩ hq
    simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨sl2EquivQuad.symm ⟨(a, b, c, d), hd⟩, ?_, sl2EquivQuad.apply_symm_apply _⟩
    simp only [mem_filter, mem_univ, true_and, hPQ]
    exact hq

/-- `SL₂(𝔽₄)` has exactly `15` elements of order `2`. -/
theorem card_class2A : class2A.card = 15 := by
  classical
  rw [class2A, card_filter_sl2_via_quad
    (fun a b c d => ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∧ a + d = 0)
    (fun g => orderOf g = 2)
    (fun g => by
      rw [(orderOf_sl2_by_trace g).1]
      have h1 : g = 1 ↔ g.val 0 0 = 1 ∧ g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1 := by
        constructor
        · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
        · rintro ⟨h00, h01, h10, h11⟩
          exact Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> assumption)
      exact and_congr (not_congr h1) Iff.rfl)]
  decide

/-- `SL₂(𝔽₄)` has exactly `20` elements of order `3`. -/
theorem card_class3A : class3A.card = 20 := by
  classical
  rw [class3A, card_filter_sl2_via_quad
    (fun a _ _ d => a + d = 1)
    (fun g => orderOf g = 3)
    (fun g => (orderOf_sl2_by_trace g).2.1)]
  decide

/-- `SL₂(𝔽₄)` has exactly `24` elements of order `5` (across `5A ∪ 5B`). -/
theorem card_class5 : class5.card = 24 := by
  classical
  rw [class5, card_filter_sl2_via_quad
    (fun a _ _ d => a + d = omega ∨ a + d = omegaSq)
    (fun g => orderOf g = 5)
    (fun g => (orderOf_sl2_by_trace g).2.2)]
  decide

private theorem sum_sl2_eq_order_classes (f : GF4.SL2 → ℝ) :
    (∑ g : GF4.SL2, f g) =
      f 1 + (∑ g ∈ class2A, f g) + (∑ g ∈ class3A, f g) + ∑ g ∈ class5, f g := by
  have hd12 : Disjoint ({1} : Finset GF4.SL2) class2A := by
    rw [Finset.disjoint_singleton_left]
    simp only [class2A, mem_filter, mem_univ, true_and, orderOf_one]
    omega
  have hd123 : Disjoint ({1} ∪ class2A) class3A := by
    refine Finset.disjoint_left.mpr fun g hg12 hg3 => ?_
    simp only [mem_union, mem_singleton, class2A, class3A, mem_filter, mem_univ, true_and]
      at hg12 hg3
    rcases hg12 with rfl | h2
    · rw [orderOf_one] at hg3; omega
    · omega
  have hd1235 : Disjoint ({1} ∪ class2A ∪ class3A) class5 := by
    refine Finset.disjoint_left.mpr fun g hg123 hg5 => ?_
    simp only [mem_union, mem_singleton, class2A, class3A, class5, mem_filter, mem_univ, true_and]
      at hg123 hg5
    rcases hg123 with (rfl | h2) | h3
    · rw [orderOf_one] at hg5; omega
    · omega
    · omega
  have huniv : ({1} : Finset GF4.SL2) ∪ class2A ∪ class3A ∪ class5 = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hd1235, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12, Finset.card_singleton, card_class2A, card_class3A,
      card_class5, card_SL2]
  rw [← huniv, Finset.sum_union hd1235, Finset.sum_union hd123, Finset.sum_union hd12,
    Finset.sum_singleton]

private theorem fixedPoints_card_ne_five {σ : Equiv.Perm (Fin 5)} (hne : σ ≠ 1) :
    (Finset.univ.filter fun i : Fin 5 => σ i = i).card ≠ 5 := by
  let F : Finset (Fin 5) := Finset.univ.filter fun i => σ i = i
  intro h5
  have hFu : F = Finset.univ := Finset.eq_univ_of_card F (by rw [Fintype.card_fin]; exact h5)
  apply hne
  refine Equiv.Perm.ext fun i => ?_
  have hi : i ∈ F := hFu ▸ mem_univ i
  exact (mem_filter.mp hi).2

private theorem fixedPoints_card_of_even_invol {σ : Equiv.Perm (Fin 5)}
    (heven : Equiv.Perm.sign σ = 1) (hne : σ ≠ 1) (hsq : σ * σ = 1) :
    (Finset.univ.filter fun i : Fin 5 => σ i = i).card = 1 := by
  have hinv : ∀ i : Fin 5, σ (σ i) = i := fun i => by
    have := congrFun (congrArg DFunLike.coe hsq) i
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq] using this
  let F : Finset (Fin 5) := Finset.univ.filter fun i => σ i = i
  let L : Finset (Fin 5) := Finset.univ.filter fun i => i < σ i
  let R : Finset (Fin 5) := Finset.univ.filter fun i => σ i < i
  have hdisj : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun i hL hR => ?_
    simp only [L, R, mem_filter, mem_univ, true_and] at hL hR
    exact lt_asymm hL hR
  have hcompl : Fᶜ = L ∪ R := by
    ext i
    simp only [F, L, R, mem_compl, mem_union, mem_filter, mem_univ, true_and, ne_iff_lt_or_gt,
      eq_comm]
  have hLR : L.card = R.card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [L, R, mem_filter, mem_univ, true_and, hinv] at hi ⊢
      exact hi
    · intro i _ j _ h; exact σ.injective h
    · intro i hi
      simp only [R, mem_filter, mem_univ, true_and] at hi
      exact ⟨σ i, by simp only [L, mem_filter, mem_univ, true_and, hinv]; exact hi, hinv i⟩
  have hsum : F.card + 2 * L.card = 5 := by
    have hc : F.card + Fᶜ.card = 5 := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    rw [hcompl, Finset.card_union_of_disjoint hdisj, ← hLR] at hc
    omega
  have hne5 : F.card ≠ 5 := fixedPoints_card_ne_five hne
  have hne3 : F.card ≠ 3 := by
    intro h3
    have hFc2 : Fᶜ.card = 2 := by
      have hc : F.card + Fᶜ.card = 5 := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hFc2
    have ha : σ a = b := by
      have hmem : σ a ∈ Fᶜ := by
        simp only [F, mem_compl, mem_filter, mem_univ, true_and]
        intro hfix
        have haF : a ∈ F := by
          simp only [F, mem_filter, mem_univ, true_and]
          exact σ.injective hfix
        have : a ∈ Fᶜ := hpair ▸ mem_insert_self a {b}
        exact (mem_compl.mp this) haF
      rw [hpair, mem_insert, mem_singleton] at hmem
      rcases hmem with h | h
      · exfalso
        have : a ∈ Fᶜ := hpair ▸ mem_insert_self a {b}
        exact (mem_compl.mp this) (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact h
    have hb : σ b = a := by rw [← ha, hinv]
    have hswap : σ = Equiv.swap a b := by
      refine Equiv.Perm.ext fun x => ?_
      by_cases hxa : x = a
      · subst hxa; rw [ha, Equiv.swap_apply_left]
      · by_cases hxb : x = b
        · subst hxb; rw [hb, Equiv.swap_apply_right]
        · have hxF : x ∈ F := by
            by_contra hxnot
            have : x ∈ ({a, b} : Finset (Fin 5)) := hpair ▸ mem_compl.mpr hxnot
            simp only [mem_insert, mem_singleton, hxa, hxb, or_self] at this
          rw [(mem_filter.mp hxF).2, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    rw [hswap, Equiv.Perm.sign_swap hab] at heven
    exact absurd heven (by decide)
  change F.card = 1
  omega

private theorem fixedPoints_card_of_cube {σ : Equiv.Perm (Fin 5)}
    (hne : σ ≠ 1) (h3 : σ ^ 3 = 1) :
    (Finset.univ.filter fun i : Fin 5 => σ i = i).card = 2 := by
  have hcube : ∀ i : Fin 5, σ (σ (σ i)) = i := fun i => by
    have := congrFun (congrArg DFunLike.coe h3) i
    simpa only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.coe_one,
      id_eq] using this
  let F : Finset (Fin 5) := Finset.univ.filter fun i => σ i = i
  let S₀ : Finset (Fin 5) := Finset.univ.filter fun i => i < σ i ∧ i < σ (σ i)
  let S₁ : Finset (Fin 5) := Finset.univ.filter fun i => σ (σ i) < i ∧ σ (σ i) < σ i
  let S₂ : Finset (Fin 5) := Finset.univ.filter fun i => σ i < i ∧ σ i < σ (σ i)
  have hd01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun i h0 h1 => by
    simp only [S₀, S₁, mem_filter, mem_univ, true_and] at h0 h1
    exact lt_asymm h0.2 h1.1
  have hd012 : Disjoint (S₀ ∪ S₁) S₂ := Finset.disjoint_left.mpr fun i h01 h2 => by
    simp only [S₀, S₁, S₂, mem_union, mem_filter, mem_univ, true_and] at h01 h2
    rcases h01 with h0 | h1
    · exact lt_asymm h0.1 h2.1
    · exact lt_asymm h1.2 h2.2
  have hcompl : Fᶜ = S₀ ∪ S₁ ∪ S₂ := by
    ext i
    simp only [F, S₀, S₁, S₂, mem_compl, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hni
      have h12 : σ i ≠ σ (σ i) := fun h => hni (σ.injective h).symm
      have h02 : i ≠ σ (σ i) := fun h => hni (by
        calc σ i = σ (σ (σ i)) := by rw [← h]
          _ = i := hcube i)
      rcases lt_or_gt_of_ne (Ne.symm hni) with h01 | h10
      · rcases lt_or_gt_of_ne h02 with h02' | h20
        · exact Or.inl (Or.inl ⟨h01, h02'⟩)
        · exact Or.inl (Or.inr ⟨h20, lt_trans h20 h01⟩)
      · rcases lt_or_gt_of_ne h12 with h12' | h21
        · exact Or.inr ⟨h10, h12'⟩
        · exact Or.inl (Or.inr ⟨lt_trans h21 h10, h21⟩)
    · rintro ((⟨h, _⟩ | ⟨_, h⟩) | ⟨h, _⟩) heq
      · exact ne_of_lt h heq.symm
      · rw [heq, heq] at h; exact lt_irrefl _ h
      · exact ne_of_lt h heq
  have h01 : S₀.card = S₁.card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro i hi
      simp only [S₀, S₁, mem_filter, mem_univ, true_and, hcube] at hi ⊢
      exact hi
    · intro i hi
      simp only [S₁, mem_filter, mem_univ, true_and] at hi
      exact ⟨σ (σ i), by simp only [S₀, mem_filter, mem_univ, true_and, hcube]; exact hi, hcube i⟩
  have h02 : S₀.card = S₂.card := by
    refine Finset.card_bij (fun i _ => σ (σ i)) ?_
      (fun _ _ _ _ h => σ.injective (σ.injective h)) ?_
    · intro i hi
      simp only [S₀, S₂, mem_filter, mem_univ, true_and, hcube] at hi ⊢
      exact ⟨hi.2, hi.1⟩
    · intro i hi
      simp only [S₂, mem_filter, mem_univ, true_and] at hi
      exact ⟨σ i, by simp only [S₀, mem_filter, mem_univ, true_and, hcube]; exact ⟨hi.2, hi.1⟩,
        hcube i⟩
  have hsum : F.card + 3 * S₀.card = 5 := by
    have hc : F.card + Fᶜ.card = 5 := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    rw [hcompl, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      ← h01, ← h02] at hc
    omega
  have hne5 : F.card ≠ 5 := fixedPoints_card_ne_five hne
  change F.card = 2
  omega

private theorem frobNormSq_nonneg_real {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem eq_zero_of_frobNormSq_eq_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (h : frobNormSq M = 0) : M = 0 := by
  refine Matrix.ext fun i j => ?_
  have hi : ∑ j' : Fin d, M i j' * M i j' = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => mul_self_nonneg _).mp h i (mem_univ i)
  have hij : M i j * M i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg _).mp hi j (mem_univ j)
  exact mul_self_eq_zero.mp hij

private theorem frobNormSq_sub_smul_one {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    frobNormSq (M - c • 1) = frobNormSq M - 2 * c * M.trace + (d : ℝ) * c ^ 2 := by
  have h1 : ∀ i j : Fin d,
      (M i j - c * (1 : Matrix (Fin d) (Fin d) ℝ) i j) *
        (M i j - c * (1 : Matrix (Fin d) (Fin d) ℝ) i j) =
      M i j * M i j - 2 * c * (if i = j then M i j else 0) +
        if i = j then c ^ 2 else 0 := fun i j => by
    by_cases hij : i = j <;> simp only [Matrix.one_apply, hij, ↓reduceIte] <;> ring
  simp only [frobNormSq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private theorem dim_mul_frobNormSq_eq {d : ℕ} (hd : d ≠ 0) (M : Matrix (Fin d) (Fin d) ℝ) :
    (d : ℝ) * frobNormSq M =
      M.trace ^ 2 + (d : ℝ) * frobNormSq (M - (M.trace / (d : ℝ)) • 1) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [frobNormSq_sub_smul_one]
  field_simp
  ring

private theorem sum_trace_eq_zero_sl2GF4 :
    (∑ g : GF4.SL2, (icosahedralRepSL2 g).val.trace) = 0 ∧
      (∑ g : GF4.SL2, (icosahedralConjRepSL2 g).val.trace) = 0 ∧
      (∑ g : GF4.SL2, (stdPermRep4OrthSL2 g).trace) = 0 ∧
      (∑ g : GF4.SL2, (symTracelessRep5OrthSL2 g).trace) = 0 := by
  have hpar := parseval_sl2GF4 (fun _ : GF4.SL2 => (1 : ℝ))
  have hsum1 : (∑ _x : GF4.SL2, (1 : ℝ)) = 60 := by
    simp only [Finset.sum_const, Finset.card_univ, card_SL2, nsmul_eq_mul, mul_one,
      Nat.cast_ofNat]
  simp only [one_pow, hsum1] at hpar
  have h1 := frobNormSq_nonneg_real
    (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) fun _ => 1)
  have h2 := frobNormSq_nonneg_real
    (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) fun _ => 1)
  have h3 := frobNormSq_nonneg_real (fourierMat stdPermRep4OrthSL2 fun _ => 1)
  have h4 := frobNormSq_nonneg_real (fourierMat symTracelessRep5OrthSL2 fun _ => 1)
  have hz : ∀ {d : ℕ} (ρ : GF4.SL2 →* Matrix (Fin d) (Fin d) ℝ),
      frobNormSq (fourierMat ρ fun _ => 1) = 0 → (∑ g : GF4.SL2, (ρ g).trace) = 0 := by
    intro d ρ hf
    have hM := congrArg Matrix.trace (eq_zero_of_frobNormSq_eq_zero hf)
    simpa only [fourierMat, one_smul, Matrix.trace_sum, Matrix.trace_zero] using hM
  refine ⟨?_, ?_, hz stdPermRep4OrthSL2 (by linarith),
    hz symTracelessRep5OrthSL2 (by linarith)⟩
  · exact hz (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) (by linarith)
  · exact hz (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) (by linarith)

private theorem fourierMat_eq_scalar_of_trace_sq_sum {f : GF4.SL2 → ℝ} {t₃ t₃' t₄ t₅ : ℝ}
    (ht₃ :
      (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f).trace = t₃)
    (ht₃' :
      (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f).trace =
        t₃')
    (ht₄ : (fourierMat stdPermRep4OrthSL2 f).trace = t₄)
    (ht₅ : (fourierMat symTracelessRep5OrthSL2 f).trace = t₅)
    (hsq : t₃ ^ 2 + t₃' ^ 2 + t₄ ^ 2 + t₅ ^ 2 =
      60 * (∑ x : GF4.SL2, f x ^ 2) - (∑ x : GF4.SL2, f x) ^ 2) :
    fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f = (t₃ / 3) • 1 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f =
        (t₃' / 3) • 1 ∧
      fourierMat stdPermRep4OrthSL2 f = (t₄ / 4) • 1 ∧
      fourierMat symTracelessRep5OrthSL2 f = (t₅ / 5) • 1 := by
  have hpar := parseval_sl2GF4 f
  have hd3 := dim_mul_frobNormSq_eq (by decide : 3 ≠ 0)
    (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f)
  have hd3' := dim_mul_frobNormSq_eq (by decide : 3 ≠ 0)
    (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f)
  have hd4 := dim_mul_frobNormSq_eq (by decide : 4 ≠ 0) (fourierMat stdPermRep4OrthSL2 f)
  have hd5 := dim_mul_frobNormSq_eq (by decide : 5 ≠ 0) (fourierMat symTracelessRep5OrthSL2 f)
  rw [ht₃] at hd3
  rw [ht₃'] at hd3'
  rw [ht₄] at hd4
  rw [ht₅] at hd5
  norm_num at hd3 hd3' hd4 hd5
  have hn3 := frobNormSq_nonneg_real
    (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f - (t₃ / 3) • 1)
  have hn3' := frobNormSq_nonneg_real
    (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f -
      (t₃' / 3) • 1)
  have hn4 := frobNormSq_nonneg_real (fourierMat stdPermRep4OrthSL2 f - (t₄ / 4) • 1)
  have hn5 := frobNormSq_nonneg_real (fourierMat symTracelessRep5OrthSL2 f - (t₅ / 5) • 1)
  exact ⟨sub_eq_zero.mp (eq_zero_of_frobNormSq_eq_zero (by linarith)),
    sub_eq_zero.mp (eq_zero_of_frobNormSq_eq_zero (by linarith)),
    sub_eq_zero.mp (eq_zero_of_frobNormSq_eq_zero (by linarith)),
    sub_eq_zero.mp (eq_zero_of_frobNormSq_eq_zero (by linarith))⟩

private theorem traces_of_orderOf_eq_two {g : GF4.SL2} (hg : orderOf g = 2) :
    (icosahedralRepSL2 g).val.trace = -1 ∧
      (icosahedralConjRepSL2 g).val.trace = -1 ∧
      (stdPermRep4OrthSL2 g).trace = 0 ∧
      (symTracelessRep5OrthSL2 g).trace = 1 := by
  have h3 : (icosahedralRepSL2 g).val.trace = -1 := trace_icosahedralRepSL2_of_orderOf_eq_two hg
  have hne : sl2GF4EquivAlternatingGroup g ≠ 1 := fun h1 => by
    have := MulEquiv.orderOf_eq sl2GF4EquivAlternatingGroup g
    rw [h1, orderOf_one] at this; omega
  have hsq : sl2GF4EquivAlternatingGroup g ^ 2 = 1 := by
    have : g ^ 2 = 1 := by simpa only [hg] using pow_orderOf_eq_one g
    rw [← map_pow, this, map_one]
  have h4 : (stdPermRep4OrthSL2 g).trace = 0 := by
    rw [trace_stdPermRep4OrthSL2]
    change (stdPermRep4 (sl2GF4EquivAlternatingGroup g)).val.trace = 0
    have hfix := fixedPoints_card_of_even_invol
      (Equiv.Perm.mem_alternatingGroup.mp (sl2GF4EquivAlternatingGroup g).property)
      (fun h1 => hne (Subtype.ext h1))
      (by
        have := congrArg Subtype.val hsq
        simpa only [sq, Subgroup.coe_mul, Subgroup.coe_one] using this)
    rw [trace_stdPermRep4, hfix]
    norm_num
  have h5 : (symTracelessRep5OrthSL2 g).trace = 1 := by
    rw [trace_symTracelessRep5OrthSL2]
    change (symTracelessRep5 (sl2GF4EquivAlternatingGroup g)).val.trace = 1
    rw [trace_symTracelessRep5, hsq, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one,
      Fintype.card_fin]
    change ((icosahedralRepSL2 g).val.trace ^ 2 + (3 : ℕ)) / 2 - 1 = 1
    rw [h3]; norm_num
  have hreg := regularChar_a5 (sl2GF4EquivAlternatingGroup g)
  simp only [hne, ↓reduceIte] at hreg
  have h4' : (stdPermRep4 (sl2GF4EquivAlternatingGroup g)).val.trace = 0 :=
    (trace_stdPermRep4OrthSL2 g).symm.trans h4
  have h5' : (symTracelessRep5 (sl2GF4EquivAlternatingGroup g)).val.trace = 1 :=
    (trace_symTracelessRep5OrthSL2 g).symm.trans h5
  have h3' : (icosahedralConjRepSL2 g).val.trace = -1 := by
    change (icosahedralConjRep (sl2GF4EquivAlternatingGroup g)).val.trace = -1
    have h3a : (icosahedralRep (sl2GF4EquivAlternatingGroup g)).val.trace = -1 := h3
    linarith
  exact ⟨h3, h3', h4, h5⟩

private theorem traces_of_orderOf_eq_three {g : GF4.SL2} (hg : orderOf g = 3) :
    (icosahedralRepSL2 g).val.trace = 0 ∧
      (icosahedralConjRepSL2 g).val.trace = 0 ∧
      (stdPermRep4OrthSL2 g).trace = 1 ∧
      (symTracelessRep5OrthSL2 g).trace = -1 := by
  have h3 : (icosahedralRepSL2 g).val.trace = 0 := trace_icosahedralRepSL2_of_orderOf_eq_three hg
  have hne : sl2GF4EquivAlternatingGroup g ≠ 1 := fun h1 => by
    have := MulEquiv.orderOf_eq sl2GF4EquivAlternatingGroup g
    rw [h1, orderOf_one] at this; omega
  have hcube : sl2GF4EquivAlternatingGroup g ^ 3 = 1 := by
    have : g ^ 3 = 1 := by simpa only [hg] using pow_orderOf_eq_one g
    rw [← map_pow, this, map_one]
  have h4 : (stdPermRep4OrthSL2 g).trace = 1 := by
    rw [trace_stdPermRep4OrthSL2]
    change (stdPermRep4 (sl2GF4EquivAlternatingGroup g)).val.trace = 1
    have hfix := fixedPoints_card_of_cube
      (fun h1 => hne (Subtype.ext h1))
      (by
        have := congrArg Subtype.val hcube
        simpa only [Subgroup.coe_pow, Subgroup.coe_one] using this)
    rw [trace_stdPermRep4, hfix]
    norm_num
  have hord2 : orderOf (g ^ 2) = 3 := by
    rw [orderOf_pow, hg]
    decide
  have h5 : (symTracelessRep5OrthSL2 g).trace = -1 := by
    rw [trace_symTracelessRep5OrthSL2]
    change (symTracelessRep5 (sl2GF4EquivAlternatingGroup g)).val.trace = -1
    rw [trace_symTracelessRep5, ← map_pow]
    change ((icosahedralRepSL2 g).val.trace ^ 2 + (icosahedralRepSL2 (g ^ 2)).val.trace) / 2 - 1 =
        -1
    rw [h3, trace_icosahedralRepSL2_of_orderOf_eq_three hord2]
    norm_num
  have hreg := regularChar_a5 (sl2GF4EquivAlternatingGroup g)
  simp only [hne, ↓reduceIte] at hreg
  have h4' : (stdPermRep4 (sl2GF4EquivAlternatingGroup g)).val.trace = 1 :=
    (trace_stdPermRep4OrthSL2 g).symm.trans h4
  have h5' : (symTracelessRep5 (sl2GF4EquivAlternatingGroup g)).val.trace = -1 :=
    (trace_symTracelessRep5OrthSL2 g).symm.trans h5
  have h3' : (icosahedralConjRepSL2 g).val.trace = 0 := by
    change (icosahedralConjRep (sl2GF4EquivAlternatingGroup g)).val.trace = 0
    have h3a : (icosahedralRep (sl2GF4EquivAlternatingGroup g)).val.trace = 0 := h3
    linarith
  exact ⟨h3, h3', h4, h5⟩

private theorem trace_fourierMat_uniformFinsetDist {d : ℕ}
    (ρ : GF4.SL2 →* Matrix (Fin d) (Fin d) ℝ) (C : Finset GF4.SL2) :
    (fourierMat ρ (uniformFinsetDist C)).trace =
      ((1 : ℝ) / C.card) * ∑ g ∈ C, (ρ g).trace := by
  simp only [fourierMat, uniformFinsetDist, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

private theorem sum_sq_uniformFinsetDist {C : Finset GF4.SL2} (hC : C.Nonempty) :
    (∑ x : GF4.SL2, uniformFinsetDist C x ^ 2) = 1 / (C.card : ℝ) := by
  have hne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hpt : ∀ x : GF4.SL2,
      uniformFinsetDist C x ^ 2 = if x ∈ C then ((1 : ℝ) / C.card) ^ 2 else 0 := fun x => by
    dsimp only [uniformFinsetDist]; split_ifs <;> norm_num
  simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

private theorem avg_const_over_finset {C : Finset GF4.SL2} (hC : C.Nonempty)
    {f : GF4.SL2 → ℝ} {c : ℝ} (hf : ∀ g ∈ C, f g = c) :
    ((1 : ℝ) / C.card) * ∑ g ∈ C, f g = c := by
  have hne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  rw [Finset.sum_congr rfl fun g hg => hf g hg, Finset.sum_const, nsmul_eq_mul]
  field_simp

private theorem fourierMat_uniformFinsetDist_of_const_traces {C : Finset GF4.SL2}
    (hC : C.Nonempty) {t₃ t₃' t₄ t₅ : ℝ}
    (ht : ∀ g ∈ C,
      (icosahedralRepSL2 g).val.trace = t₃ ∧
        (icosahedralConjRepSL2 g).val.trace = t₃' ∧
        (stdPermRep4OrthSL2 g).trace = t₄ ∧
        (symTracelessRep5OrthSL2 g).trace = t₅)
    (hsq : t₃ ^ 2 + t₃' ^ 2 + t₄ ^ 2 + t₅ ^ 2 = 60 * (1 / (C.card : ℝ)) - 1 ^ 2) :
    fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
        (uniformFinsetDist C) = (t₃ / 3) • 1 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2)
        (uniformFinsetDist C) = (t₃' / 3) • 1 ∧
      fourierMat stdPermRep4OrthSL2 (uniformFinsetDist C) = (t₄ / 4) • 1 ∧
      fourierMat symTracelessRep5OrthSL2 (uniformFinsetDist C) = (t₅ / 5) • 1 :=
  fourierMat_eq_scalar_of_trace_sq_sum
    (by
      rw [trace_fourierMat_uniformFinsetDist]
      exact avg_const_over_finset hC fun g hg => by obtain ⟨h3, _, _, _⟩ := ht g hg; exact h3)
    (by
      rw [trace_fourierMat_uniformFinsetDist]
      exact avg_const_over_finset hC fun g hg => by obtain ⟨_, h3', _, _⟩ := ht g hg; exact h3')
    (by
      rw [trace_fourierMat_uniformFinsetDist]
      exact avg_const_over_finset hC fun g hg => by obtain ⟨_, _, h4, _⟩ := ht g hg; exact h4)
    (by
      rw [trace_fourierMat_uniformFinsetDist]
      exact avg_const_over_finset hC fun g hg => by obtain ⟨_, _, _, h5⟩ := ht g hg; exact h5)
    (by rw [sum_sq_uniformFinsetDist hC, sum_uniformFinsetDist hC]; exact hsq)

/-- **Exact scalar Fourier diagonalization of the `class2A` (involution) Cayley walk:**
eigenvalues `(-1/3, -1/3, 0, 1/5)` on `{ρ₃, ρ₃', ρ₄, ρ₅}`. -/
theorem fourierMat_uniformFinsetDist_class2A :
    fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
        (uniformFinsetDist class2A) = (-1 / 3 : ℝ) • 1 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2)
        (uniformFinsetDist class2A) = (-1 / 3 : ℝ) • 1 ∧
      fourierMat stdPermRep4OrthSL2 (uniformFinsetDist class2A) = 0 ∧
      fourierMat symTracelessRep5OrthSL2 (uniformFinsetDist class2A) = (1 / 5 : ℝ) • 1 := by
  have hne : class2A.Nonempty := Finset.card_pos.mp (by rw [card_class2A]; omega)
  have h := fourierMat_uniformFinsetDist_of_const_traces hne
    (fun g hg => traces_of_orderOf_eq_two (Finset.mem_filter.mp hg).2)
    (by rw [card_class2A]; norm_num)
  simpa only [zero_div, zero_smul] using h

/-- **Exact scalar Fourier diagonalization of the `class3A` (3-cycle) Cayley walk:**
eigenvalues `(0, 0, 1/4, -1/5)` on `{ρ₃, ρ₃', ρ₄, ρ₅}`. -/
theorem fourierMat_uniformFinsetDist_class3A :
    fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
        (uniformFinsetDist class3A) = 0 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2)
        (uniformFinsetDist class3A) = 0 ∧
      fourierMat stdPermRep4OrthSL2 (uniformFinsetDist class3A) = (1 / 4 : ℝ) • 1 ∧
      fourierMat symTracelessRep5OrthSL2 (uniformFinsetDist class3A) = (-1 / 5 : ℝ) • 1 := by
  have hne : class3A.Nonempty := Finset.card_pos.mp (by rw [card_class3A]; omega)
  have h := fourierMat_uniformFinsetDist_of_const_traces hne
    (fun g hg => traces_of_orderOf_eq_three (Finset.mem_filter.mp hg).2)
    (by rw [card_class3A]; norm_num)
  simpa only [zero_div, zero_smul] using h

/-- **Exact scalar Fourier diagonalization of the `class5` (`5A ∪ 5B`) Cayley walk:**
purely rational eigenvalues `(1/6, 1/6, -1/4, 0)` on `{ρ₃, ρ₃', ρ₄, ρ₅}` (since
`χ₃(5A) + χ₃(5B) = 1`). -/
theorem fourierMat_uniformFinsetDist_class5 :
    fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
        (uniformFinsetDist class5) = (1 / 6 : ℝ) • 1 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2)
        (uniformFinsetDist class5) = (1 / 6 : ℝ) • 1 ∧
      fourierMat stdPermRep4OrthSL2 (uniformFinsetDist class5) = (-1 / 4 : ℝ) • 1 ∧
      fourierMat symTracelessRep5OrthSL2 (uniformFinsetDist class5) = 0 := by
  have hne : class5.Nonempty := Finset.card_pos.mp (by rw [card_class5]; omega)
  obtain ⟨hs3, hs3', hs4, hs5⟩ := sum_trace_eq_zero_sl2GF4
  have havg : ∀ (f : GF4.SL2 → ℝ) (c₁ c₂ c₃ : ℝ),
      (∑ g : GF4.SL2, f g) = 0 → f 1 = c₁ →
      (∀ g ∈ class2A, f g = c₂) → (∀ g ∈ class3A, f g = c₃) →
      ((1 : ℝ) / class5.card) * ∑ g ∈ class5, f g = -(c₁ + 15 * c₂ + 20 * c₃) / 24 := by
    intro f c₁ c₂ c₃ hall h1 h2 h3
    rw [sum_sl2_eq_order_classes f, h1,
      Finset.sum_congr rfl fun g hg => h2 g hg,
      Finset.sum_congr rfl fun g hg => h3 g hg,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_class2A, card_class3A] at hall
    rw [card_class5]
    push_cast at hall ⊢
    linarith
  have h := fourierMat_eq_scalar_of_trace_sq_sum
    (f := uniformFinsetDist class5) (t₃ := 1 / 2) (t₃' := 1 / 2) (t₄ := -1) (t₅ := 0)
    (by
      rw [trace_fourierMat_uniformFinsetDist]
      change ((1 : ℝ) / class5.card) * ∑ g ∈ class5, (icosahedralRepSL2 g).val.trace = 1 / 2
      have := havg (fun g => (icosahedralRepSL2 g).val.trace) 3 (-1) 0 hs3
        (by simp [Matrix.trace_one])
        (fun g hg => by
          obtain ⟨h3, _, _, _⟩ := traces_of_orderOf_eq_two (Finset.mem_filter.mp hg).2; exact h3)
        (fun g hg => by
          obtain ⟨h3, _, _, _⟩ := traces_of_orderOf_eq_three (Finset.mem_filter.mp hg).2; exact h3)
      linarith)
    (by
      rw [trace_fourierMat_uniformFinsetDist]
      change ((1 : ℝ) / class5.card) * ∑ g ∈ class5, (icosahedralConjRepSL2 g).val.trace = 1 / 2
      have := havg (fun g => (icosahedralConjRepSL2 g).val.trace) 3 (-1) 0 hs3'
        (by simp [Matrix.trace_one])
        (fun g hg => by
          obtain ⟨_, h3', _, _⟩ := traces_of_orderOf_eq_two (Finset.mem_filter.mp hg).2; exact h3')
        (fun g hg => by
          obtain ⟨_, h3', _, _⟩ := traces_of_orderOf_eq_three (Finset.mem_filter.mp hg).2
          exact h3')
      linarith)
    (by
      rw [trace_fourierMat_uniformFinsetDist]
      have := havg (fun g => (stdPermRep4OrthSL2 g).trace) 4 0 1 hs4
        (by simp [Matrix.trace_one])
        (fun g hg => by
          obtain ⟨_, _, h4, _⟩ := traces_of_orderOf_eq_two (Finset.mem_filter.mp hg).2; exact h4)
        (fun g hg => by
          obtain ⟨_, _, h4, _⟩ := traces_of_orderOf_eq_three (Finset.mem_filter.mp hg).2; exact h4)
      linarith)
    (by
      rw [trace_fourierMat_uniformFinsetDist]
      have := havg (fun g => (symTracelessRep5OrthSL2 g).trace) 5 1 (-1) hs5
        (by simp [Matrix.trace_one])
        (fun g hg => by
          obtain ⟨_, _, _, h5⟩ := traces_of_orderOf_eq_two (Finset.mem_filter.mp hg).2; exact h5)
        (fun g hg => by
          obtain ⟨_, _, _, h5⟩ := traces_of_orderOf_eq_three (Finset.mem_filter.mp hg).2; exact h5)
      linarith)
    (by rw [sum_sq_uniformFinsetDist hne, sum_uniformFinsetDist hne, card_class5]; norm_num)
  have h16 : ((1 / 2 : ℝ) / 3) = (1 / 6 : ℝ) := by norm_num
  simpa only [h16, zero_div, zero_smul] using h

private theorem frobNormSq_smul_one_pow {d : ℕ} (c : ℝ) (t : ℕ) :
    frobNormSq ((c • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ t) = (d : ℝ) * (c ^ 2) ^ t := by
  rw [smul_pow, one_pow]
  have h : frobNormSq ((c ^ t) • (1 : Matrix (Fin d) (Fin d) ℝ)) = (d : ℝ) * (c ^ t) ^ 2 := by
    simp only [frobNormSq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
  rw [h, pow_right_comm]

private theorem l2DistSq_convPow_of_scalar_fourier {μ : GF4.SL2 → ℝ}
    (hμ : ∑ x : GF4.SL2, μ x = 1) {c₃ c₃' c₄ c₅ : ℝ}
    (h3 : fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) μ =
      c₃ • 1)
    (h3' : fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) μ =
      c₃' • 1)
    (h4 : fourierMat stdPermRep4OrthSL2 μ = c₄ • 1)
    (h5 : fourierMat symTracelessRep5OrthSL2 μ = c₅ • 1) (t : ℕ) :
    60 * ∑ x : GF4.SL2, (convPow μ t x - 1 / 60) ^ 2 =
      9 * (c₃ ^ 2) ^ t + 9 * (c₃' ^ 2) ^ t + 16 * (c₄ ^ 2) ^ t + 25 * (c₅ ^ 2) ^ t := by
  rw [diaconisShahshahani_sl2GF4 hμ t, h3, h3', h4, h5,
    frobNormSq_smul_one_pow, frobNormSq_smul_one_pow, frobNormSq_smul_one_pow,
    frobNormSq_smul_one_pow]
  norm_num
  ring

/-- **Exact `L²` mixing formula for the `class2A` (involution) random walk on `SL₂(𝔽₄)`:**
for every `1 ≤ t`, `60 * ∑ x, (μ^{*t}(x) - 1/60)² = 18 * (1/9)^t + 25 * (1/25)^t`. -/
theorem l2DistSq_convPow_class2A {t : ℕ} (ht : 1 ≤ t) :
    60 * ∑ x : GF4.SL2, (convPow (uniformFinsetDist class2A) t x - 1 / 60) ^ 2 =
      18 * (1 / 9 : ℝ) ^ t + 25 * (1 / 25 : ℝ) ^ t := by
  obtain ⟨h3, h3', h4, h5⟩ := fourierMat_uniformFinsetDist_class2A
  have hne : class2A.Nonempty := Finset.card_pos.mp (by rw [card_class2A]; omega)
  have h := l2DistSq_convPow_of_scalar_fourier (sum_uniformFinsetDist hne)
    h3 h3' (h4.trans (zero_smul ℝ 1).symm) h5 t
  have h0 : ((0 : ℝ) ^ 2) ^ t = 0 := by
    rw [zero_pow (by decide : 2 ≠ 0), zero_pow (by omega : t ≠ 0)]
  have hc3 : ((-1 / 3 : ℝ) ^ 2) = 1 / 9 := by norm_num
  have hc5 : ((1 / 5 : ℝ) ^ 2) = 1 / 25 := by norm_num
  rw [h, h0, hc3, hc5]
  ring

/-- **Exact `L²` mixing formula for the `class3A` (3-cycle) random walk on `SL₂(𝔽₄)`:**
for every `1 ≤ t`, `60 * ∑ x, (μ^{*t}(x) - 1/60)² = 16 * (1/16)^t + 25 * (1/25)^t`. -/
theorem l2DistSq_convPow_class3A {t : ℕ} (ht : 1 ≤ t) :
    60 * ∑ x : GF4.SL2, (convPow (uniformFinsetDist class3A) t x - 1 / 60) ^ 2 =
      16 * (1 / 16 : ℝ) ^ t + 25 * (1 / 25 : ℝ) ^ t := by
  obtain ⟨h3, h3', h4, h5⟩ := fourierMat_uniformFinsetDist_class3A
  have hne : class3A.Nonempty := Finset.card_pos.mp (by rw [card_class3A]; omega)
  have h := l2DistSq_convPow_of_scalar_fourier (sum_uniformFinsetDist hne)
    (h3.trans (zero_smul ℝ 1).symm) (h3'.trans (zero_smul ℝ 1).symm) h4 h5 t
  have h0 : ((0 : ℝ) ^ 2) ^ t = 0 := by
    rw [zero_pow (by decide : 2 ≠ 0), zero_pow (by omega : t ≠ 0)]
  have hc4 : ((1 / 4 : ℝ) ^ 2) = 1 / 16 := by norm_num
  have hc5 : ((-1 / 5 : ℝ) ^ 2) = 1 / 25 := by norm_num
  rw [h, h0, hc4, hc5]
  ring

/-- **Exact `L²` mixing formula for the `class5` (`5A ∪ 5B`) random walk on `SL₂(𝔽₄)`:**
for every `1 ≤ t`, `60 * ∑ x, (μ^{*t}(x) - 1/60)² = 18 * (1/36)^t + 16 * (1/16)^t`. -/
theorem l2DistSq_convPow_class5 {t : ℕ} (ht : 1 ≤ t) :
    60 * ∑ x : GF4.SL2, (convPow (uniformFinsetDist class5) t x - 1 / 60) ^ 2 =
      18 * (1 / 36 : ℝ) ^ t + 16 * (1 / 16 : ℝ) ^ t := by
  obtain ⟨h3, h3', h4, h5⟩ := fourierMat_uniformFinsetDist_class5
  have hne : class5.Nonempty := Finset.card_pos.mp (by rw [card_class5]; omega)
  have h := l2DistSq_convPow_of_scalar_fourier (sum_uniformFinsetDist hne)
    h3 h3' h4 (h5.trans (zero_smul ℝ 1).symm) t
  have h0 : ((0 : ℝ) ^ 2) ^ t = 0 := by
    rw [zero_pow (by decide : 2 ≠ 0), zero_pow (by omega : t ≠ 0)]
  have hc3 : ((1 / 6 : ℝ) ^ 2) = 1 / 36 := by norm_num
  have hc4 : ((-1 / 4 : ℝ) ^ 2) = 1 / 16 := by norm_num
  rw [h, h0, hc3, hc4]
  ring

private theorem l1_sub_uniform_lt_half_of_l2_lt_quarter {p : GF4.SL2 → ℝ}
    (hl2 : 60 * ∑ x : GF4.SL2, (p x - 1 / 60) ^ 2 < 1 / 4) :
    ∑ x : GF4.SL2, |p x - 1 / 60| < 1 / 2 := by
  have hcs : (∑ x : GF4.SL2, |p x - 1 / 60|) ^ 2 ≤
      60 * ∑ x : GF4.SL2, (p x - 1 / 60) ^ 2 := by
    simpa only [card_SL2, Nat.cast_ofNat] using l1_sub_uniform_sq_le p
  nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset GF4.SL2))
    fun x _ => abs_nonneg (p x - 1 / 60)]

/-- **Rapid `L¹` mixing of the `class2A` walk at `t = 3` via the `L²` Cauchy–Schwarz bound:**
`‖μ^{*3} - U‖₁ < 1/2` (total variation distance `< 1/4`, since
`18/729 + 25/15625 = 1331/50625 < 1/4`). The step count `t = 3` is tight for the `L²`
Cauchy–Schwarz threshold `60 * L² < 1/4` (at `t = 2`, `60 * L² = 59/225 > 1/4`), not for the true
`L¹ < 1/2` / `TV < 1/4` mixing time (already `L¹ = 11/30 < 1/2`, `TV = 11/60 < 1/4` at `t = 2`,
not proved here). -/
theorem l1Dist_convPow_class2A_three_lt_half :
    ∑ x : GF4.SL2, |convPow (uniformFinsetDist class2A) 3 x - 1 / 60| < 1 / 2 := by
  refine l1_sub_uniform_lt_half_of_l2_lt_quarter ?_
  rw [l2DistSq_convPow_class2A (by omega : 1 ≤ 3)]
  norm_num

/-- **Rapid `L¹` mixing of the `class3A` walk at `t = 2`:** `‖μ^{*2} - U‖₁ < 1/2`
(total variation distance `< 1/4`, since `16/256 + 25/625 = 41/400 < 1/4`). -/
theorem l1Dist_convPow_class3A_two_lt_half :
    ∑ x : GF4.SL2, |convPow (uniformFinsetDist class3A) 2 x - 1 / 60| < 1 / 2 := by
  refine l1_sub_uniform_lt_half_of_l2_lt_quarter ?_
  rw [l2DistSq_convPow_class3A (by omega : 1 ≤ 2)]
  norm_num

/-- **Rapid `L¹` mixing of the `class5` (`5A ∪ 5B`) walk at `t = 2`:** `‖μ^{*2} - U‖₁ < 1/2`
(total variation distance `< 1/4`, since `18/1296 + 16/256 = 11/144 < 1/4`). -/
theorem l1Dist_convPow_class5_two_lt_half :
    ∑ x : GF4.SL2, |convPow (uniformFinsetDist class5) 2 x - 1 / 60| < 1 / 2 := by
  refine l1_sub_uniform_lt_half_of_l2_lt_quarter ?_
  rw [l2DistSq_convPow_class5 (by omega : 1 ≤ 2)]
  norm_num

/-! ### Section 3: Quantitative product-set expansion from centered Gowers mixing -/

private theorem mul_card_expansion_of_le {A B : Finset GF4.SL2} {a b : ℕ}
    (ha : a ≤ A.card) (hb : b ≤ B.card) :
    180 * a * b ≤ (A * B).card * (3 * a * b + (60 - a) * (60 - b)) := by
  have hdisj : ∀ x ∈ A, ∀ y ∈ B, x * y ∉ (A * B)ᶜ := fun x hx y hy hmem =>
    (Finset.mem_compl.mp hmem) (Finset.mul_mem_mul hx hy)
  have hgow := card_mul_le_of_disjoint_mul_sl2GF4 A B (A * B)ᶜ hdisj
  have hcompl : (A * B)ᶜ.card = 60 - (A * B).card := by
    rw [Finset.card_compl, card_SL2]
  have hABle : (A * B).card ≤ 60 := (Finset.card_le_univ (A * B)).trans_eq card_SL2
  rw [hcompl, Nat.sub_sub_self hABle] at hgow
  have hlhs : 3 * a * b * (60 - (A * B).card) ≤
      3 * A.card * B.card * (60 - (A * B).card) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha) hb)
  have hrhs : (60 - A.card) * (60 - B.card) * (A * B).card ≤
      (60 - a) * (60 - b) * (A * B).card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le_sub_left ha 60) (Nat.sub_le_sub_left hb 60))
  have hmid : 3 * a * b * (60 - (A * B).card) ≤ (60 - a) * (60 - b) * (A * B).card :=
    hlhs.trans (hgow.trans hrhs)
  have hadd := Nat.add_le_add_right hmid (3 * a * b * (A * B).card)
  have hL : 3 * a * b * (60 - (A * B).card) + 3 * a * b * (A * B).card = 180 * a * b := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hABle]
    ring
  have hR : (60 - a) * (60 - b) * (A * B).card + 3 * a * b * (A * B).card =
      (A * B).card * (3 * a * b + (60 - a) * (60 - b)) := by ring
  rwa [hL, hR] at hadd

/-- **Quantitative product-set expansion on `SL₂(𝔽₄)`:** for all `A, B : Finset GF4.SL2`,
`180 * #A * #B ≤ #(A * B) * (3 * #A * #B + (60 - #A) * (60 - #B))`. -/
theorem mul_card_expansion_sl2GF4 (A B : Finset GF4.SL2) :
    180 * A.card * B.card ≤
      (A * B).card * (3 * A.card * B.card + (60 - A.card) * (60 - B.card)) :=
  mul_card_expansion_of_le le_rfl le_rfl

/-- Every pair of subsets of `SL₂(𝔽₄)` of cardinality at least `20` expands to a product set of
cardinality at least `26`. This is the tight integer consequence of the centered-Gowers inequality
`mul_card_expansion_sl2GF4` (`72000 / 2800 = 180 / 7`, `25 * 2800 < 72000 ≤ 26 * 2800`), not the
exact minimum product-set size in `SL₂(𝔽₄) ≅ A₅`. -/
theorem twentySix_le_card_mul_of_twenty_le_sl2GF4 {A B : Finset GF4.SL2}
    (hA : 20 ≤ A.card) (hB : 20 ≤ B.card) :
    26 ≤ (A * B).card := by
  have h := mul_card_expansion_of_le hA hB
  omega

/-- Every pair of half-sized subsets of `SL₂(𝔽₄)` (`#A, #B ≥ 30`) expands to cover at least `45`
elements (`75%` of the group). This is the tight integer consequence of the centered-Gowers
inequality `mul_card_expansion_sl2GF4` (`162000 = 45 * 3600`), not the exact minimum product-set
size in `SL₂(𝔽₄) ≅ A₅` (which is `50`, not proved here). -/
theorem fortyFive_le_card_mul_of_thirty_le_sl2GF4 {A B : Finset GF4.SL2}
    (hA : 30 ≤ A.card) (hB : 30 ≤ B.card) :
    45 ≤ (A * B).card := by
  have h := mul_card_expansion_of_le hA hB
  omega

end GF4

end Cslib
