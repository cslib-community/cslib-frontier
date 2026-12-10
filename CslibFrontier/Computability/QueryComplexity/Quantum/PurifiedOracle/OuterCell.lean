/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Basic

/-!
# The outer-cell bound for the purified random oracle

A score `Γ` on tables, with `0 ≤ Γ ≤ 1`, is tested on a vector `ξ` of the purified oracle's space:
its weight is `∑ T, Γ T ‖ξ(·, T)‖²`, the squared norm of `√Γ ξ`. Suppose that `ξ` passes the test
`E z` at a target address `z`, and that it is `k`-occupied, `∑ x, ‖R x ξ‖² ≤ k ‖ξ‖²`. Suppose
also that the value `y` of the register `z` selects an *outer cell* `c y ≠ z`, injectively in `y`,
and that re-sampling the outer cell makes the score small on average:
`𝔼_v Γ (T[c (T z) ↦ v]) ≤ ε` for every table `T` (H2). Then
`∑ T, Γ T ‖ξ(·, T)‖² ≤ (√ε + √(k / κ))² ‖ξ‖²` for every `κ ≤ |V z|`.

The proof splits `ξ`, on the slice where the register `z` holds `y`, into the part `E (c y)` that
passes the test at the outer cell and the part `R (c y)` that fails it, and uses the triangle
inequality of the seminorm `‖√Γ ·‖`:

* the passing part does not depend on its outer cell, so its weight is at most `ε` times its
  squared norm, by (H2);
* the failing part has squared norm `|V z|⁻¹ ∑ y, ‖R (c y) ξ‖² ≤ (k / |V z|) ‖ξ‖²`, because a
  vector that passes `E z` spreads its mass evenly over the values of the register `z`
  (`norm_sq_valueProj_of_E_apply_eq`).

## Main results

* `Cslib.Quantum.PurifiedOracle.sum_sum_update`: summing `H T[x ↦ v]` over `T` and `v` counts
  every table `|V x|` times.
* `Cslib.Quantum.PurifiedOracle.slice_update_of_E_apply_eq`: a vector that passes `E x` does not
  depend on the register `x`.
* `Cslib.Quantum.PurifiedOracle.norm_sq_valueProj_of_E_apply_eq`: such a vector has a `|V x|⁻¹`
  share of its squared norm on every value of the register `x`.
* `Cslib.Quantum.PurifiedOracle.sqrt_sum_mul_norm_sq_slice_add_le`,
  `Cslib.Quantum.PurifiedOracle.sum_mul_norm_sq_slice_le_norm_sq`: the weighted seminorm satisfies
  the triangle inequality, and is at most the norm for a weight at most `1`.
* `Cslib.Quantum.PurifiedOracle.sum_mul_norm_sq_slice_le_of_outerCell`: the outer-cell bound.
* `Cslib.Quantum.PurifiedOracle.norm_sq_scoreOp_le_of_outerCell`: the same, as `‖√Γ ξ‖²`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
-/

public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix Finset Function TableRegister

variable {X : Type*} {V : X → Type*} {D : Type*}

/-- `a ≤ √b · c` from `a² ≤ b c²`, for `a, c ≥ 0`. -/
private theorem le_sqrt_mul_of_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : a ^ 2 ≤ b * c ^ 2) : a ≤ √b * c := by
  calc a = √(a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ √(b * c ^ 2) := Real.sqrt_le_sqrt h
    _ = √b * c := by rw [Real.sqrt_mul' b (sq_nonneg c), Real.sqrt_sq hc]

variable [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)]

/-! ### Averaging over one register -/

/-- **Averaging over one register.** Summing `H T[x ↦ v]` over every table `T` and value `v`
counts each table `|V x|` times. -/
theorem sum_sum_update {M : Type*} [AddCommMonoid M] (x : X) (H : Table V → M) :
    ∑ T, ∑ v : V x, H (update T x v) = Fintype.card (V x) • ∑ T, H T := by
  have hΦ : Involutive fun p : Table V × V x => (update p.1 x p.2, p.1 x) := by
    rintro ⟨T, v⟩
    simp
  calc ∑ T, ∑ v : V x, H (update T x v)
      = ∑ p : Table V × V x, H (hΦ.toPerm _ p).1 := by
        rw [Fintype.sum_prod_type]
        rfl
    _ = ∑ p : Table V × V x, H p.1 := Equiv.sum_comp (hΦ.toPerm _) fun p => H p.1
    _ = Fintype.card (V x) • ∑ T, H T := by
        rw [Fintype.sum_prod_type, Finset.smul_sum]
        simp

/-- `sum_sum_update` as an average: `∑ T, H T = |V x|⁻¹ ∑ T, ∑ v, H T[x ↦ v]`. -/
theorem sum_eq_inv_card_mul_sum_sum_update (x : X) [Nonempty (V x)] (H : Table V → ℝ) :
    ∑ T, H T = (Fintype.card (V x) : ℝ)⁻¹ * ∑ T, ∑ v : V x, H (update T x v) := by
  have hcard : (Fintype.card (V x) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_sum_update, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]

/-! ### The weighted seminorm -/

section Seminorm

variable [Fintype D]

/-- **The triangle inequality of the weighted seminorm** `φ ↦ √(∑ T, Γ T ‖φ(·, T)‖²)`, for a
nonnegative weight; it is `‖√Γ φ‖` (`norm_sq_scoreOp`). -/
theorem sqrt_sum_mul_norm_sq_slice_add_le {Γ : Table V → ℝ} (hΓ : ∀ T, 0 ≤ Γ T)
    (φ ψ : EuclideanSpace ℂ (D × Table V)) :
    √(∑ T, Γ T * ‖slice (φ + ψ) T‖ ^ 2) ≤
      √(∑ T, Γ T * ‖slice φ T‖ ^ 2) + √(∑ T, Γ T * ‖slice ψ T‖ ^ 2) := by
  classical
  rw [← norm_sq_scoreOp Γ hΓ, ← norm_sq_scoreOp Γ hΓ, ← norm_sq_scoreOp Γ hΓ,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    map_add]
  exact norm_add_le _ _

/-- For a weight at most `1`, the weighted seminorm is at most the norm. -/
theorem sum_mul_norm_sq_slice_le_norm_sq {Γ : Table V → ℝ} (hΓ : ∀ T, Γ T ≤ 1)
    (φ : EuclideanSpace ℂ (D × Table V)) :
    ∑ T, Γ T * ‖slice φ T‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  rw [norm_sq_eq_sum_slice]
  exact Finset.sum_le_sum fun T _ => mul_le_of_le_one_left (sq_nonneg _) (hΓ T)

end Seminorm

variable [∀ x, DecidableEq (V x)]

/-- Splitting a sum over tables by the value of the register `z`. -/
private theorem sum_eq_sum_sum_ite {M : Type*} [AddCommMonoid M] (z : X)
    (F : V z → Table V → M) :
    ∑ T, F (T z) T = ∑ y, ∑ T, if T z = y then F y T else 0 := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable [Fintype D] [DecidableEq D]

/-- The squared norm of a value slice of the register `z`. -/
theorem norm_sq_valueProj_apply (z : X) (y : V z) (u : EuclideanSpace ℂ (D × Table V)) :
    ‖(valueProj z y).toEuclideanLin u‖ ^ 2 = ∑ T, if T z = y then ‖slice u T‖ ^ 2 else 0 := by
  rw [norm_sq_eq_sum_slice]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [slice_valueProj]
  split_ifs <;> simp

/-- The value slices of one register split the squared norm. -/
theorem sum_norm_sq_valueProj (z : X) (u : EuclideanSpace ℂ (D × Table V)) :
    ∑ y, ‖(valueProj z y).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [norm_sq_valueProj_apply]
  rw [← sum_eq_sum_sum_ite z fun _ T => ‖slice u T‖ ^ 2, norm_sq_eq_sum_slice]

/-- **A vector that passes the test `E x` does not depend on the register `x`.** -/
theorem slice_update_of_E_apply_eq {x : X} {u : EuclideanSpace ℂ (D × Table V)}
    (hu : (E V D x).toEuclideanLin u = u) (T : Table V) (v : V x) :
    slice u (update T x v) = slice u T := by
  ext d
  rw [slice_apply, slice_apply, ← hu, E_toEuclideanLin_apply, E_toEuclideanLin_apply]
  simp only [update_idem]

variable [∀ x, Nonempty (V x)]

/-- **The uniform slices.** A vector that passes the test `E x` has a `|V x|⁻¹` share of its
squared norm on every value of the register `x`. -/
theorem norm_sq_valueProj_of_E_apply_eq {x : X} {u : EuclideanSpace ℂ (D × Table V)}
    (hu : (E V D x).toEuclideanLin u = u) (y : V x) :
    ‖(valueProj x y).toEuclideanLin u‖ ^ 2 = (Fintype.card (V x) : ℝ)⁻¹ * ‖u‖ ^ 2 := by
  rw [norm_sq_valueProj_apply, sum_eq_inv_card_mul_sum_sum_update x]
  simp only [update_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    slice_update_of_E_apply_eq hu]
  rw [← norm_sq_eq_sum_slice]

/-! ### The outer cell -/

section OuterCell

variable {z : X} {c : V z → X}

omit [∀ x, Nonempty (V x)] in
/-- The slice at `T` of `∑ y, M y (P_y ξ)` is that of `M (T z) ξ`, when `M y` commutes with the
value projector `P_y` of the register `z`. -/
private theorem slice_sum_valueProj (M : V z → Matrix (D × Table V) (D × Table V) ℂ)
    (hM : ∀ y, Commute (M y) (valueProj z y)) (ξ : EuclideanSpace ℂ (D × Table V))
    (T : Table V) :
    slice (∑ y, (M y).toEuclideanLin ((valueProj z y).toEuclideanLin ξ)) T =
      slice ((M (T z)).toEuclideanLin ξ) T := by
  simp only [toEuclideanLin_comm_apply (hM _)]
  ext d
  simp only [slice_apply, WithLp.ofLp_sum, Finset.sum_apply, valueProj_toEuclideanLin_apply]
  rw [Finset.sum_ite_eq]
  simp

omit [∀ x, Nonempty (V x)] in
/-- The pieces `M y (P_y ξ)` are orthogonal. -/
private theorem norm_sq_sum_valueProj (M : V z → Matrix (D × Table V) (D × Table V) ℂ)
    (hM : ∀ y, Commute (M y) (valueProj z y)) (ξ : EuclideanSpace ℂ (D × Table V)) :
    ‖∑ y, (M y).toEuclideanLin ((valueProj z y).toEuclideanLin ξ)‖ ^ 2 =
      ∑ y, ‖(valueProj z y).toEuclideanLin ((M y).toEuclideanLin ξ)‖ ^ 2 := by
  rw [norm_sq_eq_sum_slice]
  simp only [slice_sum_valueProj M hM, norm_sq_valueProj_apply]
  exact sum_eq_sum_sum_ite z fun y T => ‖slice ((M y).toEuclideanLin ξ) T‖ ^ 2

omit [∀ x, Nonempty (V x)] in
/-- The split `ξ = η + ρ`, with `η = ∑ y, E (c y) (P_y ξ)` and `ρ = ∑ y, R (c y) (P_y ξ)`. -/
private theorem split_eq (c : V z → X) (ξ : EuclideanSpace ℂ (D × Table V)) :
    ∑ y, (E V D (c y)).toEuclideanLin ((valueProj z y).toEuclideanLin ξ) +
      ∑ y, (R V D (c y)).toEuclideanLin ((valueProj z y).toEuclideanLin ξ) = ξ := by
  rw [← Finset.sum_add_distrib]
  simp only [← LinearMap.add_apply, ← map_add, E_add_R, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [← LinearMap.sum_apply, ← map_sum, sum_valueProj, Matrix.toLpLin_one, LinearMap.id_apply]

/-- **The failing part** `ρ = ∑ y, R (c y) (P_y ξ)` has squared norm at most `(k / κ) ‖ξ‖²`. -/
private theorem norm_sq_rho_le (hc_inj : Injective c) (hc : ∀ y, c y ≠ z) {κ k : ℝ}
    (hκ : 0 < κ) (hκV : κ ≤ Fintype.card (V z)) {ξ : EuclideanSpace ℂ (D × Table V)}
    (hE : (E V D z).toEuclideanLin ξ = ξ)
    (hN : ∑ x, ‖(R V D x).toEuclideanLin ξ‖ ^ 2 ≤ k * ‖ξ‖ ^ 2) :
    ‖∑ y, (R V D (c y)).toEuclideanLin ((valueProj z y).toEuclideanLin ξ)‖ ^ 2 ≤
      k / κ * ‖ξ‖ ^ 2 := by
  rw [norm_sq_sum_valueProj _ fun y => R_commute_valueProj (hc y) y]
  have hpass : ∀ y, (E V D z).toEuclideanLin ((R V D (c y)).toEuclideanLin ξ) =
      (R V D (c y)).toEuclideanLin ξ := fun y => by
    rw [toEuclideanLin_comm_apply (E_commute_R (hc y).symm), hE]
  simp only [fun y => norm_sq_valueProj_of_E_apply_eq (hpass y) y, ← Finset.mul_sum]
  have hsub : ∑ y, ‖(R V D (c y)).toEuclideanLin ξ‖ ^ 2 ≤
      ∑ x, ‖(R V D x).toEuclideanLin ξ‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun x => ‖(R V D x).toEuclideanLin ξ‖ ^ 2)
      fun a _ b _ h => hc_inj h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _
  have hk : 0 ≤ k * ‖ξ‖ ^ 2 :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hN
  have hinv : (Fintype.card (V z) : ℝ)⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ hκV
  calc (Fintype.card (V z) : ℝ)⁻¹ * ∑ y, ‖(R V D (c y)).toEuclideanLin ξ‖ ^ 2
      ≤ (Fintype.card (V z) : ℝ)⁻¹ * (k * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hsub.trans hN) (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ κ⁻¹ * (k * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_right hinv hk
    _ = k / κ * ‖ξ‖ ^ 2 := by ring

/-- **The passing part** `η = ∑ y, E (c y) (P_y ξ)` has squared norm at most `‖ξ‖²`. -/
private theorem norm_sq_eta_le (hc : ∀ y, c y ≠ z) (ξ : EuclideanSpace ℂ (D × Table V)) :
    ‖∑ y, (E V D (c y)).toEuclideanLin ((valueProj z y).toEuclideanLin ξ)‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  rw [norm_sq_sum_valueProj _ fun y => E_commute_valueProj (hc y) y, ← sum_norm_sq_valueProj z ξ]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← toEuclideanLin_comm_apply (E_commute_valueProj (hc y) y)]
  exact norm_sq_E_apply_le _ _

/-- **The passing part has weight at most `ε` times its squared norm**, by (H2): its slice at `T`
does not depend on the outer cell `c (T z)`. -/
private theorem sum_mul_norm_sq_slice_eta_le (hc : ∀ y, c y ≠ z) {Γ : Table V → ℝ} {ε : ℝ}
    (hH2 : ∀ T, (Fintype.card (V (c (T z))) : ℝ)⁻¹ *
      ∑ v : V (c (T z)), Γ (update T (c (T z)) v) ≤ ε)
    (ξ : EuclideanSpace ℂ (D × Table V)) :
    ∑ T, Γ T * ‖slice (∑ y, (E V D (c y)).toEuclideanLin ((valueProj z y).toEuclideanLin ξ)) T‖ ^ 2
      ≤ ε * ‖∑ y, (E V D (c y)).toEuclideanLin ((valueProj z y).toEuclideanLin ξ)‖ ^ 2 := by
  have hM : ∀ y, Commute (E V D (c y)) (valueProj z y) := fun y => E_commute_valueProj (hc y) y
  have hH2' : ∀ y T, T z = y → (Fintype.card (V (c y)) : ℝ)⁻¹ *
      ∑ v : V (c y), Γ (update T (c y) v) ≤ ε := by
    rintro y T rfl
    exact hH2 T
  have hinv : ∀ y T (v : V (c y)), slice ((E V D (c y)).toEuclideanLin ξ) (update T (c y) v) =
      slice ((E V D (c y)).toEuclideanLin ξ) T := fun y =>
    slice_update_of_E_apply_eq (by rw [← toEuclideanLin_mul_apply, E_mul_self])
  rw [norm_sq_eq_sum_slice, Finset.mul_sum]
  simp only [slice_sum_valueProj _ hM]
  rw [sum_eq_sum_sum_ite z fun y T => Γ T * ‖slice ((E V D (c y)).toEuclideanLin ξ) T‖ ^ 2,
    sum_eq_sum_sum_ite z fun y T => ε * ‖slice ((E V D (c y)).toEuclideanLin ξ) T‖ ^ 2]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [sum_eq_inv_card_mul_sum_sum_update (c y), Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  simp only [update_of_ne (hc y).symm, hinv]
  split_ifs with h
  · rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hH2' y T h) (sq_nonneg _)
  · simp

variable {Γ : Table V → ℝ} {ε κ k : ℝ}

/-- **The outer-cell bound.** Let `ξ` pass the test `E z` and be `k`-occupied,
`∑ x, ‖R x ξ‖² ≤ k ‖ξ‖²`. Let the outer cell `c y ≠ z` be injective in the value `y` of the
register `z`, and let the score `0 ≤ Γ ≤ 1` be at most `ε` on average over the outer cell of every
table (H2). Then `∑ T, Γ T ‖ξ(·, T)‖² ≤ (√ε + √(k / κ))² ‖ξ‖²` for `0 < κ ≤ |V z|`. -/
theorem sum_mul_norm_sq_slice_le_of_outerCell (hc_inj : Injective c) (hc : ∀ y, c y ≠ z)
    (hΓ0 : ∀ T, 0 ≤ Γ T) (hΓ1 : ∀ T, Γ T ≤ 1) (hκ : 0 < κ) (hκV : κ ≤ Fintype.card (V z))
    (hH2 : ∀ T, (Fintype.card (V (c (T z))) : ℝ)⁻¹ *
      ∑ v : V (c (T z)), Γ (update T (c (T z)) v) ≤ ε)
    {ξ : EuclideanSpace ℂ (D × Table V)} (hE : (E V D z).toEuclideanLin ξ = ξ)
    (hN : ∑ x, ‖(R V D x).toEuclideanLin ξ‖ ^ 2 ≤ k * ‖ξ‖ ^ 2) :
    ∑ T, Γ T * ‖slice ξ T‖ ^ 2 ≤ (√ε + √(k / κ)) ^ 2 * ‖ξ‖ ^ 2 := by
  set η := ∑ y, (E V D (c y)).toEuclideanLin ((valueProj z y).toEuclideanLin ξ)
  set ρ := ∑ y, (R V D (c y)).toEuclideanLin ((valueProj z y).toEuclideanLin ξ)
  have hsum_nonneg : ∀ φ : EuclideanSpace ℂ (D × Table V), 0 ≤ ∑ T, Γ T * ‖slice φ T‖ ^ 2 :=
    fun φ => Finset.sum_nonneg fun T _ => mul_nonneg (hΓ0 T) (sq_nonneg _)
  -- the passing part: `s(η) ≤ √ε ‖ξ‖`
  have hη : √(∑ T, Γ T * ‖slice η T‖ ^ 2) ≤ √ε * ‖ξ‖ := by
    have hε : 0 ≤ ε := by
      obtain ⟨T⟩ : Nonempty (Table V) := inferInstance
      exact (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun v _ => hΓ0 _)).trans (hH2 T)
    refine le_sqrt_mul_of_sq_le (Real.sqrt_nonneg _) (norm_nonneg _) ?_
    rw [Real.sq_sqrt (hsum_nonneg η)]
    exact (sum_mul_norm_sq_slice_eta_le hc hH2 ξ).trans
      (mul_le_mul_of_nonneg_left (norm_sq_eta_le hc ξ) hε)
  -- the failing part: `s(ρ) ≤ ‖ρ‖ ≤ √(k / κ) ‖ξ‖`
  have hρ : √(∑ T, Γ T * ‖slice ρ T‖ ^ 2) ≤ √(k / κ) * ‖ξ‖ := by
    refine le_sqrt_mul_of_sq_le (Real.sqrt_nonneg _) (norm_nonneg _) ?_
    rw [Real.sq_sqrt (hsum_nonneg ρ)]
    exact (sum_mul_norm_sq_slice_le_norm_sq hΓ1 ρ).trans
      (norm_sq_rho_le hc_inj hc hκ hκV hE hN)
  -- the triangle inequality
  have hsplit : η + ρ = ξ := split_eq c ξ
  have htri := sqrt_sum_mul_norm_sq_slice_add_le hΓ0 η ρ
  rw [hsplit] at htri
  have hs : √(∑ T, Γ T * ‖slice ξ T‖ ^ 2) ≤ (√ε + √(k / κ)) * ‖ξ‖ := by
    linarith
  calc ∑ T, Γ T * ‖slice ξ T‖ ^ 2 = √(∑ T, Γ T * ‖slice ξ T‖ ^ 2) ^ 2 :=
        (Real.sq_sqrt (hsum_nonneg ξ)).symm
    _ ≤ ((√ε + √(k / κ)) * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    _ = (√ε + √(k / κ)) ^ 2 * ‖ξ‖ ^ 2 := mul_pow _ _ _

/-- **The outer-cell bound, score form**: `‖√Γ ξ‖² ≤ (√ε + √(k / κ))² ‖ξ‖²`. -/
theorem norm_sq_scoreOp_le_of_outerCell (hc_inj : Injective c) (hc : ∀ y, c y ≠ z)
    (hΓ0 : ∀ T, 0 ≤ Γ T) (hΓ1 : ∀ T, Γ T ≤ 1) (hκ : 0 < κ) (hκV : κ ≤ Fintype.card (V z))
    (hH2 : ∀ T, (Fintype.card (V (c (T z))) : ℝ)⁻¹ *
      ∑ v : V (c (T z)), Γ (update T (c (T z)) v) ≤ ε)
    {ξ : EuclideanSpace ℂ (D × Table V)} (hE : (E V D z).toEuclideanLin ξ = ξ)
    (hN : ∑ x, ‖(R V D x).toEuclideanLin ξ‖ ^ 2 ≤ k * ‖ξ‖ ^ 2) :
    ‖(scoreOp Γ).toEuclideanLin ξ‖ ^ 2 ≤ (√ε + √(k / κ)) ^ 2 * ‖ξ‖ ^ 2 := by
  rw [norm_sq_scoreOp Γ hΓ0]
  exact sum_mul_norm_sq_slice_le_of_outerCell hc_inj hc hΓ0 hΓ1 hκ hκV hH2 hE hN

end OuterCell

end Cslib.Quantum.PurifiedOracle
