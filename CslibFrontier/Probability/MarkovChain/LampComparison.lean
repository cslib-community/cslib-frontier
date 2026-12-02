/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Exchange
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Comparing a demand refresh of lamps with physical moves

The comparison (5.3) in the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1], with finite
weights. A *reservoir* of `r` cells holds states of a finite chain with stationary weights `π`, a
physical kernel `P` and an exchangeable demand kernel `D` with `E_D ≤ β E_P` for every placement
in a complete CAT(0) space `Y`. An array of `m` lamps holds values in a finite additive group `A`,
and a hash `b` of the reservoir gives every value probability at least `1/(4q)` after a demand move
of all cells from every start in a set `B`.

The *physical* moves advance one reservoir cell by `P`, or add `b` of the reservoir to one lamp; the
*demand* move refreshes all lamps uniformly at the starts in `B`. For every placement `F` of the
reservoirs and lamps in `Y`, the demand energy is at most `60 r m β` times the physical energy
(`Cslib.LampComparison.demand_le`).

The proof is the paper's. Exchanging the lamps one at a time
(`Cslib.CAT0.expect_dist_sq_le_sum_expect_update`) reduces the refresh to `m` single-lamp refreshes.
At a start in `B` the uniform increment is dominated by four times the hash of a demand move of the
reservoir, which splits the refresh into three legs: a demand move of all cells (exchanged one cell
at a time, `Cslib.CAT0.sum_mul_dist_sq_le_sum_exchange`, and compared with `P` in each cell), one
physical lamp addition, and the reverse demand move, which has the same mean square by
exchangeability.

## Main results

* `Cslib.LampComparison.demand_le`: the comparison.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.LampComparison

/-! ### Marginalizing a product of row weights -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [Fintype V]

/-- Summing a product of row weights over all coordinates but `r` leaves the row sums of the other
coordinates: for weights `W` with row sums `ρ`,
`∑_{v'} ∏_i W(v_i, v'_i) g(v'_r) = (∏_{i ≠ r} ρ(v_i)) ∑_b W(v_r, b) g(b)`. -/
theorem sum_prod_mul_eq (W : V → V → ℝ) (ρ : V → ℝ) (hW : ∀ a, ∑ b, W a b = ρ a) (v : ι → V)
    (r : ι) (g : V → ℝ) :
    ∑ v' : ι → V, (∏ i, W (v i) (v' i)) * g (v' r) =
      (∏ i ∈ univ.erase r, ρ (v i)) * ∑ b, W (v r) b * g b := by
  have h : ∀ v' : ι → V, (∏ i, W (v i) (v' i)) * g (v' r) =
      ∏ i, (if i = r then W (v i) (v' i) * g (v' i) else W (v i) (v' i)) := by
    intro v'
    rw [← mul_prod_erase univ _ (mem_univ r), ← mul_prod_erase univ
      (fun i => if i = r then W (v i) (v' i) * g (v' i) else W (v i) (v' i)) (mem_univ r),
      ite_eq_left rfl]
    rw [prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)]
    ring
  simp only [h]
  rw [← Fintype.prod_sum (fun i b => if i = r then W (v i) b * g b else W (v i) b)]
  rw [← mul_prod_erase univ _ (mem_univ r)]
  simp only [↓reduceIte]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp only [ite_eq_right (ne_of_mem_erase hi)]
  exact hW _

/-- The full sum of a product of row weights is the product of the row sums. -/
theorem sum_prod_eq (W : V → V → ℝ) (ρ : V → ℝ) (hW : ∀ a, ∑ b, W a b = ρ a) (v : ι → V) :
    ∑ v' : ι → V, ∏ i, W (v i) (v' i) = ∏ i, ρ (v i) := by
  rw [← Fintype.prod_sum (fun i b => W (v i) b)]
  exact prod_congr rfl fun i _ => hW _

/-- **Re-averaging one coordinate**: if `w` and `χ(·, a)` do not depend on coordinate `i`, then
`∑_u w(u) χ(u, u_i) = |V|⁻¹ ∑_u w(u) ∑_a χ(u, a)`. -/
theorem sum_mul_apply_eq (i : ι) (w : (ι → V) → ℝ) (χ : (ι → V) → V → ℝ)
    (hw : ∀ u a, w (Function.update u i a) = w u)
    (hχ : ∀ u a a', χ (Function.update u i a') a = χ u a) :
    ∑ u : ι → V, w u * χ u (u i) =
      (Fintype.card V : ℝ)⁻¹ * ∑ u : ι → V, w u * ∑ a, χ u a := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty (ι → V) := ⟨fun u => hV.false (u i)⟩
    simp
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  -- The bijection `(u, a) ↦ (update u i a, u i)`.
  let e : (ι → V) × V ≃ (ι → V) × V :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 : ∑ p : (ι → V) × V, w p.1 * χ p.1 p.2 = ∑ p : (ι → V) × V, w p.1 * χ p.1 (p.1 i) := by
    refine Fintype.sum_equiv e _ _ fun p => ?_
    simp [e, hw, hχ]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h1
  rw [h1, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  field_simp

/-! ### A demand move of the whole reservoir -/

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-- **A demand move of all cells is paid by physical moves of single cells**: if the demand pair
weights `π a D a b` are symmetric with row sums `π`, and `E_D ≤ β E_P` for every placement of a
single cell, then for every placement `f` of the reservoir the demand move of all cells costs at
most `β` times the sum over the cells of the physical move of that cell. -/
theorem reservoir_le (π : V → ℝ) (hπ0 : ∀ a, 0 ≤ π a) (P D : V → V → ℝ) (hD0 : ∀ a b, 0 ≤ D a b)
    (hD1 : ∀ a, ∑ b, D a b = 1) (hDsym : ∀ a b, π a * D a b = π b * D b a) {β : ℝ}
    (hcomp : ∀ g : V → Y, ∑ a, ∑ b, π a * D a b * dist (g a) (g b) ^ 2 ≤
      β * ∑ a, ∑ b, π a * P a b * dist (g a) (g b) ^ 2) (f : (ι → V) → Y) :
    ∑ u : ι → V, ∑ u' : ι → V, (∏ i, π (u i) * D (u i) (u' i)) * dist (f u) (f u') ^ 2 ≤
      β * ∑ i, ∑ u : ι → V, (∏ k, π (u k)) *
        ∑ v, P (u i) v * dist (f u) (f (Function.update u i v)) ^ 2 := by
  classical
  have hexch := CAT0.sum_mul_dist_sq_le_sum_exchange (α := fun _ : ι => V)
    (fun _ a b => π a * D a b) (fun _ a b => mul_nonneg (hπ0 a) (hD0 a b))
    (fun _ a b => hDsym a b) f
  refine hexch.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hrow : ∀ a, ∑ b, π a * D a b = π a := fun a => by rw [← mul_sum, hD1, mul_one]
  -- Marginalize the other cells.
  have hmarg : ∑ u : ι → V, ∑ u' : ι → V, (∏ k, π (u k) * D (u k) (u' k)) *
      dist (f u) (f (Function.update u i (u' i))) ^ 2 =
      ∑ u : ι → V, (∏ k ∈ univ.erase i, π (u k)) *
        ∑ b, π (u i) * D (u i) b * dist (f u) (f (Function.update u i b)) ^ 2 := by
    refine sum_congr rfl fun u _ => ?_
    exact sum_prod_mul_eq (fun a b => π a * D a b) π hrow u i
      (fun b => dist (f u) (f (Function.update u i b)) ^ 2)
  rw [hmarg]
  -- Re-average the cell, compare, and re-average back.
  set w : (ι → V) → ℝ := fun u => ∏ k ∈ univ.erase i, π (u k) with hwdef
  have hw : ∀ u a, w (Function.update u i a) = w u := fun u a =>
    prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  have hw0 : ∀ u, 0 ≤ w u := fun u => prod_nonneg fun k _ => hπ0 _
  set χ : (ι → V) → (V → V → ℝ) → V → ℝ := fun u K a => ∑ b, π a * K a b *
    dist (f (Function.update u i a)) (f (Function.update u i b)) ^ 2 with hχdef
  have hχ : ∀ K u a a', χ (Function.update u i a') K a = χ u K a := fun K u a a' => by
    simp only [hχdef, Function.update_idem]
  have hD : ∑ u : ι → V, w u * ∑ b, π (u i) * D (u i) b *
      dist (f u) (f (Function.update u i b)) ^ 2 = ∑ u : ι → V, w u * χ u D (u i) := by
    refine sum_congr rfl fun u _ => ?_
    simp only [hχdef, Function.update_eq_self]
  have hP : ∑ u : ι → V, (∏ k, π (u k)) *
      ∑ v, P (u i) v * dist (f u) (f (Function.update u i v)) ^ 2 =
      ∑ u : ι → V, w u * χ u P (u i) := by
    refine sum_congr rfl fun u _ => ?_
    simp only [hχdef, Function.update_eq_self, hwdef]
    rw [← mul_prod_erase univ _ (mem_univ i), mul_sum, mul_sum]
    exact sum_congr rfl fun v _ => by ring
  rw [hD, hP, sum_mul_apply_eq i w (fun u => χ u D) hw (fun u a a' => hχ D u a a'),
    sum_mul_apply_eq i w (fun u => χ u P) hw (fun u a a' => hχ P u a a')]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hw0 u)
  exact hcomp fun a => f (Function.update u i a)

/-! ### The comparison -/

section Main

variable {V A : Type} [Fintype V] [Fintype A] [AddCommGroup A] [DecidableEq A] {r m : ℕ}

/-- The stationary weight of a reservoir: independent cells. -/
@[expose] def πr (π : V → ℝ) (u : Fin r → V) : ℝ := ∏ i, π (u i)

/-- The energy of a physical move of cell `i`. -/
@[expose] noncomputable def cellEnergy (π : V → ℝ) (P : V → V → ℝ)
    (F : (Fin r → V) × (Fin m → A) → Y) (i : Fin r) : ℝ :=
  ∑ u, πr π u * 𝔼 s, ∑ v, P (u i) v * dist (F (u, s)) (F (Function.update u i v, s)) ^ 2

/-- The energy of a physical addition of the hash to lamp `j`. -/
@[expose] noncomputable def addEnergy (π : V → ℝ) (hash : (Fin r → V) → A)
    (F : (Fin r → V) × (Fin m → A) → Y) (j : Fin m) : ℝ :=
  ∑ u, πr π u * 𝔼 s, dist (F (u, s)) (F (u, s + Pi.single j (hash u))) ^ 2

/-- The energy of the physical walk: with probability `1 - 1/r` a uniform cell moves, otherwise
the hash is added to a uniform lamp. -/
@[expose] noncomputable def physEnergy (π : V → ℝ) (P : V → V → ℝ) (hash : (Fin r → V) → A)
    (F : (Fin r → V) × (Fin m → A) → Y) : ℝ :=
  (1 - 1 / r) * (1 / r) * ∑ i, cellEnergy π P F i + 1 / r * (1 / m) * ∑ j, addEnergy π hash F j

/-- The energy of the demand move: all lamps refreshed uniformly at the starts in `B`. -/
@[expose] noncomputable def demandEnergy (π : V → ℝ) (B : Finset (Fin r → V))
    (F : (Fin r → V) × (Fin m → A) → Y) : ℝ :=
  ∑ u ∈ B, πr π u * 𝔼 s, 𝔼 s', dist (F (u, s)) (F (u, s')) ^ 2

omit [Fintype A] [DecidableEq A] in
theorem update_eq_add_single (s : Fin m → A) (j : Fin m) (z : A) :
    Function.update s j (s j + z) = s + Pi.single j z := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-- The weight of a pair of reservoirs under a demand move of all cells. -/
@[expose] def pairW (π : V → ℝ) (D : V → V → ℝ) (u u' : Fin r → V) : ℝ :=
  ∏ i, π (u i) * D (u i) (u' i)

/-- The energy of a demand move of all cells of the reservoir, lamps fixed. -/
@[expose] noncomputable def moveEnergy (π : V → ℝ) (D : V → V → ℝ)
    (F : (Fin r → V) × (Fin m → A) → Y) : ℝ :=
  ∑ u, ∑ u', pairW π D u u' * 𝔼 s : Fin m → A, dist (F (u, s)) (F (u', s)) ^ 2

/-- The three legs of a single-lamp refresh through a demand move of the reservoir. -/
@[expose] noncomputable def legs (hash : (Fin r → V) → A) (F : (Fin r → V) × (Fin m → A) → Y)
    (j : Fin m) (u u' : Fin r → V) (s : Fin m → A) : ℝ :=
  dist (F (u, s)) (F (u', s)) ^ 2 +
    dist (F (u', s)) (F (u', s + Pi.single j (hash u'))) ^ 2 +
    dist (F (u', s + Pi.single j (hash u'))) (F (u, s + Pi.single j (hash u'))) ^ 2

omit [CompleteCAT0Space Y] [Fintype V] [Fintype A] [DecidableEq A] in
theorem legs_nonneg (hash : (Fin r → V) → A) (F : (Fin r → V) × (Fin m → A) → Y) (j : Fin m)
    (u u' : Fin r → V) (s : Fin m → A) : 0 ≤ legs hash F j u u' s := by
  unfold legs; positivity

omit [AddCommGroup A] [DecidableEq A] in
/-- The demand move of the reservoir is paid by single-cell moves. -/
theorem moveEnergy_le (π : V → ℝ) (hπ0 : ∀ a, 0 ≤ π a) (P D : V → V → ℝ)
    (hD0 : ∀ a b, 0 ≤ D a b) (hD1 : ∀ a, ∑ b, D a b = 1)
    (hDsym : ∀ a b, π a * D a b = π b * D b a) {β : ℝ}
    (hcomp : ∀ g : V → Y, ∑ a, ∑ b, π a * D a b * dist (g a) (g b) ^ 2 ≤
      β * ∑ a, ∑ b, π a * P a b * dist (g a) (g b) ^ 2)
    (F : (Fin r → V) × (Fin m → A) → Y) :
    moveEnergy π D F ≤ β * ∑ i, cellEnergy π P F i := by
  have h : ∀ s : Fin m → A, ∑ u, ∑ u', pairW π D u u' * dist (F (u, s)) (F (u', s)) ^ 2 ≤
      β * ∑ i, ∑ u, (∏ k, π (u k)) *
        ∑ v, P (u i) v * dist (F (u, s)) (F (Function.update u i v, s)) ^ 2 :=
    fun s => reservoir_le π hπ0 P D hD0 hD1 hDsym hcomp fun u => F (u, s)
  have e1 : moveEnergy π D F =
      𝔼 s : Fin m → A, ∑ u, ∑ u', pairW π D u u' * dist (F (u, s)) (F (u', s)) ^ 2 := by
    simp only [moveEnergy, mul_expect, expect_sum_comm]
  have e2 : ∑ i, cellEnergy π P F i = 𝔼 s : Fin m → A, ∑ i, ∑ u, (∏ k, π (u k)) *
      ∑ v, P (u i) v * dist (F (u, s)) (F (Function.update u i v, s)) ^ 2 := by
    simp only [cellEnergy, πr, mul_expect, expect_sum_comm, mul_sum]
  rw [e1, e2, mul_expect]
  exact expect_le_expect fun s _ => h s

omit [CompleteCAT0Space Y] in
/-- **One lamp at a good start**: the uniform increment is dominated by four times the hash of a
demand move of the reservoir, and each such refresh splits into three legs. -/
theorem expect_lamp_le (D : V → V → ℝ) (hD0 : ∀ a b, 0 ≤ D a b) (hash : (Fin r → V) → A)
    (u : Fin r → V) (hu : ∀ z : A, 1 / (4 * Fintype.card A) ≤
      ∑ u', (∏ i, D (u i) (u' i)) * (if hash u' = z then 1 else 0))
    (F : (Fin r → V) × (Fin m → A) → Y) (j : Fin m) (s : Fin m → A) :
    𝔼 z : A, dist (F (u, s)) (F (u, s + Pi.single j z)) ^ 2 ≤
      12 * ∑ u', (∏ i, D (u i) (u' i)) * legs hash F j u u' s := by
  classical
  have hA : Nonempty A := ⟨0⟩
  have hq0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  set h : A → ℝ := fun z => dist (F (u, s)) (F (u, s + Pi.single j z)) ^ 2 with hh
  have hdom : 𝔼 z : A, h z ≤ 4 * ∑ u', (∏ i, D (u i) (u' i)) * h (hash u') := by
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hq0]
    have hz : ∀ z, h z ≤ 4 * Fintype.card A *
        ∑ u', (∏ i, D (u i) (u' i)) * (if hash u' = z then h z else 0) := fun z => by
      have hb := hu z
      have hh0 : 0 ≤ h z := sq_nonneg _
      have e : ∑ u', (∏ i, D (u i) (u' i)) * (if hash u' = z then h z else 0) =
          (∑ u', (∏ i, D (u i) (u' i)) * (if hash u' = z then 1 else 0)) * h z := by
        rw [sum_mul]; exact sum_congr rfl fun u' _ => by split_ifs <;> ring
      rw [e]
      rw [div_le_iff₀ (by positivity)] at hb
      nlinarith
    calc ∑ z, h z ≤ ∑ z, 4 * Fintype.card A *
          ∑ u', (∏ i, D (u i) (u' i)) * (if hash u' = z then h z else 0) :=
          sum_le_sum fun z _ => hz z
      _ = 4 * (∑ u', (∏ i, D (u i) (u' i)) * h (hash u')) * Fintype.card A := by
          rw [← mul_sum, sum_comm]
          simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
          ring
  refine hdom.trans ?_
  rw [show (12 : ℝ) = 4 * 3 by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun u' _ => ?_
  have hprod : 0 ≤ ∏ i, D (u i) (u' i) := prod_nonneg fun i _ => hD0 _ _
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hprod
  simp only [hh, legs]
  have := dist_triangle4 (F (u, s)) (F (u', s)) (F (u', s + Pi.single j (hash u')))
    (F (u, s + Pi.single j (hash u')))
  nlinarith [sq_nonneg (dist (F (u, s)) (F (u', s)) - dist (F (u', s))
      (F (u', s + Pi.single j (hash u')))),
    sq_nonneg (dist (F (u', s)) (F (u', s + Pi.single j (hash u'))) -
      dist (F (u', s + Pi.single j (hash u'))) (F (u, s + Pi.single j (hash u')))),
    sq_nonneg (dist (F (u, s)) (F (u', s)) -
      dist (F (u', s + Pi.single j (hash u'))) (F (u, s + Pi.single j (hash u')))),
    dist_nonneg (x := F (u, s)) (y := F (u, s + Pi.single j (hash u')))]

omit [CompleteCAT0Space Y] [DecidableEq A] in
/-- **The three legs in mean**: the first and the last are demand moves of the reservoir, the
middle one a physical lamp addition. -/
theorem sum_legs_eq (π : V → ℝ) (D : V → V → ℝ) (hD1 : ∀ a, ∑ b, D a b = 1)
    (hDsym : ∀ a b, π a * D a b = π b * D b a) (hash : (Fin r → V) → A)
    (F : (Fin r → V) × (Fin m → A) → Y) (j : Fin m) :
    ∑ u, ∑ u', pairW π D u u' * 𝔼 s, legs hash F j u u' s =
      2 * moveEnergy π D F + addEnergy π hash F j := by
  have hWsym : ∀ u u' : Fin r → V, pairW π D u u' = pairW π D u' u := fun u u' =>
    prod_congr rfl fun i _ => hDsym _ _
  have hWcol : ∀ u' : Fin r → V, ∑ u, pairW π D u u' = πr π u' := fun u' => by
    simp only [hWsym _ u']
    exact sum_prod_eq (fun a b => π a * D a b) π (fun a => by rw [← mul_sum, hD1, mul_one]) u'
  have e3 : ∀ u u', 𝔼 s : Fin m → A, dist (F (u', s + Pi.single j (hash u')))
      (F (u, s + Pi.single j (hash u'))) ^ 2 = 𝔼 s : Fin m → A, dist (F (u, s)) (F (u', s)) ^ 2 :=
    fun u u' => by
      calc 𝔼 s : Fin m → A, dist (F (u', s + Pi.single j (hash u')))
            (F (u, s + Pi.single j (hash u'))) ^ 2
          = 𝔼 t : Fin m → A, dist (F (u', t)) (F (u, t)) ^ 2 :=
            Fintype.expect_equiv (Equiv.addRight (Pi.single j (hash u'))) _ _ fun s => rfl
        _ = _ := expect_congr rfl fun s _ => by rw [dist_comm]
  have hsum2 : ∑ u, ∑ u', pairW π D u u' * 𝔼 s : Fin m → A,
      dist (F (u', s)) (F (u', s + Pi.single j (hash u'))) ^ 2 = addEnergy π hash F j := by
    rw [sum_comm]
    simp only [← sum_mul, hWcol]
    rfl
  simp only [legs, expect_add_distrib, mul_add, sum_add_distrib, e3, hsum2]
  unfold moveEnergy
  ring

/-- **Exchanging the lamps**: the demand refresh is paid by `12` times the legs of the
single-lamp refreshes. -/
theorem demandEnergy_le_legs (π : V → ℝ) (hπ0 : ∀ a, 0 ≤ π a) (D : V → V → ℝ)
    (hD0 : ∀ a b, 0 ≤ D a b) (hash : (Fin r → V) → A) (B : Finset (Fin r → V))
    (hB : ∀ u ∈ B, ∀ z : A, 1 / (4 * Fintype.card A) ≤
      ∑ u', (∏ i, D (u i) (u' i)) * (if hash u' = z then 1 else 0))
    (F : (Fin r → V) × (Fin m → A) → Y) :
    demandEnergy π B F ≤
      12 * ∑ j : Fin m, ∑ u, ∑ u', pairW π D u u' * 𝔼 s, legs hash F j u u' s := by
  classical
  have hA : Nonempty A := ⟨0⟩
  have hsplit : ∀ u u' : Fin r → V, πr π u * ∏ i, D (u i) (u' i) = pairW π D u u' :=
    fun u u' => by rw [πr, pairW, ← prod_mul_distrib]
  have hW0 : ∀ u u' : Fin r → V, 0 ≤ pairW π D u u' := fun u u' =>
    prod_nonneg fun i _ => mul_nonneg (hπ0 _) (hD0 _ _)
  have hshift : ∀ (u : Fin r → V) (j : Fin m) (s : Fin m → A), 𝔼 a : A, dist (F (u, s))
      (F (u, Function.update s j a)) ^ 2 =
      𝔼 z : A, dist (F (u, s)) (F (u, s + Pi.single j z)) ^ 2 := fun u j s =>
    (Fintype.expect_equiv (Equiv.addLeft (s j)) _ _ fun z => by
      simp only [Equiv.coe_addLeft, update_eq_add_single]).symm
  have hu : ∀ u ∈ B, πr π u * 𝔼 s, 𝔼 s', dist (F (u, s)) (F (u, s')) ^ 2 ≤
      12 * ∑ j : Fin m, ∑ u', pairW π D u u' * 𝔼 s, legs hash F j u u' s := by
    intro u hu
    have hex := CAT0.expect_dist_sq_le_sum_expect_update (α := fun _ : Fin m => A)
      (fun s => F (u, s))
    simp only [hshift u] at hex
    have hπu : 0 ≤ πr π u := prod_nonneg fun i _ => hπ0 _
    have hlamp : ∑ j : Fin m, 𝔼 s : Fin m → A, 𝔼 z : A,
        dist (F (u, s)) (F (u, s + Pi.single j z)) ^ 2 ≤
        ∑ j : Fin m, 𝔼 s : Fin m → A, 12 * ∑ u', (∏ i, D (u i) (u' i)) * legs hash F j u u' s :=
      sum_le_sum fun j _ => expect_le_expect fun s _ => expect_lamp_le D hD0 hash u (hB u hu) F j s
    have heq : πr π u * ∑ j : Fin m, 𝔼 s : Fin m → A,
        12 * ∑ u', (∏ i, D (u i) (u' i)) * legs hash F j u u' s =
        12 * ∑ j : Fin m, ∑ u', pairW π D u u' * 𝔼 s, legs hash F j u u' s := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_expect]
      have hpt : ∀ s : Fin m → A, πr π u * (12 * ∑ u', (∏ i, D (u i) (u' i)) *
          legs hash F j u u' s) = ∑ u', 12 * (pairW π D u u' * legs hash F j u u' s) :=
        fun s => by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun u' _ => by rw [← hsplit]; ring
      rw [expect_congr rfl fun s _ => hpt s, expect_sum_comm, mul_sum]
      exact sum_congr rfl fun u' _ => by rw [← mul_expect, ← mul_expect]
    calc πr π u * 𝔼 s, 𝔼 s', dist (F (u, s)) (F (u, s')) ^ 2
        ≤ πr π u * ∑ j : Fin m, 𝔼 s : Fin m → A,
          12 * ∑ u', (∏ i, D (u i) (u' i)) * legs hash F j u u' s :=
          mul_le_mul_of_nonneg_left (hex.trans hlamp) hπu
      _ = _ := heq
  unfold demandEnergy
  calc ∑ u ∈ B, πr π u * 𝔼 s, 𝔼 s', dist (F (u, s)) (F (u, s')) ^ 2
      ≤ ∑ u ∈ B, 12 * ∑ j : Fin m, ∑ u', pairW π D u u' * 𝔼 s, legs hash F j u u' s :=
        sum_le_sum hu
    _ ≤ ∑ u, 12 * ∑ j : Fin m, ∑ u', pairW π D u u' * 𝔼 s, legs hash F j u u' s :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ =>
          mul_nonneg (by norm_num) (sum_nonneg fun j _ => sum_nonneg fun u' _ =>
            mul_nonneg (hW0 u u') (expect_nonneg fun s _ => legs_nonneg hash F j u u' s))
    _ = _ := by rw [← mul_sum, sum_comm]

/-- **The lamp comparison** [OpenAI2026HamiltonianPermanent, proof of Theorem 5.1, (5.3)]. -/
theorem demand_le (π : V → ℝ) (hπ0 : ∀ a, 0 ≤ π a) (P D : V → V → ℝ) (hP0 : ∀ a b, 0 ≤ P a b)
    (hD0 : ∀ a b, 0 ≤ D a b) (hD1 : ∀ a, ∑ b, D a b = 1)
    (hDsym : ∀ a b, π a * D a b = π b * D b a) {β : ℝ} (hβ : 1 ≤ β)
    (hcomp : ∀ g : V → Y, ∑ a, ∑ b, π a * D a b * dist (g a) (g b) ^ 2 ≤
      β * ∑ a, ∑ b, π a * P a b * dist (g a) (g b) ^ 2)
    (hr : 2 ≤ r) (hm : 1 ≤ m) (hash : (Fin r → V) → A) (B : Finset (Fin r → V))
    (hB : ∀ u ∈ B, ∀ z : A, 1 / (4 * Fintype.card A) ≤
      ∑ u', (∏ i, D (u i) (u' i)) * (if hash u' = z then 1 else 0))
    (F : (Fin r → V) × (Fin m → A) → Y) :
    demandEnergy π B F ≤ 60 * r * m * β * physEnergy π P hash F := by
  have hdem := demandEnergy_le_legs π hπ0 D hD0 hash B hB F
  simp only [sum_legs_eq π D hD1 hDsym hash F] at hdem
  have hMv := moveEnergy_le π hπ0 P D hD0 hD1 hDsym hcomp F
  have hcell0 : 0 ≤ ∑ i, cellEnergy π P F i := sum_nonneg fun i _ => sum_nonneg fun u _ =>
    mul_nonneg (prod_nonneg fun k _ => hπ0 _) (expect_nonneg fun s _ => sum_nonneg fun v _ =>
      mul_nonneg (hP0 _ _) (sq_nonneg _))
  have hadd0 : 0 ≤ ∑ j, addEnergy π hash F j := sum_nonneg fun j _ => sum_nonneg fun u _ =>
    mul_nonneg (prod_nonneg fun k _ => hπ0 _) (expect_nonneg fun s _ => sq_nonneg _)
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hphys : 60 * r * m * β * physEnergy π P hash F =
      60 * m * β * (1 - 1 / r) * ∑ i, cellEnergy π P F i + 60 * β * ∑ j, addEnergy π hash F j := by
    unfold physEnergy
    field_simp
  rw [hphys]
  have hsum : ∑ j : Fin m, (2 * moveEnergy π D F + addEnergy π hash F j) =
      2 * m * moveEnergy π D F + ∑ j, addEnergy π hash F j := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum] at hdem
  have h1r : 1 / 2 ≤ 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr0
    linarith
  have hβ0 : (0 : ℝ) ≤ β := by linarith
  have h1 : 24 * m * moveEnergy π D F ≤ 24 * m * (β * ∑ i, cellEnergy π P F i) :=
    mul_le_mul_of_nonneg_left hMv (by positivity)
  have h2 : 60 * m * β * (1 / 2) * ∑ i, cellEnergy π P F i ≤
      60 * m * β * (1 - 1 / r) * ∑ i, cellEnergy π P F i :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1r (by positivity)) hcell0
  have h3 : 12 * ∑ j, addEnergy π hash F j ≤ 60 * β * ∑ j, addEnergy π hash F j := by nlinarith
  have hmbc : 0 ≤ m * β * ∑ i, cellEnergy π P F i := by positivity
  linarith

end Main

end Cslib.LampComparison
