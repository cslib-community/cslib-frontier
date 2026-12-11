/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn
import CslibFrontier.Foundations.Data.Finset.Involution
import CslibFrontier.Tactic.FinIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Sperner's lemma on the Kuhn-triangulated standard simplex

This file proves the classical `d`-dimensional Sperner lemma in its parity form
[Sperner1928] (pp. 265–272; Hilfssatz and Satz, pp. 267–268) on the Freudenthal / Kuhn
triangulation of the `N`-subdivided standard `d`-simplex `Δ_d(N)`, represented in cumulative
order-simplex coordinates `0 ≤ y 0 ≤ y 1 ≤ ... ≤ y (d - 1) ≤ N` converted to barycentric lattice
coordinates `Fin (d + 1) → ℕ` summing to `N`. Whereas [Sperner1928] treats general simplicial
subdivisions of a simplex, this module specializes to the Kuhn triangulation of `Δ_d(N)`.

For the Kuhn triangulation of the hypergrid `∏ i, [0, N i]`, see
`CslibFrontier/Foundations/Combinatorics/Sperner/Kuhn.lean`. Note that `IsSpernerColoring` here
enforces the classical simplex boundary condition (`∑ i, v i = N → v (c v) ≠ 0`, i.e.,
`v i = 0` forbids colour `i`), whereas `Cslib.Sperner.IsHypergridSperner` enforces the cube
boundary condition.

## Main definitions

* `Cslib.Sperner.Simplex.KuhnSimplex`: Kuhn `d`-simplices in cumulative order-simplex coordinates.
* `Cslib.Sperner.Simplex.allKuhnSimplices`: finite set of all Kuhn `d`-simplices in `Δ_d(N)`.
* `Cslib.Sperner.Simplex.cumToBary`, `Cslib.Sperner.Simplex.KuhnSimplex.vertex`: barycentric
  lattice coordinates summing to `N`.
* `Cslib.Sperner.Simplex.IsSpernerColoring`: classical simplex Sperner boundary condition.
* `Cslib.Sperner.Simplex.KuhnSimplex.IsRainbow`: panchromaticity (`Function.Bijective` coloring
  on the `d + 1` vertices).

## Main results

* `Cslib.Sperner.Simplex.odd_card_isRainbow`: **Sperner's lemma**, parity form (`Odd` count of
  rainbow simplices for every `d : ℕ` and `N ≥ 1`).
* `Cslib.Sperner.Simplex.exists_isRainbow`: **Sperner's lemma**, existence of a rainbow simplex.

## References

* [E. Sperner, *Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes*,
  Abh. Math. Semin. Univ. Hambg. 6 (1928), pp. 265–272][Sperner1928]
-/

public section

namespace Cslib.Sperner.Simplex

open Finset
open scoped BigOperators

/-! ### Kuhn simplices in cumulative and barycentric coordinates -/

section Simplices

/-- A `d`-simplex in the Kuhn / Freudenthal triangulation of the `N`-subdivided
standard `d`-simplex `Δ_d(N)`, represented in cumulative order-simplex coordinates
`0 ≤ y 0 ≤ y 1 ≤ ... ≤ y (d - 1) ≤ N`:
- `base : Fin d → ℕ` is monotone with `∀ j, base j < N`;
- `perm : Equiv.Perm (Fin d)` records the coordinate-increment order, with tie-breaking
  `base j = base (j + 1) → perm.symm (j + 1) < perm.symm j` so that every intermediate
  vertex stays monotone. -/
structure KuhnSimplex (d N : ℕ) where
  /-- Cumulative lower-corner coordinates `0 ≤ base 0 ≤ ... ≤ base (d - 1) < N`. -/
  base : Fin d → ℕ
  /-- Coordinate-increment order permutation. -/
  perm : Equiv.Perm (Fin d)
  /-- Monotonicity of cumulative base coordinates. -/
  mono : Monotone base
  /-- Strict upper bound on cumulative base coordinates. -/
  lt_N : ∀ j : Fin d, base j < N
  /-- Tie-breaking rule ensuring all simplex vertices remain monotone. -/
  tie : ∀ (j : ℕ) (hj : j + 1 < d),
    base ⟨j, Nat.lt_of_succ_lt hj⟩ = base ⟨j + 1, hj⟩ →
    perm.symm ⟨j + 1, hj⟩ < perm.symm ⟨j, Nat.lt_of_succ_lt hj⟩

instance {d N : ℕ} : DecidableEq (KuhnSimplex d N) := fun s t =>
  if h : s.base = t.base ∧ s.perm = t.perm then
    isTrue (by cases s; cases t; simp only at h; rcases h with ⟨rfl, rfl⟩; rfl)
  else
    isFalse (by rintro rfl; exact h ⟨rfl, rfl⟩)

@[ext]
theorem KuhnSimplex.ext {d N : ℕ} {s t : KuhnSimplex d N}
    (hb : s.base = t.base) (hp : s.perm = t.perm) : s = t := by
  cases s; cases t; cases hb; cases hp; rfl

/-- The `Finset` of all Kuhn `d`-simplices in `Δ_d(N)`. -/
def allKuhnSimplices (d N : ℕ) : Finset (KuhnSimplex d N) :=
  let valid := (Finset.univ : Finset ((Fin d → Fin N) × Equiv.Perm (Fin d))).filter fun p =>
    (∀ a b : Fin d, a ≤ b → (p.1 a).val ≤ (p.1 b).val) ∧
    ∀ (j : Fin d) (hj : j.val + 1 < d),
      (p.1 j).val = (p.1 ⟨j.val + 1, hj⟩).val →
      p.2.symm ⟨j.val + 1, hj⟩ < p.2.symm j
  valid.attach.image fun ⟨p, hp⟩ =>
    let h := (Finset.mem_filter.mp hp).2
    ⟨fun j => (p.1 j).val, p.2, fun _ _ hab => h.1 _ _ hab, fun j => (p.1 j).isLt,
      fun j hj => h.2 ⟨j, Nat.lt_of_succ_lt hj⟩ hj⟩

@[simp]
theorem mem_allKuhnSimplices {d N : ℕ} (σ : KuhnSimplex d N) :
    σ ∈ allKuhnSimplices d N := by
  refine Finset.mem_image.mpr ⟨⟨(fun j => ⟨σ.base j, σ.lt_N j⟩, σ.perm), ?_⟩,
    Finset.mem_attach _ _, KuhnSimplex.ext rfl rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ hab => σ.mono hab,
    fun j hj => σ.tie j.val hj⟩

/-- The `k`-th vertex (`k : Fin (d + 1)`) of `σ : KuhnSimplex d N` in cumulative order-simplex
coordinates `Fin d → ℕ`: `y j = base j + 1` if `perm.symm j < k`, else `base j`. -/
def KuhnSimplex.cumVertex {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) (j : Fin d) : ℕ :=
  σ.base j + if (σ.perm.symm j).val < k.val then 1 else 0

/-- Characterizing equation for `KuhnSimplex.cumVertex`. -/
theorem KuhnSimplex.cumVertex_apply {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1))
    (j : Fin d) :
    σ.cumVertex k j = σ.base j + if (σ.perm.symm j).val < k.val then 1 else 0 := by rfl

theorem KuhnSimplex.cumVertex_mono {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) :
    Monotone (σ.cumVertex k) := by
  suffices hstep : ∀ (m : ℕ) (hm : m + 1 < d),
      σ.cumVertex k ⟨m, Nat.lt_of_succ_lt hm⟩ ≤ σ.cumVertex k ⟨m + 1, hm⟩ by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    change a ≤ b at hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (ih (Nat.lt_of_succ_lt hb)).trans (hstep m hb)
  intro m hm
  have hble : σ.base ⟨m, Nat.lt_of_succ_lt hm⟩ ≤ σ.base ⟨m + 1, hm⟩ :=
    σ.mono (Fin.mk_le_mk.mpr (Nat.le_succ m))
  rcases eq_or_lt_of_le hble with hEq | hlt
  · have htie := σ.tie m hm hEq
    simp only [cumVertex_apply, hEq]
    split_ifs <;> omega
  · simp only [cumVertex_apply]
    split_ifs <;> omega

theorem KuhnSimplex.cumVertex_le_N {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1))
    (j : Fin d) : σ.cumVertex k j ≤ N := by
  have := σ.lt_N j
  rw [cumVertex_apply]
  split_ifs <;> omega

/-- Convert cumulative coordinates `y : Fin d → ℕ` (`0 ≤ y 0 ≤ ... ≤ y (d - 1) ≤ N`) to
barycentric lattice coordinates `v : Fin (d + 1) → ℕ` summing to `N`:
`v 0 = y 0`, `v (j + 1) = y (j + 1) - y j`, `v d = N - y (d - 1)` (and `v 0 = N` when `d = 0`). -/
def cumToBary {d : ℕ} (N : ℕ) (y : Fin d → ℕ) (i : Fin (d + 1)) : ℕ :=
  if h0 : i.val = 0 then
    if hd : 0 < d then y ⟨0, hd⟩ else N
  else if hlt : i.val < d then
    y ⟨i.val, hlt⟩ - y ⟨i.val - 1, by omega⟩
  else
    N - y ⟨d - 1, by omega⟩

/-- In dimension `0`, `cumToBary` returns `N`. -/
theorem cumToBary_zero_of_zero {N : ℕ} (y : Fin 0 → ℕ) : cumToBary N y 0 = N := by rfl

/-- In positive dimension, the `0`-th barycentric coordinate is `y 0`. -/
theorem cumToBary_zero {d N : ℕ} (y : Fin (d + 1) → ℕ) : cumToBary N y 0 = y 0 := by rfl

/-- Interior barycentric coordinates equal consecutive cumulative differences. -/
theorem cumToBary_succ_castSucc {d N : ℕ} (y : Fin (d + 1) → ℕ) (j : Fin d) :
    cumToBary N y j.succ.castSucc = y j.succ - y j.castSucc := by
  unfold cumToBary
  rw [dite_eq_right (show j.succ.castSucc.val ≠ 0 by simp),
    dite_eq_left (show j.succ.castSucc.val < d + 1 by simp [j.isLt])]
  rfl

/-- The last barycentric coordinate equals `N - y (Fin.last d)`. -/
theorem cumToBary_last {d N : ℕ} (y : Fin (d + 1) → ℕ) :
    cumToBary N y (Fin.last (d + 1)) = N - y (Fin.last d) := by
  unfold cumToBary
  rw [dite_eq_right (show (Fin.last (d + 1)).val ≠ 0 by simp),
    dite_eq_right (show ¬ (Fin.last (d + 1)).val < d + 1 by simp)]
  rfl

theorem sum_cumToBary {d N : ℕ} {y : Fin d → ℕ}
    (hmono : Monotone y) (hle : ∀ j, y j ≤ N) :
    ∑ i : Fin (d + 1), cumToBary N y i = N := by
  cases d with
  | zero => simp [cumToBary_zero_of_zero]
  | succ m =>
    have hprefix (r : ℕ) (hr : r ≤ m) :
        ∑ i ∈ Finset.range (r + 1),
          (if hi : i < m + 2 then cumToBary N y ⟨i, hi⟩ else 0) = y ⟨r, by omega⟩ := by
      induction r with
      | zero => simp [cumToBary]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        simp only [show k + 1 < m + 2 by omega, ↓reduceDIte]
        have hval : cumToBary N y ⟨k + 1, by omega⟩ =
            y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩ := by
          simp [cumToBary, show k + 1 < m + 1 by omega]
        have hle_k : y ⟨k, by omega⟩ ≤ y ⟨k + 1, by omega⟩ :=
          hmono (Fin.mk_le_mk.mpr (Nat.le_succ k))
        omega
    have hsum_cast : (∑ i : Fin (m + 1), cumToBary N y i.castSucc) =
        ∑ i ∈ Finset.range (m + 1),
          if hi : i < m + 2 then cumToBary N y ⟨i, hi⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => if hi : i < m + 2 then cumToBary N y ⟨i, hi⟩ else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [show i.val < m + 2 by omega, ↓reduceDIte]
      rfl
    rw [Fin.sum_univ_castSucc, cumToBary_last, hsum_cast, hprefix m le_rfl]
    change y (Fin.last m) + (N - y (Fin.last m)) = N
    have hle_m := hle (Fin.last m)
    omega

/-- The `k`-th vertex of `σ : KuhnSimplex d N` in barycentric lattice coordinates
`Fin (d + 1) → ℕ` summing to `N`. -/
def KuhnSimplex.vertex {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) : Fin (d + 1) → ℕ :=
  cumToBary N (σ.cumVertex k)

/-- Characterizing equation for `KuhnSimplex.vertex`. -/
theorem KuhnSimplex.vertex_eq {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) :
    σ.vertex k = cumToBary N (σ.cumVertex k) := by rfl

theorem KuhnSimplex.vertex_sum {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) :
    ∑ i : Fin (d + 1), σ.vertex k i = N :=
  sum_cumToBary (σ.cumVertex_mono k) (σ.cumVertex_le_N k)

private lemma vertex_le_vertex_add_one {d N : ℕ} (σ : KuhnSimplex d N)
    (k₁ k₂ : Fin (d + 1)) (i : Fin (d + 1)) :
    σ.vertex k₁ i ≤ σ.vertex k₂ i + 1 := by
  simp only [KuhnSimplex.vertex_eq, cumToBary, KuhnSimplex.cumVertex_apply]
  split_ifs <;> omega

/-- Any two vertices of the same Kuhn simplex differ by at most `1` in every barycentric
coordinate. -/
theorem KuhnSimplex.vertex_diff_le_one {d N : ℕ} (σ : KuhnSimplex d N)
    (k₁ k₂ : Fin (d + 1)) (i : Fin (d + 1)) :
    |((σ.vertex k₁ i : ℤ) - (σ.vertex k₂ i : ℤ))| ≤ 1 := by
  have h1 := vertex_le_vertex_add_one σ k₁ k₂ i
  have h2 := vertex_le_vertex_add_one σ k₂ k₁ i
  rw [abs_le]
  omega

/-- A coloring `c : (Fin (d + 1) → ℕ) → Fin (d + 1)` satisfies the **classical Sperner boundary
condition** on `Δ_d(N)` if every vertex `v` with `∑ i, v i = N` receives a colour `c v` whose
barycentric coordinate `v (c v)` is nonzero (equivalently, `v i = 0 → c v ≠ i`). -/
@[expose] def IsSpernerColoring (d N : ℕ) (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) : Prop :=
  ∀ v : Fin (d + 1) → ℕ, (∑ i, v i = N) → v (c v) ≠ 0

/-- A Kuhn simplex `σ` is **rainbow** (panchromatic) under `c` if its `d + 1` vertices
receive all `d + 1` distinct colours `Fin (d + 1)`. -/
@[expose] def KuhnSimplex.IsRainbow {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (σ : KuhnSimplex d N) : Prop :=
  Function.Bijective (fun k : Fin (d + 1) => c (σ.vertex k))

instance {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) (σ : KuhnSimplex d N) :
    Decidable (σ.IsRainbow c) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Simplices

/-! ### Doors, facet-pivoting involution, and boundary reduction -/

section ParityProof

/-- The facet of `σ` opposite vertex `k` is a *door* for `c` when it carries every colour
except `Fin.last d`. -/
private def IsDoor {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (σ : KuhnSimplex d N) (k : Fin (d + 1)) : Prop :=
  ∀ r : Fin d, ∃ j ≠ k, c (σ.vertex j) = r.castSucc

private instance {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (σ : KuhnSimplex d N) (k : Fin (d + 1)) : Decidable (IsDoor c σ k) :=
  inferInstanceAs (Decidable (∀ _, _))

private lemma odd_card_isDoor_iff {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (σ : KuhnSimplex d N) :
    Odd #{k | IsDoor c σ k} ↔ σ.IsRainbow c := by
  rw [KuhnSimplex.IsRainbow, Fintype.bijective_iff_surjective_and_card, and_iff_left rfl,
    ← Cslib.Sperner.odd_card_doors_iff_surjective (fun k => c (σ.vertex k)) (Fin.last d) rfl]
  congr! 3 with k
  simp only [IsDoor]
  exact ⟨fun h b hb => by obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hb; exact h r,
    fun h r => h r.castSucc (Fin.castSucc_lt_last r).ne⟩

private def goodFacetPairs (m N : ℕ) (c : (Fin (m + 2) → ℕ) → Fin (m + 2)) :
    Finset (KuhnSimplex (m + 1) N × Fin (m + 2)) :=
  ((allKuhnSimplices (m + 1) N) ×ˢ (univ : Finset (Fin (m + 2)))).filter fun p =>
    IsDoor c p.1 p.2

private lemma odd_card_goodFacetPairs_iff (m N : ℕ)
    (c : (Fin (m + 2) → ℕ) → Fin (m + 2)) :
    Odd (goodFacetPairs m N c).card ↔
      Odd ((allKuhnSimplices (m + 1) N).filter (KuhnSimplex.IsRainbow c)).card := by
  have h : (goodFacetPairs m N c).card =
      ∑ σ ∈ allKuhnSimplices (m + 1) N, #{k | IsDoor c σ k} := by
    simp only [goodFacetPairs, card_filter, sum_product]
  rw [h, odd_sum_iff_odd_card_odd]
  simp only [odd_card_isDoor_iff]

private lemma perm_zero_eq_last_of_base_add_one {m N : ℕ} (σ : KuhnSimplex (m + 1) N)
    (hmax : σ.base (σ.perm 0) + 1 = N) : σ.perm 0 = Fin.last m := by
  by_contra hne
  have hlt : (σ.perm 0).val < m := by
    have := (σ.perm 0).isLt
    have : (σ.perm 0).val ≠ m := fun h => hne (Fin.ext h)
    omega
  have hle : σ.base (σ.perm 0) ≤ σ.base ⟨(σ.perm 0).val + 1, by omega⟩ :=
    σ.mono (Fin.mk_le_mk.mpr (Nat.le_succ _))
  have hltN := σ.lt_N ⟨(σ.perm 0).val + 1, by omega⟩
  have hEq : σ.base ⟨(σ.perm 0).val, by omega⟩ =
      σ.base ⟨(σ.perm 0).val + 1, by omega⟩ := by
    change σ.base (σ.perm 0) = _; omega
  have htie := σ.tie (σ.perm 0).val (by omega) hEq
  have h0eq : (⟨(σ.perm 0).val, by omega⟩ : Fin (m + 1)) = σ.perm 0 := Fin.ext rfl
  rw [h0eq, Equiv.symm_apply_apply] at htie
  exact Nat.not_lt_zero _ htie

private lemma base_pred_lt_of_perm_last {m N : ℕ} (σ : KuhnSimplex (m + 1) N)
    (hpos : 0 < (σ.perm (Fin.last m)).val) :
    σ.base ⟨(σ.perm (Fin.last m)).val - 1, by omega⟩ < σ.base (σ.perm (Fin.last m)) := by
  have hle : σ.base ⟨(σ.perm (Fin.last m)).val - 1, by omega⟩ ≤
      σ.base (σ.perm (Fin.last m)) :=
    σ.mono (Fin.mk_le_mk.mpr (Nat.sub_le _ _))
  refine lt_of_le_of_ne hle fun hEq => ?_
  have hEq' : σ.base ⟨(σ.perm (Fin.last m)).val - 1, by omega⟩ =
      σ.base ⟨(σ.perm (Fin.last m)).val - 1 + 1, by omega⟩ := by
    have : (⟨(σ.perm (Fin.last m)).val - 1 + 1, by omega⟩ : Fin (m + 1)) =
        σ.perm (Fin.last m) := Fin.ext (by dsimp; omega)
    rwa [this]
  have htie := σ.tie ((σ.perm (Fin.last m)).val - 1) (by omega) hEq'
  have hi1eq : (⟨(σ.perm (Fin.last m)).val - 1 + 1, by omega⟩ : Fin (m + 1)) =
      σ.perm (Fin.last m) := Fin.ext (by dsimp; omega)
  rw [hi1eq, Equiv.symm_apply_apply] at htie
  have := (σ.perm.symm ⟨(σ.perm (Fin.last m)).val - 1, by omega⟩).isLt
  change m < _ at htie
  omega

private lemma pos_base_last_of_isDoor {m N : ℕ} {c : (Fin (m + 2) → ℕ) → Fin (m + 2)}
    (hc : IsSpernerColoring (m + 1) N c) {σ : KuhnSimplex (m + 1) N}
    (hd : IsDoor c σ (Fin.last (m + 1))) :
    0 < σ.base (σ.perm (Fin.last m)) := by
  by_contra h0
  have hb0 : σ.base (σ.perm (Fin.last m)) = 0 := by omega
  have hlast0 : σ.perm (Fin.last m) = 0 := by
    by_contra hne
    have hlt := base_pred_lt_of_perm_last σ (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))
    omega
  obtain ⟨j, hj, hjc⟩ := hd 0
  have hv0 : σ.vertex j 0 = 0 := by
    have hjlt : j.val < m + 1 := Fin.lt_last_iff_ne_last.mpr hj
    have hbase0 : σ.base 0 = 0 := hlast0 ▸ hb0
    have hsymm0 : σ.perm.symm 0 = Fin.last m := by rw [← hlast0, Equiv.symm_apply_apply]
    simp only [KuhnSimplex.vertex_eq, cumToBary_zero, KuhnSimplex.cumVertex_apply,
      hbase0, hsymm0, Fin.val_last, zero_add, ite_eq_right_iff]
    omega
  exact (hc (σ.vertex j) (σ.vertex_sum j) (hjc ▸ hv0)).elim

private lemma base_ne_of_isDoor_mid {m N : ℕ} {c : (Fin (m + 2) → ℕ) → Fin (m + 2)}
    (hc : IsSpernerColoring (m + 1) N c) {σ : KuhnSimplex (m + 1) N} {k : Fin (m + 2)}
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (m + 1)) (hd : IsDoor c σ k) (j : Fin m)
    (hp1 : σ.perm (k.pred hk0) = j.succ) (hp2 : σ.perm (k.castPred hkl) = j.castSucc) :
    σ.base j.castSucc ≠ σ.base j.succ := by
  intro hEq
  obtain ⟨r, hrk, hrc⟩ := hd j.succ
  have hvr : σ.vertex r j.succ.castSucc = 0 := by
    have hs1 : σ.perm.symm j.succ = k.pred hk0 := by rw [← hp1, Equiv.symm_apply_apply]
    have hs2 : σ.perm.symm j.castSucc = k.castPred hkl := by rw [← hp2, Equiv.symm_apply_apply]
    rw [KuhnSimplex.vertex_eq, cumToBary_succ_castSucc, KuhnSimplex.cumVertex_apply,
      KuhnSimplex.cumVertex_apply, hs1, hs2, hEq]
    have hk_ne : r.val ≠ k.val := Fin.val_ne_of_ne hrk
    change _ + (if (k.pred hk0).val < r.val then 1 else 0) -
      (_ + if (k.castPred hkl).val < r.val then 1 else 0) = 0
    have hp_val : (k.pred hk0).val = k.val - 1 := rfl
    have hc_val : (k.castPred hkl).val = k.val := rfl
    rw [hp_val, hc_val]
    split_ifs <;> omega
  exact hc (σ.vertex r) (σ.vertex_sum r) (hrc ▸ hvr)

/-- The facet of `σ` opposite vertex `k` is interior when it can be crossed inside `Δ_{m+1}(N)`
without colliding with a boundary wall or violating tie-breaking. -/
private def IsInteriorFacet (N : ℕ) {m : ℕ} (σ : KuhnSimplex (m + 1) N)
    (k : Fin (m + 2)) : Prop :=
  (k = 0 → σ.base (σ.perm 0) + 1 < N) ∧
  (k = Fin.last (m + 1) → 0 < σ.base (σ.perm (Fin.last m))) ∧
  (∀ (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (m + 1)) (j : Fin m),
    σ.perm (k.pred hk0) = j.succ → σ.perm (k.castPred hkl) = j.castSucc →
    σ.base j.castSucc ≠ σ.base j.succ)

private instance {N m : ℕ} (σ : KuhnSimplex (m + 1) N) (k : Fin (m + 2)) :
    Decidable (IsInteriorFacet N σ k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private lemma isInteriorFacet_of_isDoor_ne {m N : ℕ} {c : (Fin (m + 2) → ℕ) → Fin (m + 2)}
    (hc : IsSpernerColoring (m + 1) N c) {σ : KuhnSimplex (m + 1) N} {k : Fin (m + 2)}
    (hd : IsDoor c σ k) (hnb : ¬ (k = 0 ∧ σ.base (σ.perm 0) + 1 = N)) :
    IsInteriorFacet N σ k :=
  ⟨fun hk0 => by have := σ.lt_N (σ.perm 0); omega,
   fun hkl => pos_base_last_of_isDoor hc (hkl ▸ hd),
   fun hk0 hkl => base_ne_of_isDoor_mid hc hk0 hkl hd⟩

private lemma not_isInteriorFacet_zero {m N : ℕ} {σ : KuhnSimplex (m + 1) N}
    (hmax : σ.base (σ.perm 0) + 1 = N) : ¬ IsInteriorFacet N σ 0 :=
  fun h => by have := h.1 rfl; omega

private lemma simplexUp_mono {m N : ℕ} (σ : KuhnSimplex (m + 1) N) :
    Monotone (Function.update σ.base (σ.perm 0) (σ.base (σ.perm 0) + 1)) := by
  intro a b hab
  simp only [Function.update_apply]
  split_ifs with ha hb1 hb2
  · exact le_rfl
  · subst ha
    have hlt' : σ.perm 0 < b := lt_of_le_of_ne hab (Ne.symm hb1)
    have hne_eq : σ.base (σ.perm 0) ≠ σ.base ⟨(σ.perm 0).val + 1, by omega⟩ := by
      intro hEq
      have htie := σ.tie (σ.perm 0).val (by omega) hEq
      have hi0eq : (⟨(σ.perm 0).val, by omega⟩ : Fin (m + 1)) = σ.perm 0 := Fin.ext rfl
      rw [hi0eq, Equiv.symm_apply_apply] at htie
      exact Nat.not_lt_zero _ htie
    have hle1 : σ.base (σ.perm 0) ≤ σ.base ⟨(σ.perm 0).val + 1, by omega⟩ :=
      σ.mono (Fin.mk_le_mk.mpr (Nat.le_succ _))
    have hle2 : σ.base ⟨(σ.perm 0).val + 1, by omega⟩ ≤ σ.base b :=
      σ.mono (Fin.mk_le_mk.mpr hlt')
    omega
  · subst hb2
    exact le_trans (σ.mono hab) (Nat.le_succ _)
  · exact σ.mono hab

private lemma simplexUp_tie {m N : ℕ} (σ : KuhnSimplex (m + 1) N) (j : ℕ) (hj : j + 1 < m + 1)
    (hEq : Function.update σ.base (σ.perm 0) (σ.base (σ.perm 0) + 1)
        ⟨j, Nat.lt_of_succ_lt hj⟩ =
      Function.update σ.base (σ.perm 0) (σ.base (σ.perm 0) + 1) ⟨j + 1, hj⟩) :
    ((finRotate (m + 1)).trans σ.perm).symm ⟨j + 1, hj⟩ <
      ((finRotate (m + 1)).trans σ.perm).symm ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  change (finRotate (m + 1)).symm (σ.perm.symm ⟨j + 1, hj⟩) <
    (finRotate (m + 1)).symm (σ.perm.symm ⟨j, Nat.lt_of_succ_lt hj⟩)
  by_cases h1 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (m + 1)) = σ.perm 0
  · have h2 : (⟨j + 1, hj⟩ : Fin (m + 1)) ≠ σ.perm 0 := fun h => by fin_index
    have hv1 : σ.perm.symm ⟨j, Nat.lt_of_succ_lt hj⟩ = 0 := by
      rw [h1]; exact Equiv.symm_apply_apply σ.perm 0
    have hv2 : σ.perm.symm ⟨j + 1, hj⟩ ≠ 0 := fun h =>
      h2 (by rw [← h, Equiv.apply_symm_apply])
    rw [hv1, (Equiv.symm_apply_eq (finRotate (m + 1))).mpr (finRotate_last m).symm]
    fin_index [coe_finRotate_symm_of_ne_zero hv2]
  · by_cases h2 : (⟨j + 1, hj⟩ : Fin (m + 1)) = σ.perm 0
    · simp only [Function.update_of_ne h1, h2, Function.update_self] at hEq
      have hle1 : σ.base ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ σ.base (σ.perm 0) :=
        σ.mono (by rw [← h2]; exact Fin.mk_le_mk.mpr (Nat.le_succ j))
      omega
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at hEq
      have htie0 := σ.tie j hj hEq
      have hv1 : σ.perm.symm ⟨j + 1, hj⟩ ≠ 0 := fun h =>
        h2 (by rw [← h, Equiv.apply_symm_apply])
      have hv2 : σ.perm.symm ⟨j, Nat.lt_of_succ_lt hj⟩ ≠ 0 := fun h =>
        by rw [h] at htie0; exact Nat.not_lt_zero _ htie0
      fin_index [coe_finRotate_symm_of_ne_zero hv1, coe_finRotate_symm_of_ne_zero hv2]

/-- Adjacent simplex obtained by crossing the facet opposite vertex `0`. -/
private def simplexUp {m N : ℕ} (σ : KuhnSimplex (m + 1) N)
    (hlt : σ.base (σ.perm 0) + 1 < N) : KuhnSimplex (m + 1) N where
  base := Function.update σ.base (σ.perm 0) (σ.base (σ.perm 0) + 1)
  perm := (finRotate (m + 1)).trans σ.perm
  mono := simplexUp_mono σ
  lt_N j := by
    by_cases hj : j = σ.perm 0
    · subst hj; simpa using hlt
    · simp [hj, σ.lt_N j]
  tie := simplexUp_tie σ

private lemma simplexDown_mono {m N : ℕ} (σ : KuhnSimplex (m + 1) N) :
    Monotone (Function.update σ.base (σ.perm (Fin.last m))
      (σ.base (σ.perm (Fin.last m)) - 1)) := by
  intro a b hab
  simp only [Function.update_apply]
  split_ifs with ha hb1 hb2
  · exact le_rfl
  · subst ha
    exact le_trans (Nat.sub_le _ _) (σ.mono hab)
  · subst hb2
    have hlt' : a < σ.perm (Fin.last m) := lt_of_le_of_ne hab ha
    have hlt_pred := base_pred_lt_of_perm_last σ (by omega)
    have hle1 : σ.base a ≤ σ.base ⟨(σ.perm (Fin.last m)).val - 1, by omega⟩ :=
      σ.mono (Fin.mk_le_mk.mpr (by omega))
    omega
  · exact σ.mono hab

private lemma simplexDown_tie {m N : ℕ} (σ : KuhnSimplex (m + 1) N)
    (hpos : 0 < σ.base (σ.perm (Fin.last m))) (j : ℕ) (hj : j + 1 < m + 1)
    (hEq : Function.update σ.base (σ.perm (Fin.last m))
        (σ.base (σ.perm (Fin.last m)) - 1) ⟨j, Nat.lt_of_succ_lt hj⟩ =
      Function.update σ.base (σ.perm (Fin.last m))
        (σ.base (σ.perm (Fin.last m)) - 1) ⟨j + 1, hj⟩) :
    ((finRotate (m + 1)).symm.trans σ.perm).symm ⟨j + 1, hj⟩ <
      ((finRotate (m + 1)).symm.trans σ.perm).symm ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  change finRotate (m + 1) (σ.perm.symm ⟨j + 1, hj⟩) <
    finRotate (m + 1) (σ.perm.symm ⟨j, Nat.lt_of_succ_lt hj⟩)
  by_cases h2 : (⟨j + 1, hj⟩ : Fin (m + 1)) = σ.perm (Fin.last m)
  · have h1 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (m + 1)) ≠ σ.perm (Fin.last m) :=
      fun h => by fin_index
    have hv2 : σ.perm.symm ⟨j + 1, hj⟩ = Fin.last m := by
      rw [h2]; exact Equiv.symm_apply_apply σ.perm (Fin.last m)
    have hv1 : σ.perm.symm ⟨j, Nat.lt_of_succ_lt hj⟩ ≠ Fin.last m := fun h =>
      h1 (by rw [← h, Equiv.apply_symm_apply])
    rw [hv2, finRotate_last]
    fin_index [coe_finRotate]
  · by_cases h1 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (m + 1)) = σ.perm (Fin.last m)
    · simp only [h1, Function.update_self, Function.update_of_ne h2] at hEq
      have hle1 : σ.base (σ.perm (Fin.last m)) ≤ σ.base ⟨j + 1, hj⟩ :=
        σ.mono (by rw [← h1]; exact Fin.mk_le_mk.mpr (Nat.le_succ j))
      omega
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at hEq
      have htie0 := σ.tie j hj hEq
      have hv1 : σ.perm.symm ⟨j, Nat.lt_of_succ_lt hj⟩ ≠ Fin.last m := fun h =>
        h1 (by rw [← h, Equiv.apply_symm_apply])
      have hv2 : σ.perm.symm ⟨j + 1, hj⟩ ≠ Fin.last m := fun h => by
        rw [h] at htie0
        have := (σ.perm.symm ⟨j, Nat.lt_of_succ_lt hj⟩).isLt
        change m < _ at htie0
        omega
      fin_index [coe_finRotate]

/-- Adjacent simplex obtained by crossing the facet opposite vertex `Fin.last (m + 1)`. -/
private def simplexDown {m N : ℕ} (σ : KuhnSimplex (m + 1) N)
    (hpos : 0 < σ.base (σ.perm (Fin.last m))) : KuhnSimplex (m + 1) N where
  base := Function.update σ.base (σ.perm (Fin.last m)) (σ.base (σ.perm (Fin.last m)) - 1)
  perm := (finRotate (m + 1)).symm.trans σ.perm
  mono := simplexDown_mono σ
  lt_N j := by
    by_cases hj : j = σ.perm (Fin.last m)
    · subst hj; simp only [Function.update_self]; have := σ.lt_N (σ.perm (Fin.last m)); omega
    · simp [hj, σ.lt_N j]
  tie := simplexDown_tie σ hpos

private lemma swap_lt_swap_of_lt {n : ℕ} {k₁ k₂ a b : Fin n} (hk : k₂.val = k₁.val + 1)
    (hab : a < b) (hne : ¬ (a = k₁ ∧ b = k₂)) :
    Equiv.swap k₁ k₂ a < Equiv.swap k₁ k₂ b := by
  fin_index [Equiv.swap_apply_def, hk]

/-- Adjacent simplex obtained by crossing the facet opposite an intermediate vertex `k`. -/
private def simplexSwap {m N : ℕ} (σ : KuhnSimplex (m + 1) N) {k : Fin (m + 2)}
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (m + 1))
    (h : ∀ j : Fin m, σ.perm (k.pred hk0) = j.succ →
      σ.perm (k.castPred hkl) = j.castSucc → σ.base j.castSucc ≠ σ.base j.succ) :
    KuhnSimplex (m + 1) N :=
  let sw := Equiv.swap (k.pred hk0) (k.castPred hkl)
  ⟨σ.base, sw.trans σ.perm, σ.mono, σ.lt_N, fun j hj hEq => by
    change sw.symm (σ.perm.symm ⟨j + 1, hj⟩) <
      sw.symm (σ.perm.symm ⟨j, Nat.lt_of_succ_lt hj⟩)
    rw [Equiv.symm_swap]
    refine swap_lt_swap_of_lt (by fin_index) (σ.tie j hj hEq) ?_
    rintro ⟨hp1, hp2⟩
    exact h ⟨j, by omega⟩ (by rw [← hp1, Equiv.apply_symm_apply]; rfl)
      (by rw [← hp2, Equiv.apply_symm_apply]; rfl) hEq⟩

private lemma simplexUp_vertex {m N : ℕ} (σ : KuhnSimplex (m + 1) N)
    (hlt : σ.base (σ.perm 0) + 1 < N) (r : Fin (m + 1)) :
    (simplexUp σ hlt).vertex r.castSucc = σ.vertex r.succ := by
  funext i
  simp only [KuhnSimplex.vertex_eq]
  congr 1
  funext j
  simp only [KuhnSimplex.cumVertex_apply, simplexUp, Equiv.symm_trans_apply]
  by_cases hj : j = σ.perm 0
  · subst hj
    have hr1 : ¬ m < r.castSucc.val := by simp only [Fin.val_castSucc]; have := r.isLt; omega
    have hr2 : (0 : ℕ) < r.succ.val := Nat.succ_pos _
    simp only [Function.update_self, Equiv.symm_apply_apply,
      (Equiv.symm_apply_eq (finRotate (m + 1))).mpr (finRotate_last m).symm, Fin.val_last,
      Fin.val_zero, hr1, hr2, ↓reduceIte]
  · rw [Function.update_of_ne hj]
    have hpos : σ.perm.symm j ≠ 0 := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
    fin_index [coe_finRotate_symm_of_ne_zero hpos]

private lemma simplexDown_vertex {m N : ℕ} (σ : KuhnSimplex (m + 1) N)
    (hpos : 0 < σ.base (σ.perm (Fin.last m))) (r : Fin (m + 1)) :
    (simplexDown σ hpos).vertex r.succ = σ.vertex r.castSucc := by
  funext i
  simp only [KuhnSimplex.vertex_eq]
  congr 1
  funext j
  simp only [KuhnSimplex.cumVertex_apply, simplexDown, Equiv.symm_trans_apply, Equiv.symm_symm]
  by_cases hj : j = σ.perm (Fin.last m)
  · subst hj
    have hr1 : (0 : ℕ) < r.succ.val := Nat.succ_pos _
    have hr2 : ¬ m < r.castSucc.val := by simp only [Fin.val_castSucc]; have := r.isLt; omega
    simp only [Function.update_self, Equiv.symm_apply_apply, finRotate_last, Fin.val_zero,
      Fin.val_last, hr1, hr2, ↓reduceIte, add_zero]
    omega
  · rw [Function.update_of_ne hj]
    have hne : σ.perm.symm j ≠ Fin.last m := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
    fin_index [coe_finRotate]

private lemma simplexSwap_vertex {m N : ℕ} (σ : KuhnSimplex (m + 1) N) {k : Fin (m + 2)}
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (m + 1))
    (h : ∀ j : Fin m, σ.perm (k.pred hk0) = j.succ →
      σ.perm (k.castPred hkl) = j.castSucc → σ.base j.castSucc ≠ σ.base j.succ)
    {r : Fin (m + 2)} (hr : r ≠ k) :
    (simplexSwap σ hk0 hkl h).vertex r = σ.vertex r := by
  funext i
  simp only [KuhnSimplex.vertex_eq]
  congr 1
  funext j
  simp only [KuhnSimplex.cumVertex_apply, simplexSwap, Equiv.symm_trans_apply, Equiv.symm_swap]
  congr 1
  have hiff : (Equiv.swap (k.pred hk0) (k.castPred hkl) (σ.perm.symm j)).val < r.val ↔
      (σ.perm.symm j).val < r.val := by
    fin_index [Equiv.swap_apply_def]
  simp only [hiff]

private def across {m N : ℕ} (σ : KuhnSimplex (m + 1) N) (k : Fin (m + 2))
    (h : IsInteriorFacet N σ k) : KuhnSimplex (m + 1) N :=
  if hk0 : k = 0 then simplexUp σ (h.1 hk0)
  else if hkl : k = Fin.last (m + 1) then simplexDown σ (h.2.1 hkl)
  else simplexSwap σ hk0 hkl (h.2.2 hk0 hkl)

private lemma isInteriorFacet_across {m N : ℕ} (σ : KuhnSimplex (m + 1) N) (k : Fin (m + 2))
    (h : IsInteriorFacet N σ k) :
    IsInteriorFacet N (across σ k h) (Cslib.Sperner.KuhnSimplex.mate k) := by
  have hl : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
  by_cases hk0 : k = 0
  · subst hk0
    simp only [across, ↓reduceDIte, Cslib.Sperner.KuhnSimplex.mate_zero]
    refine ⟨fun h' => absurd h' hl, fun _ => ?_, fun _ hkl => absurd rfl hkl⟩
    simp only [simplexUp, Equiv.trans_apply, finRotate_last, Function.update_self]
    omega
  · by_cases hkl : k = Fin.last (m + 1)
    · subst hkl
      simp only [across, hk0, ↓reduceDIte, Cslib.Sperner.KuhnSimplex.mate_last]
      refine ⟨fun _ => ?_, fun h' => absurd h'.symm hl, fun h' => absurd rfl h'⟩
      simp only [simplexDown, Equiv.trans_apply,
        (Equiv.symm_apply_eq (finRotate (m + 1))).mpr (finRotate_last m).symm, Function.update_self]
      have := σ.lt_N (σ.perm (Fin.last m))
      have := h.2.1 rfl
      omega
    · have hm := Cslib.Sperner.KuhnSimplex.mate_of_ne hk0 hkl
      simp only [across, hk0, hkl, ↓reduceDIte, hm]
      refine ⟨fun h' => absurd h' hk0, fun h' => absurd h' hkl, fun _ _ j hp1 hp2 hEq => ?_⟩
      simp only [simplexSwap, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at hp1 hp2
      have htie := σ.tie j.val (Nat.succ_lt_succ j.isLt) hEq
      have hj0 : (⟨j.val, Nat.lt_of_succ_lt (Nat.succ_lt_succ j.isLt)⟩ : Fin (m + 1)) =
          j.castSucc := rfl
      have hj1 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 1)) = j.succ := rfl
      rw [hj0, hj1, ← hp1, ← hp2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at htie
      fin_index

private lemma across_across {m N : ℕ} (σ : KuhnSimplex (m + 1) N) (k : Fin (m + 2))
    (h : IsInteriorFacet N σ k) :
    across (across σ k h) (Cslib.Sperner.KuhnSimplex.mate k)
      (isInteriorFacet_across σ k h) = σ := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [across, ↓reduceDIte, Cslib.Sperner.KuhnSimplex.mate_zero]
    apply KuhnSimplex.ext
    · funext j
      simp only [simplexDown, simplexUp, Equiv.trans_apply, finRotate_last, Function.update_self]
      by_cases hj : j = σ.perm 0 <;> simp [hj]
    · ext j; simp [simplexDown, simplexUp]
  · by_cases hkl : k = Fin.last (m + 1)
    · subst hkl
      simp only [across, hk0, ↓reduceDIte, Cslib.Sperner.KuhnSimplex.mate_last]
      apply KuhnSimplex.ext
      · funext j
        simp only [simplexUp, simplexDown, Equiv.trans_apply,
          (Equiv.symm_apply_eq (finRotate (m + 1))).mpr (finRotate_last m).symm,
          Function.update_self]
        by_cases hj : j = σ.perm (Fin.last m)
        · subst hj
          simp only [Function.update_self]
          have := h.2.1 rfl
          omega
        · simp [hj]
      · ext j; simp [simplexUp, simplexDown]
    · have hm := Cslib.Sperner.KuhnSimplex.mate_of_ne hk0 hkl
      simp only [across, hk0, hkl, ↓reduceDIte, hm]
      apply KuhnSimplex.ext
      · rfl
      · ext j; simp [simplexSwap]

private lemma across_ne {m N : ℕ} (σ : KuhnSimplex (m + 1) N) (k : Fin (m + 2))
    (h : IsInteriorFacet N σ k) :
    (across σ k h, Cslib.Sperner.KuhnSimplex.mate k) ≠ (σ, k) := by
  intro heq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  by_cases hk0 : k = 0
  · subst hk0
    rw [Cslib.Sperner.KuhnSimplex.mate_zero] at h2
    exact Fin.last_pos.ne' h2
  · by_cases hkl : k = Fin.last (m + 1)
    · subst hkl
      rw [Cslib.Sperner.KuhnSimplex.mate_last] at h2
      exact Fin.last_pos.ne' h2.symm
    · have hp := congrArg (fun t => t.perm (k.pred hk0)) h1
      simp only [across, hk0, hkl, ↓reduceDIte, simplexSwap, Equiv.trans_apply,
        Equiv.swap_apply_left] at hp
      have := σ.perm.injective hp
      fin_index

private lemma isDoor_across {m N : ℕ} {c : (Fin (m + 2) → ℕ) → Fin (m + 2)}
    {σ : KuhnSimplex (m + 1) N} {k : Fin (m + 2)} (hd : IsDoor c σ k)
    (h : IsInteriorFacet N σ k) :
    IsDoor c (across σ k h) (Cslib.Sperner.KuhnSimplex.mate k) := by
  intro r
  obtain ⟨j, hjk, hjr⟩ := hd r
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hjk
    refine ⟨j'.castSucc, by
      rw [Cslib.Sperner.KuhnSimplex.mate_zero]
      exact (Fin.castSucc_lt_last j').ne, ?_⟩
    simpa [across, simplexUp_vertex] using hjr
  · by_cases hkl : k = Fin.last (m + 1)
    · subst hkl
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hjk
      refine ⟨j'.succ, by
        rw [Cslib.Sperner.KuhnSimplex.mate_last]
        exact Fin.succ_ne_zero j', ?_⟩
      simpa [across, hk0, simplexDown_vertex] using hjr
    · refine ⟨j, by
        rw [Cslib.Sperner.KuhnSimplex.mate_of_ne hk0 hkl]
        exact hjk, ?_⟩
      simpa [across, hk0, hkl, simplexSwap_vertex _ hk0 hkl _ hjk] using hjr

private def pivot (N : ℕ) {m : ℕ}
    (p : KuhnSimplex (m + 1) N × Fin (m + 2)) : KuhnSimplex (m + 1) N × Fin (m + 2) :=
  if h : IsInteriorFacet N p.1 p.2 then (across p.1 p.2 h, Cslib.Sperner.KuhnSimplex.mate p.2)
  else p

private lemma int_pairs_even (m N : ℕ) {c : (Fin (m + 2) → ℕ) → Fin (m + 2)}
    (hc : IsSpernerColoring (m + 1) N c) :
    Even ((goodFacetPairs m N c).filter (fun p =>
      ¬ (p.2 = 0 ∧ p.1.base (p.1.perm 0) + 1 = N))).card := by
  refine Finset.even_card_of_involution (pivot N) ?_ ?_ ?_
  · rintro ⟨σ, k⟩ hp
    obtain ⟨hpG, hpNotB⟩ := mem_filter.mp hp
    have hd : IsDoor c σ k := (mem_filter.mp hpG).2
    have hi := isInteriorFacet_of_isDoor_ne hc hd hpNotB
    simp only [pivot, hi, ↓reduceDIte, mem_filter, goodFacetPairs, mem_product,
      mem_allKuhnSimplices, mem_univ, and_self, true_and]
    refine ⟨isDoor_across hd hi, ?_⟩
    rintro ⟨hm0, hmax⟩
    have := isInteriorFacet_across σ k hi
    rw [hm0] at this
    exact not_isInteriorFacet_zero hmax this
  · rintro ⟨σ, k⟩ hp
    obtain ⟨hpG, hpNotB⟩ := mem_filter.mp hp
    have hi := isInteriorFacet_of_isDoor_ne hc (mem_filter.mp hpG).2 hpNotB
    have hi' := isInteriorFacet_across σ k hi
    simp only [pivot, hi, hi', ↓reduceDIte]
    exact Prod.ext (across_across σ k hi) (Cslib.Sperner.KuhnSimplex.mate_mate k)
  · rintro ⟨σ, k⟩ hp
    obtain ⟨hpG, hpNotB⟩ := mem_filter.mp hp
    have hi := isInteriorFacet_of_isDoor_ne hc (mem_filter.mp hpG).2 hpNotB
    simp only [pivot, hi, ↓reduceDIte]
    exact across_ne σ k hi

/-! ### Boundary face bijection (`v (m + 1) = 0`) -/

private lemma cumToBary_snoc_N {m N : ℕ} (y : Fin m → ℕ) :
    cumToBary N (Fin.snoc y N) = Fin.snoc (cumToBary N y) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]
    simp only [cumToBary, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, lt_self_iff_false, Nat.add_sub_cancel]
    rw [show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m from rfl, Fin.snoc_last,
      Nat.sub_self]
  · rw [Fin.snoc_castSucc]
    cases m with
    | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      rw [Fin.castSucc_zero, cumToBary_zero, cumToBary_zero_of_zero,
        show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    | succ m =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.castSucc_zero, cumToBary_zero, cumToBary_zero,
          show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, Fin.snoc_castSucc]
      · rw [cumToBary_succ_castSucc]
        refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, cumToBary_last]
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, cumToBary_succ_castSucc]

private def liftPerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cons (Fin.last m) (fun i => (π i).castSucc)
  invFun j := if h : j.val < m then (π.symm ⟨j.val, h⟩).succ else 0
  left_inv i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp
  right_inv j := by
    by_cases h : j.val < m
    · simp [h]
    · have hj : j = Fin.last m := Fin.ext (by change j.val = m; have := j.isLt; omega)
      subst hj
      simp

private def unliftPerm {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (h0 : π 0 = Fin.last m) :
    Equiv.Perm (Fin m) where
  toFun i :=
    ⟨(π i.succ).val, by
      have hne : π i.succ ≠ Fin.last m := by
        rw [← h0]; exact π.injective.ne (Fin.succ_ne_zero i)
      exact Fin.lt_last_iff_ne_last.mpr hne⟩
  invFun i :=
    ⟨(π.symm i.castSucc).val - 1, by
      have hne : π.symm i.castSucc ≠ 0 := fun h => by
        have := congrArg π h
        rw [Equiv.apply_symm_apply, h0] at this
        exact (Fin.castSucc_lt_last i).ne this
      have hpos : 0 < (π.symm i.castSucc).val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
      have := (π.symm i.castSucc).isLt
      omega⟩
  left_inv i := by
    ext
    dsimp only
    have hne : π i.succ ≠ Fin.last m := by
      rw [← h0]; exact π.injective.ne (Fin.succ_ne_zero i)
    have hcast : (⟨(π i.succ).val, Fin.lt_last_iff_ne_last.mpr hne⟩ : Fin m).castSucc =
        π i.succ := Fin.ext rfl
    rw [hcast, Equiv.symm_apply_apply]
    simp
  right_inv i := by
    ext
    dsimp only
    have hpos : 0 < (π.symm i.castSucc).val := by
      by_contra hz
      have h0' : π.symm i.castSucc = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have := congrArg π h0'
      rw [Equiv.apply_symm_apply, h0] at this
      exact (Fin.castSucc_lt_last i).ne this
    have hmk : (⟨(π.symm i.castSucc).val - 1 + 1, by omega⟩ : Fin (m + 1)) =
        π.symm i.castSucc := Fin.ext (by dsimp; omega)
    change (π ⟨(π.symm i.castSucc).val - 1 + 1, _⟩).val = i.val
    rw [hmk, Equiv.apply_symm_apply]
    rfl

private def liftSimplex {m N : ℕ} (hN : 1 ≤ N) (τ : KuhnSimplex m N) :
    KuhnSimplex (m + 1) N where
  base := Fin.snoc τ.base (N - 1)
  perm := liftPerm τ.perm
  mono := by
    refine Fin.lastCases (fun b hb => ?_) (fun a => Fin.lastCases (fun hab => ?_) (fun b hab => ?_))
    · have hb_eq : b = Fin.last m := Fin.eq_last_of_not_lt (by fin_index)
      subst hb_eq
      exact le_rfl
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have := τ.lt_N a
      omega
    · simp only [Fin.snoc_castSucc]
      exact τ.mono (Fin.castSucc_le_castSucc_iff.mp hab)
  lt_N := by
    refine Fin.lastCases ?_ (fun j => ?_)
    · simp only [Fin.snoc_last]; omega
    · simp only [Fin.snoc_castSucc]; exact τ.lt_N j
  tie := fun j hj hEq => by
    by_cases h2 : j + 1 < m
    · have h1 : j < m := by omega
      have hEq' : τ.base ⟨j, h1⟩ = τ.base ⟨j + 1, h2⟩ := by
        simpa [Fin.snoc, h1, h2] using hEq
      have htie0 := τ.tie j h2 hEq'
      simp only [liftPerm, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte]
      exact Fin.succ_lt_succ_iff.mpr htie0
    · have h1 : j < m := by omega
      simp [liftPerm, h1, h2]

private def unliftSimplex {m N : ℕ} (σ : KuhnSimplex (m + 1) N)
    (h0 : σ.perm 0 = Fin.last m) : KuhnSimplex m N where
  base := Fin.init σ.base
  perm := unliftPerm σ.perm h0
  mono := fun _ _ hab => σ.mono (Fin.castSucc_le_castSucc_iff.mpr hab)
  lt_N := fun j => σ.lt_N j.castSucc
  tie := fun j hj hEq => by
    have htie0 := σ.tie j (by omega) hEq
    change (unliftPerm σ.perm h0).symm ⟨j + 1, hj⟩ <
      (unliftPerm σ.perm h0).symm ⟨j, Nat.lt_of_succ_lt hj⟩
    simp only [unliftPerm, Equiv.coe_fn_symm_mk, Fin.lt_def]
    have hpos1 : 0 < (σ.perm.symm ⟨j + 1, by omega⟩).val := by
      by_contra hz
      have h0' : σ.perm.symm ⟨j + 1, by omega⟩ = 0 :=
        Fin.ext (by simp only [Fin.val_zero]; omega)
      have := congrArg σ.perm h0'
      rw [Equiv.apply_symm_apply, h0, Fin.ext_iff, Fin.val_mk, Fin.val_last] at this
      omega
    exact Nat.sub_lt_sub_right hpos1 htie0

private lemma unliftSimplex_liftSimplex {m N : ℕ} (hN : 1 ≤ N) (τ : KuhnSimplex m N) :
    unliftSimplex (liftSimplex hN τ) (by simp [liftSimplex, liftPerm]) = τ := by
  apply KuhnSimplex.ext
  · simp [unliftSimplex, liftSimplex, Fin.init_snoc]
  · ext j
    simp [unliftSimplex, liftSimplex, unliftPerm, liftPerm]

private lemma liftSimplex_unliftSimplex {m N : ℕ} (hN : 1 ≤ N) (σ : KuhnSimplex (m + 1) N)
    (h0 : σ.perm 0 = Fin.last m) (hmax : σ.base (Fin.last m) + 1 = N) :
    liftSimplex hN (unliftSimplex σ h0) = σ := by
  apply KuhnSimplex.ext
  · change Fin.snoc (Fin.init σ.base) (N - 1) = σ.base
    rw [show N - 1 = σ.base (Fin.last m) from by omega]
    exact Fin.snoc_init_self σ.base
  · ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [liftSimplex, liftPerm, h0]
    · simp [liftSimplex, unliftSimplex, liftPerm, unliftPerm]

private lemma liftSimplex_vertex_succ {m N : ℕ} (hN : 1 ≤ N) (τ : KuhnSimplex m N)
    (r : Fin (m + 1)) :
    (liftSimplex hN τ).vertex r.succ = Fin.snoc (τ.vertex r) 0 := by
  rw [KuhnSimplex.vertex_eq, KuhnSimplex.vertex_eq, ← cumToBary_snoc_N]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Fin.snoc_last, KuhnSimplex.cumVertex_apply, liftSimplex]
    have hp : (liftPerm τ.perm).symm (Fin.last m) = 0 := by simp [liftPerm]
    simp only [hp, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
    omega
  · simp only [Fin.snoc_castSucc, KuhnSimplex.cumVertex_apply, liftSimplex]
    have hp : ((liftPerm τ.perm).symm j.castSucc).val = (τ.perm.symm j).val + 1 := by
      simp [liftPerm, j.isLt]
    simp [hp]

private def restrictColoring (m : ℕ) (c : (Fin (m + 2) → ℕ) → Fin (m + 2))
    (v : Fin (m + 1) → ℕ) : Fin (m + 1) :=
  let col := c (Fin.snoc v 0)
  if h : col.val < m + 1 then ⟨col.val, h⟩ else 0

private lemma restrictColoring_castSucc {m N : ℕ} {c : (Fin (m + 2) → ℕ) → Fin (m + 2)}
    (hc : IsSpernerColoring (m + 1) N c) {v : Fin (m + 1) → ℕ} (hv : ∑ i, v i = N) :
    (restrictColoring m c v).castSucc = c (Fin.snoc v 0) := by
  have hsum : ∑ i : Fin (m + 2), Fin.snoc v 0 i = N := by
    simpa [Fin.sum_univ_castSucc] using hv
  have hsp := hc (Fin.snoc v 0) hsum
  have hlt : (c (Fin.snoc v 0)).val < m + 1 := by
    by_contra hge
    have hlast : c (Fin.snoc v 0) = Fin.last (m + 1) := by
      ext
      simp only [Fin.val_last]
      have := (c (Fin.snoc v 0)).isLt
      omega
    rw [hlast, Fin.snoc_last] at hsp
    exact hsp rfl
  ext
  simp [restrictColoring, hlt]

private lemma isSpernerColoring_restrictColoring (m : ℕ) {N : ℕ}
    {c : (Fin (m + 2) → ℕ) → Fin (m + 2)} (hc : IsSpernerColoring (m + 1) N c) :
    IsSpernerColoring m N (restrictColoring m c) := by
  intro v hv
  have hsum : ∑ i : Fin (m + 2), Fin.snoc v 0 i = N := by
    simpa [Fin.sum_univ_castSucc] using hv
  have hsp := hc (Fin.snoc v 0) hsum
  rw [← restrictColoring_castSucc hc hv, Fin.snoc_castSucc] at hsp
  exact hsp

private lemma bdry_pairs_card_eq (m : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {c : (Fin (m + 2) → ℕ) → Fin (m + 2)} (hc : IsSpernerColoring (m + 1) N c) :
    ((goodFacetPairs m N c).filter (fun p =>
      p.2 = 0 ∧ p.1.base (p.1.perm 0) + 1 = N)).card =
    ((allKuhnSimplices m N).filter (KuhnSimplex.IsRainbow (restrictColoring m c))).card := by
  symm
  refine Finset.card_nbij (fun τ => (liftSimplex hN τ, 0)) ?_ ?_ ?_
  · intro τ hτ
    simp only [mem_coe, mem_filter, mem_allKuhnSimplices, true_and] at hτ
    simp only [mem_coe, mem_filter, goodFacetPairs, mem_product, mem_allKuhnSimplices,
      mem_univ, and_self, true_and]
    refine ⟨fun r => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hτ.2 r
      refine ⟨j.succ, Fin.succ_ne_zero j, ?_⟩
      rw [liftSimplex_vertex_succ hN τ j, ← restrictColoring_castSucc hc (τ.vertex_sum j)]
      exact congrArg Fin.castSucc hj
    · simp only [liftSimplex, liftPerm, Equiv.coe_fn_mk, Fin.cons_zero, Fin.snoc_last]
      omega
  · intro τ₁ _ τ₂ _ hEq
    have h1 : liftSimplex hN τ₁ = liftSimplex hN τ₂ := congrArg Prod.fst hEq
    rw [← unliftSimplex_liftSimplex hN τ₁, ← unliftSimplex_liftSimplex hN τ₂]
    simp only [h1]
  · rintro ⟨σ, k⟩ hp
    simp only [mem_coe, mem_filter, goodFacetPairs, mem_product, mem_allKuhnSimplices,
      mem_univ, and_self, true_and] at hp
    obtain ⟨hd, rfl, hmax⟩ := hp
    have h0 := perm_zero_eq_last_of_base_add_one σ hmax
    refine ⟨unliftSimplex σ h0, ?_,
      Prod.ext (liftSimplex_unliftSimplex hN σ h0 (h0 ▸ hmax)) rfl⟩
    simp only [mem_coe, mem_filter, mem_allKuhnSimplices, true_and]
    rw [KuhnSimplex.IsRainbow, Fintype.bijective_iff_surjective_and_card, and_iff_left rfl]
    intro r
    obtain ⟨j, hj, hjc⟩ := hd r
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
    refine ⟨j', ?_⟩
    have hsnoc : Fin.snoc ((unliftSimplex σ h0).vertex j') 0 = σ.vertex j'.succ := by
      have hlift := liftSimplex_unliftSimplex hN σ h0 (h0 ▸ hmax)
      simpa [hlift] using (liftSimplex_vertex_succ hN (unliftSimplex σ h0) j').symm
    apply Fin.castSucc_injective (m + 1)
    rw [restrictColoring_castSucc hc ((unliftSimplex σ h0).vertex_sum j'), hsnoc, hjc]

/-- **Sperner's Lemma (Freudenthal / Kuhn Triangulation):**
For any dimension `d : ℕ`, subdivision `N ≥ 1`, and proper Sperner coloring
`c : (Fin (d + 1) → ℕ) → Fin (d + 1)` on `Δ_d(N)`, the number of rainbow Kuhn `d`-simplices
in `Δ_d(N)` is **odd**. -/
theorem odd_card_isRainbow (d : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (hc : IsSpernerColoring d N c) :
    Odd ((allKuhnSimplices d N).filter (KuhnSimplex.IsRainbow c)).card := by
  induction d with
  | zero =>
    let σ₀ : KuhnSimplex 0 N :=
      ⟨Fin.elim0, Equiv.refl _, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun _ hj => by omega⟩
    have hall : allKuhnSimplices 0 N = {σ₀} := by
      ext σ
      simp only [mem_singleton]
      exact ⟨fun _ => KuhnSimplex.ext (funext fun i => Fin.elim0 i)
          (Equiv.ext fun i => Fin.elim0 i),
        fun h => h ▸ mem_allKuhnSimplices σ₀⟩
    have hrb : σ₀.IsRainbow c :=
      ⟨fun a b _ => Fin.eq_zero a ▸ (Fin.eq_zero b).symm,
        fun y => ⟨0, (Fin.eq_zero (c (σ₀.vertex 0))).trans (Fin.eq_zero y).symm⟩⟩
    rw [hall, Finset.filter_singleton, ite_eq_left_iff.mpr fun h => absurd hrb h,
      Finset.card_singleton]
    exact odd_one
  | succ m ih =>
    rw [← odd_card_goodFacetPairs_iff,
      ← card_filter_add_card_filter_not (fun p : KuhnSimplex (m + 1) N × Fin (m + 2) =>
        p.2 = 0 ∧ p.1.base (p.1.perm 0) + 1 = N) (s := goodFacetPairs m N c),
      bdry_pairs_card_eq m hN hc]
    exact (ih (restrictColoring m c) (isSpernerColoring_restrictColoring m hc)).add_even
      (int_pairs_even m N hc)

/-- **Existence form of Sperner's Lemma:** every proper Sperner coloring of `Δ_d(N)` (`N ≥ 1`)
has at least one rainbow Kuhn simplex. -/
theorem exists_isRainbow (d : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (hc : IsSpernerColoring d N c) :
    ∃ σ : KuhnSimplex d N, σ.IsRainbow c := by
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (odd_card_isRainbow d hN c hc).pos
  exact ⟨σ, (mem_filter.mp hσ).2⟩

end ParityProof

end Cslib.Sperner.Simplex
