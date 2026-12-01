/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.PortObstruction
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Symmetric kernels with sparse rows

[OpenAI2026HamiltonianPermanent, Corollary 4.3]: if a symmetric stochastic matrix `P` on `n ≥ 2`
states, with at most `d ≥ 1` positive entries in each row, has a squared-distance Poincaré bound
`β` for the uniform law in every space of a family of complete CAT(0) spaces without ports, then
`n` is at most exponential in `β log d` (`Cslib.RotationMap.card_lt_pow_of_sparse`).

The proof is the paper's. Put `⌈d P_ij⌉` edges between `i ≠ j` and pad each vertex with loops to
degree `2d`; this is possible because the row has at most `d` positive entries summing to one
(`Cslib.RotationMap.sum_arcs_le`). The walk on this `2d`-regular multigraph
(`Cslib.RotationMap.ofSparse`) dominates `P / 2` off the diagonal, so it has Poincaré bound
`2β`, and the port obstruction for regular graphs (`Cslib.RotationMap.card_lt_pow_of_not_hasPorts`)
applies.

## Main definitions

* `Cslib.RotationMap.ofSparse`: the regular multigraph of a sparse symmetric matrix.

## Main results

* `Cslib.RotationMap.card_lt_pow_of_sparse`: Corollary 4.3.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Corollary 4.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.RotationMap

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The number of edges between `i` and `j ≠ i`: `⌈d P_ij⌉`. -/
@[expose] noncomputable def arcs (P : V → V → ℝ) (d : ℕ) (i j : V) : ℕ :=
  if i = j then 0 else ⌈(d : ℝ) * P i j⌉₊

omit [Fintype V] in
theorem arcs_symm {P : V → V → ℝ} (hsym : ∀ i j, P i j = P j i) (d : ℕ) (i j : V) :
    arcs P d i j = arcs P d j i := by
  unfold arcs
  by_cases h : i = j
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hsym]

/-- **A row of a sparse stochastic matrix needs at most `2d` edges.** -/
theorem sum_arcs_le {P : V → V → ℝ} {d : ℕ} (hP0 : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hsparse : ∀ i, #{j | 0 < P i j} ≤ d) (i : V) : ∑ j, arcs P d i j ≤ 2 * d := by
  have hle : ∀ j, (arcs P d i j : ℝ) ≤ d * P i j + if 0 < P i j then 1 else 0 := by
    intro j
    unfold arcs
    split_ifs with h1 h2 h2
    · rw [Nat.cast_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP0 i j)) zero_le_one
    · rw [Nat.cast_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (hP0 i j)
    · exact (Nat.ceil_lt_add_one (by positivity)).le
    · have hz : P i j = 0 := le_antisymm (not_lt.1 h2) (hP0 i j)
      simp [hz]
  have hsum : (∑ j, arcs P d i j : ℝ) ≤ 2 * d := by
    calc (∑ j, arcs P d i j : ℝ) ≤ ∑ j, ((d : ℝ) * P i j + if 0 < P i j then 1 else 0) := by
          exact sum_le_sum fun j _ => hle j
      _ = d * ∑ j, P i j + #{j | 0 < P i j} := by
          rw [sum_add_distrib, ← mul_sum, sum_boole]
      _ ≤ d * 1 + d := by
          rw [hrow]
          exact add_le_add le_rfl (by exact_mod_cast hsparse i)
      _ = 2 * d := by ring
  exact_mod_cast hsum

/-- The darts at `i`: an edge towards some `j` with its index, or a loop. -/
abbrev Dart (P : V → V → ℝ) (d : ℕ) (i : V) : Type :=
  (Σ j : V, Fin (arcs P d i j)) ⊕ Fin (2 * d - ∑ j, arcs P d i j)

variable {P : V → V → ℝ} {d : ℕ}

theorem card_dart (hP0 : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hsparse : ∀ i, #{j | 0 < P i j} ≤ d) (i : V) : Fintype.card (Dart P d i) = 2 * d := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have := sum_arcs_le hP0 hrow hsparse i
  omega

/-- The labelling of the darts at each vertex by `Fin (2d)`. -/
@[expose] noncomputable def dartEquiv (hP0 : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hsparse : ∀ i, #{j | 0 < P i j} ≤ d) (i : V) : Dart P d i ≃ Fin (2 * d) :=
  Fintype.equivFinOfCardEq (card_dart hP0 hrow hsparse i)

/-- The rotation map on darts: an edge towards `j` is seen from `j`; a loop stays. -/
@[expose] noncomputable def rotDart (hsym : ∀ i j, P i j = P j i) (hP0 : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hsparse : ∀ i, #{j | 0 < P i j} ≤ d) (p : V × Fin (2 * d)) :
    V × Fin (2 * d) :=
  match (dartEquiv hP0 hrow hsparse p.1).symm p.2 with
  | .inl ⟨j, k⟩ => (j, dartEquiv hP0 hrow hsparse j
      (.inl ⟨p.1, Fin.cast (arcs_symm hsym d p.1 j) k⟩))
  | .inr _ => p

theorem rotDart_involutive (hsym : ∀ i j, P i j = P j i) (hP0 : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hsparse : ∀ i, #{j | 0 < P i j} ≤ d) :
    Function.Involutive (rotDart hsym hP0 hrow hsparse) := by
  rintro ⟨i, a⟩
  unfold rotDart
  rcases h : (dartEquiv hP0 hrow hsparse i).symm a with ⟨j, k⟩ | l
  · simp only [Equiv.symm_apply_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [← h, Equiv.apply_symm_apply]
  · simp only [h]

/-- **The `2d`-regular multigraph of a sparse symmetric stochastic matrix.** -/
@[expose] noncomputable def ofSparse (hsym : ∀ i j, P i j = P j i) (hP0 : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hsparse : ∀ i, #{j | 0 < P i j} ≤ d) :
    RotationMap V (Fin (2 * d)) where
  rot := rotDart hsym hP0 hrow hsparse
  rot_involutive := rotDart_involutive hsym hP0 hrow hsparse

/-- The squared edge lengths at a vertex: `⌈d P_ij⌉` copies of each `|f i, f j|²`. -/
theorem sum_dist_ofSparse (hsym : ∀ i j, P i j = P j i) (hP0 : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hsparse : ∀ i, #{j | 0 < P i j} ≤ d) {X : Type*}
    [PseudoMetricSpace X] (f : V → X) (i : V) :
    ∑ a, dist (f i) (f ((ofSparse hsym hP0 hrow hsparse).rot (i, a)).1) ^ 2 =
      ∑ j, (arcs P d i j : ℝ) * dist (f i) (f j) ^ 2 := by
  rw [← (dartEquiv hP0 hrow hsparse i).sum_comp]
  simp only [ofSparse, rotDart, Equiv.symm_apply_apply, Fintype.sum_sum_type,
    Fintype.sum_sigma, dist_self]
  simp

/-- **Domination**: the walk on the multigraph has at least half the energy of `P`. -/
theorem energy_le_ofSparse (hsym : ∀ i j, P i j = P j i) (hP0 : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hsparse : ∀ i, #{j | 0 < P i j} ≤ d) (hd : 1 ≤ d)
    [Nonempty V] {X : Type*} [PseudoMetricSpace X] (f : V → X) :
    𝔼 i, ∑ j, P i j * dist (f i) (f j) ^ 2 ≤
      2 * 𝔼 p : V × Fin (2 * d),
        dist (f p.1) (f ((ofSparse hsym hP0 hrow hsparse).rot p).1) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Fintype.expect_prod_type]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hrowle : ∀ i, ∑ j, P i j * dist (f i) (f j) ^ 2 ≤
      (∑ a : Fin (2 * d), dist (f i) (f ((ofSparse hsym hP0 hrow hsparse).rot (i, a)).1) ^ 2) /
        d := by
    intro i
    rw [sum_dist_ofSparse, le_div_iff₀ hd0, sum_mul]
    refine sum_le_sum fun j _ => ?_
    unfold arcs
    split_ifs with h
    · subst h; simp
    · have := Nat.le_ceil ((d : ℝ) * P i j)
      have hsq := sq_nonneg (dist (f i) (f j))
      nlinarith
  calc (∑ i, ∑ j, P i j * dist (f i) (f j) ^ 2) / Fintype.card V
      ≤ (∑ i, (∑ a : Fin (2 * d),
          dist (f i) (f ((ofSparse hsym hP0 hrow hsparse).rot (i, a)).1) ^ 2) / d) /
          Fintype.card V := by
        gcongr with i
        exact hrowle i
    _ = 2 * ((∑ i, (∑ a : Fin (2 * d),
          dist (f i) (f ((ofSparse hsym hP0 hrow hsparse).rot (i, a)).1) ^ 2) /
          ((2 * d : ℕ) : ℝ)) / Fintype.card V) := by
        rw [← sum_div, ← sum_div, Nat.cast_mul, Nat.cast_ofNat]
        field_simp

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompleteCAT0Space (X i)]

omit [DecidableEq V] in
/-- **Symmetric kernels with sparse rows** [OpenAI2026HamiltonianPermanent, Corollary 4.3]: a
symmetric stochastic matrix with at most `d ≥ 1` positive entries per row and a squared-distance
Poincaré bound `β ≥ 0` for the uniform law in every space of a family without ports has fewer than
`(16 d) ^ (2 ⌈7000 (1 + 2β)⌉)` states. -/
theorem card_lt_pow_of_sparse (hno : ¬HasPorts X) (hV : 2 ≤ Fintype.card V)
    (hsym : ∀ i j, P i j = P j i) (hP0 : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hsparse : ∀ i, #{j | 0 < P i j} ≤ d) (hd : 1 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (hpoinc : ∀ k (f : V → X k),
      (𝔼 i, 𝔼 j, dist (f i) (f j) ^ 2) ≤ β * 𝔼 i, ∑ j, P i j * dist (f i) (f j) ^ 2) :
    Fintype.card V < (8 * (2 * d)) ^ (2 * ⌈7000 * (1 + 2 * β)⌉₊) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  have h := (ofSparse hsym hP0 hrow hsparse).card_lt_pow_of_not_hasPorts (b := 2 * β)
    (by positivity) hV (fun k f => by
      change (𝔼 i, 𝔼 j, dist (f i) (f j) ^ 2) ≤ 2 * β * 𝔼 p : V × Fin (2 * d),
        dist (f p.1) (f ((ofSparse hsym hP0 hrow hsparse).rot p).1) ^ 2
      refine (hpoinc k f).trans ?_
      have := energy_le_ofSparse hsym hP0 hrow hsparse hd f
      calc β * 𝔼 i, ∑ j, P i j * dist (f i) (f j) ^ 2
          ≤ β * (2 * 𝔼 p : V × Fin (2 * d),
            dist (f p.1) (f ((ofSparse hsym hP0 hrow hsparse).rot p).1) ^ 2) :=
            mul_le_mul_of_nonneg_left this hβ
        _ = 2 * β * 𝔼 p : V × Fin (2 * d),
            dist (f p.1) (f ((ofSparse hsym hP0 hrow hsparse).rot p).1) ^ 2 := by ring) hno
  simpa [Fintype.card_fin] using h

end Cslib.RotationMap
