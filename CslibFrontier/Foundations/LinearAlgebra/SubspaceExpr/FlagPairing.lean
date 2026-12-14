/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.FlagGrid
import Mathlib.Tactic.Ring

/-!
# The pairing of flags

The *pairing* of two finite flags is `⟨F, G⟩ = 𝔼[FG]` under their pair law
[OpenAI2026HamiltonianPermanent, Section 9.3]. In Abel form,
`⟨F, G⟩ = Σ_{k, l} Δa_k Δb_l dim_*(F_k ∩ G_l)` (`Cslib.SubspaceExpr.Flag.pairing`), where
`Δa_0 = a_0` and `Δa_k = a_k - a_{k-1}` are the jumps of the levels.

A flag `P` is *represented* on the grid of two flags `X, Y` by a chain of upper sets `S` when its
thresholds are universally the subspaces `U_{S j}` of the grid
(`Cslib.SubspaceExpr.Flag.Represents`); the chain then represents a function on the grid. Fix the
weights `ν` of the grid (`Cslib.SubspaceExpr.Flag.gridMass`), the increments of the modular
valuation `S ↦ dim_* U_S` along an enumeration. They are nonnegative, and the pairing of two flags
represented on the same grid is the sum of the product of their functions against `ν`
(`Cslib.SubspaceExpr.Flag.pairing_eq_sum`).
The flags `X` and `Y` are represented by their rows and columns.

For `α, β ≥ 0`, the *grid combination* `αX + βY` (`Cslib.SubspaceExpr.Flag.comb`) is the flag of
upper level sets of the function `α a + β b` on the grid, represented by the initial segments of a
decreasing enumeration of the grid. For every third flag `Q`,
`⟨Q, αX + βY⟩ ≥ α ⟨Q, X⟩ + β ⟨Q, Y⟩` (`Cslib.SubspaceExpr.Flag.pairing_comb_ge`): for each threshold
`Q_k` the pairing is a Choquet sum of the supermodular function `S ↦ dim_*(Q_k ∩ U_S)`, and Choquet
sums are concave; the first threshold `Q_0 = X` gives a modular function, hence equality.

## Main definitions

* `Cslib.SubspaceExpr.Flag.pairing`, `Cslib.SubspaceExpr.Flag.Represents`,
  `Cslib.SubspaceExpr.Flag.gridMass`, `Cslib.SubspaceExpr.Flag.comb`.

## Main results

* `Cslib.SubspaceExpr.Flag.pairing_eq_sum`, `Cslib.SubspaceExpr.Flag.pairing_comb_ge`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 9.3 and the proof
  of Proposition 9.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.Order

namespace Cslib.SubspaceExpr

universe u

variable {K : Type u} {J : Type*} [Field K]

namespace Flag

variable (F G : Flag K J) (D : DimCalculus K J)

/-- The levels as a sequence, zero beyond the last. -/
@[expose] def lev (k : ℕ) : ℝ := if h : k < F.n then F.a ⟨k, h⟩ else 0

theorem lev_of_lt {k : ℕ} (hk : k < F.n) : F.lev k = F.a ⟨k, hk⟩ := by
  simp [lev, hk]

private theorem delta_lev_nonneg {j : ℕ} (hj0 : 0 < j) (hj : j < F.n) : 0 ≤ delta F.lev j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj0
  simp only [zero_add] at *
  rw [delta, sub_nonneg, F.lev_of_lt hj, F.lev_of_lt (by omega)]
  exact F.a_mono (Fin.mk_le_mk.mpr (by omega))

/-- **The pairing** `⟨F, G⟩ = 𝔼[FG]` under the pair law, in Abel form
`Σ_{k, l} Δa_k Δb_l dim_*(F_k ∩ G_l)`. -/
@[expose] noncomputable def pairing : ℝ :=
  ∑ k ∈ range F.n, ∑ l ∈ range G.n, delta F.lev k * delta G.lev l * F.pairDim G D k l

theorem pairDim_comm (k l : ℕ) : F.pairDim G D k l = G.pairDim F D l k :=
  D.dim_eq_of_eval_eq fun _ _ _ Sub => by rw [PPExpr.eval_inf, PPExpr.eval_inf, inf_comm]

theorem pairing_comm : F.pairing G D = G.pairing F D := by
  rw [pairing, pairing, sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [pairDim_comm, mul_comm (delta F.lev k)]

/-! ### Flags represented on a grid -/

/-- A flag `P` is *represented* on the grid of `X, Y` by a chain `S` of upper sets: its thresholds
are universally the subspaces `U_{S j}`. -/
structure Represents (X Y P : Flag K J) (S : ℕ → Finset (Fin X.n × Fin Y.n)) : Prop where
  upper : ∀ j < P.n, IsUpperSet (S j : Set (Fin X.n × Fin Y.n))
  zero : S 0 = univ
  eval_eq : ∀ j < P.n, ∀ (N : Type u) [AddCommGroup N] [Module K N] (Sub : J → Submodule K N),
    (P.thr j).eval Sub = (X.gridExpr Y (S j)).eval Sub

variable {D} {X Y P P' : Flag K J} {S S' : ℕ → Finset (Fin X.n × Fin Y.n)}

private theorem Represents.isUpperFamily (h : Represents X Y P S) : IsUpperFamily P.n P.lev S where
  upper := h.upper
  zero _ := h.zero
  delta_nonneg _ hj0 hj := P.delta_lev_nonneg hj0 hj

/-- The pairing with a represented flag, as Choquet sums of the functions `S ↦ dim_*(Q_k ∩ U_S)`. -/
private theorem pairing_eq_choquet (hP : Represents X Y P S) (Q : Flag K J) :
    Q.pairing P D =
      ∑ k ∈ range Q.n, delta Q.lev k * choquet (X.eventDim Y D (Q.thr k)) P.n P.lev S := by
  rw [pairing]
  refine sum_congr rfl fun k _ => ?_
  rw [choquet, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : Q.pairDim P D k j = X.eventDim Y D (Q.thr k) (S j) := by
    unfold pairDim eventDim
    exact D.dim_eq_of_eval_eq fun N _ _ Sub => by
      rw [PPExpr.eval_inf, PPExpr.eval_inf, hP.eval_eq j (mem_range.mp hj) N Sub]
  rw [eventDim_empty, sub_zero, h, mul_assoc]

variable (X Y)

/-- A fixed enumeration of the grid of `X, Y` listing larger points first. -/
@[expose] noncomputable def gridEnum :
    Fin (Fintype.card (Fin X.n × Fin Y.n)) ≃ (Fin X.n × Fin Y.n) :=
  (exists_isLinExt_antitone (fun _ => (0 : ℝ)) monotone_const).choose

private theorem isLinExt_gridEnum : IsLinExt (gridEnum X Y) :=
  (exists_isLinExt_antitone (fun _ => (0 : ℝ)) monotone_const).choose_spec.1

/-- The weights `ν` of the pair law on the grid: the increments of `S ↦ dim_* U_S`. -/
@[expose] noncomputable def gridMass (D : DimCalculus K J) (p : Fin X.n × Fin Y.n) : ℝ :=
  incr (X.gridDim Y D) (gridEnum X Y) p

theorem gridMass_nonneg (p : Fin X.n × Fin Y.n) : 0 ≤ X.gridMass Y D p :=
  sub_nonneg.mpr (gridDim_mono D (initSeg_mono _ (Nat.le_succ _)))

variable {X Y}

/-- The weights of an upper set add up to its dimension. -/
theorem sum_gridMass {U : Finset (Fin X.n × Fin Y.n)}
    (hU : IsUpperSet (U : Set (Fin X.n × Fin Y.n))) :
    ∑ p ∈ U, X.gridMass Y D p = X.gridDim Y D U := by
  unfold gridMass
  rw [sum_incr_eq (fun _ _ => gridDim_modular D) (isLinExt_gridEnum X Y) hU,
    gridDim_empty, sub_zero]

/-- **The pairing of two flags represented on one grid** is the sum of the product of their
functions against the weights of the grid. -/
theorem pairing_eq_sum (hP : Represents X Y P S) (hP' : Represents X Y P' S') :
    P.pairing P' D =
      ∑ p, X.gridMass Y D p * (chainFun P.n P.lev S p * chainFun P'.n P'.lev S' p) := by
  have h1 : ∀ k < P.n, ∀ l < P'.n, P.pairDim P' D k l = ∑ p, X.gridMass Y D p *
      ((if p ∈ S k then (1 : ℝ) else 0) * (if p ∈ S' l then 1 else 0)) := by
    intro k hk l hl
    have hU : IsUpperSet (↑(S k ∩ S' l) : Set (Fin X.n × Fin Y.n)) := by
      rw [Finset.coe_inter]
      exact (hP.upper k hk).inter (hP'.upper l hl)
    have e1 : P.pairDim P' D k l = X.gridDim Y D (S k ∩ S' l) := by
      unfold pairDim gridDim
      exact D.dim_eq_of_eval_eq fun N _ _ Sub => by
        rw [PPExpr.eval_inf, hP.eval_eq k hk N Sub, hP'.eval_eq l hl N Sub,
          eval_gridExpr_inter]
    rw [e1, ← sum_gridMass hU, ← sum_ite_mem_eq]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p ∈ S k <;> by_cases h' : p ∈ S' l <;> simp [h, h']
  rw [pairing]
  simp_rw [chainFun, sum_mul_sum, mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [h1 k (mem_range.mp hk) l (mem_range.mp hl), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  ring

/-! ### Rows and columns -/

variable (X Y)

/-- The rows from `k` on. -/
@[expose] def rowSet (k : ℕ) : Finset (Fin X.n × Fin Y.n) := univ.filter fun p => k ≤ (p.1 : ℕ)

/-- The columns from `l` on. -/
@[expose] def colSet (l : ℕ) : Finset (Fin X.n × Fin Y.n) := univ.filter fun p => l ≤ (p.2 : ℕ)

theorem represents_rows : Represents X Y X (rowSet X Y) where
  upper k _ := isUpperSet_rows k
  zero := by simp [rowSet]
  eval_eq k hk N _ _ Sub := by rw [rowSet, eval_gridExpr_rows k]

theorem represents_cols : Represents X Y Y (colSet X Y) where
  upper l _ := isUpperSet_cols l
  zero := by simp [colSet]
  eval_eq l hl N _ _ Sub := by rw [colSet, eval_gridExpr_cols l]

theorem chainFun_rows (p : Fin X.n × Fin Y.n) : chainFun X.n X.lev (rowSet X Y) p = X.a p.1 := by
  rw [chainFun, ← X.lev_of_lt p.1.isLt, ← sum_delta_mul_ite_le X.lev p.1.isLt]
  refine sum_congr rfl fun j _ => ?_
  simp [rowSet]

theorem chainFun_cols (p : Fin X.n × Fin Y.n) : chainFun Y.n Y.lev (colSet X Y) p = Y.a p.2 := by
  rw [chainFun, ← Y.lev_of_lt p.2.isLt, ← sum_delta_mul_ite_le Y.lev p.2.isLt]
  refine sum_congr rfl fun j _ => ?_
  simp [colSet]

/-! ### Grid combinations -/

/-- The function `α a + β b` on the grid of `X, Y`. -/
@[expose] def combFun (α β : ℝ) (p : Fin X.n × Fin Y.n) : ℝ := α * X.a p.1 + β * Y.a p.2

variable {α β : ℝ}

theorem combFun_mono (hα : 0 ≤ α) (hβ : 0 ≤ β) : Monotone (combFun X Y α β) := fun _ _ h =>
  add_le_add (mul_le_mul_of_nonneg_left (X.a_mono h.1) hα)
    (mul_le_mul_of_nonneg_left (Y.a_mono h.2) hβ)

/-- A decreasing enumeration of the grid for `α a + β b`, listing larger points first. -/
@[expose] noncomputable def combEnum (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Fin (Fintype.card (Fin X.n × Fin Y.n)) ≃ (Fin X.n × Fin Y.n) :=
  (exists_isLinExt_antitone _ (combFun_mono X Y hα hβ)).choose

private theorem combEnum_spec (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsLinExt (combEnum X Y hα hβ) ∧ Antitone (combFun X Y α β ∘ combEnum X Y hα hβ) :=
  (exists_isLinExt_antitone _ (combFun_mono X Y hα hβ)).choose_spec

/-- **The grid combination** `αX + βY`: the flag of upper level sets of `α a + β b` on the grid of
`X, Y`, one level per grid point. -/
@[expose] noncomputable def comb (hα : 0 ≤ α) (hβ : 0 ≤ β) : Flag K J where
  n := Fintype.card (Fin X.n × Fin Y.n)
  a j := enumLevel (combEnum X Y hα hβ) (combFun X Y α β) j
  T j := X.gridExpr Y (enumSet (combEnum X Y hα hβ) j)
  a_mono i j hij := by
    have hi := i.isLt
    have hj := j.isLt
    simp only [enumLevel, show Fintype.card (Fin X.n × Fin Y.n) - 1 - (i : ℕ) <
      Fintype.card (Fin X.n × Fin Y.n) by omega, show Fintype.card (Fin X.n × Fin Y.n) - 1 -
      (j : ℕ) < Fintype.card (Fin X.n × Fin Y.n) by omega, ↓reduceDIte]
    exact (combEnum_spec X Y hα hβ).2 (Fin.mk_le_mk.mpr (by have := Fin.le_def.mp hij; omega))
  T_anti k l hkl := fun _ _ _ Sub =>
    eval_gridExpr_mono
      (initSeg_mono _ (by have := Fin.le_def.mp hkl; omega)) Sub
  pos := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos X.pos Y.pos
  T_zero := by
    simp only [enumSet, Nat.sub_zero, initSeg_of_le _ le_rfl]
    exact fun _ _ _ Sub => by rw [eval_gridExpr_univ, PPExpr.eval_top]

variable (hα : 0 ≤ α) (hβ : 0 ≤ β)

theorem represents_comb :
    Represents X Y (comb X Y hα hβ) (enumSet (combEnum X Y hα hβ)) where
  upper _ _ := isUpperSet_initSeg (combEnum_spec X Y hα hβ).1 _
  zero := by rw [enumSet, Nat.sub_zero, initSeg_of_le _ le_rfl]
  eval_eq j hj N _ _ Sub := by rw [thr_of_lt _ hj]; rfl

theorem chainFun_comb (p : Fin X.n × Fin Y.n) :
    chainFun (comb X Y hα hβ).n (comb X Y hα hβ).lev (enumSet (combEnum X Y hα hβ)) p =
      combFun X Y α β p := by
  rw [chainFun_congr (h₂ := enumLevel (combEnum X Y hα hβ) (combFun X Y α β))
    (fun j hj => by rw [lev_of_lt _ hj]; rfl)]
  exact chainFun_enum p

private theorem chainFun_comb_eq (p : Fin X.n × Fin Y.n) :
    chainFun (comb X Y hα hβ).n (comb X Y hα hβ).lev (enumSet (combEnum X Y hα hβ)) p =
      α * chainFun X.n X.lev (rowSet X Y) p + β * chainFun Y.n Y.lev (colSet X Y) p := by
  rw [chainFun_comb, chainFun_rows, chainFun_cols, combFun]

/-- **Comparison with a third flag** [OpenAI2026HamiltonianPermanent, proof of Proposition 9.3]:
`⟨Q, αX + βY⟩ ≥ α ⟨Q, X⟩ + β ⟨Q, Y⟩` for `α, β ≥ 0`. -/
theorem pairing_comb_ge (Q : Flag K J) :
    α * Q.pairing X D + β * Q.pairing Y D ≤ Q.pairing (comb X Y hα hβ) D := by
  rw [pairing_eq_choquet (represents_rows X Y), pairing_eq_choquet (represents_cols X Y),
    pairing_eq_choquet (represents_comb X Y hα hβ), mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hw : X.eventDim Y D (Q.thr 0) = X.gridDim Y D := funext fun S =>
      D.dim_eq_of_eval_eq fun N _ _ Sub => by rw [PPExpr.eval_inf, Q.eval_thr_zero, top_inf_eq]
    have he := isLinExt_gridEnum X Y
    rw [hw, choquet_eq_sum_of_modular (fun _ _ => gridDim_modular D) he (represents_rows X Y).upper,
      choquet_eq_sum_of_modular (fun _ _ => gridDim_modular D) he (represents_cols X Y).upper,
      choquet_eq_sum_of_modular (fun _ _ => gridDim_modular D) he (represents_comb X Y hα hβ).upper]
    simp only [chainFun_comb_eq, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    apply le_of_eq
    ring
  · have h := choquet_combo_le (supermodularOn_eventDim D (Q.thr k)) (combEnum_spec X Y hα hβ).1
      (represents_rows X Y).isUpperFamily (represents_cols X Y).isUpperFamily
      (S₃ := enumSet (combEnum X Y hα hβ)) (fun j _ => ⟨_, rfl⟩) hα hβ (chainFun_comb_eq X Y hα hβ)
    have hδ := Q.delta_lev_nonneg hk0 (mem_range.mp hk)
    rw [mul_left_comm α, mul_left_comm β, ← mul_add]
    exact mul_le_mul_of_nonneg_left h hδ

end Flag

end Cslib.SubspaceExpr
