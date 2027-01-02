/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.LinearStateMachineMap
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.Code.LinearStateMachineReachability
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PowerSpan

/-!
# Observable linear state machines

Two states of a linear state machine are distinguishable if some stream of tags gives different
labels from them. The labels from two states differ by the same amounts for every stream of tags, so
the difference of the states decides the matter. By the Cayley–Hamilton theorem the first `m` labels
suffice, where `m` is the number of state coordinates. Identifying states that are not
distinguishable gives an observable machine with the same response.

## Main definitions

* `Cslib.Code.LinearStateMachine.obsMatrix`: the matrix with blocks `P ^ t Q` for `t < l`.
* `Cslib.Code.LinearStateMachine.Distinguishable` and
  `Cslib.Code.LinearStateMachine.Observable`.
* `Cslib.Code.LinearStateMachine.unobservable`: the states that are not distinguishable from zero.

## Main results

* `Cslib.Code.LinearStateMachine.distinguishable_tfae`: five forms of distinguishability.
* `Cslib.Code.LinearStateMachine.observable_iff_rank`: the rank criterion.
* `Cslib.Code.LinearStateMachine.finrank_unobservable`: the dimension of the unobservable states.
* `Cslib.Code.LinearStateMachine.exists_observable_isHom`: the observable quotient.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 14.13, pp. 506–507][Roth2006]
-/

public section

open Matrix Finset Submodule

namespace Cslib.Code.LinearStateMachine

variable {F : Type*} {k n m : ℕ}

section

variable [Semiring F] (G : LinearStateMachine F k n m)

/-- The matrix `Ω_l` of [Roth2006], Problem 14.13, p. 506. Its column `(t, j)` is column `j` of
`P ^ t Q`. -/
@[expose] def obsMatrix (l : ℕ) : Matrix (Fin m) (Fin l × Fin n) F :=
  Matrix.of fun i p => (G.P ^ (p.1 : ℕ) * G.Q) i p.2

/-- Some stream of tags gives different labels from the two states, [Roth2006], p. 506. -/
@[expose] def Distinguishable (s s' : Fin m → F) : Prop :=
  ∃ u t, G.output s u t ≠ G.output s' u t

/-- Distinct states are distinguishable, [Roth2006], p. 507. -/
@[expose] def Observable : Prop :=
  ∀ s s', s ≠ s' → G.Distinguishable s s'

private theorem vecMul_obsMatrix_eq_zero {l : ℕ} {v : Fin m → F} :
    v ᵥ* G.obsMatrix l = 0 ↔ ∀ t < l, v ᵥ* (G.P ^ t * G.Q) = 0 := by
  constructor
  · intro h t ht
    funext j
    exact congrFun h (⟨t, ht⟩, j)
  · intro h
    funext p
    exact congrFun (h p.1 p.1.isLt) p.2

end

section

variable [CommRing F] (G : LinearStateMachine F k n m)

/-- The labels from two states under the same tags differ by a term that does not depend on the
tags. -/
theorem output_sub_output (s s' : Fin m → F) (u : ℕ → Fin k → F) (t : ℕ) :
    G.output s u t - G.output s' u t = (s - s') ᵥ* (G.P ^ t * G.Q) := by
  rw [← output_sub, sub_self, output, state_zero_right, label, Pi.zero_apply, zero_vecMul, add_zero,
    vecMul_vecMul]

/-- [Roth2006], Problem 14.13, part 1, p. 506, for one combination of the rows. A vector that
annihilates the first `m` blocks annihilates all of them. -/
theorem vecMul_obsMatrix_eq_zero_iff {v : Fin m → F} :
    v ᵥ* G.obsMatrix m = 0 ↔ ∀ t, v ᵥ* (G.P ^ t * G.Q) = 0 := by
  rw [vecMul_obsMatrix_eq_zero]
  refine ⟨fun h t => ?_, fun h t _ => h t⟩
  obtain ⟨c, hc⟩ := Cslib.ForMathlib.Matrix.exists_pow_eq_sum_smul G.P t
  rw [hc, Matrix.sum_mul, vecMul_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [Matrix.smul_mul, vecMul_smul, h i (mem_range.mp hi), smul_zero]

/-- [Roth2006], Problem 14.13, part 1, p. 506. The columns with a higher power of `P` lie in the
span of the first `m` blocks. -/
theorem span_col_obsMatrix_le (l : ℕ) :
    span F (Set.range (G.obsMatrix l).col) ≤ span F (Set.range (G.obsMatrix m).col) := by
  rw [span_le]
  rintro _ ⟨⟨t, j⟩, rfl⟩
  obtain ⟨c, hc⟩ := Cslib.ForMathlib.Matrix.exists_pow_eq_sum_smul G.P (t : ℕ)
  have h : (G.obsMatrix l).col (t, j) = ∑ i ∈ range m, c i • (G.P ^ i * G.Q).col j := by
    funext a
    change (G.P ^ (t : ℕ) * G.Q) a j = _
    rw [hc, Matrix.sum_mul]
    simp [Matrix.sum_apply, Finset.sum_apply]
  rw [h]
  refine sum_mem fun i hi => smul_mem _ _ (subset_span ?_)
  exact ⟨(⟨i, mem_range.mp hi⟩, j), rfl⟩

/-- The states that are not distinguishable from zero. See `mem_unobservable_iff`. -/
@[expose] def unobservable : Submodule F (Fin m → F) :=
  LinearMap.ker (G.obsMatrix m).vecMulLinear

private theorem mem_unobservable {s : Fin m → F} :
    s ∈ G.unobservable ↔ ∀ t, s ᵥ* (G.P ^ t * G.Q) = 0 :=
  LinearMap.mem_ker.trans G.vecMul_obsMatrix_eq_zero_iff

private theorem distinguishable_iff {s s' : Fin m → F} :
    G.Distinguishable s s' ↔ s' - s ∉ G.unobservable := by
  rw [mem_unobservable, not_forall]
  have key (u t) : G.output s u t ≠ G.output s' u t ↔ (s' - s) ᵥ* (G.P ^ t * G.Q) ≠ 0 := by
    rw [← G.output_sub_output s' s u t, ne_comm, Ne, Ne, sub_eq_zero]
  exact ⟨fun ⟨u, t, h⟩ => ⟨t, (key u t).mp h⟩, fun ⟨t, h⟩ => ⟨0, t, (key 0 t).mpr h⟩⟩

/-- The unobservable states of [Roth2006], Problem 14.13, part 4, p. 507. -/
theorem mem_unobservable_iff {s : Fin m → F} :
    s ∈ G.unobservable ↔ ¬ G.Distinguishable s 0 := by
  rw [distinguishable_iff, not_not, zero_sub, neg_mem_iff]

/-- [Roth2006], Problem 14.13, part 4, p. 507: the matrix `P` preserves the unobservable states. -/
theorem vecMul_P_mem_unobservable {s : Fin m → F} (hs : s ∈ G.unobservable) :
    s ᵥ* G.P ∈ G.unobservable := by
  rw [mem_unobservable] at hs ⊢
  intro t
  rw [vecMul_vecMul, ← Matrix.mul_assoc, ← pow_succ']
  exact hs (t + 1)

open PowerSeries in
/-- [Roth2006], Problem 14.13, part 2, p. 506. Distinguishability can be read from the response to
the difference of the states, from any or from `m` blocks of `Ω`, or from the first `m` labels along
any one stream of tags. -/
theorem distinguishable_tfae (s s' : Fin m → F) :
    [G.Distinguishable s s',
      (C ∘ (s' - s)) ᵥ* (1 - (X : PowerSeries F) • G.P.map C)⁻¹ ᵥ* G.Q.map C ≠ 0,
      ∃ l, (s' - s) ᵥ* G.obsMatrix l ≠ 0,
      (s' - s) ᵥ* G.obsMatrix m ≠ 0,
      ∀ u, ∃ t < m, G.output s u t ≠ G.output s' u t].TFAE := by
  have hser : (C ∘ (s' - s)) ᵥ* (1 - (X : PowerSeries F) • G.P.map C)⁻¹ ᵥ* G.Q.map C =
      series fun t => (s' - s) ᵥ* (G.P ^ t * G.Q) := by
    have h := G.series_output (s' - s) 0
    rw [show series (0 : ℕ → Fin k → F) = 0 from funext fun _ => PowerSeries.ext fun _ => by simp,
      zero_vecMul, zero_add] at h
    rw [← h]
    congr 1
    funext t
    have := G.output_sub_output (s' - s) 0 0 t
    rwa [sub_zero, show G.output 0 0 t = 0 by
      rw [output, state_zero_right, label]; simp, sub_zero] at this
  tfae_have 1 ↔ 4 := by
    rw [distinguishable_iff, unobservable, LinearMap.mem_ker]
    rfl
  tfae_have 2 ↔ 4 := by
    rw [hser, Ne, Ne, not_iff_not, vecMul_obsMatrix_eq_zero_iff]
    constructor
    · intro h t
      funext j
      rw [← coeff_series (fun t => (s' - s) ᵥ* (G.P ^ t * G.Q)) t j, h]
      simp
    · intro h
      funext j
      ext t
      rw [coeff_series, h t]
      simp
  tfae_have 4 → 3 := fun h => ⟨m, h⟩
  tfae_have 3 → 4 := by
    rintro ⟨l, hl⟩ h
    exact hl (G.vecMul_obsMatrix_eq_zero.mpr fun t _ => G.vecMul_obsMatrix_eq_zero_iff.mp h t)
  tfae_have 4 → 5 := by
    intro h u
    rw [Ne, vecMul_obsMatrix_eq_zero] at h
    push Not at h
    obtain ⟨t, ht, h⟩ := h
    refine ⟨t, ht, fun e => h ?_⟩
    rw [← G.output_sub_output s' s u t, e, sub_self]
  tfae_have 5 → 1 := fun h => by
    obtain ⟨t, _, ht⟩ := h 0
    exact ⟨0, t, ht⟩
  tfae_finish

variable {G}

theorem observable_iff_unobservable : G.Observable ↔ G.unobservable = ⊥ := by
  rw [eq_bot_iff]
  constructor
  · intro h s hs
    by_contra hne
    exact G.mem_unobservable_iff.mp hs (h s 0 hne)
  · intro h s s' hne
    rw [distinguishable_iff]
    exact fun hs => hne (sub_eq_zero.mp (h hs)).symm

end

variable [Field F]

/-- [Roth2006], Problem 14.13, part 4, p. 507: the dimension of the space of unobservable states. -/
theorem finrank_unobservable (G : LinearStateMachine F k n m) :
    Module.finrank F G.unobservable = m - (G.obsMatrix m).rank := by
  have h := (G.obsMatrix m).vecMulLinear.finrank_range_add_finrank_ker
  rw [range_vecMulLinear, finrank_span_range_row, Module.finrank_fin_fun] at h
  exact Nat.eq_sub_of_add_eq' h

/-- [Roth2006], Problem 14.13, part 3, p. 507. -/
theorem observable_iff_rank {G : LinearStateMachine F k n m} :
    G.Observable ↔ (G.obsMatrix m).rank = m := by
  have hle : (G.obsMatrix m).rank ≤ m := by simpa using (G.obsMatrix m).rank_le_card_height
  rw [observable_iff_unobservable, ← finrank_eq_zero (R := F), finrank_unobservable]
  omega

/-- [Roth2006], Problem 14.13, part 5, p. 507. Identifying the states that are not distinguishable
gives an observable machine with `rank Ω_m` state coordinates. The matrix `Z` maps the states of `G`
onto its states. Paths with the same tags have the same labels, so the response is the same by
`IsHom.response_eq_of_one`. -/
theorem exists_observable_isHom (G : LinearStateMachine F k n m) :
    ∃ (H : LinearStateMachine F k n (G.obsMatrix m).rank)
      (Z : Matrix (Fin m) (Fin (G.obsMatrix m).rank) F),
      G.IsHom H Z 1 ∧ Function.Surjective (· ᵥ* Z) ∧ H.Observable := by
  obtain ⟨Z, R, hZR⟩ := (G.obsMatrix m).exists_eq_mul_rank
  have hR : R.rank = Fintype.card (Fin (G.obsMatrix m).rank) := by
    refine le_antisymm R.rank_le_card_height ?_
    rw [Fintype.card_fin]
    exact (congrArg rank hZR).trans_le (rank_mul_le_right Z R)
  have hZ : Zᵀ.rank = Fintype.card (Fin (G.obsMatrix m).rank) := by
    refine le_antisymm Zᵀ.rank_le_card_height ?_
    rw [Fintype.card_fin, rank_transpose]
    exact (congrArg rank hZR).trans_le (rank_mul_le_left Z R)
  obtain ⟨S, hS⟩ := exists_mul_eq_one_of_rank_eq_card hR
  obtain ⟨W, hW⟩ := exists_mul_eq_one_of_rank_eq_card hZ
  replace hW : Wᵀ * Z = 1 := by
    rw [← transpose_transpose Z, ← transpose_mul, hW, transpose_one]
  have hker (s : Fin m → F) : s ∈ G.unobservable ↔ s ᵥ* Z = 0 := by
    change s ᵥ* G.obsMatrix m = 0 ↔ _
    rw [show s ᵥ* G.obsMatrix m = s ᵥ* Z ᵥ* R from
      (congrArg (s ᵥ* ·) hZR).trans (vecMul_vecMul ..).symm]
    refine ⟨fun h => ?_, fun h => by rw [h, zero_vecMul]⟩
    have := congrArg (· ᵥ* S) h
    simpa only [vecMul_vecMul, hS, vecMul_one, Matrix.mul_assoc, Matrix.mul_one, zero_vecMul]
      using this
  have hmem (s : Fin m → F) : s - s ᵥ* (Z * Wᵀ) ∈ G.unobservable := by
    rw [hker, sub_vecMul, vecMul_vecMul, Matrix.mul_assoc, hW, Matrix.mul_one, sub_self]
  have hmap : G.IsHom (⟨Wᵀ * G.P * Z, G.B * Z, Wᵀ * G.Q, G.D⟩ :
      LinearStateMachine F k n (G.obsMatrix m).rank) Z 1 := by
    refine ⟨ext_of_single_vecMul fun i => ?_, (Matrix.one_mul _).symm,
      ext_of_single_vecMul fun i => ?_, (Matrix.one_mul _).symm⟩
    · have := (hker _).mp (G.vecMul_P_mem_unobservable (hmem (Pi.single i 1)))
      rw [vecMul_vecMul, sub_vecMul, sub_eq_zero, vecMul_vecMul] at this
      simpa only [Matrix.mul_assoc] using this
    · have := G.mem_unobservable.mp (hmem (Pi.single i 1)) 0
      rw [pow_zero, Matrix.one_mul, sub_vecMul, sub_eq_zero, vecMul_vecMul] at this
      simpa only [Matrix.mul_assoc] using this
  refine ⟨_, Z, hmap, fun r => ⟨r ᵥ* Wᵀ, by simp only [vecMul_vecMul, hW, vecMul_one]⟩, ?_⟩
  intro r r' hne
  have hr (r : Fin (G.obsMatrix m).rank → F) : r ᵥ* Wᵀ ᵥ* Z = r := by
    rw [vecMul_vecMul, hW, vecMul_one]
  have hd : G.Distinguishable (r ᵥ* Wᵀ) (r' ᵥ* Wᵀ) := by
    rw [distinguishable_iff, hker, sub_vecMul, hr, hr, sub_eq_zero]
    exact hne.symm
  obtain ⟨u, t, h⟩ := hd
  refine ⟨u, t, ?_⟩
  rw [← hmap.output_vecMul, ← hmap.output_vecMul, hr, hr] at h
  simpa only [vecMul_one] using h

end Cslib.Code.LinearStateMachine
