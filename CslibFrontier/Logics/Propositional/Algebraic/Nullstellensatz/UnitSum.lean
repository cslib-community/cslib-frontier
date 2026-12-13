/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import Mathlib.Algebra.BigOperators.Fin

/-!
# Unit-multiplier Nullstellensatz combinations

Helpers for building Nullstellensatz certificates (`Cslib.Logic.PL.NS.IsProof`) with simultaneous
monomial size (`Cslib.Logic.PL.NS.size`) and degree (`Cslib.Logic.PL.NS.degree`) bounds.

A finite sum `∑ t ∈ s, f t` of input polynomials `f t ∈ F` admits a Nullstellensatz certificate
whose multipliers are scalar multiples of `1`, bounding both `NS.size` and `NS.degree`
(`Cslib.Logic.PL.NS.exists_isProof_of_unit_sum`). Appending extra axioms on the right of `F`
preserves an `NS` proof together with its exact `NS.size` and `NS.degree`
(`Cslib.Logic.PL.NS.exists_isProof_append_right`).

## Main results

* `Cslib.Logic.PL.NS.exists_isProof_of_unit_sum`: a finite sum of input polynomials admits a
  Nullstellensatz certificate with scalar-multiple-of-`1` multipliers, bounding both `NS.size`
  and `NS.degree`.
* `Cslib.Logic.PL.NS.exists_isProof_append_right`: extending an input list `F` to `F ++ G`
  preserves an `NS` certificate together with its exact `NS.size` and `NS.degree`.
-/

public section

namespace Cslib.Logic.PL

open Finset MvPolynomial

namespace NS

/-- A finite sum of inputs with unit multipliers admits an `NS` certificate whose multipliers are
all scalar multiples of `1`, bounding both `NS.size` and `NS.degree`. -/
theorem exists_isProof_of_unit_sum {κ V R : Type*} [CommSemiring R]
    {F : List (MvPolynomial V R)} (s : Finset κ) (f : κ → MvPolynomial V R)
    (hf : ∀ t ∈ s, f t ∈ F) {d : ℕ} (hd : ∀ t ∈ s, (f t).totalDegree ≤ d) :
    ∃ P, IsProof F P (∑ t ∈ s, f t) ∧
      size F P ≤ ∑ i : Fin F.length, (F.get i).support.card ∧ degree F P ≤ d := by
  classical
  choose index hindex using fun t : s => List.get_of_mem (hf t.val t.property)
  let fiber (i : Fin F.length) := s.attach.filter fun t => index t = i
  let P (i : Fin F.length) : MvPolynomial V R := ∑ _ ∈ fiber i, 1
  have hP_eq_C (i : Fin F.length) : P i = C ((fiber i).card : R) := by
    simp only [P, Finset.sum_const, nsmul_eq_mul, mul_one, map_natCast]
  refine ⟨P, ?_, ?_, degree_le_iff.2 ?_⟩
  · change ∑ i, F.get i * P i = _
    calc ∑ i, F.get i * P i
        = ∑ i, ∑ t ∈ fiber i, f t.val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [P, Finset.mul_sum, mul_one]
          exact Finset.sum_congr rfl fun t ht => by
            rw [← (Finset.mem_filter.mp ht).2, hindex t]
      _ = ∑ t ∈ s.attach, f t.val := Finset.sum_fiberwise _ _ _
      _ = ∑ t ∈ s, f t := Finset.sum_attach s f
  · refine Finset.sum_le_sum fun i _ => ?_
    have hPcard : (P i).support.card ≤ 1 := by
      rw [hP_eq_C i, C_apply]
      exact card_support_monomial_le_one _ _
    simpa only [mul_one] using Nat.mul_le_mul_left (F.get i).support.card hPcard
  · intro i hi
    have hne : (fiber i).Nonempty := Finset.nonempty_of_ne_empty fun h =>
      hi (by simp only [P, h, sum_empty])
    obtain ⟨t, ht⟩ := hne
    have hPdeg : (P i).totalDegree ≤ 0 := by rw [hP_eq_C i, totalDegree_C]
    have hfi : F.get i = f t.val := by rw [← (Finset.mem_filter.mp ht).2, hindex t]
    rw [hfi]
    have := hd t.val t.property
    omega

/-- Appending extra axioms on the right of `F` preserves an `NS` proof together with its exact
monomial size and degree. -/
theorem exists_isProof_append_right {V R : Type*} [CommSemiring R]
    {F G : List (MvPolynomial V R)} {P : Fin F.length → MvPolynomial V R} {q : MvPolynomial V R}
    (hP : IsProof F P q) :
    ∃ Q : Fin (F ++ G).length → MvPolynomial V R,
      IsProof (F ++ G) Q q ∧ size (F ++ G) Q = size F P ∧ degree (F ++ G) Q = degree F P := by
  let Q (i : Fin (F ++ G).length) : MvPolynomial V R :=
    if hi : i.val < F.length then P ⟨i.val, hi⟩ else 0
  have hQ_cast (j : Fin F.length) :
      Q (Fin.cast List.length_append.symm (Fin.castAdd G.length j)) = P j := by
    simp only [Q, Fin.val_cast, Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta]
  have hQ_nat (j : Fin G.length) :
      Q (Fin.cast List.length_append.symm (Fin.natAdd F.length j)) = 0 := by
    simp only [Q, Fin.val_cast, Fin.val_natAdd, show ¬(F.length + j.val < F.length) by omega,
      ↓reduceDIte]
  have hget_cast (j : Fin F.length) :
      (F ++ G).get (Fin.cast List.length_append.symm (Fin.castAdd G.length j)) = F.get j := by
    simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_castAdd, List.getElem_append_left j.isLt]
  refine ⟨Q, ?_, ?_, ?_⟩
  · change ∑ i : Fin (F ++ G).length, (F ++ G).get i * Q i = q
    rw [← Equiv.sum_comp (finCongr List.length_append.symm), Fin.sum_univ_add]
    simp only [finCongr_apply]
    have hzero : ∑ j : Fin G.length,
        (F ++ G).get (Fin.cast List.length_append.symm (Fin.natAdd F.length j)) *
          Q (Fin.cast List.length_append.symm (Fin.natAdd F.length j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hQ_nat, mul_zero]
    rw [hzero, add_zero]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hP
    rw [hget_cast, hQ_cast]
  · simp only [size]
    rw [← Equiv.sum_comp (finCongr List.length_append.symm), Fin.sum_univ_add]
    simp only [finCongr_apply]
    have hzero : ∑ j : Fin G.length,
        ((F ++ G).get (Fin.cast List.length_append.symm (Fin.natAdd F.length j))).support.card *
          (Q (Fin.cast List.length_append.symm (Fin.natAdd F.length j))).support.card = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hQ_nat, support_zero, card_empty, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hget_cast, hQ_cast]
  · refine le_antisymm ?_ ?_
    · refine degree_le_iff.2 fun i hi => ?_
      have hlt : i.val < F.length := by
        by_contra hge
        exact hi (by simp only [Q, hge, ↓reduceDIte])
      have hQi : Q i = P ⟨i.val, hlt⟩ := by simp only [Q, hlt, ↓reduceDIte]
      have hgi : (F ++ G).get i = F.get ⟨i.val, hlt⟩ := by
        simp only [List.get_eq_getElem, List.getElem_append_left hlt]
      rw [hgi, hQi]
      exact degree_le_iff.1 le_rfl ⟨i.val, hlt⟩ (hQi ▸ hi)
    · refine degree_le_iff.2 fun j hj => ?_
      have hi := degree_le_iff.1 (le_rfl : degree (F ++ G) Q ≤ degree (F ++ G) Q)
        (Fin.cast List.length_append.symm (Fin.castAdd G.length j))
        (by rwa [hQ_cast])
      rwa [hget_cast, hQ_cast] at hi

end NS

end Cslib.Logic.PL
