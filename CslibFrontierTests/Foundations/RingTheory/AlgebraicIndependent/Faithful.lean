/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Faithful

/-!
# Tests for `CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Faithful`

Concrete instances exercising BMS faithfulness transfer and mixed-radix Kronecker substitution.
-/

namespace CslibFrontierTests.Foundations.RingTheory.AlgebraicIndependent.Faithful

open MvPolynomial

/-- Test family `![X 0, X 0 ^ 2]`. -/
public noncomputable def pairFam : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![X 0, X 0 ^ 2]

/-- Test algebra homomorphism dropping `X 1`. -/
public noncomputable def dropSecond : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
  aeval ![X 0, 0]

private theorem not_algIndep_of_zero_one_mem {A : Type*} [CommRing A] [Algebra ℚ A]
    {h : Fin 2 → A} (hh : h 1 = h 0 ^ 2) {S : Finset (Fin 2)} (h0 : 0 ∈ S) (h1 : 1 ∈ S) :
    ¬ AlgebraicIndependent ℚ (fun b : S => h b.val) := by
  intro hind
  let Q : MvPolynomial S ℚ := X ⟨0, h0⟩ ^ 2 - X ⟨1, h1⟩
  have hQ0 : aeval (fun b : S => h b.val) Q = 0 := by simp [Q, hh]
  have hQeq := algebraicIndependent_iff.mp hind Q hQ0
  have heval := congrArg (aeval (fun b : S => if b.val = 0 then (1 : ℚ) else 0)) hQeq
  simp [Q] at heval

/-- Concrete BMS faithfulness check on `![X 0, X 0 ^ 2]` under `aeval ![X 0, 0]`. -/
public theorem bms_pair_faithful_check :
    dropSecond (aeval pairFam (X 0 + C 1 : MvPolynomial (Fin 2) ℚ)) = 0 ↔
      aeval pairFam (X 0 + C 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
  refine aeval_map_eq_zero_iff_of_max_algebraicIndependent pairFam dropSecond {0} ?_ ?_ _
  · intro S hS
    by_contra hgt
    have h1 : ({0} : Finset (Fin 2)).card = 1 := rfl
    have h2 : S.card ≤ 2 := (Finset.card_le_univ S).trans (by simp)
    have hcard : S.card = 2 := by omega
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    exact not_algIndep_of_zero_one_mem (h := pairFam) (by simp [pairFam])
      (hS_univ ▸ Finset.mem_univ 0) (hS_univ ▸ Finset.mem_univ 1) hS
  · rw [algebraicIndependent_iff]
    intro Q hQ
    let f : ({0} : Finset (Fin 2)) → Fin 1 := fun _ => 0
    have hinj : Function.Injective f := fun a b _ => Subtype.ext (by
      have ha := Finset.mem_singleton.mp a.property
      have hb := Finset.mem_singleton.mp b.property
      omega)
    have hfn : (fun b : ({0} : Finset (Fin 2)) => dropSecond (pairFam b.val)) =
        (fun b => X (f b)) := by
      funext b
      have hb := Finset.mem_singleton.mp b.property
      simp [f, hb, pairFam, dropSecond]
    have hren : ∀ P : MvPolynomial ({0} : Finset (Fin 2)) ℚ,
        aeval (fun b => (X (f b) : MvPolynomial (Fin 1) ℚ)) P = rename f P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [hfn, hren Q] at hQ
    exact rename_injective f hinj (hQ.trans (map_zero _).symm)

/-- Concrete mixed-radix weight and degree bound check. -/
public theorem mixedRadix_concrete_check :
    mixedRadixWeight ![2, 3] 0 = 1 ∧
      mixedRadixWeight ![2, 3] 1 = 2 ∧
      Finsupp.weight (mixedRadixWeight ![2, 3])
          (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2) <
        ∏ i : Fin 2, ![2, 3] i ∧
      (aeval (fun i => (Polynomial.X : Polynomial ℚ) ^ mixedRadixWeight ![2, 3] i)
        (X 0 * X 1 ^ 2 + C 3 : MvPolynomial (Fin 2) ℚ)).natDegree ≤
          (∏ i : Fin 2, ![2, 3] i) - 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine weight_mixedRadixWeight_lt_prod ![2, 3] _ fun i => ?_
    fin_cases i <;> simp
  · refine natDegree_aeval_mixedRadixWeight_le ![2, 3] fun i => ?_
    fin_cases i <;> dsimp
    · have h1 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).degreeOf 0 ≤ 1 := by
        have ha : (X 0 : MvPolynomial (Fin 2) ℚ).degreeOf 0 ≤ 1 := by simp
        have hb : (X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).degreeOf 0 ≤ 0 :=
          (degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X]; decide)
        exact (degreeOf_mul_le _ _ _).trans (by omega)
      have h2 : (C 3 : MvPolynomial (Fin 2) ℚ).degreeOf 0 = 0 := degreeOf_C 3 0
      exact (degreeOf_add_le _ _ _).trans_lt (by rw [h2]; exact max_lt (by omega) (by omega))
    · have h1 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).degreeOf 1 ≤ 2 := by
        have ha : (X 0 : MvPolynomial (Fin 2) ℚ).degreeOf 1 ≤ 0 := by rw [degreeOf_X]; decide
        have hb : (X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).degreeOf 1 ≤ 2 :=
          (degreeOf_pow_le _ _ _).trans (by simp)
        exact (degreeOf_mul_le _ _ _).trans (by omega)
      have h2 : (C 3 : MvPolynomial (Fin 2) ℚ).degreeOf 1 = 0 := degreeOf_C 3 1
      exact (degreeOf_add_le _ _ _).trans_lt (by rw [h2]; exact max_lt (by omega) (by omega))

/-- Concrete three-block mixed-radix Kronecker nonvanishing check. -/
public theorem threeBlock_concrete_check :
    aeval (fun x => (Polynomial.X : Polynomial ℚ) ^ threeBlockWeight 2 2 2 1 x)
      (X (Sum.inl 0) + X (Sum.inr (Sum.inl 0)) * X (Sum.inr (Sum.inr 0)) :
        MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℚ) ≠ 0 := by
  refine aeval_threeBlockWeight_ne_zero (by
    intro h0
    have hval := congrArg (aeval (fun _ => (1 : ℚ))) h0
    simp at hval) ?_ ?_ ?_
  · intro j
    fin_cases j
    dsimp
    have h1 : (X (Sum.inl (0 : Fin 1)) :
        MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℚ).degreeOf (Sum.inl 0) ≤ 1 := by
      simp
    have h2 : (X (Sum.inr (Sum.inl (0 : Fin 1))) * X (Sum.inr (Sum.inr (0 : Fin 1))) :
        MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℚ).degreeOf (Sum.inl 0) ≤ 0 :=
      (degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X])
    exact (degreeOf_add_le _ _ _).trans_lt (max_lt (by omega) (by omega))
  · intro ℓ
    fin_cases ℓ
    dsimp
    have h1 : (X (Sum.inl (0 : Fin 1)) :
        MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℚ).degreeOf (Sum.inr (Sum.inl 0)) ≤ 0 := by
      simp [degreeOf_X]
    have h2 : (X (Sum.inr (Sum.inl (0 : Fin 1))) * X (Sum.inr (Sum.inr (0 : Fin 1))) :
        MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℚ).degreeOf (Sum.inr (Sum.inl 0)) ≤ 1 :=
      (degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X])
    exact (degreeOf_add_le _ _ _).trans_lt (max_lt (by omega) (by omega))
  · intro ℓ
    fin_cases ℓ
    dsimp
    have h1 : (X (Sum.inl (0 : Fin 1)) :
        MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℚ).degreeOf (Sum.inr (Sum.inr 0)) ≤ 0 := by
      simp [degreeOf_X]
    have h2 : (X (Sum.inr (Sum.inl (0 : Fin 1))) * X (Sum.inr (Sum.inr (0 : Fin 1))) :
        MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℚ).degreeOf (Sum.inr (Sum.inr 0)) ≤ 1 :=
      (degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X])
    exact (degreeOf_add_le _ _ _).trans_lt (max_lt (by omega) (by omega))

end CslibFrontierTests.Foundations.RingTheory.AlgebraicIndependent.Faithful
