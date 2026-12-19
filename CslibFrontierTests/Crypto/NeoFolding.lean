/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Neo.PayPerBitAjtai

/-!
# Concrete Small-Field Tests for Neo/SuperNeo CCS and Pay-per-Bit Ajtai Commitments

External-module non-vacuity and concrete small-field witnesses over `ZMod 7` and `ZMod 23`
(`X^2 + 1` irreducible mod `7` and `23`, plus trinomial `X^2 + X + 1`) exercising:
1. `CCSStructure`, `CCSStructure.Sat`, `CCSStructure.ofR1CS`, and Lemma 3 zero-check.
2. `constTermMatrix` invertibility for trinomial cyclotomics (`X^2 + X + 1`), `negacyclicTrans`,
   `packNegacyclic`, `neoEmbed`, and `negacyclicCt_evalMLE_matEval`.
3. `signedDigit`, `splitZModVec`, `ajtaiCommit`, and `ajtaiCommit_payPerBit_decomp`.
4. Concrete `StrongSamplingSet` over `Negacyclic (ZMod 7) 2`, `CERel`, `ceRel_linearCombo`,
   `IsBindingCollision` / `IsRelaxedBindingCollision` to `ModuleSIS.IsSolution`, and Section 8
   parameter validity.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.NeoFolding

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Neo Cslib.Crypto.Protocols.Spartan
open scoped Polynomial _root_.Matrix

/-! ### 1. Concrete Small-Field CCS and R1CS Bridge (`ZMod 7`) -/

private noncomputable def toyR1CS : SpartanR1CS (ZMod 7) 1 where
  A x y := if x 0 = false ∧ y 0 = false then 1 else if x 0 = true ∧ y 0 = true then 1 else 0
  B x y := if x 0 = false ∧ y 0 = true then 1 else if x 0 = true ∧ y 0 = false then 1 else 0
  C _x y := if y 0 = true then 1 else 0

private def toyZ : (Fin 1 → Bool) → ZMod 7 := fun b => if b 0 then 2 else 1

private theorem toyR1CS_sat : toyR1CS.Sat toyZ := by
  intro x
  have hx : x = (fun _ => x 0) := funext fun i => by fin_cases i; rfl
  rw [hx]
  cases x 0 <;> decide

/-- `CCSStructure.ofR1CS` preserves satisfiability on a concrete `ZMod 7` R1CS witness. -/
example : (CCSStructure.ofR1CS toyR1CS).Sat (toyZ ∘ (cubeEquivFin 1).symm) :=
  (CCSStructure.sat_ofR1CS_iff toyR1CS toyZ).mpr toyR1CS_sat

/-- Concrete Plonkish CCS over `ZMod 7` (`z₀² = z₁` on both rows) with satisfying and
unsatisfying witnesses. -/
private noncomputable def toyPlonkishCCS : CCSStructure (ZMod 7) 1 2 2 where
  M j _x i :=
    match j with
    | ⟨0, _⟩ => if i.val = 0 then 1 else 0
    | ⟨1, _⟩ => if i.val = 1 then 1 else 0
  f := MvPolynomial.X 0 * MvPolynomial.X 0 - MvPolynomial.X 1

private theorem toyPlonkishCCS_sat_witness : toyPlonkishCCS.Sat ![2, 4] := by
  intro x
  simp only [toyPlonkishCCS, ccsMatVec, map_sub, map_mul, MvPolynomial.eval_X]
  decide

private theorem toyPlonkishCCS_unsat_witness : ¬ toyPlonkishCCS.Sat ![2, 3] := by
  intro h
  have h1 := h (fun _ => true)
  simp only [toyPlonkishCCS, ccsMatVec, map_sub, map_mul, MvPolynomial.eval_X] at h1
  revert h1; decide

/-! ### 2. Trinomial Cyclotomic `constTermMatrix` (`X^2 + X + 1`) and Computable `Negacyclic` -/

/-- Lemma 5 on the trinomial cyclotomic `Φ₃(X) = X^2 + X + 1` over `ZMod 7`. -/
example :
    let Φ : (ZMod 7)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    have hΦ : Φ.Monic := by
      have : Φ = Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
      rw [this]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    have hd : 0 < Φ.natDegree := by
      have hdeg : Φ.natDegree = 2 := by
        have hsplit : Φ = Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
        rw [hsplit]
        compute_degree!
      omega
    IsUnit (constTermMatrix hΦ hd).det := by
  intro Φ hΦ hd
  refine isUnit_det_constTermMatrix hΦ hd ?_
  have h0 : Φ.coeff 0 = 1 := by simp [Φ]
  rw [h0]
  exact isUnit_one

/-- Computable `negacyclicTrans` inner-product identity on concrete `ZMod 23` vectors. -/
example : negacyclicMul (negacyclicTrans (![3, 5] : Fin 2 → ZMod 23)) ![4, 7] ⟨0, by omega⟩ =
    (![3, 5] : Fin 2 → ZMod 23) ⬝ᵥ ![4, 7] :=
  negacyclicMul_trans_zero (by omega) ![3, 5] ![4, 7]

/-- Computable `packNegacyclic` inner-product trick on length-4 `ZMod 23` vectors. -/
example :
    let v₁ : Fin (2 * 2) → ZMod 23 := ![1, 2, 3, 4]
    let v₂ : Fin (2 * 2) → ZMod 23 := ![5, 6, 7, 8]
    negacyclicCt (by omega : 0 < 2) (transNegacyclic v₁ ⬝ᵥ packNegacyclic v₂) = v₁ ⬝ᵥ v₂ :=
  negacyclicCt_trans_dot_pack (by omega) _ _

/-! ### 3. Signed Base-`b` Decomposition and Pay-per-Bit Ajtai Commitments -/

/-- Concrete `signedDigit` base-2 decomposition of `-5` in `3` bits (`-5 = -1 - 0*2 - 1*4`). -/
example : ∑ i : Fin 3, (2 : ℤ) ^ i.val * signedDigit 2 (-5) i.val = -5 :=
  sum_pow_mul_signedDigit (b := 2) (k := 3) (x := -5) (by decide)

/-- Concrete `splitZModVec` reconstruction and norm bound over `ZMod 23`. -/
example :
    let z : Fin 2 → ZMod 23 := ![5, -6]
    (∑ i : Fin 3, ((2 : ZMod 23) ^ i.val) • splitZModVec 2 3 z i = z) ∧
    (∀ i j, |(splitZModVec 2 3 z i j).valMinAbs| ≤ 1) := by
  refine ⟨sum_pow_smul_splitZModVec fun j => ?_, fun i j => ?_⟩
  · fin_cases j <;> decide
  · have h := valMinAbs_splitZModVec_lt (b := 2) (k := 3) (by omega)
      (![5, -6] : Fin 2 → ZMod 23) i j
    omega

private def toyAjtaiMat : Matrix (Fin 1) (Fin 2) (Negacyclic (ZMod 7) 2) :=
  !![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]]

/-- Concrete pay-per-bit Ajtai commitment decomposition on a 2-bit `ZMod 7` witness. -/
example :
    let z : Fin (2 * 2) → ZMod 7 := ![1, -1, 2, -2]
    ajtaiCommit toyAjtaiMat (packNegacyclic z) =
      ∑ i : Fin 2, ((2 : ZMod 7) ^ i.val) •
        ajtaiCommit toyAjtaiMat (packNegacyclic (splitZModVec 2 2 z i)) :=
  (ajtaiCommit_payPerBit_decomp toyAjtaiMat ![1, -1, 2, -2] fun p => by
    fin_cases p <;> decide).1

/-! ### 4. Concrete Strong Sampling Set (`Negacyclic (ZMod 7) 2`) and Relaxed Binding -/

private def isSmallTernary (a : Negacyclic (ZMod 7) 2) : Bool :=
  decide (∀ i : Fin 2, |(a.coeffs i).valMinAbs| ≤ 1)

private def smallChalSet : Finset (Negacyclic (ZMod 7) 2) :=
  Finset.univ.filter fun a => isSmallTernary a = true

/-- In `Negacyclic (ZMod 7) 2 ≃ 𝔽₄₉` (`X^2 + 1` irreducible mod `7`), every nonzero element is a
unit. -/
private theorem isUnit_of_ne_zero_zmod7 (a : Negacyclic (ZMod 7) 2) (ha : a ≠ 0) : IsUnit a := by
  have hex : ∀ x : Negacyclic (ZMod 7) 2, x ≠ 0 → ∃ y : Negacyclic (ZMod 7) 2, x * y = 1 := by
    decide
  exact isUnit_iff_exists_inv.mpr (hex a ha)

/-- `smallChalSet` (all `9` ternary elements `{-1, 0, 1}^2` in `Negacyclic (ZMod 7) 2`) is a
`StrongSamplingSet` with expansion factor `T = 2`. -/
private theorem strongSamplingSet_smallChalSet : StrongSamplingSet 7 2 smallChalSet 2 where
  diff_isUnit a _ b _ hab := isUnit_of_ne_zero_zmod7 (a - b) (sub_ne_zero.mpr hab)
  expansion_le ρ hρ v β hv i := by
    have hρ' : ∀ j : Fin 2, |(ρ.coeffs j).valMinAbs| ≤ 1 := by
      simp only [smallChalSet, Finset.mem_filter, Finset.mem_univ, true_and, isSmallTernary,
        decide_eq_true_eq] at hρ
      exact hρ
    simpa only [mul_one] using expansion_bound_negacyclic hρ' hv i

/-- Concrete `IsBindingCollision` maps to canonical `ModuleSIS.IsSolution` via Theorem 6(a). -/
example :
    let A : Matrix (Fin 1) (Fin 2) (Negacyclic (ZMod 7) 2) :=
      !![1, Negacyclic.ofCoeffs ![6, 0]]
    let z₁ : Fin 2 → Negacyclic (ZMod 7) 2 := ![1, 1]
    let z₂ : Fin 2 → Negacyclic (ZMod 7) 2 := ![0, 0]
    ModuleSIS.IsSolution (A.map Negacyclic.coeffs) (2 * (2 - 1))
      (liftRingVec z₁ - liftRingVec z₂) := by
  refine isBindingCollision_to_moduleSIS ?_
  decide

/-- Concrete `IsRelaxedBindingCollision` over `smallChalSet` maps to canonical
`ModuleSIS.IsSolution` via Theorem 6(b). -/
example :
    let A : Matrix (Fin 1) (Fin 2) (Negacyclic (ZMod 7) 2) :=
      !![1, Negacyclic.ofCoeffs ![6, 0]]
    let Δ₁ : Negacyclic (ZMod 7) 2 := 1
    let Δ₂ : Negacyclic (ZMod 7) 2 := 1
    let z₁ : Fin 2 → Negacyclic (ZMod 7) 2 := ![1, 1]
    let z₂ : Fin 2 → Negacyclic (ZMod 7) 2 := ![0, 0]
    ModuleSIS.IsSolution (A.map Negacyclic.coeffs) (4 * 2 * (2 - 1))
      (liftRingVec (Δ₁ • z₂ - Δ₂ • z₁)) := by
  refine isRelaxedBindingCollision_to_moduleSIS strongSamplingSet_smallChalSet
    (c := ![0]) ?_
  decide

/-- Concrete `CERel` and `ceRel_linearCombo` witness with `ajtaiCommitLin` over `ZMod 7`. -/
example :
    let L := ajtaiCommitLin toyAjtaiMat
    let S : CCSStructure (ZMod 7) 2 ((1 + 1) * 2) 1 :=
      { M := fun _ _ _ => 0, f := 0 }
    have hnF : (1 + 1) * 2 ≤ 2 ^ 2 := by omega
    let r : Fin 2 → ZMod 7 := ![1, 2]
    let z : Fin ((1 + 1) * 2) → ZMod 7 := ![1, 0, 1, 0]
    let u : CEInstance 7 (Fin 1 → Negacyclic (ZMod 7) 2) (ZMod 7) 2 1 2 1 :=
      { comm := L (packNegacyclic z)
        pubIn := ![1, 0]
        point := r
        evalFlat := negacyclicEvalMLE (negacyclicMatEval (padMatrix hnF) (packNegacyclic z)) r
        evalMat := fun j => negacyclicEvalMLE (negacyclicMatEval (S.M j) (packNegacyclic z)) r }
    let ρ : Fin 1 → Negacyclic (ZMod 7) 2 := ![1]
    CERel S hnF 3 L (combineCEInstance ρ r ![u]) (combineCEWitness ρ ![z]) := by
  intro L S hnF r z u ρ
  have hsat : CERel S hnF 2 L u z :=
    { comm_eq := rfl
      pubIn_eq := by decide
      norm_lt := fun i => by fin_cases i <;> decide
      evalFlat_eq := rfl
      evalMat_eq := fun _ => rfl }
  refine ceRel_linearCombo ρ r ![u] ![z] (fun i => by fin_cases i; rfl)
    (fun i => by fin_cases i; exact hsat) ?_
  refine combineCEWitness_norm_lt_of_strongSamplingSet strongSamplingSet_smallChalSet (b := 2) ρ
    (fun i => by fin_cases i; decide) ![z] (fun i p => by fin_cases i; fin_cases p <;> decide)
    (by omega)

/-- Section 8 concrete parameter sets are all arithmetically valid. -/
example : almostGoldilocksParams.Valid ∧ goldilocksParams.Valid ∧ mersenne61Params.Valid :=
  ⟨almostGoldilocksParams_valid, goldilocksParams_valid, mersenne61Params_valid⟩

end CslibFrontierTests.Crypto.NeoFolding
