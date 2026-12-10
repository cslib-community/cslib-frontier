/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumMarginal
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.QuantumRaz
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.Product
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Single-Bit Conditioning and Quantum Raz Inequality

This module isolates the **original** bit-conditioning distribution `condBitPMF` and applies
Quantum Raz's lemma
(`Cslib.Quantum.sum_mutualInformation_classicalQuantumMarginal_le_relativeEntropy`) to bound
the sum of coordinate Holevo informations of any pure-state encoding of `ι → Bool` by the
von Neumann entropy of the average state:
`∑ i, χ(Xᵢ; ψ) ≤ S(𝔼_X |ψ_X⟩⟨ψ_X|)`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.condBitPMF`: uniform distribution on `ι → Bool` conditioned on
  coordinate `i` taking value `b`.

## Main results

* `Cslib.Crypto.Protocols.PIR.condBitPMF_apply`
* `Cslib.Crypto.Protocols.PIR.sum_condBitPMF_holevo_le_entropy`
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Matrix Finset
open scoped BigOperators ComplexOrder ENNReal MatrixOrder

section BitConditioningAndRaz

variable {ι ℋ : Type*} [Fintype ι] [DecidableEq ι]

private theorem uniformBoolFun_eval_eq (i : ι) :
    (PMF.uniformOfFintype (ι → Bool)).map (fun x => x i) = PMF.uniformOfFintype Bool := by
  let sw (x : ι → Bool) : ι → Bool := fun j => if j = i then !x j else x j
  have hsw_inv : Function.Involutive sw := fun x => by
    ext j; by_cases h : j = i <;> simp [sw, h]
  have heq : (PMF.uniformOfFintype (ι → Bool)).map (fun x => x i) false =
      (PMF.uniformOfFintype (ι → Bool)).map (fun x => x i) true := by
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [← Equiv.tsum_eq (Equiv.ofBijective sw hsw_inv.bijective)]
    refine tsum_congr fun x => ?_
    cases hx : x i <;> simp [sw, hx]
  have hsum : (PMF.uniformOfFintype (ι → Bool)).map (fun x => x i) false +
      (PMF.uniformOfFintype (ι → Bool)).map (fun x => x i) true = 1 := by
    have h := PMF.tsum_coe ((PMF.uniformOfFintype (ι → Bool)).map (fun x => x i))
    rwa [tsum_fintype, Fintype.sum_bool, add_comm] at h
  have hhalf : (PMF.uniformOfFintype (ι → Bool)).map (fun x => x i) false = (2 : ℝ≥0∞)⁻¹ := by
    have h2 : (2 : ℝ≥0∞) * (PMF.uniformOfFintype (ι → Bool)).map (fun x => x i) false = 1 := by
      rw [two_mul, ← hsum, heq]
    calc (PMF.uniformOfFintype (ι → Bool)).map (fun x => x i) false
        = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) *
            (PMF.uniformOfFintype (ι → Bool)).map (fun x => x i) false) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [h2, mul_one]
  ext b
  cases b <;> simp [PMF.uniformOfFintype_apply, Fintype.card_bool, ← heq, hhalf]

/-- Uniform distribution on `ι → Bool` conditioned on bit `x i = b`. -/
noncomputable def condBitPMF (i : ι) (b : Bool) : PMF (ι → Bool) :=
  conditionalSnd ((PMF.uniformOfFintype (ι → Bool)).map fun x => (x i, x)) b

theorem condBitPMF_apply (i : ι) (b : Bool) (x : ι → Bool) :
    (condBitPMF i b x).toReal =
      if x i = b then 2 * ((PMF.uniformOfFintype (ι → Bool)) x).toReal else 0 := by
  let pX := PMF.uniformOfFintype (ι → Bool)
  let joint := pX.map fun y => (y i, y)
  have hfst : joint.map Prod.fst = PMF.uniformOfFintype Bool := by
    have hm : joint.map Prod.fst = pX.map (fun y => y i) := by
      simp only [joint, PMF.map_comp]; rfl
    rw [hm, uniformBoolFun_eval_eq i]
  have hj : (joint (b, x)).toReal = if x i = b then (pX x).toReal else 0 := by
    have hmem : joint (b, x) = if x i = b then pX x else 0 := by
      split_ifs with hxi
      · exact Cslib.Probability.PMF.map_apply_eq_of_unique pX (by simp [hxi])
          fun _ _ h => (Prod.mk.inj h).2
      · exact Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne pX
          fun _ _ h => hxi ((Prod.mk.inj h).2 ▸ (Prod.mk.inj h).1)
    rw [hmem]; split_ifs <;> simp
  have hmarg := congrArg ENNReal.toReal (marginal_mul_conditionalSnd joint b x)
  rw [ENNReal.toReal_mul, hfst, hj] at hmarg
  have hb_val : ((PMF.uniformOfFintype Bool) b).toReal = 1 / 2 := by
    simp [PMF.uniformOfFintype_apply, Fintype.card_bool]
  rw [hb_val] at hmarg
  change 1 / 2 * (condBitPMF i b x).toReal = _ at hmarg
  by_cases hxi : x i = b <;> simp only [hxi, ↓reduceIte] at hmarg ⊢ <;> linarith

/-- **Quantum Raz coordinate sum bound for pure-state encodings:** for any normalized states
`ψ : (ι → Bool) → EuclideanSpace ℂ ℋ`,
`∑ i, χ(Xᵢ; ψ) ≤ S(𝔼_X |ψ_X⟩⟨ψ_X|)`. -/
theorem sum_condBitPMF_holevo_le_entropy [Fintype ℋ] [DecidableEq ℋ]
    (ψ : (ι → Bool) → EuclideanSpace ℂ ℋ) (hψ : ∀ x, ‖ψ x‖ = 1) :
    let pX := PMF.uniformOfFintype (ι → Bool)
    ∑ i : ι, holevoInformation (PMF.uniformOfFintype Bool)
        (fun b => ∑ x : ι → Bool, (condBitPMF i b x).toReal • pureState (ψ x)) ≤
      vonNeumannEntropy (∑ x : ι → Bool, (pX x).toReal • pureState (ψ x)) := by
  classical
  intro pX
  let n := Fintype.card ι
  let eFin : ι ≃ Fin n := Fintype.equivFin ι
  let eFun : (ι → Bool) ≃ (Fin n → Bool) := Equiv.piCongrLeft' (fun _ => Bool) eFin
  let p : PMF (Fin n → Bool) := pX.map eFun
  let q : ∀ _ : Fin n, PMF Bool := fun _ => PMF.uniformOfFintype Bool
  have hp_pi : p = PMF.pi q := by
    calc p = PMF.uniformOfFintype (Fin n → Bool) := uniformOfFintype_map_equiv eFun
      _ = PMF.pi q := pi_uniformOfFintype.symm
  let ρ : (Fin n → Bool) → Matrix ℋ ℋ ℂ := fun z => pureState (ψ (eFun.symm z))
  have hρ (z : Fin n → Bool) : IsDensityMatrix (ρ z) := isDensityMatrix_pureState (hψ _)
  let σ : Matrix ℋ ℋ ℂ := partialTraceRight (classicalQuantumState p ρ)
  have hσ : IsDensityMatrix σ := (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight
  have hσ_eq : σ = ∑ x : ι → Bool, (pX x).toReal • pureState (ψ x) := by
    dsimp only [σ]
    rw [partialTraceRight_classicalQuantumState]
    refine (Fintype.sum_equiv eFun _ _ fun x => ?_).symm
    have hp_val : p (eFun x) = pX x := PMF.map_apply_of_injective pX eFun.injective x
    change (pX x).toReal • pureState (ψ x) =
      (p (eFun x)).toReal • pureState (ψ (eFun.symm (eFun x)))
    rw [hp_val, eFun.symm_apply_apply]
  have hraz := sum_mutualInformation_classicalQuantumMarginal_le_relativeEntropy
    (fun _ : Fin n => Bool) p hρ q hσ
  have hrhs_eq :
      relativeEntropy (classicalQuantumState p ρ) (classicalQuantumState (PMF.pi q) (fun _ => σ)) =
        ((Real.log 2 * vonNeumannEntropy (∑ x : ι → Bool, (pX x).toReal • pureState (ψ x)) :
          ℝ) : WithTop ℝ) := by
    let : MeasurableSpace (Fin n → Bool) := ⊤
    let : MeasurableSingletonClass (Fin n → Bool) := ⟨fun _ => trivial⟩
    rw [← hp_pi, relativeEntropy_classicalQuantumState p p hρ (fun _ => hσ),
      InformationTheory.klDiv_self]
    simp only [ENNReal.toReal_zero, ENNReal.zero_ne_top, ↓reduceIte, WithTop.coe_zero, zero_add]
    rw [← mutualInformation_classicalQuantumState p hρ,
      mutualInformation_classicalQuantumState_eq_holevoInformation p hρ]
    congr 2
    rw [holevoInformation, ← hσ_eq, ← partialTraceRight_classicalQuantumState p ρ,
      show partialTraceRight (classicalQuantumState p ρ) = σ from rfl]
    have hpure : ∑ z : Fin n → Bool, (p z).toReal * vonNeumannEntropy (ρ z) = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [vonNeumannEntropy_pureState (hψ _), mul_zero]
    rw [hpure, sub_zero]
  have hlhs_term (k : Fin n) :
      mutualInformation (classicalQuantumMarginal p ρ (fun z => z k)) =
        ((Real.log 2 * holevoInformation (PMF.uniformOfFintype Bool)
          (fun b => ∑ x : ι → Bool, (condBitPMF (eFin.symm k) b x).toReal • pureState (ψ x)) :
          ℝ) : WithTop ℝ) := by
    rw [classicalQuantumMarginal_eq_state]
    have hmap_k : p.map (fun z => z k) = PMF.uniformOfFintype Bool := by
      have hm : p.map (fun z => z k) = pX.map (fun x => x (eFin.symm k)) := by
        simp only [p, PMF.map_comp]; rfl
      rw [hm, uniformBoolFun_eval_eq]
    have hcond_eq (b : Bool) :
        quantumMarginalGivenMap p ρ (fun z => z k) b =
          ∑ x : ι → Bool, (condBitPMF (eFin.symm k) b x).toReal • pureState (ψ x) := by
      have hsmul := smul_quantumMarginalGivenMap p ρ (fun z => z k) b
      rw [hmap_k] at hsmul
      have hb_val : ((PMF.uniformOfFintype Bool) b).toReal = 1 / 2 := by
        simp [PMF.uniformOfFintype_apply, Fintype.card_bool]
      rw [hb_val] at hsmul
      have hLHS : quantumMarginalGivenMap p ρ (fun z => z k) b =
          (2 : ℝ) • ∑ z ∈ Finset.univ.filter (fun z => z k = b), (p z).toReal • ρ z := by
        calc quantumMarginalGivenMap p ρ (fun z => z k) b
            = (2 * (1 / 2 : ℝ)) • quantumMarginalGivenMap p ρ (fun z => z k) b := by norm_num
          _ = (2 : ℝ) • ((1 / 2 : ℝ) • quantumMarginalGivenMap p ρ (fun z => z k) b) := by
              rw [smul_smul]
          _ = _ := by rw [hsmul]
      rw [hLHS, Finset.smul_sum]
      have hsum_x : (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z k = b),
          (2 : ℝ) • ((p z).toReal • ρ z)) =
          ∑ x ∈ Finset.univ.filter (fun x : ι → Bool => x (eFin.symm k) = b),
            (2 * (pX x).toReal) • pureState (ψ x) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine (Fintype.sum_equiv eFun _ _ fun x => ?_).symm
        have hp_val : p (eFun x) = pX x := PMF.map_apply_of_injective pX eFun.injective x
        have hek : eFun x k = x (eFin.symm k) := rfl
        rw [hek]
        by_cases hxi : x (eFin.symm k) = b
        · simp only [hxi, ↓reduceIte, ρ, hp_val, eFun.symm_apply_apply, smul_smul]
        · simp only [hxi, ↓reduceIte]
      rw [hsum_x, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [condBitPMF_apply]
      by_cases hxi : x (eFin.symm k) = b
      · simp [hxi, pX, PMF.uniformOfFintype_apply]
      · simp [hxi]
    rw [hmap_k]
    have hdens_cond : ∀ b, IsDensityMatrix (quantumMarginalGivenMap p ρ (fun z => z k) b) :=
      fun b => isDensityMatrix_quantumMarginalGivenMap p hρ (fun z => z k) b
    rw [mutualInformation_classicalQuantumState_eq_holevoInformation
      (PMF.uniformOfFintype Bool) hdens_cond]
    congr 2
    exact congrArg (holevoInformation (PMF.uniformOfFintype Bool)) (funext hcond_eq)
  simp_rw [hlhs_term, hrhs_eq] at hraz
  rw [← WithTop.coe_sum, WithTop.coe_le_coe, ← Finset.mul_sum] at hraz
  have hle := le_of_mul_le_mul_left hraz (Real.log_pos one_lt_two)
  exact (Fintype.sum_equiv eFin.symm _ _ fun _ => rfl).symm.trans_le hle

end BitConditioningAndRaz

end Cslib.Crypto.Protocols.PIR
