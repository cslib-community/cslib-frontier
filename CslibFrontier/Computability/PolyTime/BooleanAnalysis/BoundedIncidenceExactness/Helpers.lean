/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceSemantics
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Data.List.GetD

/-!
# Formal parity-factor and measurement-fiber helpers for `BoundedIncidenceExactness`

Formal cleared parity-factor polynomials (`formalEqParityFactor`), the Taylor-jet evaluation
homomorphism (`evalJetHom`), graded total-degree bounds, per-equation replacement-row jet
identities, measurement-fiber baseline invariance (`formalEqParityFactor_congr_fiber`),
radix-box reindexing (`sum_radix_eq_sum_piFinset_image`), and per-group jet-product equivalence
(`toJetTable_prodJet_groupEquationsAt`) supporting the Proposition 5.3 exactness proof in
`BoundedIncidenceExactness`.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.formalEqParityFactor`: formal cleared
  parity-factor polynomial in `Polynomial (Polynomial (MvPolynomial (Fin n') ℤ))`.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.evalJetHom`: ring homomorphism mapping
  formal parity polynomials to `JetTable J ℓ ℤ` by evaluating the `MvPolynomial` coordinates at
  `y : Fin n' → ℤ`.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.eqScopeIndex`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.eqDesignRows`: augmented-scope index and
  scaled integer replacement rows of equation `f`.

## Main results

* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.map_formalEqParityFactor`,
  `SparsePolyCounter.totalDegree_coeff_prod_formalEqParityFactor_le`:
  specialization and graded total-degree bounds for formal parity factors.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.formalEqParityFactor_congr_fiber`:
  measurement-fiber baseline invariance on each factor's variable group.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.sum_radix_eq_sum_piFinset_image`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.sum_piFinset_checkRestrictedGroup_eq`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.toJetTable_prodJet_groupEquationsAt`:
  measurement-box reindexing, restricted-cube equivalence, and per-group executable jet products.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §§3.4–3.5, §4.6, §§5.3–5.5,
  Proposition 5.3, and Appendix B.2–B.3.
-/

public section

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Finset Cslib Cslib.BitString Cslib.Complexity Cslib.GenericRAM Cslib.LinearAlgebra

/-! ### 1. Formal Cleared Parity-Factor Polynomials and Graded Degree Subring -/

section Stage2Formal

private noncomputable def formalClearedMonomialSum {n' : ℕ} (dDen : ℤ) (k' : ℕ)
    (θ : Fin n' → Polynomial (MvPolynomial (Fin n') ℤ))
    (𝓜 : Finset (Finset (Fin n'))) : Polynomial (MvPolynomial (Fin n') ℤ) :=
  ∑ M ∈ 𝓜, Polynomial.C (MvPolynomial.C (dDen ^ (k' - #M))) * ∏ v ∈ M, θ v

/-- Formal cleared parity factor for equation `𝓜` with replacement rows `rows`, interpolation
node `node`, and baseline assignment `x`. -/
noncomputable def formalEqParityFactor {n' : ℕ} (dDen : ℤ) (k' ℓ : ℕ)
    (rows : Fin n' → Fin n' → Polynomial ℤ) (node : ℤ) (x : BitString n')
    (𝓜 : Finset (Finset (Fin n'))) : Polynomial (Polynomial (MvPolynomial (Fin n') ℤ)) :=
  parityFactorCleared ℓ (Polynomial.C (MvPolynomial.C (dDen ^ k')))
    (formalClearedMonomialSum dDen k' (fun v => Cslib.AffineTaylor.affineInput (rows v) node x) 𝓜)

/-- Ring homomorphism extracting the `(J × ℓ)` Taylor-jet table after evaluating formal
`MvPolynomial (Fin n') ℤ` coefficients at `y : Fin n' → ℤ`. -/
noncomputable def evalJetHom (n' J ℓ : ℕ) (y : Fin n' → ℤ) :
    Polynomial (Polynomial (MvPolynomial (Fin n') ℤ)) →+* JetTable J ℓ ℤ :=
  (JetTable.ofPolyVPolyZ J ℓ).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (MvPolynomial.eval y)))

/-- Entrywise evaluation of `evalJetHom`. -/
theorem evalJetHom_apply {n' J ℓ : ℕ} (y : Fin n' → ℤ)
    (P : Polynomial (Polynomial (MvPolynomial (Fin n') ℤ))) (j : Fin J) (u : Fin ℓ) :
    evalJetHom n' J ℓ y P j u = MvPolynomial.eval y ((P.coeff u.val).coeff j.val) := by
  simp only [evalJetHom, RingHom.comp_apply, JetTable.ofPolyVPolyZ_apply,
    Polynomial.coe_mapRingHom, Polynomial.coeff_map]

/-- Evaluating the `MvPolynomial` coefficients of `formalEqParityFactor` at `y` yields the
cleared parity factor of the evaluated affine inputs. -/
theorem map_formalEqParityFactor {n' : ℕ} (dDen : ℤ) (k' ℓ : ℕ)
    (rows : Fin n' → Fin n' → Polynomial ℤ) (node : ℤ) (x : BitString n')
    (𝓜 : Finset (Finset (Fin n'))) (y : Fin n' → ℤ) :
    (formalEqParityFactor dDen k' ℓ rows node x 𝓜).map
        (Polynomial.mapRingHom (MvPolynomial.eval y)) =
      parityFactorCleared ℓ (Polynomial.C (dDen ^ k'))
        (clearedMonomialSumPoly dDen k'
          (fun v => (Cslib.AffineTaylor.affineInput (rows v) node x).map (MvPolynomial.eval y))
          𝓜) := by
  unfold clearedMonomialSumPoly clearedMonomialPoly
  simp only [formalEqParityFactor,
    map_parityFactorCleared (Polynomial.mapRingHom (MvPolynomial.eval y)),
    Polynomial.map_C, Polynomial.coe_mapRingHom, MvPolynomial.eval_C, formalClearedMonomialSum,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod]

private noncomputable def gradedDegSubring (n' : ℕ) :
    Subring (Polynomial (MvPolynomial (Fin n') ℤ)) where
  carrier := {Q | ∀ j, (Q.coeff j).totalDegree ≤ j}
  mul_mem' {P Q} hP hQ j := by total_degree [Polynomial.coeff_mul]
  one_mem' j := by total_degree [Polynomial.coeff_one]
  add_mem' {P Q} hP hQ j := by total_degree [Polynomial.coeff_add]
  zero_mem' j := by simp
  neg_mem' {P} hP j := by total_degree [Polynomial.coeff_neg]

private theorem const_mem_gradedDegSubring (n' : ℕ) (c : ℤ) :
    Polynomial.C (MvPolynomial.C c) ∈ gradedDegSubring n' := fun j => by
  total_degree [Polynomial.coeff_C]

private theorem formalClearedMonomialSum_mem_gradedDegSubring {n' : ℕ} (dDen : ℤ) (k' : ℕ)
    (rows : Fin n' → Fin n' → Polynomial ℤ) (node : ℤ) (x : BitString n')
    (𝓜 : Finset (Finset (Fin n'))) :
    formalClearedMonomialSum dDen k' (fun v => Cslib.AffineTaylor.affineInput (rows v) node x) 𝓜 ∈
      gradedDegSubring n' :=
  Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (const_mem_gradedDegSubring n' _)
      (Subring.prod_mem _ fun v _ j =>
        Cslib.AffineTaylor.totalDegree_coeff_affineInput_le (rows v) node x j)

/-- The `z ^ j`-coefficient in the `V ^ s`-coordinate of any product of formal cleared parity
factors has multivariate total degree at most `j`. -/
theorem totalDegree_coeff_prod_formalEqParityFactor_le {κ : Type*} {n' : ℕ}
    (I_eq : Finset κ) (dDen : ℤ) (k' ℓ : ℕ) (rows : κ → Fin n' → Fin n' → Polynomial ℤ)
    (node : ℤ) (x : BitString n') (P_eq : κ → Finset (Finset (Fin n'))) (s j : ℕ) :
    ((((∏ f ∈ I_eq, formalEqParityFactor dDen k' ℓ (rows f) node x (P_eq f)).coeff s).coeff
        j)).totalDegree ≤ j := by
  let S := gradedDegSubring n'
  let ΔS : S := ⟨Polynomial.C (MvPolynomial.C (dDen ^ k')), const_mem_gradedDegSubring n' _⟩
  let AS (f : κ) : S :=
    ⟨_, formalClearedMonomialSum_mem_gradedDegSubring dDen k' (rows f) node x (P_eq f)⟩
  have hprod : (∏ f ∈ I_eq, formalEqParityFactor dDen k' ℓ (rows f) node x (P_eq f)) =
      (∏ f ∈ I_eq, parityFactorCleared ℓ ΔS (AS f)).map S.subtype := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun f _ => (map_parityFactorCleared S.subtype ℓ ΔS (AS f)).symm
  rw [hprod, Polynomial.coeff_map]
  exact (((∏ f ∈ I_eq, parityFactorCleared ℓ ΔS (AS f)).coeff s)).property j

/-! ### 2. Per-Equation Jet Evaluation and Measurement-Fiber Baseline Invariance -/

private theorem toJetTable_evalEquationParityFactorJet_eq {n' J ℓ k' : ℕ} (dDen node : ℤ)
    {rowsCoeffs : List (List (List ℤ))}
    (indU xList : List Bool) {eq : List (List ℕ)} (heq : IsCanonicalEquation eq)
    (hdeg : ∀ mon ∈ eq, mon.length ≤ k') (hvars : ∀ mon ∈ eq, ∀ v ∈ mon, v < n')
    (hrows_len : ∀ mon ∈ eq, ∀ v ∈ mon, (rowsCoeffs.getD v []).length ≤ n') :
    CommonCountingAccum.toJetTable J ℓ
        (evalEquationParityFactorJet J ℓ k' dDen
          (evalAffineInputZJetTable J node rowsCoeffs indU xList) eq) =
      evalJetHom n' J ℓ (fun i => bitVal ℤ (indU.getD i.val false))
        (formalEqParityFactor dDen k' ℓ
          (fun v i => Polynomial.ofCoeffList ((rowsCoeffs.getD v.val []).getD i.val []))
          node (fun i => xList.getD i.val false) (HeavyBranchFold.toFinsetEquation n' eq)) := by
  let θ (v : ℕ) : Polynomial ℤ :=
    (Cslib.AffineTaylor.affineInput
      (fun i : Fin n' => Polynomial.ofCoeffList ((rowsCoeffs.getD v []).getD i.val [])) node
      (fun i : Fin n' => xList.getD i.val false)).map
      (MvPolynomial.eval fun i : Fin n' => bitVal ℤ (indU.getD i.val false))
  apply JetTable.ext
  intro j u
  rw [CommonCountingAccum.toJetTable_apply,
    evalEquationParityFactorJet_entry_eq_parityFactorCleared j.isLt ℓ u.val dDen heq hdeg (θ := θ)
      (fun mon hmon v hv i hi =>
        (rowEntry_evalAffineInputZJetTable_of_lt hi node rowsCoeffs indU xList v).trans
          (getD_evalAffineInputZJet_eq_coeff_affineInput_fin hi node (hrows_len mon hmon v hv)
            indU xList)),
    evalJetHom, RingHom.comp_apply, JetTable.ofPolyVPolyZ_apply, Polynomial.coe_mapRingHom,
    map_formalEqParityFactor]
  refine congrArg (fun P : Polynomial (Polynomial ℤ) => (P.coeff u.val).coeff j.val)
    (congrArg (parityFactorCleared ℓ (Polynomial.C (dDen ^ k'))) ?_)
  unfold clearedMonomialSumPoly clearedMonomialPoly
  rw [← HeavyBranchFold.image_toFinsetEquation_val hvars,
    Finset.sum_image fun _ _ _ _ h => Finset.image_injective Fin.val_injective h]
  exact Finset.sum_congr rfl fun M _ => by
    rw [Finset.card_image_of_injective M Fin.val_injective,
      Finset.prod_image fun _ _ _ _ h => Fin.ext h]

private theorem evalBoolRow_restrictGroup_eq_sum (Vg : List ℕ) (row : List ℤ)
    (ug : BitString Vg.length) :
    BooleanMeasurements.evalBoolRow (Vg.map fun v => row.getD v 0) (List.ofFn ug) =
      ∑ j : Fin Vg.length, row.getD Vg[j] 0 * bitVal ℤ (ug j) := by
  unfold BooleanMeasurements.evalBoolRow
  rw [List.length_map, List.sum_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem (List.ofFn ug) false (by simp only [List.length_ofFn]; exact j.isLt),
    List.getElem_ofFn, List.getD_eq_getElem _ 0 (by simp only [List.length_map]; exact j.isLt),
    List.getElem_map, Fin.getElem_fin]
  cases ug j <;> simp only [bitVal, mul_zero, mul_one, ↓reduceIte, Bool.false_eq_true]

private theorem localBitsEquiv_apply_of_eq {n' r : ℕ} {vGroups_t : List (List ℕ)}
    {varAssign : Fin n' → Fin r}
    (hVG : ∀ g : Fin r, (vGroups_t.getD g.val []).Nodup ∧ (∀ w ∈ vGroups_t.getD g.val [], w < n') ∧
      ∀ v : Fin n', v.val ∈ vGroups_t.getD g.val [] ↔ varAssign v = g)
    (u : ∀ g : Fin r, BitString (vGroups_t.getD g.val []).length) {v : Fin n'} {g : Fin r}
    (hv : varAssign v = g) :
    localBitsEquiv hVG u v = u g ((groupIdxEquiv (hVG g)).symm ⟨v, hv⟩) := by
  subst hv
  exact localBitsEquiv_apply hVG u v

private theorem sum_measurementRow_localBitsEquiv_eq {n' r : ℕ} {vGroups_t : List (List ℕ)}
    {varAssign : Fin n' → Fin r}
    (hVG : ∀ g : Fin r, (vGroups_t.getD g.val []).Nodup ∧ (∀ w ∈ vGroups_t.getD g.val [], w < n') ∧
      ∀ v : Fin n', v.val ∈ vGroups_t.getD g.val [] ↔ varAssign v = g)
    (row : List ℤ) (u : ∀ g : Fin r, BitString (vGroups_t.getD g.val []).length) :
    (∑ i : Fin n', row.getD i.val 0 * bitVal ℤ (localBitsEquiv hVG u i)) =
      ∑ g : Fin r, BooleanMeasurements.evalBoolRow
        ((vGroups_t.getD g.val []).map fun v => row.getD v 0) (List.ofFn (u g)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (varAssign i))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [evalBoolRow_restrictGroup_eq_sum]
  refine (Finset.sum_bij (fun j _ => (groupIdxEquiv (hVG g) j).val)
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (groupIdxEquiv (hVG g) j).property⟩)
    (fun _ _ _ _ h => (groupIdxEquiv (hVG g)).injective (Subtype.ext h))
    (fun i hi => ⟨(groupIdxEquiv (hVG g)).symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _,
      congrArg Subtype.val ((groupIdxEquiv (hVG g)).apply_symm_apply _)⟩)
    fun j _ => ?_).symm
  rw [localBitsEquiv_apply_of_eq hVG u (groupIdxEquiv (hVG g) j).property,
    (groupIdxEquiv (hVG g)).symm_apply_apply, val_groupIdxEquiv (hVG g) j]

/-- A cleared parity factor reads its rows and input bits only on the variables of its equation:
if the affine inputs agree on `equationScope 𝓜`, so do the factors. -/
private theorem formalEqParityFactor_congr {n' : ℕ} (dDen : ℤ) (k' ℓ : ℕ)
    {rows rows' : Fin n' → Fin n' → Polynomial ℤ} (node : ℤ) {x x' : BitString n'}
    {𝓜 : Finset (Finset (Fin n'))}
    (h : ∀ v ∈ equationScope 𝓜, Cslib.AffineTaylor.affineInput (rows v) node x =
      Cslib.AffineTaylor.affineInput (rows' v) node x') :
    formalEqParityFactor dDen k' ℓ rows node x 𝓜 =
      formalEqParityFactor dDen k' ℓ rows' node x' 𝓜 :=
  congrArg (parityFactorCleared ℓ _) <| Finset.sum_congr rfl fun M hM =>
    congrArg (_ * ·) <| Finset.prod_congr rfl fun v hvM => h v (Finset.mem_biUnion.mpr ⟨M, hM, hvM⟩)

/-- Local bit assignments with equal group measurements and equal bits on the factor's group
give equal cleared parity factors for any equation scoped inside that factor whenever `rows`
matches the design's scaled integer replacement rows on `equationScope 𝓜`. -/
theorem formalEqParityFactor_congr_fiber {n' Q r A₀ R k' ℓ : ℕ} {τ : ℚ}
    {augScopes : List (List ℕ)} {data : ReplacementDesignData}
    {D : ReplacementDesign (listScopeFamily n' augScopes) Q r A₀ R τ}
    (href : data.Refines augScopes D) (t : Fin Q)
    (hCth : ∀ h : Fin r, (data.groupMeasurementMatrices.getD t.val []).getD h.val [] =
      CopyPlacement.restrictGroupColumns ((data.varGroups.getD t.val []).getD h.val [])
        data.measurementMatrix)
    (hVG : ∀ g : Fin r, ((data.varGroups.getD t.val []).getD g.val []).Nodup ∧
      (∀ w ∈ (data.varGroups.getD t.val []).getD g.val [], w < n') ∧
      ∀ v : Fin n', v.val ∈ (data.varGroups.getD t.val []).getD g.val [] ↔ D.varAssign v t = g)
    (f_aug : Fin augScopes.length) {𝓜 : Finset (Finset (Fin n'))}
    (hscope : equationScope 𝓜 ⊆ listScopeFamily n' augScopes f_aug)
    {rows : Fin n' → Fin n' → Polynomial ℤ}
    (hrows : ∀ v (hv : v ∈ equationScope 𝓜),
      rows v = varReplacementRowScaledInt Q r A₀ R D.place
        (BalancedSchedules.scopeVarOf (listScopeFamily n' augScopes)) ⟨f_aug, ⟨v, hscope hv⟩⟩)
    (dDen : ℤ)
    (x x' : ∀ h : Fin r, BitString ((data.varGroups.getD t.val []).getD h.val []).length)
    (hmeas_eq : ∀ h : Fin r,
      BooleanMeasurements.evalBoolMatrix
        ((data.groupMeasurementMatrices.getD t.val []).getD h.val [])
        (List.ofFn (x h)) =
      BooleanMeasurements.evalBoolMatrix
        ((data.groupMeasurementMatrices.getD t.val []).getD h.val [])
        (List.ofFn (x' h)))
    (hg_eq : x (D.factorAssign f_aug t) = x' (D.factorAssign f_aug t)) :
    formalEqParityFactor dDen k' ℓ rows ((t.val : ℤ) + 1) (localBitsEquiv hVG x) 𝓜 =
      formalEqParityFactor dDen k' ℓ rows ((t.val : ℤ) + 1) (localBitsEquiv hVG x') 𝓜 := by
  let scope := listScopeFamily n' augScopes
  let x₁ := localBitsEquiv hVG x
  let x₂ := localBitsEquiv hVG x'
  have hmulVec : (varMeasurementMatrix Q r A₀ R ℚ D.place
        (BalancedSchedules.scopeVarOf scope)).mulVec (fun i => bitVal ℚ (x₁ i)) =
      (varMeasurementMatrix Q r A₀ R ℚ D.place
        (BalancedSchedules.scopeVarOf scope)).mulVec (fun i => bitVal ℚ (x₂ i)) := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub]
    change (varMeasurementMatrix Q r A₀ R ℚ D.place (BalancedSchedules.scopeVarOf scope)).mulVec
      (fun i => bitVal ℚ (x₁ i) - bitVal ℚ (x₂ i)) = 0
    rw [href.2.2.2.2.2.1]
    intro row hrow
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hrow
    have hrow_eq (y : ∀ h : Fin r, BitString ((data.varGroups.getD t.val []).getD h.val []).length)
        (h : Fin r) :
        BooleanMeasurements.evalBoolRow (((data.varGroups.getD t.val []).getD h.val []).map
          fun v => data.measurementMatrix[idx].getD v 0) (List.ofFn (y h)) =
        (BooleanMeasurements.evalBoolMatrix
          ((data.groupMeasurementMatrices.getD t.val []).getD h.val []) (List.ofFn (y h))).getD
          idx 0 := by
      rw [hCth h, BooleanMeasurements.evalBoolMatrix, CopyPlacement.restrictGroupColumns,
        List.getD_eq_getElem _ 0 (by simp only [List.length_map]; exact hidx),
        List.getElem_map, List.getElem_map]
    have hint_eq : (∑ i : Fin n', data.measurementMatrix[idx].getD i.val 0 * bitVal ℤ (x₁ i)) =
        ∑ i : Fin n', data.measurementMatrix[idx].getD i.val 0 * bitVal ℤ (x₂ i) := by
      rw [sum_measurementRow_localBitsEquiv_eq hVG, sum_measurementRow_localBitsEquiv_eq hVG]
      exact Finset.sum_congr rfl fun h _ => by rw [hrow_eq, hrow_eq, hmeas_eq h]
    have hbit (b : Bool) : ((bitVal ℤ b : ℤ) : ℚ) = bitVal ℚ b := by cases b <;> rfl
    have hq_eq : (∑ i : Fin n', (data.measurementMatrix[idx].getD i.val 0 : ℚ) * bitVal ℚ (x₁ i)) =
        ∑ i : Fin n', (data.measurementMatrix[idx].getD i.val 0 : ℚ) * bitVal ℚ (x₂ i) := by
      simpa only [Int.cast_sum, Int.cast_mul, hbit] using congrArg (Int.cast : ℤ → ℚ) hint_eq
    simp only [mul_sub, Finset.sum_sub_distrib, hq_eq, sub_self]
  have hgrp (w) (hw : w ∈ varGroup D.varAssign t (D.factorAssign f_aug t)) : x₁ w = x₂ w := by
    simp only [x₁, x₂, localBitsEquiv_apply_of_eq hVG _ (mem_varGroup.mp hw), hg_eq]
  refine formalEqParityFactor_congr dDen k' ℓ _ fun v hv => ?_
  let e : BalancedSchedules.ScopeIncidence scope := ⟨f_aug, ⟨v, hscope hv⟩⟩
  rw [hrows v hv]
  apply Cslib.AffineTaylor.affineInput_congr_baseline
  have hscaled_q :
      ((evalVarReplacementRowScaledIntPoly D e x₁).map (Int.castRingHom ℚ)).eval (nodePoint t) =
      ((evalVarReplacementRowScaledIntPoly D e x₂).map (Int.castRingHom ℚ)).eval (nodePoint t) := by
    simp only [map_evalVarReplacementRowScaledIntPoly, Polynomial.eval_mul, Polynomial.eval_C,
      eval_evalVarReplacementRowPoly_nodePoint_eq_of_eq_on_varGroup D e t x₁ x₂
        hgrp hmulVec]
  rw [show (nodePoint t : ℚ) = Int.castRingHom ℚ ((t.val : ℤ) + 1) by simp [nodePoint],
    Polynomial.eval_map_apply, Polynomial.eval_map_apply] at hscaled_q
  have heval_sum (y : Fin n' → Bool) :
      (evalVarReplacementRowScaledIntPoly D e y).eval ((t.val : ℤ) + 1) =
        ∑ i : Fin n', (varReplacementRowScaledInt Q r A₀ R D.place
          (BalancedSchedules.scopeVarOf scope) e i).eval ((t.val : ℤ) + 1) * bitVal ℤ (y i) := by
    dsimp only [evalVarReplacementRowScaledIntPoly]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, mul_comm, scope]
  have hint_eval := Int.cast_injective (by simpa only [Int.coe_castRingHom] using hscaled_q)
  rwa [heval_sum x₁, heval_sum x₂] at hint_eval

/-- Index of the scope of the `f`-th equation in the neutral-scope-augmented scope family; the
equation scopes come first. -/
def eqScopeIndex (n' : ℕ) (eqs' : List (List (List ℕ))) (f : Fin eqs'.length) :
    Fin (withNeutralScopesList (eqs'.map equationVars) n').length :=
  withNeutralScopesIndexEquiv (eqs'.map equationVars) n'
    (Sum.inl ⟨f.val, by simp only [List.length_map]; exact f.isLt⟩)

/-- The underlying index of `eqScopeIndex n' eqs' f` is `f.val`. -/
theorem val_eqScopeIndex (n' : ℕ) (eqs' : List (List (List ℕ))) (f : Fin eqs'.length) :
    (eqScopeIndex n' eqs' f).val = f.val :=
  val_withNeutralScopesIndexEquiv_inl _ _ _

/-- The augmented scope of the `f`-th equation is the variable scope of that equation. -/
theorem listScopeFamily_eqScopeIndex (n' : ℕ) (eqs' : List (List (List ℕ)))
    (f : Fin eqs'.length) :
    listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n') (eqScopeIndex n' eqs' f) =
      equationScope (HeavyBranchFold.toFinsetEquation n' (eqs'[f.val]'f.isLt)) := by
  rw [eqScopeIndex, listScopeFamily_withNeutralScopesList]
  exact listScopeFamily_map_equationVars n' eqs' f

/-- Scaled integer replacement rows of the design `D` on the scope of the `f`-th equation,
extended by zero outside that scope. -/
noncomputable def eqDesignRows {n' Q r A₀ R : ℕ} {τ : ℚ} {eqs' : List (List (List ℕ))}
    (D : ReplacementDesign (listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n'))
      Q r A₀ R τ) (f : Fin eqs'.length) (v i : Fin n') : Polynomial ℤ :=
  let scope := listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n')
  if hv : v ∈ scope (eqScopeIndex n' eqs' f) then
    varReplacementRowScaledInt Q r A₀ R D.place (BalancedSchedules.scopeVarOf scope)
      ⟨eqScopeIndex n' eqs' f, ⟨v, hv⟩⟩ i
  else 0

/-- On the scope of the `f`-th equation, `eqDesignRows` is the scaled integer replacement row of
the corresponding incidence. -/
theorem eqDesignRows_of_mem {n' Q r A₀ R : ℕ} {τ : ℚ} {eqs' : List (List (List ℕ))}
    (D : ReplacementDesign (listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n'))
      Q r A₀ R τ) (f : Fin eqs'.length) {v : Fin n'}
    (hv : v ∈ listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n')
      (eqScopeIndex n' eqs' f)) :
    eqDesignRows D f v = varReplacementRowScaledInt Q r A₀ R D.place
      (BalancedSchedules.scopeVarOf _) ⟨eqScopeIndex n' eqs' f, ⟨v, hv⟩⟩ :=
  funext fun _ => dite_eq_left hv

/-- Outside the scope of the `f`-th equation, `eqDesignRows` vanishes. -/
theorem eqDesignRows_of_not_mem {n' Q r A₀ R : ℕ} {τ : ℚ} {eqs' : List (List (List ℕ))}
    (D : ReplacementDesign (listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n'))
      Q r A₀ R τ) (f : Fin eqs'.length) {v : Fin n'}
    (hv : v ∉ listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n')
      (eqScopeIndex n' eqs' f)) :
    eqDesignRows D f v = 0 :=
  funext fun _ => dite_eq_right hv

/-! ### 3. Measurement-Tuple Coverage and Per-Group Jet Products -/

/-- Reindexing decoded signed measurement words by the measurement box. When every local
measurement is a length-`m` word with entries in `[-D, D]`, each realizable measurement tuple is
the block decomposition of exactly one radix index, so a sum over the radix indices of a summand
that vanishes off realizable tuples is the sum over the box. -/
theorem sum_radix_eq_sum_piFinset_image {r m D : ℕ} {X : Fin r → Type*}
    [∀ g, Fintype (X g)] {A : Type*} [AddCommMonoid A] (meas : ∀ g, X g → List ℤ)
    (hlen : ∀ g x, (meas g x).length = m)
    (hbound : ∀ g x, ∀ z ∈ meas g x, -(D : ℤ) ≤ z ∧ z ≤ D)
    (F : (Fin r → List ℤ) → A) (hF : ∀ y, F y ≠ 0 → ∀ g, ∃ x, meas g x = y g) :
    ∑ idx : Fin ((2 * D + 1) ^ (r * m)),
        F (fun g => ((Cslib.Radix.measurementValues (r * m) D idx.val).drop (g.val * m)).take m) =
      ∑ y ∈ Fintype.piFinset fun g => univ.image (meas g), F y := by
  let mv := Cslib.Radix.measurementValues (r * m) D
  let split (word : List ℤ) (g : Fin r) : List ℤ := (word.drop (g.val * m)).take m
  have hcov (u : ∀ g, X g) :
      ∃! idx : Fin ((2 * D + 1) ^ (r * m)), split (mv idx.val) = fun g => meas g (u g) := by
    have hW_bnd (z) (hz : z ∈ (List.ofFn fun g => meas g (u g)).flatten) :
        -(D : ℤ) ≤ z ∧ z ≤ D := by
      obtain ⟨_, hsub, hz⟩ := List.mem_flatten.mp hz
      obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hsub
      exact hbound g (u g) z hz
    obtain ⟨idx, hidx, huniq⟩ := Cslib.Radix.measurementValues_coverage (r * m) D _
      (by simp [List.sum_ofFn, hlen]) hW_bnd
    have hsplit (j : Fin ((2 * D + 1) ^ (r * m))) : split (mv j.val) = (fun g => meas g (u g)) ↔
        mv j.val = (List.ofFn fun g => meas g (u g)).flatten :=
      funext_iff.trans (List.sliceBlocks_iff_eq_flatten _ (fun g => hlen g (u g))
        (Cslib.Radix.length_measurementValues (r * m) D j.val))
    exact ⟨idx, (hsplit idx).mpr hidx, fun j hj => huniq j ((hsplit j).mp hj)⟩
  refine Finset.sum_bij_ne_zero (fun idx _ _ => split (mv idx.val)) ?_ ?_ ?_ fun _ _ _ => rfl
  · exact fun idx _ hne => Fintype.mem_piFinset.mpr fun g =>
      let ⟨x, hx⟩ := hF _ hne g; Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩
  · intro a _ ha b _ _ hab
    choose u hu using hF _ ha
    exact (hcov u).unique (funext fun g => (hu g).symm)
      (hab.symm.trans (funext fun g => (hu g).symm))
  · intro y _ hne
    choose u hu using hF y hne
    obtain ⟨idx, hidx, -⟩ := hcov u
    have hy : split (mv idx.val) = y := hidx.trans (funext hu)
    exact ⟨idx, Finset.mem_univ _, by change F (split (mv idx.val)) ≠ 0; rwa [hy], hy⟩

/-- Under `localBitsEquiv`, the product of the `indE`-restricted local cubes is the restricted
global cube `{x | ∀ i ∈ supportOfList n' indE, x i = true}`. -/
theorem sum_piFinset_checkRestrictedGroup_eq {n' r : ℕ} {vGroups_t : List (List ℕ)}
    {varAssign : Fin n' → Fin r}
    (hVG : ∀ g : Fin r, (vGroups_t.getD g.val []).Nodup ∧ (∀ w ∈ vGroups_t.getD g.val [], w < n') ∧
      ∀ v : Fin n', v.val ∈ vGroups_t.getD g.val [] ↔ varAssign v = g)
    (indE : List Bool) {A : Type*} [AddCommMonoid A] (F : (Fin n' → Bool) → A) :
    ∑ u ∈ Fintype.piFinset (fun g : Fin r =>
        univ.filter fun ug : BitString (vGroups_t.getD g.val []).length =>
          checkRestrictedGroup n' indE (vGroups_t.getD g.val []) (List.ofFn ug) = true),
        F (localBitsEquiv hVG u) =
      ∑ x ∈ univ.filter (fun x : Fin n' → Bool => ∀ i ∈ supportOfList n' indE, x i = true),
        F x := by
  refine Finset.sum_equiv (localBitsEquiv hVG) (fun u => ?_) fun _ _ => rfl
  simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h i hi => ?_, fun h g =>
    (checkRestrictedGroup_ofFn_iff indE (hVG g).2.1 (u g)).mpr fun j hj => ?_⟩
  · rw [localBitsEquiv_apply hVG]
    exact (checkRestrictedGroup_ofFn_iff indE (hVG _).2.1 _).mp (h _) _
      (by rwa [← val_groupIdxEquiv (hVG (varAssign i)),
        congrArg Subtype.val ((groupIdxEquiv (hVG _)).apply_symm_apply ⟨i, rfl⟩)])
  · have h' := h (groupIdxEquiv (hVG g) j).val (by rwa [val_groupIdxEquiv (hVG g) j])
    rwa [localBitsEquiv_apply_of_eq hVG u (groupIdxEquiv (hVG g) j).property,
      (groupIdxEquiv (hVG g)).symm_apply_apply] at h'

/-- At node `t`, the executable product of cleared parity-factor jets over the equations that
`groupEquationsAt` assigns to group `g` is the jet of the formal product over the equations whose
design factor group is `g`, evaluated at the Boolean point `indU`. -/
theorem toJetTable_prodJet_groupEquationsAt {n' Q r A₀ R J ℓ k' : ℕ} {τ : ℚ}
    {eqs' : List (List (List ℕ))}
    (hcan : ∀ eq ∈ eqs', IsCanonicalEquation eq)
    (hvars : ∀ eq ∈ eqs', ∀ m ∈ eq, ∀ v ∈ m, v < n')
    (hk_deg : ∀ eq ∈ eqs', ∀ m ∈ eq, m.length ≤ k')
    {data : ReplacementDesignData}
    {D : ReplacementDesign (listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n'))
      Q r A₀ R τ}
    (href : data.Refines (withNeutralScopesList (eqs'.map equationVars) n') D)
    (t : Fin Q) (g : Fin r) (dDen node : ℤ) (indU xList : List Bool) :
    CommonCountingAccum.toJetTable J ℓ
        (CommonCountingAccum.prodJet J ℓ
          ((groupEquationsAt eqs' data.factorGroups (buildEqRowTables n' eqs' data) t.val g).map
            fun eqPair => evalEquationParityFactorJet J ℓ k' dDen
              (evalAffineInputZJetTable J node eqPair.2 indU xList) eqPair.1)) =
      evalJetHom n' J ℓ (fun i => bitVal ℤ (decide (i ∈ supportOfList n' indU)))
        (∏ f ∈ univ.filter (fun f : Fin eqs'.length =>
            D.factorAssign (eqScopeIndex n' eqs' f) t = g),
          formalEqParityFactor dDen k' ℓ (eqDesignRows D f) node (fun i => xList.getD i.val false)
            (HeavyBranchFold.toFinsetEquation n' (eqs'[f.val]'f.isLt))) := by
  rw [CommonCountingAccum.toJetTable_prodJet]
  unfold groupEquationsAt
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  simp only [List.map_map, Function.comp_def]
  let p_pred : Fin eqs'.length → Bool := fun f =>
    decide ((data.factorGroups.getD f.val []).getD t.val 0 = g.val)
  let F_jet : Fin eqs'.length → JetTable J ℓ ℤ := fun f =>
    evalJetHom n' J ℓ (fun i => bitVal ℤ (decide (i ∈ supportOfList n' indU)))
      (formalEqParityFactor dDen k' ℓ (eqDesignRows D f) node (fun i => xList.getD i.val false)
        (HeavyBranchFold.toFinsetEquation n' (eqs'[f.val]'f.isLt)))
  have hy_U : (fun i : Fin n' => bitVal ℤ (indU.getD i.val false)) =
      fun i => bitVal ℤ (decide (i ∈ supportOfList n' indU)) :=
    funext fun i => congrArg (bitVal ℤ) (Bool.eq_iff_iff.mpr
      (by simp only [decide_eq_true_eq, mem_supportOfList]))
  -- Each executable equation jet is the jet of its formal parity factor with the design rows.
  have hmap_eq :
      ((List.finRange eqs'.length).filter p_pred).map (fun f =>
        CommonCountingAccum.toJetTable J ℓ
          (evalEquationParityFactorJet J ℓ k' dDen
            (evalAffineInputZJetTable J node ((buildEqRowTables n' eqs' data).getD f.val [])
              indU xList) (eqs'.getD f.val []))) =
      ((List.finRange eqs'.length).filter p_pred).map F_jet := by
    refine List.map_congr_left fun f _ => ?_
    have hert : (buildEqRowTables n' eqs' data).getD f.val [] =
        (List.range n').map fun v => data.lookupReplacementRow f.val v :=
      List.getD_map_range _ [] f.isLt
    have hf_mem := List.getElem_mem f.isLt
    have hrows_len : ∀ mon ∈ eqs'[f.val]'f.isLt, ∀ v ∈ mon,
        (((buildEqRowTables n' eqs' data).getD f.val []).getD v []).length ≤ n' :=
      fun mon hmon v hv => by
        have hv_lt : v < n' := hvars _ hf_mem mon hmon v hv
        have hv_sc : (⟨v, hv_lt⟩ : Fin n') ∈
            listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n')
              (eqScopeIndex n' eqs' f) := by
          rw [listScopeFamily_eqScopeIndex, HeavyBranchFold.mem_equationScope_toFinsetEquation,
            List.any_eq_true]
          exact ⟨mon, hmon, decide_eq_true hv⟩
        rw [hert, List.getD_map_range _ [] hv_lt, ← val_eqScopeIndex n' eqs' f]
        exact (href.2.2.2.2.1 ⟨eqScopeIndex n' eqs' f, ⟨⟨v, hv_lt⟩, hv_sc⟩⟩).2.1.1.le
    rw [List.getD_eq_getElem eqs' [] f.isLt, toJetTable_evalEquationParityFactorJet_eq dDen node
      indU xList (hcan _ hf_mem) (hk_deg _ hf_mem) (hvars _ hf_mem) hrows_len, hy_U]
    refine congrArg (evalJetHom n' J ℓ _) (formalEqParityFactor_congr dDen k' ℓ node fun v hv => ?_)
    have hv_sc : v ∈ listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n')
        (eqScopeIndex n' eqs' f) := by rwa [listScopeFamily_eqScopeIndex]
    refine congrArg (fun row => Cslib.AffineTaylor.affineInput row node _) ?_
    rw [eqDesignRows_of_mem D f hv_sc]
    funext i
    rw [hert, List.getD_map_range _ [] v.isLt, ← (href.2.2.2.2.1 ⟨_, ⟨v, hv_sc⟩⟩).2.2 i]
    exact congrArg (fun a =>
      Polynomial.ofCoeffList ((data.lookupReplacementRow a v.val).getD i.val []))
      (val_eqScopeIndex n' eqs' f).symm
  rw [hmap_eq, ← List.prod_toFinset F_jet ((List.nodup_finRange _).filter p_pred), ← map_prod]
  refine congrArg (evalJetHom n' J ℓ _) (Finset.prod_congr ?_ fun _ _ => rfl)
  ext f
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter,
    Finset.mem_univ, p_pred, decide_eq_true_eq]
  rw [← val_eqScopeIndex n' eqs' f, href.2.2.2.1 (eqScopeIndex n' eqs' f) t, Fin.ext_iff]

end Stage2Formal

end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
