/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.SpanProgram.Composition
public import CslibFrontier.Crypto.Protocols.MPC.CDM
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Converse `Q2` Multiplicative Monotone Span Program Construction for CDM

This module formalizes the dual monotone span program construction and the converse
Cramer–Damgård–Maurer `Q2` doubling theorem (after Cramer, Damgård, and Maurer, EUROCRYPT 2000;
completing the `Q2` converse item tracked in #5829):

1. **Dual monotone span program (`MonotoneSpanProgram.dual`):** for any monotone span program `P`
   over a field `F` and finite party type `Party` satisfying `P.Accepts Finset.univ`, choosing a
   full-party target-recombination vector `w₀` and a basis of the row-combination kernel
   `ker (fun w => ∑ i, w i ᵥ* P.matrix i)` produces a monotone span program `P.dual hU` with:
   - identical per-party row dimensions (`(P.dual hU).rowDim i = P.rowDim i`) and total size
     `(P.dual hU).size = P.size` (`dual_rowDim`, `dual_size`),
   - dual coalition acceptance `(P.dual hU).Accepts s ↔ ¬ P.Accepts sᶜ` (`dual_accepts_iff`,
     hence `(P.dual hU).accessStructure = P.accessStructure.dual`, `dual_accessStructure`), and
   - exact bilinear pairing `∑ i, (P.matrix i *ᵥ x) ⬝ᵥ ((P.dual hU).matrix i *ᵥ y) = x 0 * y 0`
     (`sum_dotProduct_mulVec_dual`).
2. **Converse `Q2` doubling and `Q2` characterization:** when `P.accessStructure.IsQ2`,
   `P.Accepts Finset.univ` holds automatically and `P.dual` only accepts coalitions already accepted
   by `P`. Taking `multiplicativeMSP P hQ2 := P.or (P.dual _)` together with the cross-block
   inner-product recombination `multiplicativeRecombination P hQ2` preserves the access structure
   (`multiplicativeMSP_accessStructure`), has size `2 * P.size`
   (`multiplicativeMSP_size`), and is multiplicative (`isMultiplicative_multiplicativeMSP`).
   Combined with `IsMultiplicative.isQ2`, this characterizes `Q2` among access structures computed
   by monotone span programs (`isQ2_iff_exists_multiplicative`).
3. **Protocol wiring:** instantiates `CDM.mulProtocol` on `multiplicativeMSP P hQ2` and
   `multiplicativeRecombination P hQ2`, proving multiplication correctness for `P`-accepted
   coalitions (`output_mulProtocol_multiplicativeMSP_eq_linearShare_mul`,
   `linearReconstruct_output_mulProtocol_multiplicativeMSP_eq_mul`) and view-only privacy for
   `P`-rejected coalitions (`map_restrict_evalWith_mulProtocol_multiplicativeMSP`,
   `bind_map_restrict_evalWith_mulProtocol_multiplicativeMSP_eq`).

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.rowCombMap`: linear map combining per-party row weights.
* `Cslib.Circuits.MonotoneSpanProgram.dual`: dual monotone span program for `P` when `Finset.univ`
  is accepted.
* `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeMSP`,
  `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeRecombination`: the `Q2` doubling construction and
  its cross-block product recombination.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.dual_rowDim`,
  `Cslib.Circuits.MonotoneSpanProgram.dual_size`,
  `Cslib.Circuits.MonotoneSpanProgram.dual_accepts_iff`,
  `Cslib.Circuits.MonotoneSpanProgram.dual_accessStructure`,
  `Cslib.Circuits.MonotoneSpanProgram.sum_dotProduct_mulVec_dual`: size, dual access structure, and
  bilinear pairing of `MonotoneSpanProgram.dual`.
* `Cslib.Crypto.Protocols.MPC.CDM.accepts_univ_of_isQ2`,
  `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeMSP_rowDim`,
  `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeMSP_size`,
  `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeMSP_accepts_iff`,
  `Cslib.Crypto.Protocols.MPC.CDM.multiplicativeMSP_accessStructure`,
  `Cslib.Crypto.Protocols.MPC.CDM.isMultiplicative_multiplicativeMSP`: interface and
  multiplicativity of the doubled span program.
* `Cslib.Crypto.Protocols.MPC.CDM.exists_multiplicative_of_isQ2`,
  `Cslib.Crypto.Protocols.MPC.CDM.isQ2_iff_exists_multiplicative`: converse `Q2` doubling theorem
  (`≤ 2 * P.size`) and `Q2` characterization.
* `Cslib.Crypto.Protocols.MPC.CDM.output_mulProtocol_multiplicativeMSP_eq_linearShare_mul`,
  `Cslib.Crypto.Protocols.MPC.CDM.linearReconstruct_output_mulProtocol_multiplicativeMSP_eq_mul`,
  `Cslib.Crypto.Protocols.MPC.CDM.map_restrict_evalWith_mulProtocol_multiplicativeMSP`,
  `Cslib.Crypto.Protocols.MPC.CDM.bind_map_restrict_evalWith_mulProtocol_multiplicativeMSP_eq`:
  multiplication gate correctness and view-only privacy over `P`-authorized and unauthorized
  coalitions.

## Scope

* Standalone formalization after Cramer, Damgård, and Maurer (EUROCRYPT 2000); no primary-source
  statement numbers or page locators are verified or cited here, and this module does not register
  a cited result in `CslibFrontierResults/` (#5829).
* `MonotoneSpanProgram.dual` and `multiplicativeMSP` are `noncomputable` (selecting a full-party
  target combination and kernel basis via `Classical.choose` / `Module.finBasis`) over arbitrary
  fields `[Field F]` and finite party types `[Fintype Party]`.
* The `Q3` strongly multiplicative converse, active security, and joint view-and-output privacy with
  PPT simulators remain open in #5829 and #5293.

## References

* R. Cramer, I. Damgård, and U. Maurer, "General Secure Multi-Party Computation from any Linear
  Secret-Sharing Scheme", EUROCRYPT 2000 (background only; no locators verified here).
-/

public section

open scoped Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

section Dual

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Linear map taking a full-party row-weight family to the combined row vector
`∑ i, w i ᵥ* P.matrix i`. -/
@[expose] def rowCombMap (P : MonotoneSpanProgram F Party) :
    ((i : Party) → Fin (P.rowDim i) → F) →ₗ[F] (Fin (P.tailDim + 1) → F) where
  toFun w := ∑ i : Party, Matrix.vecMul (w i) (P.matrix i)
  map_add' w₁ w₂ := by
    simp only [Pi.add_apply, Matrix.add_vecMul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, Matrix.smul_vecMul, Finset.smul_sum, RingHom.id_apply]

private theorem rowCombMap_apply (P : MonotoneSpanProgram F Party)
    (w : (i : Party) → Fin (P.rowDim i) → F) :
    rowCombMap P w = ∑ i : Party, Matrix.vecMul (w i) (P.matrix i) :=
  rfl

private theorem rowCombMap_dotProduct (P : MonotoneSpanProgram F Party)
    (w : (i : Party) → Fin (P.rowDim i) → F) (x : Fin (P.tailDim + 1) → F) :
    (∑ i : Party, (w i) ⬝ᵥ (P.matrix i *ᵥ x)) = rowCombMap P w ⬝ᵥ x := by
  rw [rowCombMap_apply, sum_dotProduct]
  exact Finset.sum_congr rfl fun i _ => Matrix.dotProduct_mulVec (w i) (P.matrix i) x

private noncomputable def univWeights (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) : (i : Party) → Fin (P.rowDim i) → F :=
  fun i => Classical.choose ((P.accepts_iff_exists_vecMul Finset.univ).mp hU) ⟨i, Finset.mem_univ i⟩

private theorem rowCombMap_univWeights (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) : rowCombMap P (univWeights P hU) = P.target := by
  have hw := Classical.choose_spec ((P.accepts_iff_exists_vecMul Finset.univ).mp hU)
  rw [rowCombMap_apply, ← hw]
  symm
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

/-- Dual monotone span program for `P` given `P.Accepts Finset.univ`: its columns consist of a
full-party target-combination vector `w₀` followed by a basis of `ker (rowCombMap P)`, with the
same per-party row dimensions `P.rowDim`. -/
@[expose] noncomputable def dual (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ) :
    MonotoneSpanProgram F Party where
  tailDim := Module.finrank F (LinearMap.ker (rowCombMap P))
  rowDim := P.rowDim
  matrix i r :=
    Fin.cons
      (Classical.choose ((P.accepts_iff_exists_vecMul Finset.univ).mp hU)
        ⟨i, Finset.mem_univ i⟩ r)
      fun j => ((Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
        (i : Party) → Fin (P.rowDim i) → F) i r)

@[simp]
theorem dual_rowDim (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ)
    (i : Party) : (P.dual hU).rowDim i = P.rowDim i :=
  rfl

@[simp]
theorem dual_size (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ) :
    (P.dual hU).size = P.size :=
  rfl

private theorem dual_mulVec_eq (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ)
    (y : Fin ((P.dual hU).tailDim + 1) → F) :
    (fun i : Party => ((P.dual hU).matrix i *ᵥ y : Fin (P.rowDim i) → F)) =
      y 0 • univWeights P hU +
        ∑ j, y j.succ • (Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
          (i : Party) → Fin (P.rowDim i) → F) := by
  funext i r
  have hsum :
      ((P.dual hU).matrix i *ᵥ y : Fin (P.rowDim i) → F) r =
        ∑ c : Fin (Module.finrank F (LinearMap.ker (rowCombMap P)) + 1),
          (P.dual hU).matrix i r c * y c := by
    simp only [Matrix.mulVec, dotProduct]
    rfl
  rw [hsum, Fin.sum_univ_succ]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  · rw [mul_comm]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl

private theorem rowCombMap_dual_mulVec (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) (y : Fin ((P.dual hU).tailDim + 1) → F) :
    rowCombMap P (fun i => ((P.dual hU).matrix i *ᵥ y : Fin (P.rowDim i) → F)) =
      y 0 • P.target := by
  rw [dual_mulVec_eq P hU y, map_add, map_smul, rowCombMap_univWeights P hU, map_sum,
    Finset.sum_eq_zero (fun j _ => by
      rw [map_smul,
        LinearMap.mem_ker.mp (Module.finBasis F (LinearMap.ker (rowCombMap P)) j).property,
        smul_zero]),
    add_zero]

/-- **Bilinear duality pairing:** the sum of per-party dot products of a `P`-sharing of `x 0` and
a `(P.dual hU)`-sharing of `y 0` equals `x 0 * y 0`. -/
theorem sum_dotProduct_mulVec_dual (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ)
    (x : Fin (P.tailDim + 1) → F) (y : Fin ((P.dual hU).tailDim + 1) → F) :
    ∑ i : Party, (P.matrix i *ᵥ x) ⬝ᵥ ((P.dual hU).matrix i *ᵥ y) = x 0 * y 0 := by
  have hcomm :
      ∑ i : Party, (P.matrix i *ᵥ x) ⬝ᵥ ((P.dual hU).matrix i *ᵥ y) =
        ∑ i : Party, (((P.dual hU).matrix i *ᵥ y : Fin (P.rowDim i) → F)) ⬝ᵥ
          (P.matrix i *ᵥ x) :=
    Finset.sum_congr rfl fun i _ => dotProduct_comm _ _
  rw [hcomm, rowCombMap_dotProduct, rowCombMap_dual_mulVec, smul_dotProduct, target,
    single_one_dotProduct, smul_eq_mul, mul_comm]

private def rowFunctional (P : MonotoneSpanProgram F Party)
    (wExt : (i : Party) → Fin (P.rowDim i) → F) :
    ((i : Party) → Fin (P.rowDim i) → F) →ₗ[F] F where
  toFun u := ∑ i : Party, wExt i ⬝ᵥ u i
  map_add' u v := by
    simp only [Pi.add_apply, dotProduct_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, dotProduct_smul, Finset.smul_sum, RingHom.id_apply]

private theorem mem_ker_rowFunctional (P : MonotoneSpanProgram F Party)
    {wExt : (i : Party) → Fin (P.rowDim i) → F}
    (hker : ∀ j : Fin (Module.finrank F (LinearMap.ker (rowCombMap P))),
      ∑ i : Party, wExt i ⬝ᵥ
        ((Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
          (i : Party) → Fin (P.rowDim i) → F) i) = 0) :
    LinearMap.ker (rowCombMap P) ≤ LinearMap.ker (rowFunctional P wExt) := by
  intro u hu
  rw [LinearMap.mem_ker, rowFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  set B := Module.finBasis F (LinearMap.ker (rowCombMap P))
  have hu_eq : (⟨u, hu⟩ : LinearMap.ker (rowCombMap P)) = ∑ j, B.repr ⟨u, hu⟩ j • B j :=
    (B.sum_repr ⟨u, hu⟩).symm
  have hsub : u = ∑ j, B.repr ⟨u, hu⟩ j • (B j : (i : Party) → Fin (P.rowDim i) → F) := by
    have := congrArg Subtype.val hu_eq
    simpa only [Submodule.coe_sum, SetLike.val_smul] using this
  conv_lhs => rw [hsub]
  simp_rw [Finset.sum_apply, Pi.smul_apply, dotProduct_sum, dotProduct_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.smul_sum, hker j, smul_zero]

private theorem exists_extend_functional_rowCombMap (P : MonotoneSpanProgram F Party)
    (φ : ((i : Party) → Fin (P.rowDim i) → F) →ₗ[F] F)
    (hker : LinearMap.ker (rowCombMap P) ≤ LinearMap.ker φ) :
    ∃ ψ : (Fin (P.tailDim + 1) → F) →ₗ[F] F, ∀ u, ψ (rowCombMap P u) = φ u := by
  let L : LinearMap.range (rowCombMap P) →ₗ[F] F :=
    ((LinearMap.ker (rowCombMap P)).liftQ φ hker).comp
      (rowCombMap P).quotKerEquivRange.symm.toLinearMap
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range (rowCombMap P))
  let ψ : (Fin (P.tailDim + 1) → F) →ₗ[F] F :=
    L.comp ((LinearMap.range (rowCombMap P)).projectionOnto Q hQ)
  refine ⟨ψ, fun u => ?_⟩
  have hu : (LinearMap.range (rowCombMap P)).projectionOnto Q hQ (rowCombMap P u) =
      ⟨rowCombMap P u, LinearMap.mem_range_self _ u⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨rowCombMap P u, LinearMap.mem_range_self _ u⟩
  dsimp only [ψ]
  rw [LinearMap.comp_apply, hu]
  dsimp only [L]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivRange_symm_apply_image]
  exact Submodule.liftQ_apply _ _ u

private theorem sum_vecMul_dual_zero (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) (u : (i : Party) → Fin ((P.dual hU).rowDim i) → F) :
    (∑ i : Party, u i ᵥ* (P.dual hU).matrix i) 0 =
      ∑ i : Party, (fun r : Fin (P.rowDim i) => u i ⟨r.val, r.isLt⟩) ⬝ᵥ univWeights P hU i := by
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  rfl

private theorem sum_vecMul_dual_succ (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) (u : (i : Party) → Fin ((P.dual hU).rowDim i) → F)
    (j : Fin (P.dual hU).tailDim) :
    (∑ i : Party, u i ᵥ* (P.dual hU).matrix i) j.succ =
      ∑ i : Party, (fun r : Fin (P.rowDim i) => u i ⟨r.val, r.isLt⟩) ⬝ᵥ
        ((Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
          (i : Party) → Fin (P.rowDim i) → F) i) := by
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  rfl

private theorem dual_target_zero (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ) :
    (P.dual hU).target 0 = 1 := by
  simp [target]

private theorem dual_target_succ (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ)
    (j : Fin (P.dual hU).tailDim) :
    (P.dual hU).target j.succ = 0 := by
  simp [target]

private theorem not_accepts_compl_of_dual_accepts [DecidableEq Party]
    (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ) {s : Finset Party}
    (hs : (P.dual hU).Accepts s) : ¬ P.Accepts sᶜ := by
  obtain ⟨w, hw⟩ := ((P.dual hU).accepts_iff_exists_vecMul s).mp hs
  let wDual : (i : Party) → Fin ((P.dual hU).rowDim i) → F :=
    fun i => if hi : i ∈ s then w ⟨i, hi⟩ else 0
  let wExt : (i : Party) → Fin (P.rowDim i) → F := fun i r => wDual i ⟨r.val, r.isLt⟩
  have hvec : (∑ i : Party, wDual i ᵥ* (P.dual hU).matrix i) = (P.dual hU).target := by
    rw [← hw, ← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by
      simp only [wDual, hi, ↓reduceDIte]
      rw [Matrix.zero_vecMul]), ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [wDual, i.property, ↓reduceDIte]
  have hker : LinearMap.ker (rowCombMap P) ≤ LinearMap.ker (rowFunctional P wExt) :=
    mem_ker_rowFunctional P fun j => by
      let j' : Fin (P.dual hU).tailDim := ⟨j.val, j.isLt⟩
      have hj := congrFun hvec j'.succ
      rwa [sum_vecMul_dual_succ, dual_target_succ] at hj
  obtain ⟨ψ, hψ⟩ := exists_extend_functional_rowCombMap P (rowFunctional P wExt) hker
  let x : Fin (P.tailDim + 1) → F := fun c => ψ (Pi.single c 1)
  have hψ_dot : ∀ v : Fin (P.tailDim + 1) → F, ψ v = v ⬝ᵥ x := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum, map_smul, dotProduct, x]
  have hx0 : x 0 = 1 := by
    have h0 := congrFun hvec 0
    rw [sum_vecMul_dual_zero, dual_target_zero] at h0
    change rowFunctional P wExt (univWeights P hU) = 1 at h0
    rwa [← hψ, rowCombMap_univWeights P hU, hψ_dot, target, single_one_dotProduct] at h0
  refine P.not_accepts_of_exists_nullVector x hx0 fun i hi => ?_
  ext r
  let e : (k : Party) → Fin (P.rowDim k) → F := Pi.single i (Pi.single r 1)
  have hmul : (P.matrix i *ᵥ x) r = rowFunctional P wExt e := by
    have hlhs : (P.matrix i *ᵥ x) r = ∑ k : Party, (e k) ⬝ᵥ (P.matrix k *ᵥ x) := by
      rw [Finset.sum_eq_single i]
      · simp only [e, Pi.single_eq_same, single_one_dotProduct]
      · intro k _ hk
        simp [e, Pi.single_eq_of_ne hk]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [hlhs, rowCombMap_dotProduct P e x, ← hψ_dot, hψ]
  rw [hmul]
  change (∑ k : Party, wExt k ⬝ᵥ e k) = 0
  rw [Finset.sum_eq_single i]
  · have hw0 : wExt i = 0 := by
      ext r'
      simp only [wExt, wDual, Finset.mem_compl.mp hi, ↓reduceDIte, Pi.zero_apply]
    rw [hw0, zero_dotProduct]
  · intro k _ hk
    simp [e, Pi.single_eq_of_ne hk]
  · exact fun h => absurd (Finset.mem_univ i) h

private theorem dual_accepts_of_not_accepts_compl [DecidableEq Party]
    (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ) {s : Finset Party}
    (hs : ¬ P.Accepts sᶜ) : (P.dual hU).Accepts s := by
  obtain ⟨x, hx0, hx_null⟩ := P.exists_nullVector_of_not_accepts hs
  let uDual : (i : Party) → Fin ((P.dual hU).rowDim i) → F :=
    fun i r => (P.matrix i *ᵥ x) ⟨r.val, r.isLt⟩
  refine ((P.dual hU).accepts_iff_exists_vecMul s).mpr ⟨fun i => uDual i.val, ?_⟩
  rw [Finset.sum_coe_sort s (fun i => uDual i ᵥ* (P.dual hU).matrix i),
    Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by
      have hu0 : uDual i = 0 := by
        ext r
        simp [uDual, hx_null i (Finset.mem_compl.mpr hi)]
      rw [hu0, Matrix.zero_vecMul])]
  ext c
  induction c using Fin.cases with
  | zero =>
    rw [sum_vecMul_dual_zero, dual_target_zero]
    calc
      ∑ i : Party, (P.matrix i *ᵥ x) ⬝ᵥ univWeights P hU i
        = ∑ i : Party, univWeights P hU i ⬝ᵥ (P.matrix i *ᵥ x) :=
            Finset.sum_congr rfl fun i _ => dotProduct_comm _ _
      _ = rowCombMap P (univWeights P hU) ⬝ᵥ x := rowCombMap_dotProduct P _ x
      _ = P.target ⬝ᵥ x := by rw [rowCombMap_univWeights]
      _ = 1 := by rw [target, single_one_dotProduct, hx0]
  | succ j =>
    rw [sum_vecMul_dual_succ, dual_target_succ]
    calc
      ∑ i : Party, (P.matrix i *ᵥ x) ⬝ᵥ
          ((Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
            (i : Party) → Fin (P.rowDim i) → F) i)
        = ∑ i : Party,
            ((Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
              (i : Party) → Fin (P.rowDim i) → F) i) ⬝ᵥ (P.matrix i *ᵥ x) :=
            Finset.sum_congr rfl fun i _ => dotProduct_comm _ _
      _ = rowCombMap P (Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
            (i : Party) → Fin (P.rowDim i) → F) ⬝ᵥ x := rowCombMap_dotProduct P _ x
      _ = 0 := by
            rw [LinearMap.mem_ker.mp
              (Module.finBasis F (LinearMap.ker (rowCombMap P)) j).property, zero_dotProduct]

/-- **Dual coalition characterization:** `P.dual hU` accepts coalition `s` iff `P` rejects `sᶜ`. -/
theorem dual_accepts_iff [DecidableEq Party] (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) (s : Finset Party) :
    (P.dual hU).Accepts s ↔ ¬ P.Accepts sᶜ :=
  ⟨not_accepts_compl_of_dual_accepts P hU, dual_accepts_of_not_accepts_compl P hU⟩

/-- `P.dual hU` recognizes `P.accessStructure.dual`. -/
@[simp]
theorem dual_accessStructure [DecidableEq Party] (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) :
    (P.dual hU).accessStructure = P.accessStructure.dual := by
  ext s
  rw [accessStructure_authorized_iff, dual_accepts_iff P hU s,
    Cslib.Crypto.Protocols.SecretSharing.AccessStructure.dual_authorized_iff,
    Finset.compl_eq_univ_sdiff]
  rfl

end Dual

end Cslib.Circuits.MonotoneSpanProgram

namespace Cslib.Crypto.Protocols.MPC.CDM

open Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto.Protocols.SecretSharing
open Matrix

section ConverseQ2

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Every monotone span program whose access structure is `Q2` accepts `Finset.univ`. -/
theorem accepts_univ_of_isQ2 {P : MonotoneSpanProgram F Party}
    (hQ2 : P.accessStructure.IsQ2) : P.Accepts Finset.univ := by
  classical
  have h := (Cslib.Crypto.Protocols.SecretSharing.AccessStructure.isQ2_iff_compl
    P.accessStructure).mp hQ2 ∅ P.not_accepts_empty
  rw [Finset.compl_empty] at h
  exact (MonotoneSpanProgram.accessStructure_authorized_iff P Finset.univ).mp h

/-- **Cramer–Damgård–Maurer `Q2` doubling construction:** given a monotone span program `P`
recognizing a `Q2` access structure, `multiplicativeMSP P hQ2` is `P.or (P.dual _)`, preserving
acceptance and doubling the size to `2 * P.size`. -/
@[expose] noncomputable def multiplicativeMSP (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) : MonotoneSpanProgram F Party :=
  P.or (P.dual (accepts_univ_of_isQ2 hQ2))

/-- Cross-block inner-product recombination for `multiplicativeMSP P hQ2`: pairs row `r` of party
`i`'s `P`-block with row `r` of party `i`'s `P.dual`-block. -/
@[expose] noncomputable def multiplicativeRecombination (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) : ProductRecombination (multiplicativeMSP P hQ2) :=
  fun _i r c =>
    match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
    | Sum.inl r₁, Sum.inr r₂ => if r₁.val = r₂.val then 1 else 0
    | _, _ => 0

@[simp]
theorem multiplicativeMSP_rowDim (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (i : Party) :
    (multiplicativeMSP P hQ2).rowDim i = 2 * P.rowDim i := by
  change P.rowDim i + (P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i = _
  rw [MonotoneSpanProgram.dual_rowDim, two_mul]

@[simp]
theorem multiplicativeMSP_size (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) :
    (multiplicativeMSP P hQ2).size = 2 * P.size := by
  simp only [MonotoneSpanProgram.size, multiplicativeMSP_rowDim, ← Finset.mul_sum]

/-- `multiplicativeMSP P hQ2` accepts the exact same coalitions as `P`. -/
@[simp]
theorem multiplicativeMSP_accepts_iff (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (s : Finset Party) :
    (multiplicativeMSP P hQ2).Accepts s ↔ P.Accepts s := by
  classical
  rw [multiplicativeMSP, MonotoneSpanProgram.or_accepts_iff, MonotoneSpanProgram.dual_accepts_iff]
  refine ⟨fun h => h.elim id fun hc => ?_, Or.inl⟩
  by_contra hs
  exact hc ((Cslib.Crypto.Protocols.SecretSharing.AccessStructure.isQ2_iff_compl
    P.accessStructure).mp hQ2 s hs)

/-- `multiplicativeMSP P hQ2` recognizes the same access structure as `P`. -/
@[simp]
theorem multiplicativeMSP_accessStructure (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) :
    (multiplicativeMSP P hQ2).accessStructure = P.accessStructure := by
  ext s
  exact multiplicativeMSP_accepts_iff P hQ2 s

omit [Field F] in
private theorem or_vec_split {m₁ m₂ : ℕ} (x : Fin ((m₁ + m₂) + 1) → F) :
    x = Fin.cons (x 0)
      (Fin.append (fun j : Fin m₁ => Fin.tail x (Fin.castAdd m₂ j))
        (fun j : Fin m₂ => Fin.tail x (Fin.natAdd m₁ j))) := by
  ext k
  induction k using Fin.cases with
  | zero => simp
  | succ j =>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp [Fin.tail]
    · simp [Fin.tail]

private theorem multiplicativeRecombination_inr (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (i : Party)
    (r₂ : Fin ((P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i))
    (c : Fin ((multiplicativeMSP P hQ2).rowDim i)) :
    multiplicativeRecombination P hQ2 i (finSumFinEquiv (Sum.inr r₂)) c = 0 := by
  dsimp only [multiplicativeRecombination]
  rw [Equiv.symm_apply_apply]

private theorem multiplicativeRecombination_inl_inl (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (i : Party) (r₁ c₁ : Fin (P.rowDim i)) :
    multiplicativeRecombination P hQ2 i (finSumFinEquiv (Sum.inl r₁))
        (finSumFinEquiv (Sum.inl c₁)) = 0 := by
  dsimp only [multiplicativeRecombination]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem multiplicativeRecombination_inl_inr (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (i : Party)
    (r₁ : Fin (P.rowDim i)) (c₂ : Fin ((P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i)) :
    multiplicativeRecombination P hQ2 i (finSumFinEquiv (Sum.inl r₁))
        (finSumFinEquiv (Sum.inr c₂)) =
      if r₁.val = c₂.val then 1 else 0 := by
  dsimp only [multiplicativeRecombination]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem localProduct_multiplicativeRecombination (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) (i : Party)
    (u v : LinearShare (multiplicativeMSP P hQ2) i) :
    localProduct (multiplicativeMSP P hQ2) (multiplicativeRecombination P hQ2) i u v =
      (fun r : Fin (P.rowDim i) => u (finSumFinEquiv (Sum.inl r))) ⬝ᵥ
        (fun r : Fin ((P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i) =>
          v (finSumFinEquiv (Sum.inr r))) := by
  dsimp only [localProduct] at *
  change ∑ r : Fin (P.rowDim i + (P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i),
      u r * ((multiplicativeRecombination P hQ2 i) *ᵥ v) r = _
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hzero_r : ∀ r₂ : Fin ((P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i),
      u (finSumFinEquiv (Sum.inr r₂)) *
          ((multiplicativeRecombination P hQ2 i) *ᵥ v) (finSumFinEquiv (Sum.inr r₂)) = 0 := by
    intro r₂
    have hm : ((multiplicativeRecombination P hQ2 i) *ᵥ v) (finSumFinEquiv (Sum.inr r₂)) = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun c _ => by
        rw [multiplicativeRecombination_inr, zero_mul]
    rw [hm, mul_zero]
  rw [Finset.sum_eq_zero (fun r₂ _ => hzero_r r₂), add_zero]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  congr 1
  change ∑ c : Fin (P.rowDim i + (P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i),
      multiplicativeRecombination P hQ2 i (finSumFinEquiv (Sum.inl r₁)) c * v c = _
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hl :
      ∑ c₁ : Fin (P.rowDim i),
          multiplicativeRecombination P hQ2 i (finSumFinEquiv (Sum.inl r₁))
              (finSumFinEquiv (Sum.inl c₁)) *
            v (finSumFinEquiv (Sum.inl c₁)) = 0 :=
    Finset.sum_eq_zero fun c₁ _ => by rw [multiplicativeRecombination_inl_inl, zero_mul]
  rw [hl, zero_add]
  let r₁' : Fin ((P.dual (accepts_univ_of_isQ2 hQ2)).rowDim i) := ⟨r₁.val, r₁.isLt⟩
  rw [Finset.sum_eq_single r₁']
  · rw [multiplicativeRecombination_inl_inr]
    simp [r₁']
  · intro c₂ _ hc₂
    have hne : r₁.val ≠ c₂.val := fun h => hc₂ (Fin.ext h.symm)
    rw [multiplicativeRecombination_inl_inr]
    simp [hne]
  · exact fun h => absurd (Finset.mem_univ r₁') h

/-- `multiplicativeMSP P hQ2` is multiplicative under `multiplicativeRecombination P hQ2`. -/
theorem isMultiplicative_multiplicativeMSP (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) :
    IsMultiplicative (multiplicativeMSP P hQ2) (multiplicativeRecombination P hQ2) := by
  intro x y
  let x₁ : Fin P.tailDim → F := fun j => Fin.tail x (Fin.castAdd _ j)
  let x₂ : Fin (P.dual (accepts_univ_of_isQ2 hQ2)).tailDim → F :=
    fun j => Fin.tail x (Fin.natAdd _ j)
  let y₁ : Fin P.tailDim → F := fun j => Fin.tail y (Fin.castAdd _ j)
  let y₂ : Fin (P.dual (accepts_univ_of_isQ2 hQ2)).tailDim → F :=
    fun j => Fin.tail y (Fin.natAdd _ j)
  have hx : x = Fin.cons (x 0) (Fin.append x₁ x₂) := or_vec_split x
  have hy : y = Fin.cons (y 0) (Fin.append y₁ y₂) := or_vec_split y
  have hterm : ∀ i : Party,
      localProduct (multiplicativeMSP P hQ2) (multiplicativeRecombination P hQ2) i
          ((multiplicativeMSP P hQ2).matrix i *ᵥ x)
          ((multiplicativeMSP P hQ2).matrix i *ᵥ y) =
        (P.matrix i *ᵥ Fin.cons (x 0) x₁) ⬝ᵥ
          ((P.dual (accepts_univ_of_isQ2 hQ2)).matrix i *ᵥ Fin.cons (y 0) y₂) := by
    intro i
    rw [localProduct_multiplicativeRecombination]
    congr 1
    · funext r₁
      conv_lhs => rw [hx]
      exact MonotoneSpanProgram.or_mulVec_inl P (P.dual (accepts_univ_of_isQ2 hQ2)) i (x 0) x₁ x₂
        r₁
    · funext r₂
      conv_lhs => rw [hy]
      exact MonotoneSpanProgram.or_mulVec_inr P (P.dual (accepts_univ_of_isQ2 hQ2)) i (y 0) y₁ y₂
        r₂
  simp_rw [hterm]
  simpa using MonotoneSpanProgram.sum_dotProduct_mulVec_dual P (accepts_univ_of_isQ2 hQ2)
    (Fin.cons (x 0) x₁) (Fin.cons (y 0) y₂)

/-- **Cramer–Damgård–Maurer converse `Q2` theorem:** every monotone span program `P` whose
access structure is `Q2` admits a multiplicative monotone span program recognizing the same
access structure with size at most `2 * P.size`. -/
theorem exists_multiplicative_of_isQ2 (P : MonotoneSpanProgram F Party)
    (hQ2 : P.accessStructure.IsQ2) :
    ∃ (P' : MonotoneSpanProgram F Party) (ρ : ProductRecombination P'),
      P'.accessStructure = P.accessStructure ∧ P'.size ≤ 2 * P.size ∧ IsMultiplicative P' ρ :=
  ⟨multiplicativeMSP P hQ2, multiplicativeRecombination P hQ2,
    multiplicativeMSP_accessStructure P hQ2,
    (multiplicativeMSP_size P hQ2).le,
    isMultiplicative_multiplicativeMSP P hQ2⟩

/-- **`Q2` characterization of multiplicative linear secret sharing:** for any access structure `A`
computed by a monotone span program over `F`, `A` is `Q2` iff `A` admits a multiplicative monotone
span program over `F`. -/
theorem isQ2_iff_exists_multiplicative
    {A : Cslib.Crypto.Protocols.SecretSharing.AccessStructure Party}
    (hA : ∃ P : MonotoneSpanProgram F Party, P.accessStructure = A) :
    A.IsQ2 ↔
      ∃ (P' : MonotoneSpanProgram F Party) (ρ : ProductRecombination P'),
        P'.accessStructure = A ∧ IsMultiplicative P' ρ := by
  constructor
  · intro hQ2
    obtain ⟨P, rfl⟩ := hA
    obtain ⟨P', ρ, hacc, _, hmul⟩ := exists_multiplicative_of_isQ2 P hQ2
    exact ⟨P', ρ, hacc, hmul⟩
  · rintro ⟨P', ρ, rfl, hmul⟩
    exact hmul.isQ2

end ConverseQ2

section ProtocolWiring

variable {F : Type} [Field F] [Fintype F] {m : ℕ}

/-- Output correctness of `mulProtocol` instantiated with `multiplicativeMSP P hQ2`: every
supported execution on sharings of `a` and `b` produces a sharing of `a * b` under the sum of the
fresh keys. -/
theorem output_mulProtocol_multiplicativeMSP_eq_linearShare_mul
    (P : MonotoneSpanProgram F (Fin m)) (hQ2 : P.accessStructure.IsQ2)
    (k₁ k₂ : LinearKey (multiplicativeMSP P hQ2)) (a b : F)
    {res : ((i : Fin m) → PartyView (MulInput (multiplicativeMSP P hQ2))
        (fun _ => LinearKey (multiplicativeMSP P hQ2))
        (allToAllSchedule m (spec := noOracleSpec) (SubShares (multiplicativeMSP P hQ2))) i) ×
      ((i : Fin m) → LinearShare (multiplicativeMSP P hQ2) i)}
    (hres : res ∈ ((mulProtocol (multiplicativeMSP P hQ2)
        (multiplicativeRecombination P hQ2)).evalWith noOracleWorld
        (fun i => (linearShare (multiplicativeMSP P hQ2) k₁ a i,
          linearShare (multiplicativeMSP P hQ2) k₂ b i))).support) :
    res.snd = fun i =>
      linearShare (multiplicativeMSP P hQ2) (∑ s, (res.fst s).coins) (a * b) i :=
  output_mulProtocol_eq_linearShare_mul (multiplicativeMSP P hQ2)
    (isMultiplicative_multiplicativeMSP P hQ2) k₁ k₂ a b hres

/-- Reconstruction correctness of `mulProtocol` on `multiplicativeMSP P hQ2`: every coalition `s`
accepted by the original program `P` reconstructs `a * b` from the gate outputs. -/
theorem linearReconstruct_output_mulProtocol_multiplicativeMSP_eq_mul
    (P : MonotoneSpanProgram F (Fin m)) (hQ2 : P.accessStructure.IsQ2)
    (k₁ k₂ : LinearKey (multiplicativeMSP P hQ2)) (a b : F)
    {res : ((i : Fin m) → PartyView (MulInput (multiplicativeMSP P hQ2))
        (fun _ => LinearKey (multiplicativeMSP P hQ2))
        (allToAllSchedule m (spec := noOracleSpec) (SubShares (multiplicativeMSP P hQ2))) i) ×
      ((i : Fin m) → LinearShare (multiplicativeMSP P hQ2) i)}
    (hres : res ∈ ((mulProtocol (multiplicativeMSP P hQ2)
        (multiplicativeRecombination P hQ2)).evalWith noOracleWorld
        (fun i => (linearShare (multiplicativeMSP P hQ2) k₁ a i,
          linearShare (multiplicativeMSP P hQ2) k₂ b i))).support)
    {s : Finset (Fin m)} (hs : P.Accepts s) :
    linearReconstruct (multiplicativeMSP P hQ2) s (fun i => res.snd i.val) = a * b :=
  linearReconstruct_output_mulProtocol_eq_mul (multiplicativeMSP P hQ2)
    (isMultiplicative_multiplicativeMSP P hQ2) k₁ k₂ a b hres
    ((multiplicativeMSP_accepts_iff P hQ2 s).mpr hs)

/-- View-only privacy of `mulProtocol` on `multiplicativeMSP P hQ2`: every coalition `I` rejected
by `P` has restricted views identically distributed to `mulViewSim` run on `I`'s inputs alone. -/
theorem map_restrict_evalWith_mulProtocol_multiplicativeMSP
    (P : MonotoneSpanProgram F (Fin m)) (hQ2 : P.accessStructure.IsQ2)
    {I : Finset (Fin m)} (hI : ¬ P.Accepts I)
    (uv : (i : Fin m) → MulInput (multiplicativeMSP P hQ2) i) :
    ((mulProtocol (multiplicativeMSP P hQ2)
        (multiplicativeRecombination P hQ2)).evalWith noOracleWorld uv).map
        (fun r => I.restrict r.fst) =
      ProbComp.eval (mulViewSim (multiplicativeMSP P hQ2)
        (multiplicativeRecombination P hQ2) I (I.restrict uv)) :=
  map_restrict_evalWith_mulProtocol (multiplicativeMSP P hQ2)
    (multiplicativeRecombination P hQ2)
    ((multiplicativeMSP_accepts_iff P hQ2 I).not.mpr hI) uv

/-- Fresh-sharing view-only privacy of `mulProtocol` on `multiplicativeMSP P hQ2`: for any
coalition `I` rejected by `P`, coalition `I`'s views on fresh sharings of `(a, b)` and `(a', b')`
are identically distributed. -/
theorem bind_map_restrict_evalWith_mulProtocol_multiplicativeMSP_eq
    (P : MonotoneSpanProgram F (Fin m)) (hQ2 : P.accessStructure.IsQ2)
    {I : Finset (Fin m)} (hI : ¬ P.Accepts I) (a b a' b' : F) :
    ((PMF.uniformOfFintype (LinearKey (multiplicativeMSP P hQ2) ×
          LinearKey (multiplicativeMSP P hQ2))).bind fun k =>
        ((mulProtocol (multiplicativeMSP P hQ2)
            (multiplicativeRecombination P hQ2)).evalWith noOracleWorld
          (fun i => (linearShare (multiplicativeMSP P hQ2) k.fst a i,
            linearShare (multiplicativeMSP P hQ2) k.snd b i))).map
          (fun r => I.restrict r.fst)) =
      (PMF.uniformOfFintype (LinearKey (multiplicativeMSP P hQ2) ×
          LinearKey (multiplicativeMSP P hQ2))).bind fun k =>
        ((mulProtocol (multiplicativeMSP P hQ2)
            (multiplicativeRecombination P hQ2)).evalWith noOracleWorld
          (fun i => (linearShare (multiplicativeMSP P hQ2) k.fst a' i,
            linearShare (multiplicativeMSP P hQ2) k.snd b' i))).map
          (fun r => I.restrict r.fst) :=
  bind_map_restrict_evalWith_mulProtocol_eq (multiplicativeMSP P hQ2)
    (multiplicativeRecombination P hQ2)
    ((multiplicativeMSP_accepts_iff P hQ2 I).not.mpr hI) a b a' b'

end ProtocolWiring

end Cslib.Crypto.Protocols.MPC.CDM
