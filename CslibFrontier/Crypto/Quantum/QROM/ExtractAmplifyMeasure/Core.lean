/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.MeasureReprogram
public import CslibFrontier.Crypto.Quantum.QROM.O2HCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extract-Amplify-Measure (EAM) Core: Unitary Rewinding and Quantum Amplitude Amplification

This module provides the foundational unitary-rewinding, exact telescoping, and general
Hilbert-space quantum amplitude amplification machinery powering the Extract-Amplify-Measure (EAM)
One-Way to Hiding (O2H) theorems inspired by Ge, Yang, and Yu ([GeYangYu2026], IACR ePrint
2026/2370; bibliographic metadata and abstract verified from `https://eprint.iacr.org/2026/2370`,
raw PDF not inspected locally and no internal theorem numbers or page locators attributed here).

All constructions operate directly over the canonical `Cslib.Crypto.QROM.QuantumOracleAlg` model
(`CslibFrontier/Crypto/Quantum/QROM/QuantumOracle.lean`) without duplicating quantum oracle types:

1. **Finite-dimensional unitary rewinding (`unitaryEquiv`, `runFromEquiv`, `rewindAfter`)**:
   every `LinearIsometry` on finite-dimensional `EuclideanSpace ℂ κ` is canonically a
   `LinearIsometryEquiv`, yielding the exact adjoint `(runFrom step A H t k)†` and rewound
   measure-rewind-measure (MRM) extraction probabilities (`mrmBranchExtractProb`,
   `mrmComplBranchExtractProb`, `mrmTotalExtractProb`).
2. **Exact subset telescoping (`runAt_sub_runPunctured_eq_sum`, `runAt_sub_runAt_eq_sum`)**:
   decomposes `A.runAt step H k - runPunctured step A H S k` and
   `A.runAt step G k - A.runAt step H k` into `k` suffix-propagated query-projection terms on
   any subset `S : Finset ι`.
3. **General Quantum Amplitude Amplification (`goodReflection`, `stateReflection`, `ampIterate`,
   `measureProb_ampIterate_pow`, `eamAmpProb`, `eamAmpProb_lower_bound`)**:
   formalizes Brassard–Høyer–Mosca–Tapp amplitude amplification ([BrassardHoyerMoscaTapp2002]) on
   an arbitrary finite-dimensional Hilbert space `EuclideanSpace ℂ κ` and arbitrary outcome
   predicate `good : κ → Prop`, proving the exact `sin²((2k + 1) θ)` evolution and the universal
   randomized-round quadratic lower bound
   `(1 / 8) * min ‖ψ‖² (R² * measureProb ψ (univ.filter good)) ≤ eamAmpProb ψ good R` for all
   `R ≥ 1` (reusing `Cslib.Quantum.le_sum_sin_sq` from `UnknownSearch.lean`).
4. **Coherent EAM extractor states (`o2hCoherentState`, `mrmCoherentState`, `eamO2HProb`,
   `eamMRMProb`)**: lifts truncated forward (`extractProb`) and rewound (`mrmTotalExtractProb`)
   extraction into coherent quantum states with exact norm preservation and exact base measurement
   probabilities, ready for `eamAmpProb` amplification.

## Main definitions

* `Cslib.Crypto.QROM.unitaryEquiv`, `Cslib.Crypto.QROM.runFromEquiv`,
  `Cslib.Crypto.QROM.rewindAfter`: canonical unitary inverses and rewinding for `QuantumOracleAlg`.
* `Cslib.Crypto.QROM.mrmBranchExtractProb`, `Cslib.Crypto.QROM.mrmComplBranchExtractProb`,
  `Cslib.Crypto.QROM.mrmTotalExtractProb`: single-sided rewound query extraction probabilities.
* `Cslib.Crypto.QROM.goodReflection`, `Cslib.Crypto.QROM.stateReflection`,
  `Cslib.Crypto.QROM.ampIterate`, `Cslib.Crypto.QROM.ampAngle`, `Cslib.Crypto.QROM.eamAmpProb`:
  general quantum amplitude amplification operators and randomized-round success probability.
* `Cslib.Crypto.QROM.o2hCoherentState`, `Cslib.Crypto.QROM.mrmCoherentState`,
  `Cslib.Crypto.QROM.eamO2HProb`, `Cslib.Crypto.QROM.eamMRMProb`: coherent EAM extractor states
  and amplified extraction probabilities.

## Main results

* `Cslib.Crypto.QROM.runAt_sub_runPunctured_eq_sum`, `Cslib.Crypto.QROM.runAt_sub_runAt_eq_sum`:
  exact subset telescoping identities for punctured and reprogrammed oracle runs.
* `Cslib.Crypto.QROM.mrmTotalExtractProb_le_norm_sq`: normalization bound
  `mrmTotalExtractProb ≤ ‖A.init‖²`.
* `Cslib.Crypto.QROM.measureProb_ampIterate_pow`: exact BHMT amplitude amplification probability
  `‖ψ‖² * sin²((2k + 1) θ)` for arbitrary nonzero `ψ` and predicate `good`.
* `Cslib.Crypto.QROM.eamAmpProb_lower_bound`: universal randomized-round amplification lower bound
  `(1 / 8) * min ‖ψ‖² (R² * p) ≤ eamAmpProb ψ good R`.
* `Cslib.Crypto.QROM.eamO2HProb_lower_bound`, `Cslib.Crypto.QROM.eamMRMProb_lower_bound`:
  amplification lower bounds for coherent forward and rewound O2H extractors.

## References

* [J. Ge, K. Yang, Y. Yu, *Extract-Amplify-Measure: Single-Sided and Tight O2H with Applications
  to CCA Security in the Quantum Random Oracle Model*][GeYangYu2026], IACR ePrint 2026/2370
  (metadata and abstract verified; raw PDF not inspected locally).
* [G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum Amplitude Amplification and
  Estimation*][BrassardHoyerMoscaTapp2002], Contemporary Mathematics 305:53–74, 2002.
* [M. Boyer, G. Brassard, P. Høyer, A. Tapp, *Tight Bounds on Quantum
  Searching*][BoyerBrassardHoyerTapp1998], Fortschr. Phys. 46(4–5):493–505, 1998.
* [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (`ePrint 2018/904`, locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib.Quantum

/-! ### Finite-Dimensional Unitary Inverses and Rewinding -/

section UnitaryRewind

/-- Promote a linear isometry endomorphism on a finite-dimensional complex Euclidean space to a
unitary equivalence (`LinearIsometryEquiv`), giving exact adjoint rewinding without modifying
`QuantumOracleAlg`. -/
@[expose] noncomputable def unitaryEquiv {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toLinearEquiv := LinearEquiv.ofInjectiveEndo U.toLinearMap U.injective
  norm_map' := U.norm_map

/-- Forward evaluation of `unitaryEquiv U` agrees with `U`. -/
@[simp, scoped grind =]
theorem unitaryEquiv_apply {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ κ) :
    unitaryEquiv U ψ = U ψ :=
  rfl

/-- Right-inverse cancellation for `unitaryEquiv U`. -/
@[simp, scoped grind =]
theorem unitaryEquiv_apply_symm {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ κ) :
    U ((unitaryEquiv U).symm ψ) = ψ :=
  (unitaryEquiv U).apply_symm_apply ψ

/-- Left-inverse cancellation for `unitaryEquiv U`. -/
@[simp, scoped grind =]
theorem unitaryEquiv_symm_apply {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (ψ : EuclideanSpace ℂ κ) :
    (unitaryEquiv U).symm (U ψ) = ψ :=
  (unitaryEquiv U).symm_apply_apply ψ

/-- Unitary adjoint inner-product identity for a `LinearIsometryEquiv`. -/
theorem inner_linearIsometryEquiv_right {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) (η ξ : EuclideanSpace ℂ κ) :
    inner ℂ η (U ξ) = inner ℂ (U.symm η) ξ := by
  conv_lhs => rw [← U.apply_symm_apply η]
  exact U.inner_map_map _ _

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Suffix execution `runFrom step A H t k` packaged as a unitary equivalence
`ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W`. -/
@[expose] noncomputable def runFromEquiv
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) :
    ℕ → (ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W)
  | 0 => LinearIsometryEquiv.refl ℂ _
  | k + 1 =>
    ((runFromEquiv step A H t k).trans (valueOracle step H)).trans
      (unitaryEquiv (A.unitary (t + k + 1)))

/-- Forward action of `runFromEquiv` equals `runFrom`. -/
@[simp, scoped grind =]
theorem runFromEquiv_apply
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t k : ℕ) (ψ : ValueState ι V W) :
    runFromEquiv step A H t k ψ = runFrom step A H t k ψ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runFromEquiv, LinearIsometryEquiv.trans_apply, unitaryEquiv_apply, ih, runFrom]

/-- Rewind a post-final-measurement state `η` from query `A.queries` back to right after query `t`
(applying `U_{t+1}† ∘ (runFrom ... (t+1) (A.queries - (t+1)))†`). -/
@[expose] noncomputable def rewindAfter
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) :
    ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W :=
  ((unitaryEquiv (A.unitary (t + 1))).trans
    (runFromEquiv step A H (t + 1) (A.queries - (t + 1)))).symm

/-- Rewinding preserves norms. -/
@[scoped grind =]
theorem norm_rewindAfter
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) (η : ValueState ι V W) :
    ‖rewindAfter step A H t η‖ = ‖η‖ :=
  (rewindAfter step A H t).norm_map η

/-- Adjoint identity pairing `η` against a suffix-propagated state `runFrom ... (U_{t+1} ξ)`. -/
theorem inner_runFrom_unitary_eq_rewindAfter
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) (η ξ : ValueState ι V W) :
    inner ℂ η
        (runFrom step A H (t + 1) (A.queries - (t + 1)) (A.unitary (t + 1) ξ)) =
      inner ℂ (rewindAfter step A H t η) ξ := by
  rw [← runFromEquiv_apply, ← unitaryEquiv_apply]
  exact inner_linearIsometryEquiv_right
    ((unitaryEquiv (A.unitary (t + 1))).trans
      (runFromEquiv step A H (t + 1) (A.queries - (t + 1)))) η ξ

/-- `valueOracle step H` commutes with `setQueryProj S` because it acts diagonally on query
indices `ι`. -/
theorem valueOracle_setQueryProj_comm [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (H : ι → α) (S : Finset ι) (ψ : ValueState ι V W) :
    valueOracle step H (setQueryProj S ψ) = setQueryProj S (valueOracle step H ψ) := by
  ext ⟨i, v, w⟩
  simp only [valueOracle_apply, setQueryProj_apply]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
  · simp only [hi, ↓reduceIte]
    have hzero : (WithLp.toLp 2 fun _ : V => (0 : ℂ)) = (0 : EuclideanSpace ℂ V) := rfl
    rw [hzero, map_zero]
    rfl

/-- Orthogonal projections `projOutcomes p` are self-adjoint under the complex inner product. -/
theorem inner_projOutcomes_right {κ : Type*} [Fintype κ] (p : κ → Prop) [DecidablePred p]
    (φ ψ : EuclideanSpace ℂ κ) :
    inner ℂ φ (projOutcomes p ψ) = inner ℂ (projOutcomes p φ) ψ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun x _ => ?_
  simp only [projOutcomes_apply, RCLike.inner_apply]
  split_ifs <;> simp

/-- `setQueryProj S` is self-adjoint under the complex inner product. -/
theorem inner_setQueryProj_right [DecidableEq ι] (S : Finset ι) (φ ψ : ValueState ι V W) :
    inner ℂ φ (setQueryProj S ψ) = inner ℂ (setQueryProj S φ) ψ :=
  inner_projOutcomes_right (fun p : ι × V × W => p.1 ∈ S) φ ψ

omit [Fintype ι] [Fintype V] [Fintype W] in
/-- `setQueryProj S` is idempotent. -/
@[simp, scoped grind =]
theorem setQueryProj_idem [DecidableEq ι] (S : Finset ι) (ψ : ValueState ι V W) :
    setQueryProj S (setQueryProj S ψ) = setQueryProj S ψ := by
  simpa only [setQueryProj, and_self] using
    projOutcomes_projOutcomes (fun p : ι × V × W => p.1 ∈ S) (fun p => p.1 ∈ S) ψ

/-- Norm of `setQueryProj S (valueOracle step H ψ)` equals `‖setQueryProj S ψ‖`. -/
@[simp, scoped grind =]
theorem norm_setQueryProj_valueOracle [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (H : ι → α) (S : Finset ι) (ψ : ValueState ι V W) :
    ‖setQueryProj S (valueOracle step H ψ)‖ = ‖setQueryProj S ψ‖ := by
  rw [← valueOracle_setQueryProj_comm, (valueOracle step H).norm_map]

end UnitaryRewind

/-! ### Exact Subset Telescoping Identities -/

section SubsetTelescope

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

private theorem runFrom_sum_step
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (k : ℕ) (f : ℕ → ValueState ι V W) :
    A.unitary (k + 1) (valueOracle step H
        (∑ t ∈ range k, runFrom step A H (t + 1) (k - (t + 1)) (f t))) =
      ∑ t ∈ range k, runFrom step A H (t + 1) (k + 1 - (t + 1)) (f t) := by
  rw [map_sum, map_sum]
  refine sum_congr rfl fun t ht => ?_
  have hlt : t < k := mem_range.mp ht
  rw [show k + 1 - (t + 1) = k - (t + 1) + 1 by omega, runFrom,
    show t + 1 + (k - (t + 1)) + 1 = k + 1 by omega]

variable [DecidableEq ι]

/-- **Exact Punctured-Run Telescoping Identity**: decomposes `A.runAt step H k - runPunctured ... k`
into `k` suffix-propagated query-projection terms on `S`. -/
theorem runAt_sub_runPunctured_eq_sum
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (k : ℕ) :
    A.runAt step H k - runPunctured step A H S k =
      ∑ t ∈ range k,
        runFrom step A H (t + 1) (k - (t + 1))
          (A.unitary (t + 1)
            (valueOracle step H (setQueryProj S (runPunctured step A H S t)))) := by
  induction k with
  | zero =>
    simp only [QuantumOracleAlg.runAt, runValue, runPunctured, sub_self, range_zero, sum_empty]
  | succ k ih =>
    have hsplit : A.runAt step H k - complQueryProj S (runPunctured step A H S k) =
        (A.runAt step H k - runPunctured step A H S k) +
          setQueryProj S (runPunctured step A H S k) := by
      have hcomp : complQueryProj S (runPunctured step A H S k) =
          runPunctured step A H S k - setQueryProj S (runPunctured step A H S k) :=
        eq_sub_of_add_eq' (setQueryProj_add_complQueryProj S (runPunctured step A H S k))
      rw [hcomp]
      abel
    change A.unitary (k + 1) (valueOracle step H (A.runAt step H k)) -
      A.unitary (k + 1) (valueOracle step H (complQueryProj S (runPunctured step A H S k))) = _
    rw [← map_sub, ← map_sub, hsplit, ih, map_add, map_add, runFrom_sum_step, sum_range_succ,
      Nat.sub_self, runFrom_zero]

/-- **Exact General-Subset Oracle-Difference Telescoping Identity**: if `G` and `H` agree outside
`S`, then `A.runAt step G k - A.runAt step H k` equals the sum of `k` suffix-propagated `H`-runs
acting on the one-step oracle differences `(O_G - O_H) P_S (A.runAt step G t)`. -/
theorem runAt_sub_runAt_eq_sum
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (k : ℕ) :
    A.runAt step G k - A.runAt step H k =
      ∑ t ∈ range k,
        runFrom step A H (t + 1) (k - (t + 1))
          (A.unitary (t + 1)
            (valueOracle step G (setQueryProj S (A.runAt step G t)) -
              valueOracle step H (setQueryProj S (A.runAt step G t)))) := by
  induction k with
  | zero =>
    simp only [QuantumOracleAlg.runAt, runValue, sub_self, range_zero, sum_empty]
  | succ k ih =>
    have hdiff :
        valueOracle step G (A.runAt step G k) - valueOracle step H (A.runAt step H k) =
          valueOracle step H (A.runAt step G k - A.runAt step H k) +
            (valueOracle step G (setQueryProj S (A.runAt step G k)) -
              valueOracle step H (setQueryProj S (A.runAt step G k))) := by
      have h1 :
          valueOracle step G (A.runAt step G k) - valueOracle step H (A.runAt step G k) =
            valueOracle step G (setQueryProj S (A.runAt step G k)) -
              valueOracle step H (setQueryProj S (A.runAt step G k)) := by
        conv_lhs =>
          rw [← setQueryProj_add_complQueryProj S (A.runAt step G k), map_add, map_add,
            valueOracle_complQueryProj_eq step hagree]
        abel
      rw [map_sub, ← h1]
      abel
    change A.unitary (k + 1) (valueOracle step G (A.runAt step G k)) -
      A.unitary (k + 1) (valueOracle step H (A.runAt step H k)) = _
    rw [← map_sub, hdiff, ih, map_add, runFrom_sum_step, sum_range_succ, Nat.sub_self, runFrom_zero]

end SubsetTelescope

/-! ### Single-Sided Measure-Rewind-Measure (MRM) Extraction Weights -/

section MRMExtract

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Single-sided rewound extraction weight conditioned on a final-measurement predicate `P`:
executes `A` against `H`, projects onto `P`, rewinds `(A^H)†` to a uniformly random query index
`t ∈ {0, ..., A.queries - 1}`, and measures whether the query register lands in `S`. -/
@[expose] noncomputable def mrmPredExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α)
    (P : ι × V × W → Prop) [DecidablePred P] (S : Finset ι) : ℝ :=
  if A.queries = 0 then 0
  else (A.queries : ℝ)⁻¹ *
    ∑ t ∈ range A.queries,
      ‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖ ^ 2

/-- Rewound extraction weight on the accepting branch `· ∈ acc`. -/
@[expose] noncomputable def mrmBranchExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) : ℝ :=
  open Classical in
  mrmPredExtractProb step A H (· ∈ acc) S

/-- Rewound extraction weight on the rejecting branch `· ∉ acc`. -/
@[expose] noncomputable def mrmComplBranchExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) : ℝ :=
  open Classical in
  mrmPredExtractProb step A H (· ∉ acc) S

/-- Total single-sided MRM extraction weight (measuring the output bit `· ∈ acc` vs `· ∉ acc`,
rewinding `(A^H)†` to a uniformly random query `t < A.queries`, and measuring whether the query
register lands in `S`). -/
@[expose] noncomputable def mrmTotalExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) : ℝ :=
  mrmBranchExtractProb step A H acc S + mrmComplBranchExtractProb step A H acc S

/-- `mrmBranchExtractProb` equals `mrmPredExtractProb` for any decidability instance on
`· ∈ acc`. -/
theorem mrmBranchExtractProb_eq_pred
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι)
    [DecidablePred (· ∈ acc)] :
    mrmBranchExtractProb step A H acc S = mrmPredExtractProb step A H (· ∈ acc) S := by
  unfold mrmBranchExtractProb
  convert rfl

/-- `mrmComplBranchExtractProb` equals `mrmPredExtractProb` for any decidability instance on
`· ∉ acc`. -/
theorem mrmComplBranchExtractProb_eq_pred
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι)
    [DecidablePred (· ∉ acc)] :
    mrmComplBranchExtractProb step A H acc S = mrmPredExtractProb step A H (· ∉ acc) S := by
  unfold mrmComplBranchExtractProb
  convert rfl

/-- `mrmPredExtractProb` is always nonnegative. -/
theorem mrmPredExtractProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α)
    (P : ι × V × W → Prop) [DecidablePred P] (S : Finset ι) :
    0 ≤ mrmPredExtractProb step A H P S := by
  unfold mrmPredExtractProb
  split_ifs
  · exact le_rfl
  · positivity

/-- `mrmBranchExtractProb` is always nonnegative. -/
theorem mrmBranchExtractProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    0 ≤ mrmBranchExtractProb step A H acc S := by
  classical exact mrmPredExtractProb_nonneg step A H (· ∈ acc) S

/-- `mrmComplBranchExtractProb` is always nonnegative. -/
theorem mrmComplBranchExtractProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    0 ≤ mrmComplBranchExtractProb step A H acc S := by
  classical exact mrmPredExtractProb_nonneg step A H (· ∉ acc) S

/-- `mrmTotalExtractProb` is always nonnegative. -/
theorem mrmTotalExtractProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    0 ≤ mrmTotalExtractProb step A H acc S :=
  add_nonneg (mrmBranchExtractProb_nonneg ..) (mrmComplBranchExtractProb_nonneg ..)

/-- `mrmBranchExtractProb` is at most `mrmTotalExtractProb`. -/
theorem mrmBranchExtractProb_le_total
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    mrmBranchExtractProb step A H acc S ≤ mrmTotalExtractProb step A H acc S :=
  le_add_of_nonneg_right (mrmComplBranchExtractProb_nonneg ..)

/-- `mrmComplBranchExtractProb` is at most `mrmTotalExtractProb`. -/
theorem mrmComplBranchExtractProb_le_total
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    mrmComplBranchExtractProb step A H acc S ≤ mrmTotalExtractProb step A H acc S :=
  le_add_of_nonneg_left (mrmBranchExtractProb_nonneg ..)

/-- `mrmPredExtractProb` is bounded by `‖projOutcomes P (A.run step H)‖²`. -/
theorem mrmPredExtractProb_le_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α)
    (P : ι × V × W → Prop) [DecidablePred P] (S : Finset ι) :
    mrmPredExtractProb step A H P S ≤ ‖projOutcomes P (A.run step H)‖ ^ 2 := by
  unfold mrmPredExtractProb
  split_ifs with hq
  · exact sq_nonneg _
  · have hqpos : (0 : ℝ) < A.queries := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    calc
      (A.queries : ℝ)⁻¹ *
          ∑ t ∈ range A.queries,
            ‖setQueryProj S (rewindAfter step A H t (projOutcomes P (A.run step H)))‖ ^ 2
          ≤ (A.queries : ℝ)⁻¹ * ∑ _t ∈ range A.queries, ‖projOutcomes P (A.run step H)‖ ^ 2 := by
        gcongr with t _
        have hle := norm_projOutcomes_le (fun p : ι × V × W => p.1 ∈ S)
          (rewindAfter step A H t (projOutcomes P (A.run step H)))
        rw [norm_rewindAfter] at hle
        exact hle
      _ = ‖projOutcomes P (A.run step H)‖ ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hqpos.ne', one_mul]

omit [DecidableEq ι] in
/-- Pythagorean decomposition of the squared norm of `A.run step H` across `· ∈ acc` and
`· ∉ acc`. -/
theorem norm_sq_projOutcomes_mem_add_not_mem
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    [DecidablePred (· ∈ acc)] [DecidablePred (· ∉ acc)] :
    ‖projOutcomes (· ∈ acc) (A.run step H)‖ ^ 2 +
      ‖projOutcomes (· ∉ acc) (A.run step H)‖ ^ 2 = ‖A.init‖ ^ 2 := by
  rw [norm_projOutcomes_sq, norm_projOutcomes_sq, measureProb, measureProb,
    sum_filter_add_sum_filter_not, ← EuclideanSpace.norm_sq_eq, A.norm_run]

/-- Total MRM extraction probability is bounded by `‖A.init‖²`. -/
theorem mrmTotalExtractProb_le_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    mrmTotalExtractProb step A H acc S ≤ ‖A.init‖ ^ 2 := by
  classical
  have h1 := mrmPredExtractProb_le_norm_sq step A H (· ∈ acc) S
  have h2 := mrmPredExtractProb_le_norm_sq step A H (· ∉ acc) S
  exact (add_le_add h1 h2).trans_eq (norm_sq_projOutcomes_mem_add_not_mem step A H acc)

/-- For subnormalized initial state `‖A.init‖ ≤ 1`, `mrmTotalExtractProb ≤ 1`. -/
theorem mrmTotalExtractProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    mrmTotalExtractProb step A H acc S ≤ 1 :=
  (mrmTotalExtractProb_le_norm_sq step A H acc S).trans (pow_le_one₀ (norm_nonneg _) hinit)

end MRMExtract

/-! ### General Hilbert-Space Quantum Amplitude Amplification (`[BrassardHoyerMoscaTapp2002]`) -/

section AmplitudeAmplification

variable {κ : Type*} [Fintype κ]

/-- Phase reflection `R_good = I - 2 P_good` flipping the sign on coordinates satisfying `good`. -/
@[expose] noncomputable def goodReflection (good : κ → Prop) [DecidablePred good] :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toLinearEquiv :=
    { toFun := fun φ => WithLp.toLp 2 fun x => if good x then -φ.ofLp x else φ.ofLp x
      invFun := fun φ => WithLp.toLp 2 fun x => if good x then -φ.ofLp x else φ.ofLp x
      left_inv := fun φ => by ext x; dsimp only; split_ifs <;> simp
      right_inv := fun φ => by ext x; dsimp only; split_ifs <;> simp
      map_add' := fun φ₁ φ₂ => by
        ext x; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c φ => by
        ext x
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  norm_map' := fun φ => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun x _ => ?_
    change ‖if good x then -φ.ofLp x else φ.ofLp x‖ ^ 2 = ‖φ.ofLp x‖ ^ 2
    split_ifs <;> simp

/-- Coordinate evaluation of `goodReflection`. -/
@[simp, scoped grind =]
theorem goodReflection_apply (good : κ → Prop) [DecidablePred good]
    (φ : EuclideanSpace ℂ κ) (x : κ) :
    (goodReflection good φ).ofLp x = if good x then -φ.ofLp x else φ.ofLp x :=
  rfl

/-- `goodReflection` acts as `-1` on `projOutcomes good φ` and `+1` on
`projOutcomes (¬ good ·) φ`. -/
theorem goodReflection_projOutcomes (good : κ → Prop) [DecidablePred good]
    (φ : EuclideanSpace ℂ κ) :
    goodReflection good (projOutcomes good φ) = -projOutcomes good φ ∧
      goodReflection good (projOutcomes (fun x => ¬good x) φ) =
        projOutcomes (fun x => ¬good x) φ := by
  constructor <;>
    (ext x
     simp only [goodReflection_apply, projOutcomes_apply, WithLp.ofLp_neg, Pi.neg_apply]
     split_ifs <;> simp_all)

/-- State reflection `R_ψ = 2 |ψ⟩⟨ψ| / ‖ψ‖² - I` across the 1D subspace spanned by `ψ`. -/
@[expose] noncomputable def stateReflection (ψ : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  (ℂ ∙ ψ).reflection

/-- One Brassard–Høyer–Mosca–Tapp amplitude amplification iterate `Q = R_ψ ∘ R_good`. -/
@[expose] noncomputable def ampIterate (ψ : EuclideanSpace ℂ κ)
    (good : κ → Prop) [DecidablePred good] :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  (goodReflection good).trans (stateReflection ψ)

/-- Amplitude amplification angle `θ ∈ [0, π / 2]` with `sin θ = √(measureProb ψ good) / ‖ψ‖`
(defined as `0` when `ψ = 0`). -/
@[expose] noncomputable def ampAngle (ψ : EuclideanSpace ℂ κ)
    (good : κ → Prop) [DecidablePred good] : ℝ :=
  if ψ = 0 then 0 else Real.arcsin (‖projOutcomes good ψ‖ / ‖ψ‖)

/-- `ampAngle` lies in `[0, π / 2]`. -/
theorem ampAngle_mem_Icc (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good] :
    0 ≤ ampAngle ψ good ∧ ampAngle ψ good ≤ Real.pi / 2 := by
  unfold ampAngle
  split_ifs
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨Real.arcsin_nonneg.mpr (by positivity), Real.arcsin_le_pi_div_two _⟩

/-- `sin (ampAngle ψ good) = ‖projOutcomes good ψ‖ / ‖ψ‖` for nonzero `ψ`. -/
theorem sin_ampAngle {ψ : EuclideanSpace ℂ κ} (hψ : ψ ≠ 0)
    (good : κ → Prop) [DecidablePred good] :
    Real.sin (ampAngle ψ good) = ‖projOutcomes good ψ‖ / ‖ψ‖ := by
  simp only [ampAngle, hψ, ↓reduceIte]
  have hle : ‖projOutcomes good ψ‖ / ‖ψ‖ ≤ 1 :=
    (div_le_one (norm_pos_iff.mpr hψ)).mpr (norm_projOutcomes_le good ψ)
  have hnn : 0 ≤ ‖projOutcomes good ψ‖ / ‖ψ‖ :=
    div_nonneg (norm_nonneg (projOutcomes good ψ)) (norm_nonneg ψ)
  exact Real.sin_arcsin (by linarith) hle

/-- `cos (ampAngle ψ good) = ‖projOutcomes (¬ good ·) ψ‖ / ‖ψ‖` for nonzero `ψ`. -/
theorem cos_ampAngle {ψ : EuclideanSpace ℂ κ} (hψ : ψ ≠ 0)
    (good : κ → Prop) [DecidablePred good] :
    Real.cos (ampAngle ψ good) = ‖projOutcomes (fun x => ¬good x) ψ‖ / ‖ψ‖ := by
  have hpyth : ‖projOutcomes good ψ‖ ^ 2 + ‖projOutcomes (fun x => ¬good x) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_projOutcomes_sq, norm_projOutcomes_sq, measureProb, measureProb,
      sum_filter_add_sum_filter_not, EuclideanSpace.norm_sq_eq]
  have hcos_nonneg : 0 ≤ Real.cos (ampAngle ψ good) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(ampAngle_mem_Icc ψ good).1, Real.pi_pos],
      (ampAngle_mem_Icc ψ good).2⟩
  refine (sq_eq_sq₀ hcos_nonneg (by positivity)).mp ?_
  have hsc := Real.sin_sq_add_cos_sq (ampAngle ψ good)
  rw [sin_ampAngle hψ good] at hsc
  have hne : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
  field_simp at hsc ⊢
  linarith

private theorem stateReflection_span_eq (ψ φ : EuclideanSpace ℂ κ) :
    stateReflection ψ φ = ((2 : ℂ) * (inner ℂ ψ φ / ((‖ψ‖ ^ 2 : ℝ) : ℂ))) • ψ - φ := by
  rw [stateReflection, Submodule.reflection_apply, Submodule.starProjection_singleton]
  simp only [two_smul, mul_smul, div_eq_inv_mul]
  module

/-- Exact 2D invariant-subspace rotation formula for `k` iterations of `ampIterate ψ good` when both
good and bad components are nonzero (`[BrassardHoyerMoscaTapp2002]`). -/
theorem ampIterate_pow_decomp {ψ : EuclideanSpace ℂ κ}
    (good : κ → Prop) [DecidablePred good]
    (hg : projOutcomes good ψ ≠ 0) (hb : projOutcomes (fun x => ¬good x) ψ ≠ 0) (k : ℕ) :
    (ampIterate ψ good ^ k) ψ =
      (((Real.sin ((2 * k + 1) * ampAngle ψ good) * ‖ψ‖ / ‖projOutcomes good ψ‖ : ℝ) : ℂ)) •
          projOutcomes good ψ +
        (((Real.cos ((2 * k + 1) * ampAngle ψ good) * ‖ψ‖ /
            ‖projOutcomes (fun x => ¬good x) ψ‖ : ℝ) : ℂ)) •
          projOutcomes (fun x => ¬good x) ψ := by
  set g := projOutcomes good ψ
  set b := projOutcomes (fun x => ¬good x) ψ
  set θ := ampAngle ψ good
  have hψ : ψ ≠ 0 := fun h => hg (by simp [g, h])
  have hgb : g + b = ψ := projOutcomes_add_projOutcomes_not good ψ
  have horth_gb : inner ℂ g b = 0 :=
    inner_projOutcomes_eq_zero good _ (fun _ ⟨h1, h2⟩ => h2 h1) ψ ψ
  have horth_bg : inner ℂ b g = 0 :=
    inner_projOutcomes_eq_zero _ good (fun _ ⟨h1, h2⟩ => h1 h2) ψ ψ
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hψn : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
  have hs : Real.sin θ = ‖g‖ / ‖ψ‖ := sin_ampAngle hψ good
  have hc : Real.cos θ = ‖b‖ / ‖ψ‖ := cos_ampAngle hψ good
  have hrg := goodReflection_projOutcomes good ψ
  induction k with
  | zero =>
    change ψ = _
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hs, hc]
    have h1 : ‖g‖ / ‖ψ‖ * ‖ψ‖ / ‖g‖ = 1 := by field_simp
    have h2 : ‖b‖ / ‖ψ‖ * ‖ψ‖ / ‖b‖ = 1 := by field_simp
    rw [h1, h2, Complex.ofReal_one, one_smul, one_smul, hgb]
  | succ k ih =>
    rw [pow_succ']
    change stateReflection ψ (goodReflection good ((ampIterate ψ good ^ k) ψ)) = _
    rw [ih]
    set S := Real.sin ((2 * k + 1) * θ)
    set C := Real.cos ((2 * k + 1) * θ)
    have hRgood :
        goodReflection good
          ((((S * ‖ψ‖ / ‖g‖ : ℝ) : ℂ)) • g + (((C * ‖ψ‖ / ‖b‖ : ℝ) : ℂ)) • b) =
        (((-(S * ‖ψ‖ / ‖g‖) : ℝ) : ℂ)) • g + (((C * ‖ψ‖ / ‖b‖ : ℝ) : ℂ)) • b := by
      rw [map_add, map_smul, map_smul, hrg.1, hrg.2, smul_neg, ← neg_smul, Complex.ofReal_neg]
    have hinner :
        inner ℂ ψ ((((-(S * ‖ψ‖ / ‖g‖) : ℝ) : ℂ)) • g + (((C * ‖ψ‖ / ‖b‖ : ℝ) : ℂ)) • b) =
          (((‖ψ‖ ^ 2 * Real.cos ((2 * k + 2) * θ) : ℝ) : ℂ)) := by
      have hlin :
          inner ℂ ψ ((((-(S * ‖ψ‖ / ‖g‖) : ℝ) : ℂ)) • g + (((C * ‖ψ‖ / ‖b‖ : ℝ) : ℂ)) • b) =
            inner ℂ (g + b)
              ((((-(S * ‖ψ‖ / ‖g‖) : ℝ) : ℂ)) • g + (((C * ‖ψ‖ / ‖b‖ : ℝ) : ℂ)) • b) := by
        rw [hgb]
      rw [hlin, inner_add_left, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_smul_right, horth_gb, horth_bg,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      simp only [mul_zero, add_zero, zero_add, Complex.coe_algebraMap]
      have hreal : -(S * ‖ψ‖ / ‖g‖) * ‖g‖ ^ 2 + C * ‖ψ‖ / ‖b‖ * ‖b‖ ^ 2 =
          ‖ψ‖ ^ 2 * Real.cos ((2 * (k : ℝ) + 2) * θ) := by
        have hcos_add : Real.cos ((2 * (k : ℝ) + 2) * θ) = C * Real.cos θ - S * Real.sin θ := by
          rw [show (2 * (k : ℝ) + 2) * θ = (2 * k + 1) * θ + θ by ring, Real.cos_add]
        rw [hcos_add, hs, hc]
        field_simp
        ring
      exact_mod_cast hreal
    rw [hRgood, stateReflection_span_eq, hinner]
    have hdiv : ((2 : ℂ) * (((‖ψ‖ ^ 2 * Real.cos ((2 * k + 2) * θ) : ℝ) : ℂ) /
        ((‖ψ‖ ^ 2 : ℝ) : ℂ))) = (((2 * Real.cos ((2 * k + 2) * θ) : ℝ) : ℂ)) := by
      norm_cast
      field_simp
    have hψ_smul :
        (((2 * Real.cos ((2 * k + 2) * θ) : ℝ) : ℂ)) • ψ =
          (((2 * Real.cos ((2 * k + 2) * θ) : ℝ) : ℂ)) • g +
            (((2 * Real.cos ((2 * k + 2) * θ) : ℝ) : ℂ)) • b := by
      rw [← hgb, smul_add]
    rw [hdiv, hψ_smul]
    have harg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * k + 2) * θ + θ := by push_cast; ring
    have harg' : (2 * (k : ℝ) + 1) * θ = (2 * k + 2) * θ - θ := by ring
    have hcoeff_g :
        2 * Real.cos ((2 * k + 2) * θ) + S * ‖ψ‖ / ‖g‖ =
          Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) * ‖ψ‖ / ‖g‖ := by
      have htrig : Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) - S =
          2 * Real.cos ((2 * k + 2) * θ) * Real.sin θ := by
        rw [harg, show S = Real.sin ((2 * k + 2) * θ - θ) by rw [← harg'],
          Real.sin_add, Real.sin_sub]
        ring
      rw [hs] at htrig
      field_simp at htrig ⊢
      linarith
    have hcoeff_b :
        2 * Real.cos ((2 * k + 2) * θ) - C * ‖ψ‖ / ‖b‖ =
          Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) * ‖ψ‖ / ‖b‖ := by
      have htrig : Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) + C =
          2 * Real.cos ((2 * k + 2) * θ) * Real.cos θ := by
        rw [harg, show C = Real.cos ((2 * k + 2) * θ - θ) by rw [← harg'],
          Real.cos_add, Real.cos_sub]
        ring
      rw [hc] at htrig
      field_simp at htrig ⊢
      linarith
    have hcomb :
        (((2 * Real.cos ((2 * k + 2) * θ) : ℝ) : ℂ) • g +
            ((2 * Real.cos ((2 * k + 2) * θ) : ℝ) : ℂ) • b) -
          (((-(S * ‖ψ‖ / ‖g‖) : ℝ) : ℂ) • g + ((C * ‖ψ‖ / ‖b‖ : ℝ) : ℂ) • b) =
        (((2 * Real.cos ((2 * k + 2) * θ) + S * ‖ψ‖ / ‖g‖ : ℝ) : ℂ)) • g +
          (((2 * Real.cos ((2 * k + 2) * θ) - C * ‖ψ‖ / ‖b‖ : ℝ) : ℂ)) • b := by
      push_cast
      module
    rw [hcomb, hcoeff_g, hcoeff_b]

/-- **Exact Brassard–Høyer–Mosca–Tapp Amplitude Amplification Probability**:
after `k` iterations of `ampIterate ψ good` on any state `ψ`, measuring `good` succeeds with
probability `‖ψ‖² * sin²((2k + 1) * ampAngle ψ good)`. -/
theorem measureProb_ampIterate_pow (ψ : EuclideanSpace ℂ κ)
    (good : κ → Prop) [DecidablePred good] (k : ℕ) :
    measureProb ((ampIterate ψ good ^ k) ψ) (univ.filter good) =
      ‖ψ‖ ^ 2 * Real.sin ((2 * k + 1) * ampAngle ψ good) ^ 2 := by
  by_cases hψ : ψ = 0
  · subst hψ
    simp only [map_zero, measureProb, WithLp.ofLp_zero, Pi.zero_apply, norm_zero,
      zero_pow two_ne_zero, sum_const_zero, zero_mul]
  · by_cases hg : projOutcomes good ψ = 0
    · have hθ : ampAngle ψ good = 0 := by
        simp only [ampAngle, hψ, ↓reduceIte, hg, norm_zero, zero_div, Real.arcsin_zero]
      have hfix : ampIterate ψ good ψ = ψ := by
        have hb : projOutcomes (fun x => ¬good x) ψ = ψ := by
          simpa only [hg, zero_add] using projOutcomes_add_projOutcomes_not good ψ
        change stateReflection ψ (goodReflection good ψ) = ψ
        rw [← hb, (goodReflection_projOutcomes good ψ).2, hb, stateReflection]
        exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self ψ)
      have hpow : (ampIterate ψ good ^ k) ψ = ψ := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ']
          change ampIterate ψ good ((ampIterate ψ good ^ k) ψ) = ψ
          rw [ih, hfix]
      rw [hpow, ← norm_projOutcomes_sq, hg, hθ, norm_zero, zero_pow two_ne_zero, mul_zero,
        Real.sin_zero, zero_pow two_ne_zero, mul_zero]
    · by_cases hb : projOutcomes (fun x => ¬good x) ψ = 0
      · have hgψ : projOutcomes good ψ = ψ := by
          simpa only [hb, add_zero] using projOutcomes_add_projOutcomes_not good ψ
        have hθ : ampAngle ψ good = Real.pi / 2 := by
          simp only [ampAngle, hψ, ↓reduceIte, hgψ, div_self (norm_ne_zero_iff.mpr hψ),
            Real.arcsin_one]
        have hneg : ampIterate ψ good ψ = -ψ := by
          change stateReflection ψ (goodReflection good ψ) = -ψ
          rw [← hgψ, (goodReflection_projOutcomes good ψ).1, hgψ, map_neg, stateReflection,
            Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self ψ)]
        have hpow : (ampIterate ψ good ^ k) ψ = ((-1 : ℂ) ^ k) • ψ := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ']
            change ampIterate ψ good ((ampIterate ψ good ^ k) ψ) = _
            rw [ih, map_smul, hneg, smul_neg, pow_succ, mul_smul, neg_one_smul]
            simp only [smul_neg]
        rw [hpow, ← norm_projOutcomes_sq, map_smul, hgψ, norm_smul, norm_pow, norm_neg, norm_one,
          one_pow, one_mul, hθ]
        have hsin : Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
          rw [show (2 * (k : ℝ) + 1) * (Real.pi / 2) = (k : ℝ) * Real.pi + Real.pi / 2 by ring,
            Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← sq_abs, abs_pow, abs_neg, abs_one,
            one_pow, one_pow]
        rw [hsin, mul_one]
      · rw [ampIterate_pow_decomp good hg hb k, ← norm_projOutcomes_sq, map_add, map_smul,
          map_smul, projOutcomes_projOutcomes, projOutcomes_projOutcomes]
        have h1 : projOutcomes (fun y => good y ∧ good y) ψ = projOutcomes good ψ := by
          ext x; simp only [projOutcomes_apply, and_self]
        have h2 : projOutcomes (fun y => good y ∧ ¬good y) ψ = 0 := by
          ext x; simp only [projOutcomes_apply, and_not_self, ↓reduceIte, WithLp.ofLp_zero,
            Pi.zero_apply]
        rw [h1, h2, smul_zero, add_zero, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          sq_abs, div_pow, mul_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]
        ring

/-- Randomized-round Extract-Amplify-Measure success probability: selects `k ∈ {0, ..., R - 1}`
uniformly at random, applies `k` iterates of `ampIterate ψ good`, and measures `good`. -/
@[expose] noncomputable def eamAmpProb (ψ : EuclideanSpace ℂ κ)
    (good : κ → Prop) [DecidablePred good] (R : ℕ) : ℝ :=
  if R = 0 then 0
  else (R : ℝ)⁻¹ * ∑ k ∈ range R, measureProb ((ampIterate ψ good ^ k) ψ) (univ.filter good)

/-- `eamAmpProb` at `R = 0` is `0`. -/
@[simp, scoped grind =]
theorem eamAmpProb_zero (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good] :
    eamAmpProb ψ good 0 = 0 :=
  rfl

/-- `eamAmpProb` at `R = 1` equals the unamplified base measurement probability. -/
@[simp, scoped grind =]
theorem eamAmpProb_one (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good] :
    eamAmpProb ψ good 1 = measureProb ψ (univ.filter good) := by
  simp only [eamAmpProb, one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_mul, range_one,
    sum_singleton, pow_zero]
  rfl

/-- `eamAmpProb` is always nonnegative. -/
theorem eamAmpProb_nonneg (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good] (R : ℕ) :
    0 ≤ eamAmpProb ψ good R := by
  unfold eamAmpProb
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => measureProb_nonneg _ _)

/-- `eamAmpProb` is at most `‖ψ‖²`. -/
theorem eamAmpProb_le_norm_sq (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good]
    (R : ℕ) :
    eamAmpProb ψ good R ≤ ‖ψ‖ ^ 2 := by
  unfold eamAmpProb
  split_ifs with hR
  · exact sq_nonneg _
  · have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR)
    calc
      (R : ℝ)⁻¹ * ∑ k ∈ range R, measureProb ((ampIterate ψ good ^ k) ψ) (univ.filter good)
          ≤ (R : ℝ)⁻¹ * ∑ _k ∈ range R, ‖ψ‖ ^ 2 := by
        gcongr with k _
        refine (measureProb_le_measureProb_univ _ _).trans_eq ?_
        rw [measureProb_univ, (ampIterate ψ good ^ k).norm_map]
      _ = ‖ψ‖ ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]

/-- Exact trigonometric average formula for `eamAmpProb`. -/
theorem eamAmpProb_eq_avg_sin_sq (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good]
    {R : ℕ} (hR : R ≠ 0) :
    eamAmpProb ψ good R =
      ‖ψ‖ ^ 2 * ((R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * ampAngle ψ good) ^ 2) := by
  simp only [eamAmpProb, hR, ↓reduceIte, measureProb_ampIterate_pow, ← mul_sum]
  ring

private theorem sum_odd_sq_ge_cube (R : ℕ) :
    (R : ℝ) ^ 3 ≤ ∑ k ∈ range R, (2 * (k : ℝ) + 1) ^ 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) R]

private theorem sum_odd_sq_le_four_thirds_cube (R : ℕ) :
    ∑ k ∈ range R, (2 * (k : ℝ) + 1) ^ 2 ≤ (4 / 3 : ℝ) * (R : ℝ) ^ 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) R]

private theorem sin_sq_add_nat_mul_pi (x : ℝ) (k : ℕ) :
    Real.sin (x + (k : ℝ) * Real.pi) ^ 2 = Real.sin x ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [show x + ((k : ℝ) + 1) * Real.pi = (x + (k : ℝ) * Real.pi) + Real.pi by ring,
      Real.sin_add_pi, neg_sq, ih]

/-- Small-angle (`θ ∈ [0, π / 4]`, `R · sin(2θ) < 2 / 3`) trigonometric average lower bound for
randomized `R`-round amplitude amplification. -/
theorem avg_sin_sq_small_angle {θ : ℝ} (hθ0 : 0 ≤ θ) (hhalf : θ ≤ Real.pi / 4)
    {R : ℕ} (hR : 1 ≤ R) (hbig : (R : ℝ) * Real.sin (2 * θ) < 2 / 3) :
    (1 / 8 : ℝ) * ((R : ℝ) ^ 2 * Real.sin θ ^ 2) ≤
      (R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hlin : (2 / Real.pi) * (2 * θ) ≤ Real.sin (2 * θ) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hRθ : (R : ℝ) * θ < Real.pi / 6 := by
    have h1 : (4 / Real.pi) * ((R : ℝ) * θ) < 2 / 3 := by
      have hmul := mul_le_mul_of_nonneg_left hlin hRpos.le
      linarith [show (R : ℝ) * (2 / Real.pi * (2 * θ)) = (4 / Real.pi) * ((R : ℝ) * θ) by ring]
    have hmul2 := mul_lt_mul_of_pos_left h1 Real.pi_pos
    have hsimp : Real.pi * ((4 / Real.pi) * ((R : ℝ) * θ)) = 4 * ((R : ℝ) * θ) := by field_simp
    linarith
  have hterm (k : ℕ) (hk : k ∈ range R) :
      ((2 / Real.pi) * (2 * (k : ℝ) + 1) * Real.sin θ) ^ 2 ≤
        Real.sin ((2 * k + 1) * θ) ^ 2 := by
    have hkR : (k : ℝ) + 1 ≤ R := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
    have harg0 : 0 ≤ (2 * (k : ℝ) + 1) * θ := by positivity
    have hargpi : (2 * (k : ℝ) + 1) * θ ≤ Real.pi / 2 := by
      have h2k : (2 * (k : ℝ) + 1) * θ ≤ 2 * ((R : ℝ) * θ) := by nlinarith
      linarith [Real.pi_pos]
    have h1 := Real.mul_le_sin harg0 hargpi
    have h2 : Real.sin θ ≤ θ := Real.sin_le hθ0
    have hsin0 : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    have h3 : (2 / Real.pi) * (2 * (k : ℝ) + 1) * Real.sin θ ≤
        Real.sin ((2 * (k : ℝ) + 1) * θ) := by
      have hfac : 0 ≤ (2 / Real.pi) * (2 * (k : ℝ) + 1) := by positivity
      exact (by nlinarith : (2 / Real.pi) * (2 * (k : ℝ) + 1) * Real.sin θ ≤
        (2 / Real.pi) * ((2 * (k : ℝ) + 1) * θ)).trans h1
    exact pow_le_pow_left₀ (by positivity) h3 2
  have hsum :
      (2 / Real.pi) ^ 2 * Real.sin θ ^ 2 * (R : ℝ) ^ 3 ≤
        ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := by
    calc
      (2 / Real.pi) ^ 2 * Real.sin θ ^ 2 * (R : ℝ) ^ 3
          ≤ (2 / Real.pi) ^ 2 * Real.sin θ ^ 2 * ∑ k ∈ range R, (2 * (k : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_odd_sq_ge_cube R) (by positivity)
      _ = ∑ k ∈ range R, ((2 / Real.pi) * (2 * (k : ℝ) + 1) * Real.sin θ) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := sum_le_sum hterm
  have hc : (1 / 8 : ℝ) ≤ (2 / Real.pi) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  calc
    (1 / 8 : ℝ) * ((R : ℝ) ^ 2 * Real.sin θ ^ 2)
        ≤ (2 / Real.pi) ^ 2 * ((R : ℝ) ^ 2 * Real.sin θ ^ 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (R : ℝ)⁻¹ * ((2 / Real.pi) ^ 2 * Real.sin θ ^ 2 * (R : ℝ) ^ 3) := by field_simp
    _ ≤ (R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Near-`π / 2` (`θ ∈ (π / 4, π / 2]`, `R · sin(2θ) < 2 / 3`) trigonometric average lower bound
for randomized `R`-round amplitude amplification. -/
theorem avg_sin_sq_near_pi_div_two {θ : ℝ} (hhalf : Real.pi / 4 < θ)
    (hθpi : θ ≤ Real.pi / 2) {R : ℕ} (hR : 1 ≤ R) (hbig : (R : ℝ) * Real.sin (2 * θ) < 2 / 3) :
    (1 / 8 : ℝ) ≤ (R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  let φ := Real.pi / 2 - θ
  have hφ0 : 0 ≤ φ := by dsimp only [φ]; linarith
  have h2φ_le : 2 * φ ≤ Real.pi / 2 := by dsimp only [φ]; linarith
  have hsin2φ : Real.sin (2 * φ) = Real.sin (2 * θ) := by
    rw [show 2 * φ = Real.pi - 2 * θ by ring, Real.sin_pi_sub]
  have hlin : (2 / Real.pi) * (2 * φ) ≤ Real.sin (2 * φ) :=
    Real.mul_le_sin (by linarith) h2φ_le
  have hRφ : (R : ℝ) * φ < 2 / 3 := by
    have h1 : (4 / Real.pi) * ((R : ℝ) * φ) < 2 / 3 := by
      have hmul := mul_le_mul_of_nonneg_left (hsin2φ ▸ hlin) hRpos.le
      linarith [show (R : ℝ) * (2 / Real.pi * (2 * φ)) = (4 / Real.pi) * ((R : ℝ) * φ) by ring]
    have hmul2 := mul_lt_mul_of_pos_left h1 Real.pi_pos
    have hsimp : Real.pi * ((4 / Real.pi) * ((R : ℝ) * φ)) = 4 * ((R : ℝ) * φ) := by field_simp
    nlinarith
  have hterm (k : ℕ) :
      1 - ((2 * (k : ℝ) + 1) * φ) ^ 2 ≤ Real.sin ((2 * k + 1) * θ) ^ 2 := by
    have hcos : Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 = Real.cos ((2 * (k : ℝ) + 1) * φ) ^ 2 := by
      rw [show (2 * (k : ℝ) + 1) * θ =
          (Real.pi / 2 - (2 * (k : ℝ) + 1) * φ) + (k : ℝ) * Real.pi by ring,
        sin_sq_add_nat_mul_pi, Real.sin_pi_div_two_sub]
    rw [hcos, Real.cos_sq']
    have hle : Real.sin ((2 * (k : ℝ) + 1) * φ) ^ 2 ≤ ((2 * (k : ℝ) + 1) * φ) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((2 * (k : ℝ) + 1) * φ)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    linarith
  have hsum :
      (R : ℝ) - (4 / 3 : ℝ) * (R : ℝ) ^ 3 * φ ^ 2 ≤
        ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := by
    have hsub :
        ∑ k ∈ range R, (1 - ((2 * (k : ℝ) + 1) * φ) ^ 2) =
          (R : ℝ) - φ ^ 2 * ∑ k ∈ range R, (2 * (k : ℝ) + 1) ^ 2 := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, mul_sum]
      congr 1; refine sum_congr rfl fun k _ => by ring
    have hupper := mul_le_mul_of_nonneg_left (sum_odd_sq_le_four_thirds_cube R) (sq_nonneg φ)
    calc
      (R : ℝ) - (4 / 3 : ℝ) * (R : ℝ) ^ 3 * φ ^ 2
          ≤ (R : ℝ) - φ ^ 2 * ∑ k ∈ range R, (2 * (k : ℝ) + 1) ^ 2 := by linarith
      _ = ∑ k ∈ range R, (1 - ((2 * (k : ℝ) + 1) * φ) ^ 2) := hsub.symm
      _ ≤ ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := sum_le_sum fun k _ => hterm k
  have havg : (1 / 8 : ℝ) ≤ (R : ℝ)⁻¹ * ((R : ℝ) - (4 / 3 : ℝ) * (R : ℝ) ^ 3 * φ ^ 2) := by
    have heq : (R : ℝ)⁻¹ * ((R : ℝ) - (4 / 3 : ℝ) * (R : ℝ) ^ 3 * φ ^ 2) =
        1 - (4 / 3 : ℝ) * ((R : ℝ) * φ) ^ 2 := by field_simp
    rw [heq]
    have hsq : ((R : ℝ) * φ) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hRφ.le 2
    linarith
  exact havg.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- **Universal BBHT Trigonometric Average Lower Bound**:
for every `θ ∈ [0, π / 2]` and `R ≥ 1`, the average of `sin²((2k + 1) θ)` over `k ∈ {0, ..., R-1}`
is at least `(1 / 8) * min 1 (R² * sin² θ)`. -/
theorem avg_sin_sq_lower_bound {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    {R : ℕ} (hR : 1 ≤ R) :
    (1 / 8 : ℝ) * min 1 ((R : ℝ) ^ 2 * Real.sin θ ^ 2) ≤
      (R : ℝ)⁻¹ * ∑ k ∈ range R, Real.sin ((2 * k + 1) * θ) ^ 2 := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  by_cases hbig : (2 / 3 : ℝ) ≤ (R : ℝ) * Real.sin (2 * θ)
  · have hsin2 : 0 < Real.sin (2 * θ) := by nlinarith
    have hbbht := Cslib.Quantum.le_sum_sin_sq θ R hsin2
    have h14 : (1 / 8 : ℝ) ≤ (R : ℝ)⁻¹ * ((R : ℝ) / 2 - 1 / (4 * Real.sin (2 * θ))) := by
      have hstep : (1 : ℝ) / (4 * ((R : ℝ) * Real.sin (2 * θ))) ≤ 3 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have heq : (R : ℝ)⁻¹ * ((R : ℝ) / 2 - 1 / (4 * Real.sin (2 * θ))) =
          1 / 2 - 1 / (4 * ((R : ℝ) * Real.sin (2 * θ))) := by field_simp
      linarith
    exact ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq
      (mul_one _)).trans (h14.trans (mul_le_mul_of_nonneg_left hbbht (by positivity)))
  · push Not at hbig
    by_cases hhalf : θ ≤ Real.pi / 4
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
        (avg_sin_sq_small_angle hθ0 hhalf hR hbig)
    · push Not at hhalf
      exact ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq
        (mul_one _)).trans (avg_sin_sq_near_pi_div_two hhalf hθpi hR hbig)

/-- **Universal Extract-Amplify-Measure Amplification Lower Bound**:
for any state `ψ : EuclideanSpace ℂ κ`, any outcome predicate `good`, and any amplification budget
`R ≥ 1`, randomized `R`-round amplitude amplification achieves at least
`(1 / 8) * min ‖ψ‖² (R² * measureProb ψ (univ.filter good))`. -/
theorem eamAmpProb_lower_bound (ψ : EuclideanSpace ℂ κ) (good : κ → Prop) [DecidablePred good]
    {R : ℕ} (hR : 1 ≤ R) :
    (1 / 8 : ℝ) * min (‖ψ‖ ^ 2) ((R : ℝ) ^ 2 * measureProb ψ (univ.filter good)) ≤
      eamAmpProb ψ good R := by
  by_cases hψ : ψ = 0
  · subst hψ
    simp only [norm_zero, zero_pow two_ne_zero, measureProb, WithLp.ofLp_zero, Pi.zero_apply,
      sum_const_zero, mul_zero, min_self, eamAmpProb_nonneg]
  · have hRne : R ≠ 0 := by omega
    rw [eamAmpProb_eq_avg_sin_sq ψ good hRne]
    have hθ := ampAngle_mem_Icc ψ good
    have hbase := avg_sin_sq_lower_bound hθ.1 hθ.2 hR
    have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg ‖ψ‖)
    have hsin_sq : ‖ψ‖ ^ 2 * Real.sin (ampAngle ψ good) ^ 2 =
        measureProb ψ (univ.filter good) := by
      rw [sin_ampAngle hψ good, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)), norm_projOutcomes_sq]
    have hmin :
        ‖ψ‖ ^ 2 * ((1 / 8 : ℝ) * min 1 ((R : ℝ) ^ 2 * Real.sin (ampAngle ψ good) ^ 2)) =
          (1 / 8 : ℝ) * min (‖ψ‖ ^ 2) ((R : ℝ) ^ 2 * measureProb ψ (univ.filter good)) := by
      rw [← mul_assoc, mul_comm (‖ψ‖ ^ 2) (1 / 8 : ℝ), mul_assoc,
        mul_min_of_nonneg _ _ (sq_nonneg ‖ψ‖), mul_one,
        show ‖ψ‖ ^ 2 * ((R : ℝ) ^ 2 * Real.sin (ampAngle ψ good) ^ 2) =
          (R : ℝ) ^ 2 * (‖ψ‖ ^ 2 * Real.sin (ampAngle ψ good) ^ 2) by ring, hsin_sq]
    exact hmin ▸ hmul

end AmplitudeAmplification

/-! ### Coherent EAM Extractor States and Amplified Extraction Probabilities -/

section CoherentExtractors

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Coherent forward O2H extractor state on `Fin A.queries × (ι × V × W)`, preparing the uniform
superposition over `t : Fin A.queries` of `A.runAt step H t`. -/
@[expose] noncomputable def o2hCoherentState
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) :
    EuclideanSpace ℂ (Fin A.queries × (ι × V × W)) :=
  WithLp.toLp 2 fun p =>
    (((Real.sqrt (A.queries : ℝ))⁻¹ : ℝ) : ℂ) * (A.runAt step H p.1).ofLp p.2

/-- Norm squared of `o2hCoherentState` equals `‖A.init‖²` when `A.queries ≠ 0`. -/
theorem norm_sq_o2hCoherentState
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (hq : A.queries ≠ 0) :
    ‖o2hCoherentState step A H‖ ^ 2 = ‖A.init‖ ^ 2 := by
  have hqpos : (0 : ℝ) < A.queries := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hinner (t : Fin A.queries) :
      ∑ p : ι × V × W, ‖(o2hCoherentState step A H).ofLp (t, p)‖ ^ 2 =
        (A.queries : ℝ)⁻¹ * ‖A.init‖ ^ 2 := by
    simp only [o2hCoherentState, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow, Real.sq_sqrt hqpos.le, ← mul_sum, ← EuclideanSpace.norm_sq_eq, A.norm_runAt]
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hqpos.ne', one_mul]

/-- Base measurement probability of `o2hCoherentState` landing in `S` equals `extractProb`. -/
@[simp] theorem measureProb_o2hCoherentState [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    measureProb (o2hCoherentState step A H)
        (univ.filter fun (_, x, _, _) => x ∈ S) =
      extractProb step A H S := by
  by_cases hq : A.queries = 0
  · have : IsEmpty (Fin A.queries) := by rw [hq]; infer_instance
    simp only [extractProb, hq, ↓reduceIte, measureProb, Finset.univ_eq_empty, filter_empty,
      sum_empty]
  · have hqpos : (0 : ℝ) < A.queries := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    simp only [extractProb, hq, ↓reduceIte, measureProb, sum_filter]
    rw [Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun t => ‖setQueryProj S (A.runAt step H t)‖ ^ 2) A.queries,
      mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [norm_sq_setQueryProj_eq_measureProb, measureProb, sum_filter, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rcases p with ⟨x, v, w⟩
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, o2hCoherentState, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, inv_pow, Real.sq_sqrt hqpos.le]
    · simp only [hx, ↓reduceIte, mul_zero]

/-- Coherent MRM extractor state on `Fin A.queries × Bool × (ι × V × W)`, preparing the uniform
superposition over `t : Fin A.queries` and outcome bit `b : Bool` of the rewound post-measurement
states `rewindAfter step A H t (projOutcomes ... (A.run step H))`. -/
@[expose] noncomputable def mrmCoherentState
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) :
    EuclideanSpace ℂ (Fin A.queries × Bool × (ι × V × W)) :=
  open Classical in
  WithLp.toLp 2 fun (t, b, x) =>
    (((Real.sqrt (A.queries : ℝ))⁻¹ : ℝ) : ℂ) *
      (if b then
        (rewindAfter step A H t (projOutcomes (· ∈ acc) (A.run step H))).ofLp x
      else
        (rewindAfter step A H t (projOutcomes (· ∉ acc) (A.run step H))).ofLp x)

/-- Norm squared of `mrmCoherentState` equals `‖A.init‖²` when `A.queries ≠ 0`. -/
theorem norm_sq_mrmCoherentState
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (hq : A.queries ≠ 0) :
    ‖mrmCoherentState step A H acc‖ ^ 2 = ‖A.init‖ ^ 2 := by
  classical
  have hqpos : (0 : ℝ) < A.queries := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hpyth := norm_sq_projOutcomes_mem_add_not_mem step A H acc
  have hinner (t : Fin A.queries) :
      ∑ bp : Bool × (ι × V × W), ‖(mrmCoherentState step A H acc).ofLp (t, bp)‖ ^ 2 =
        (A.queries : ℝ)⁻¹ * ‖A.init‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [mrmCoherentState, ↓reduceIte, Bool.false_eq_true, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hqpos.le, ← mul_sum,
      ← EuclideanSpace.norm_sq_eq, norm_rewindAfter, ← mul_add, hpyth]
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hqpos.ne', one_mul]

/-- Base measurement probability of `mrmCoherentState` landing in `S` equals
`mrmTotalExtractProb`. -/
@[simp] theorem measureProb_mrmCoherentState [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    measureProb (mrmCoherentState step A H acc)
        (univ.filter fun (_, _, x, _, _) => x ∈ S) =
      mrmTotalExtractProb step A H acc S := by
  classical
  by_cases hq : A.queries = 0
  · have : IsEmpty (Fin A.queries) := by rw [hq]; infer_instance
    simp only [mrmTotalExtractProb, mrmBranchExtractProb, mrmComplBranchExtractProb,
      mrmPredExtractProb, hq, ↓reduceIte, add_zero, measureProb, Finset.univ_eq_empty, filter_empty,
      sum_empty]
  · have hqpos : (0 : ℝ) < A.queries := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    simp only [mrmTotalExtractProb, mrmBranchExtractProb, mrmComplBranchExtractProb,
      mrmPredExtractProb, hq, ↓reduceIte, ← mul_add, ← sum_add_distrib, measureProb, sum_filter]
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun t =>
      ‖setQueryProj S (rewindAfter step A H t (projOutcomes (· ∈ acc) (A.run step H)))‖ ^ 2 +
        ‖setQueryProj S (rewindAfter step A H t (projOutcomes (· ∉ acc) (A.run step H)))‖ ^ 2)
      A.queries, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, norm_sq_setQueryProj_eq_measureProb,
      norm_sq_setQueryProj_eq_measureProb, measureProb, measureProb, sum_filter, sum_filter,
      mul_add, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun p _ => ?_ <;>
      (rcases p with ⟨x, v, w⟩
       by_cases hx : x ∈ S
       · simp only [hx, ↓reduceIte, mrmCoherentState, Bool.false_eq_true, norm_mul,
           Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hqpos.le]
         congr!
       · simp only [hx, ↓reduceIte, mul_zero])

variable [DecidableEq ι]

/-- `R`-round Extract-Amplify-Measure probability of the coherent forward O2H extractor state. -/
@[expose] noncomputable def eamO2HProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (R : ℕ) : ℝ :=
  eamAmpProb (o2hCoherentState step A H) (fun (_, x, _, _) => x ∈ S) R

/-- `R`-round Extract-Amplify-Measure probability of the coherent MRM rewound extractor state. -/
@[expose] noncomputable def eamMRMProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    (S : Finset ι) (R : ℕ) : ℝ :=
  eamAmpProb (mrmCoherentState step A H acc) (fun (_, _, x, _, _) => x ∈ S) R

/-- `eamO2HProb` at `R = 1` equals `extractProb`. -/
@[simp, scoped grind =]
theorem eamO2HProb_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    eamO2HProb step A H S 1 = extractProb step A H S := by
  simp only [eamO2HProb, eamAmpProb_one, measureProb_o2hCoherentState]

/-- `eamMRMProb` at `R = 1` equals `mrmTotalExtractProb`. -/
@[simp, scoped grind =]
theorem eamMRMProb_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) :
    eamMRMProb step A H acc S 1 = mrmTotalExtractProb step A H acc S := by
  simp only [eamMRMProb, eamAmpProb_one, measureProb_mrmCoherentState]

/-- `eamO2HProb` is always nonnegative. -/
theorem eamO2HProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (R : ℕ) :
    0 ≤ eamO2HProb step A H S R :=
  eamAmpProb_nonneg ..

/-- `eamMRMProb` is always nonnegative. -/
theorem eamMRMProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    (S : Finset ι) (R : ℕ) :
    0 ≤ eamMRMProb step A H acc S R :=
  eamAmpProb_nonneg ..

/-- For subnormalized `‖A.init‖ ≤ 1`, `eamO2HProb ≤ 1`. -/
theorem eamO2HProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1) (H : ι → α) (S : Finset ι) (R : ℕ) :
    eamO2HProb step A H S R ≤ 1 := by
  by_cases hq : A.queries = 0
  · have h0 : o2hCoherentState step A H = 0 := by
      ext ⟨i, _⟩; exact absurd i.isLt (by omega)
    exact (eamAmpProb_le_norm_sq ..).trans
      (by rw [h0, norm_zero, zero_pow two_ne_zero]; exact zero_le_one)
  · exact (eamAmpProb_le_norm_sq ..).trans
      ((norm_sq_o2hCoherentState step A H hq).le.trans (pow_le_one₀ (norm_nonneg _) hinit))

/-- For subnormalized `‖A.init‖ ≤ 1`, `eamMRMProb ≤ 1`. -/
theorem eamMRMProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) (R : ℕ) :
    eamMRMProb step A H acc S R ≤ 1 := by
  by_cases hq : A.queries = 0
  · have h0 : mrmCoherentState step A H acc = 0 := by
      ext ⟨i, _⟩; exact absurd i.isLt (by omega)
    exact (eamAmpProb_le_norm_sq ..).trans
      (by rw [h0, norm_zero, zero_pow two_ne_zero]; exact zero_le_one)
  · exact (eamAmpProb_le_norm_sq ..).trans
      ((norm_sq_mrmCoherentState step A H acc hq).le.trans (pow_le_one₀ (norm_nonneg _) hinit))

/-- Quadratic EAM amplification lower bound for the coherent forward O2H extractor state. -/
theorem eamO2HProb_lower_bound
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hq : A.queries ≠ 0)
    (H : ι → α) (S : Finset ι) {R : ℕ} (hR : 1 ≤ R) :
    (1 / 8 : ℝ) * min (‖A.init‖ ^ 2) ((R : ℝ) ^ 2 * extractProb step A H S) ≤
      eamO2HProb step A H S R := by
  have h := eamAmpProb_lower_bound (o2hCoherentState step A H) (fun (_, x, _, _) => x ∈ S) hR
  rwa [norm_sq_o2hCoherentState step A H hq, measureProb_o2hCoherentState] at h

/-- Quadratic EAM amplification lower bound for the coherent MRM rewound extractor state. -/
theorem eamMRMProb_lower_bound
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hq : A.queries ≠ 0)
    (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) {R : ℕ} (hR : 1 ≤ R) :
    (1 / 8 : ℝ) * min (‖A.init‖ ^ 2) ((R : ℝ) ^ 2 * mrmTotalExtractProb step A H acc S) ≤
      eamMRMProb step A H acc S R := by
  have h := eamAmpProb_lower_bound (mrmCoherentState step A H acc)
    (fun (_, _, x, _, _) => x ∈ S) hR
  rwa [norm_sq_mrmCoherentState step A H acc hq, measureProb_mrmCoherentState] at h

end CoherentExtractors

end Cslib.Crypto.QROM
