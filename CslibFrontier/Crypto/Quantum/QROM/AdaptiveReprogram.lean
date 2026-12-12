/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.O2H
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Two-Stage and Multi-Proof QROM Reprogramming

This module formalizes tight adaptive Quantum Random Oracle Model (QROM) reprogramming bounds
building on `CslibFrontier.Crypto.Quantum.QROM.O2H` (following Grilo, Hövelmanns, Hülsing, and
Majenz, *Tight Adaptive Reprogramming in the QROM*, ASIACRYPT 2021, together with the O2H and
Fiat–Shamir reprogramming techniques of [AHU2019] and [DFMS2019], locators not verified):

1. **Coherent stage execution (`runStage`) and association-list reprogramming (`reprogList`)**:
   runs a `QuantumOracleAlg` from an arbitrary incoming coherent state `ψ` and composes
   key-value oracle updates with disjoint-key commutativity.
2. **Tight two-stage adaptive QROM reprogramming (`qrom_twoStage_reprog_pointwise`,
   `qrom_twoStage_reprog_le`, `qrom_twoStage_salted_reprog_le`)**: switching a first-stage
   `q₁`-query quantum algorithm from `H` to a reprogrammed oracle `H'` (agreeing outside a target
   set `S` of marginal hit probability `≤ δ`) before an arbitrary second-stage quantum algorithm
   `A₂^{H'}` shifts acceptance probability by at most `2 * q₁ * √δ`, independent of `A₂`'s query
   count.
3. **Exact multi-point coordinate resampling (`expect_reprog_fin_swap`,
   `twoPhase_expect_resample`)**: resamples `m` distinct oracle inputs and two-phase `(1 + m)`-query
   salted round-tagged inputs (`FinMRQuery`) uniformly over `H : ι → α`.
4. **Sequential `Qp`-proof adaptive QROM Fiat–Shamir reprogramming (`evalMultiReal_salt_hiding_le`,
   `evalMultiErase_eq_sim`, `qrom_multiProof_fs_reprog_le`)**: for any `Qp`-proof coherent quantum
   adversary (`MultiStageQromAdv`) with total query budget `Qro`, switching from the real
   `Qp`-proof QROM game to the online-reprogrammed, abort-erasing hybrid shifts acceptance by at
   most `Qp * (Qp - 1) / |Salt| + 2 * Qp * Qro / √|Salt|` (independent of `m`), and exact HVZK
   substitutes any matching continuation-form simulator (`evalMultiErase_eq_sim`).

**Model scope:** Inherits the sequential unitary single-query `QuantumOracleAlg` model from
`CslibFrontier/Crypto/Quantum/QROM/QuantumOracle.lean` (no parallel query rounds, intermediate
measurements, or quantum advice), passing coherent quantum states between stages via `runStage`.
Multi-proof reprogramming covers salted two-phase `(1 + m)`-query specifications
(`QromTwoPhaseSpec`) whose abort predicate is independent of the fresh salt.

## Main definitions

* `Cslib.Crypto.QROM.runStage`: coherent execution of a `QuantumOracleAlg` from an incoming state.
* `Cslib.Crypto.QROM.reprogList`: oracle reprogramming along a list of `(input, output)` entries.
* `Cslib.Crypto.QROM.FinMRQuery`, `Cslib.Crypto.QROM.embSaltOf`: finite salt- and round-tagged
  query domain and partial salt projection on an embedded image.
* `Cslib.Crypto.QROM.twoPhaseRealEval`, `Cslib.Crypto.QROM.twoPhaseEntries`: evaluation and
  oracle-entry list of a salted two-phase `(1 + m)`-query Fiat–Shamir attempt.
* `Cslib.Crypto.QROM.QromTwoPhaseSpec`, `Cslib.Crypto.QROM.MultiStageQromAdv`,
  `Cslib.Crypto.QROM.MultiStageQueryBounded`: prover specification, sequential `k`-proof coherent
  adversary, and total superposition query budget.
* `Cslib.Crypto.QROM.evalMultiReal`, `Cslib.Crypto.QROM.evalMultiErase`,
  `Cslib.Crypto.QROM.evalMultiSim`: real, abort-erasing online-reprogrammed, and simulated
  `k`-proof QROM games.

## Main results

* `Cslib.Crypto.QROM.expect_norm_runStage_sub_le_of_salt`: expected `2 * q / √|Salt|` state
  disturbance for reprogramming confined to a random salt fiber.
* `Cslib.Crypto.QROM.qrom_twoStage_reprog_pointwise`,
  `Cslib.Crypto.QROM.qrom_twoStage_reprog_le`,
  `Cslib.Crypto.QROM.qrom_twoStage_salted_reprog_le`: tight two-stage adaptive QROM reprogramming
  bounds.
* `Cslib.Crypto.QROM.expect_reprog_fin_swap`, `Cslib.Crypto.QROM.twoPhase_expect_resample`:
  exact multi-point and salted two-phase coordinate-resampling identities.
* `Cslib.Crypto.QROM.evalMultiReal_salt_hiding_le`: multi-stage QROM salt-hiding bound on
  `evalMultiReal`.
* `Cslib.Crypto.QROM.evalMultiErase_eq_sim`: exact continuation-form HVZK substitution.
* `Cslib.Crypto.QROM.qrom_multiProof_fs_reprog_le`: sequential `Qp`-proof adaptive QROM
  reprogramming bound `Qp * (Qp - 1) / |Salt| + 2 * Qp * Qro / √|Salt|`.

## References

* A. Grilo, K. Hövelmanns, A. Hülsing, and C. Majenz,
  *Tight Adaptive Reprogramming in the QROM*, ASIACRYPT 2021.
* [J. Don, S. Fehr, C. Majenz, and C. Schaffner,
  *Security of the Fiat–Shamir Transformation in the Quantum Random-Oracle Model*][DFMS2019],
  CRYPTO 2019 (locator not verified).
* [A. Ambainis, M. Hamburg, and D. Unruh,
  *Quantum Security Proofs Using Semi-classical Oracles*][AHU2019],
  CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

/-! ### Coherent Stage Execution and List Reprogramming -/

section Stage

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Execute `A` on an incoming coherent quantum state `ψ` against oracle `H`. -/
@[expose] noncomputable def runStage
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (ψ : ValueState ι V W) : ValueState ι V W :=
  runValue step A.unitary ψ H A.queries

/-- Running `runStage` from `A.init` equals `A.run`. -/
@[simp] theorem runStage_init
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) :
    runStage step A H A.init = A.run step H :=
  rfl

/-- `runStage` preserves Euclidean norm. -/
theorem norm_runStage (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (ψ : ValueState ι V W) :
    ‖runStage step A H ψ‖ = ‖ψ‖ :=
  norm_runValue step A.unitary ψ H A.queries

private theorem runValue_sub (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (H : ι → α)
    (ψ φ : ValueState ι V W) :
    ∀ k, runValue step U (ψ - φ) H k = runValue step U ψ H k - runValue step U φ H k
  | 0 => map_sub (U 0) ψ φ
  | k + 1 => by
    rw [runValue, runValue, runValue, runValue_sub step U H ψ φ k, map_sub, map_sub]

/-- `runStage` distributes over subtraction of quantum states. -/
theorem runStage_sub (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (ψ φ : ValueState ι V W) :
    runStage step A H (ψ - φ) = runStage step A H ψ - runStage step A H φ :=
  runValue_sub step A.unitary H ψ φ A.queries

/-- `runStage` preserves pairwise Euclidean distance between coherent states. -/
theorem norm_runStage_sub (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (ψ φ : ValueState ι V W) :
    ‖runStage step A H ψ - runStage step A H φ‖ = ‖ψ - φ‖ := by
  rw [← runStage_sub, norm_runStage]

end Stage

section ReprogList

variable {ι α : Type*} [DecidableEq ι]

/-- Reprogram oracle `H` along association list `es` (earlier entries take precedence). -/
@[expose] def reprogList (H : ι → α) : List (ι × α) → (ι → α)
  | [] => H
  | (k, v) :: tl => Function.update (reprogList H tl) k v

/-- `reprogList` over `es₁ ++ es₂` applies `es₂` first, then `es₁`. -/
theorem reprogList_append (H : ι → α) (es₁ es₂ : List (ι × α)) :
    reprogList H (es₁ ++ es₂) = reprogList (reprogList H es₂) es₁ := by
  induction es₁ with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨_, _⟩
    simp only [List.cons_append, reprogList, ih]

/-- Outside the keys of `es`, `reprogList H es` agrees with `H`. -/
theorem reprogList_of_not_mem (H : ι → α) (es : List (ι × α)) {i : ι}
    (h : ∀ e ∈ es, e.1 ≠ i) : reprogList H es i = H i := by
  induction es with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨k, v⟩
    dsimp only [reprogList]
    rw [Function.update_of_ne (Ne.symm (h (k, v) List.mem_cons_self))]
    exact ih fun e he => h e (List.mem_cons_of_mem _ he)

/-- Pointwise congruence of `reprogList` in the base oracle. -/
theorem reprogList_congr_at {G H : ι → α} (es : List (ι × α)) {i : ι} (hi : G i = H i) :
    reprogList G es i = reprogList H es i := by
  induction es with
  | nil => exact hi
  | cons hd _ ih =>
    rcases hd with ⟨k, _⟩
    dsimp only [reprogList]
    by_cases hki : i = k
    · subst hki
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hki, ih]

/-- Reprogramming along two lists with disjoint key sets commutes. -/
theorem reprogList_comm_of_disjoint (H : ι → α) (es₁ es₂ : List (ι × α))
    (hdisj : ∀ e₁ ∈ es₁, ∀ e₂ ∈ es₂, e₁.1 ≠ e₂.1) :
    reprogList (reprogList H es₁) es₂ = reprogList (reprogList H es₂) es₁ := by
  funext i
  by_cases h1 : ∃ e₁ ∈ es₁, e₁.1 = i
  · obtain ⟨e₁, he₁, rfl⟩ := h1
    have h2 : ∀ e₂ ∈ es₂, e₂.1 ≠ e₁.1 := fun e₂ he₂ heq => hdisj e₁ he₁ e₂ he₂ heq.symm
    rw [reprogList_of_not_mem _ es₂ h2]
    exact reprogList_congr_at es₁ (reprogList_of_not_mem H es₂ h2).symm
  · have h1' : ∀ e₁ ∈ es₁, e₁.1 ≠ i := fun e₁ he₁ heq => h1 ⟨e₁, he₁, heq⟩
    rw [reprogList_of_not_mem (reprogList H es₂) es₁ h1']
    exact reprogList_congr_at es₂ (reprogList_of_not_mem H es₁ h1')

end ReprogList

/-! ### Two-Stage Adaptive QROM Reprogramming -/

private theorem abs_expect_sub_le_expect_abs {β : Type*} [Fintype β] (f g : β → ℝ) :
    |(𝔼 b : β, f b) - (𝔼 b : β, g b)| ≤ 𝔼 b : β, |f b - g b| := by
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

private theorem abs_expect_sub_le_of_forall {β : Type*} [Fintype β] [Nonempty β]
    (f g : β → ℝ) {B : ℝ} (h : ∀ b, |f b - g b| ≤ B) :
    |(𝔼 b : β, f b) - (𝔼 b : β, g b)| ≤ B :=
  (abs_expect_sub_le_expect_abs f g).trans (expect_le univ_nonempty fun b _ => h b)

private theorem abs_expect_swap_le {β γ : Type*} [Fintype β] [Fintype γ] [Nonempty γ]
    (f g : β → γ → ℝ) {B : ℝ} (h : ∀ c, |(𝔼 b, f b c) - (𝔼 b, g b c)| ≤ B) :
    |(𝔼 b, 𝔼 c, f b c) - (𝔼 b, 𝔼 c, g b c)| ≤ B := by
  rw [Finset.expect_comm (f := f), Finset.expect_comm (f := g)]
  exact abs_expect_sub_le_of_forall _ _ h

private theorem pmf_sum_mul_sqrt_le {Ω : Type*} [Fintype Ω] (ν : PMF Ω) (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) :
    ∑ ω : Ω, (ν ω).toReal * Real.sqrt (f ω) ≤ Real.sqrt (∑ ω : Ω, (ν ω).toReal * f ω) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset Ω)
    (fun ω => Real.sqrt (ν ω).toReal) (fun ω => Real.sqrt ((ν ω).toReal * f ω))
  have hl : (∑ ω : Ω, (ν ω).toReal * Real.sqrt (f ω)) =
      ∑ ω : Ω, Real.sqrt (ν ω).toReal * Real.sqrt ((ν ω).toReal * f ω) :=
    sum_congr rfl fun ω _ => by
      rw [Real.sqrt_mul ENNReal.toReal_nonneg, ← mul_assoc,
        Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hr1 : ∑ ω : Ω, Real.sqrt (ν ω).toReal ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact Cslib.Probability.PMF.sum_toReal ν
  have hr2 : ∑ ω : Ω, Real.sqrt ((ν ω).toReal * f ω) ^ 2 = ∑ ω : Ω, (ν ω).toReal * f ω :=
    sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hf ω))
  rw [hl]
  exact hcs.trans_eq (by rw [hr1, hr2, Real.sqrt_one, one_mul])

private def saltFiber {ι Salt : Type*} [Fintype ι] [DecidableEq Salt]
    (saltOf : ι → Option Salt) (s : Salt) : Finset ι :=
  univ.filter fun i => saltOf i = some s

private theorem saltFiber_marginal_le {ι Salt : Type*} [Fintype ι] [DecidableEq ι] [Fintype Salt]
    [Nonempty Salt] [DecidableEq Salt] (saltOf : ι → Option Salt) (i : ι) :
    (∑ s : Salt, if i ∈ saltFiber saltOf s then
        (Cslib.Probability.PMF.uniformOfFintype Salt s).toReal else 0) ≤
      (Fintype.card Salt : ℝ)⁻¹ := by
  simp only [saltFiber, mem_filter, mem_univ, true_and,
    Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  cases saltOf i with
  | none =>
    simp only [reduceCtorEq, ↓reduceIte, sum_const_zero]
    positivity
  | some s₀ =>
    rw [sum_eq_single s₀ (fun s _ hs => by simp only [Option.some.injEq, Ne.symm hs, ↓reduceIte])
      (fun hs => absurd (mem_univ s₀) hs)]
    simp only [↓reduceIte, le_rfl]

private theorem pmf_sqrt_extract_le {Ω ι V W α : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [Fintype V] [Fintype W] (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1) (H : ι → α) (ν : PMF Ω) (S : Ω → Finset ι)
    {δ : ℝ} (hmarg : ∀ i, (∑ ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ δ) :
    (∑ ω, (ν ω).toReal * (2 * (A.queries : ℝ) * Real.sqrt (extractProb step A H (S ω)))) ≤
      2 * (A.queries : ℝ) * Real.sqrt δ := by
  calc _ = 2 * (A.queries : ℝ) * ∑ ω, (ν ω).toReal * Real.sqrt (extractProb step A H (S ω)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * (A.queries : ℝ) * Real.sqrt (∑ ω, (ν ω).toReal * extractProb step A H (S ω)) :=
        mul_le_mul_of_nonneg_left (pmf_sum_mul_sqrt_le ν _ fun _ => extractProb_nonneg ..)
          (by positivity)
    _ ≤ 2 * (A.queries : ℝ) * Real.sqrt δ := by
        gcongr
        exact expected_extractProb_le_of_marginal step A hinit H ν S hmarg

/-- Expected state-distance bound for `runStage` when `G s` agrees with `H` outside salt `s`. -/
theorem expect_norm_runStage_sub_le_of_salt
    {ι V W α Salt : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype Salt] [Nonempty Salt]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (saltOf : ι → Option Salt) (A : QuantumOracleAlg ι V W)
    (H : ι → α) (G : Salt → ι → α) (ψ : ValueState ι V W) (hψ : ‖ψ‖ = 1)
    (hagree : ∀ s i, saltOf i ≠ some s → G s i = H i) :
    (𝔼 s : Salt, ‖runStage step A (G s) ψ - runStage step A H ψ‖) ≤
      2 * (A.queries : ℝ) / Real.sqrt (Fintype.card Salt) := by
  classical
  let A' : QuantumOracleAlg ι V W := ⟨A.queries, ψ, A.unitary⟩
  let ν : PMF Salt := Cslib.Probability.PMF.uniformOfFintype Salt
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]
  refine (sum_le_sum fun s _ => ?_).trans ((pmf_sqrt_extract_le step A' hψ H ν
    (saltFiber saltOf) (saltFiber_marginal_le saltOf)).trans_eq
      (by rw [Real.sqrt_inv, div_eq_mul_inv]))
  have hν : (Fintype.card Salt : ℝ)⁻¹ = (ν s).toReal := by
    simp only [ν, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  rw [hν]
  exact mul_le_mul_of_nonneg_left (o2h_deterministic_norm step A' fun i hi =>
    hagree s i fun heq => hi (mem_filter.mpr ⟨mem_univ i, heq⟩)) ENNReal.toReal_nonneg

/-- **Pointwise two-stage coherent-state QROM reprogramming bound**: switching `A₁` from `H` to
`H'` (agreeing outside `S`) before `A₂^{H'}` shifts acceptance by `≤ 2 * q₁ * √extractProb`. -/
theorem qrom_twoStage_reprog_pointwise
    {ι V W α : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A₁ A₂ : QuantumOracleAlg ι V W) (hinit : ‖A₁.init‖ = 1)
    {H H' : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, H' i = H i) (acc : Finset (ι × V × W)) :
    |measureProb (runStage step A₂ H' (A₁.run step H)) acc -
      measureProb (runStage step A₂ H' (A₁.run step H')) acc| ≤
      2 * (A₁.queries : ℝ) * Real.sqrt (extractProb step A₁ H S) := by
  have hn : ∀ K, ‖runStage step A₂ H' (A₁.run step K)‖ = 1 := fun K => by
    rw [norm_runStage, A₁.norm_run, hinit]
  refine (abs_measureProb_sub_le_norm_sub (hn H) (hn H') acc).trans ?_
  rw [norm_runStage_sub, norm_sub_rev]
  exact o2h_deterministic_norm step A₁ hagree

/-- **General two-stage adaptive QROM reprogramming (tight `2 * q₁ * √δ`, independent of `q₂`)**:
`|Pr[A₂^{H'}(A₁^H, π) ∈ acc] - Pr[A₂^{H'}(A₁^{H'}, π) ∈ acc]| ≤ 2 * q₁ * √δ`. -/
theorem qrom_twoStage_reprog_le
    {Ω Prf ι V W α : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A₁ : QuantumOracleAlg ι V W) (hinit : ‖A₁.init‖ = 1)
    (A₂ : Prf → QuantumOracleAlg ι V W) (acc : Prf → Finset (ι × V × W))
    (H : ι → α) (ν : PMF Ω) (π : Ω → Prf) (H' : Ω → ι → α) (S : Ω → Finset ι)
    (hagree : ∀ ω ∈ ν.support, ∀ i ∉ S ω, H' ω i = H i) {δ : ℝ}
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ δ) :
    |(∑ ω, (ν ω).toReal *
        measureProb (runStage step (A₂ (π ω)) (H' ω) (A₁.run step H)) (acc (π ω))) -
      (∑ ω, (ν ω).toReal *
        measureProb (runStage step (A₂ (π ω)) (H' ω) (A₁.run step (H' ω))) (acc (π ω)))| ≤
      2 * (A₁.queries : ℝ) * Real.sqrt δ := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun ω _ => ?_).trans
    (pmf_sqrt_extract_le step A₁ hinit H ν S hmarg))
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases hm : ω ∈ ν.support
  · exact mul_le_mul_of_nonneg_left (qrom_twoStage_reprog_pointwise step A₁ (A₂ (π ω))
      hinit (hagree ω hm) (acc (π ω))) ENNReal.toReal_nonneg
  · rw [(ν.apply_eq_zero_iff ω).mpr hm, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- **Salted `BitString saltBits` two-stage adaptive QROM reprogramming bound**:
`≤ 2 * q₁ / √(2 ^ saltBits)` for any reprogramming confined to salt fiber `s`. -/
theorem qrom_twoStage_salted_reprog_le
    {Prf ι V W α : Type*} {saltBits : ℕ} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (saltOf : ι → Option (BitString saltBits))
    (A₁ : QuantumOracleAlg ι V W) (hinit : ‖A₁.init‖ = 1)
    (A₂ : Prf → QuantumOracleAlg ι V W) (acc : Prf → Finset (ι × V × W))
    (H : ι → α) (π : BitString saltBits → Prf) (H' : BitString saltBits → ι → α)
    (hagree : ∀ s i, saltOf i ≠ some s → H' s i = H i) :
    |(𝔼 s : BitString saltBits,
        measureProb (runStage step (A₂ (π s)) (H' s) (A₁.run step H)) (acc (π s))) -
      (𝔼 s : BitString saltBits,
        measureProb (runStage step (A₂ (π s)) (H' s) (A₁.run step (H' s))) (acc (π s)))| ≤
      2 * (A₁.queries : ℝ) / Real.sqrt ((2 : ℝ) ^ saltBits) := by
  classical
  have h := qrom_twoStage_reprog_le (δ := (Fintype.card (BitString saltBits) : ℝ)⁻¹)
    step A₁ hinit A₂ acc H (Cslib.Probability.PMF.uniformOfFintype (BitString saltBits)) π H'
    (saltFiber saltOf) (fun s _ i hi => hagree s i fun heq => hi (mem_filter.mpr ⟨mem_univ i, heq⟩))
    (saltFiber_marginal_le saltOf)
  have heq : ∀ f : BitString saltBits → ℝ,
      ∑ s, (Cslib.Probability.PMF.uniformOfFintype (BitString saltBits) s).toReal * f s =
        𝔼 s, f s := fun f => by
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rwa [heq, heq, BitString.card, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_inv,
    ← div_eq_mul_inv] at h

/-! ### Finite Round-Tagged Queries and Exact Multi-Point Coordinate Resampling -/

/-- Finite salt- and round-tagged query domain for `μ`-round QROM Fiat–Shamir protocols. -/
structure FinMRQuery (Salt Payload : Type*) (μ : ℕ) where
  /-- Per-attempt fresh salt. -/
  salt : Salt
  /-- Bounded domain-separating round index `r < μ`. -/
  round : Fin μ
  /-- Round payload. -/
  payload : Payload
  deriving DecidableEq

/-- `Fintype` instance on `FinMRQuery`. -/
instance instFintypeFinMRQuery {Salt Payload : Type*} {μ : ℕ}
    [Fintype Salt] [Fintype Payload] : Fintype (FinMRQuery Salt Payload μ) :=
  Fintype.ofEquiv (Salt × Fin μ × Payload)
    { toFun := fun ⟨s, r, pl⟩ => ⟨s, r, pl⟩
      invFun := fun q => (q.salt, q.round, q.payload)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun q => by cases q; rfl }

/-- Partial salt projection recovering `some q.salt` on the image of `emb : FinMRQuery ↪ ι`. -/
@[expose] noncomputable def embSaltOf {Salt Payload ι : Type*} {μ : ℕ}
    (emb : FinMRQuery Salt Payload μ ↪ ι) (i : ι) : Option Salt :=
  Function.extend emb (fun q => some q.salt) (fun _ => none) i

/-- `embSaltOf emb (emb q) = some q.salt`. -/
theorem embSaltOf_apply {Salt Payload ι : Type*} {μ : ℕ}
    (emb : FinMRQuery Salt Payload μ ↪ ι) (q : FinMRQuery Salt Payload μ) :
    embSaltOf emb (emb q) = some q.salt :=
  emb.injective.extend_apply (fun q => some q.salt) (fun _ => none) q

private theorem expect_update_swap {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (x₀ : ι) (F : α → (ι → α) → ℝ) :
    (𝔼 H : ι → α, F (H x₀) H) = 𝔼 v : α, 𝔼 H : ι → α, F v (Function.update H x₀ v) := by
  rw [← Fintype.expect_expect_update (fun H => F (H x₀) H) x₀, Finset.expect_comm]
  simp only [Function.update_self]

/-- Multi-point exact coordinate resampling for `m` pairwise distinct query points `qs`. -/
theorem expect_reprog_fin_swap {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] :
    ∀ (m : ℕ) (qs : Fin m → ι) (_ : Function.Injective qs) (F : (Fin m → α) → (ι → α) → ℝ),
      (𝔼 H : ι → α, F (fun k => H (qs k)) H) =
        𝔼 cs : Fin m → α, 𝔼 H : ι → α, F cs (reprogList H (List.ofFn fun k => (qs k, cs k)))
  | 0, _, _, F => by
    symm
    simp only [List.ofFn_zero, reprogList, Fintype.expect_unique]
    exact Finset.expect_congr rfl fun H _ => congrArg (F · H) (funext fun k => k.elim0)
  | m + 1, qs, hinj, F => by
    rcases isEmpty_or_nonempty α with hE | _
    · have : IsEmpty (ι → α) := ⟨fun f => hE.false (f (qs 0))⟩
      have : IsEmpty (Fin (m + 1) → α) := ⟨fun f => hE.false (f 0)⟩
      simp only [Finset.univ_eq_empty, expect_empty]
    have hs1 := expect_update_swap (qs 0) fun c0 H => F (Fin.cons c0 fun k => H (qs k.succ)) H
    have hcons : ∀ H : ι → α, (Fin.cons (H (qs 0)) fun k => H (qs k.succ)) = fun k => H (qs k) :=
      fun _ => funext fun k => Fin.cases rfl (fun _ => rfl) k
    simp_rw [hcons] at hs1
    rw [hs1, Fin.expect_univ_cons]
    refine Finset.expect_congr rfl fun c0 _ => ?_
    have hne : ∀ (H : ι → α) (k : Fin m),
        Function.update H (qs 0) c0 (qs k.succ) = H (qs k.succ) := fun H k =>
      Function.update_of_ne (fun h => Fin.succ_ne_zero k (hinj h)) c0 H
    simp_rw [hne]
    rw [expect_reprog_fin_swap m (fun k => qs k.succ)
      (fun _ _ h => Fin.succ_injective m (hinj h))
      (fun cs' H => F (Fin.cons c0 cs') (Function.update H (qs 0) c0))]
    refine Finset.expect_congr rfl fun cs' _ => ?_
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, reprogList]

/-- Evaluate a salted two-phase `(1 + m)`-query FS prover against oracle `H`. -/
@[expose] def twoPhaseRealEval {Salt Payload ι α Prf : Type*} {m : ℕ}
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι) (H : ι → α) (s : Salt)
    (q1 : Payload) (mkQ2 : α → Fin m → Payload) (out : α → (Fin m → α) → Option Prf) :
    Option Prf :=
  let c1 := H (emb ⟨s, Fin.last m, q1⟩)
  out c1 (fun k => H (emb ⟨s, k.castSucc, mkQ2 c1 k⟩))

/-- The `m + 1` embedded `(key, value)` entries of a two-phase salted FS attempt. -/
@[expose] def twoPhaseEntries {Salt Payload ι α : Type*} {m : ℕ}
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι) (s : Salt)
    (q1 : Payload) (mkQ2 : α → Fin m → Payload) (c1 : α) (cs : Fin m → α) : List (ι × α) :=
  (List.ofFn fun k : Fin m => (emb ⟨s, k.castSucc, mkQ2 c1 k⟩, cs k)) ++
    [(emb ⟨s, Fin.last m, q1⟩, c1)]

/-- Every entry in `twoPhaseEntries` lies in salt fiber `some s`. -/
theorem twoPhaseEntries_salt {Salt Payload ι α : Type*} {m : ℕ}
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι) (s : Salt) (q1 : Payload)
    (mkQ2 : α → Fin m → Payload) (c1 : α) (cs : Fin m → α) {e : ι × α}
    (he : e ∈ twoPhaseEntries emb s q1 mkQ2 c1 cs) : embSaltOf emb e.1 = some s := by
  simp only [twoPhaseEntries, List.mem_append, List.mem_ofFn, List.mem_singleton] at he
  rcases he with ⟨_, rfl⟩ | rfl <;> exact embSaltOf_apply emb _

/-- `twoPhaseRealEval` depends only on oracle values inside salt fiber `some s`. -/
theorem twoPhaseRealEval_congr_of_salt {Salt Payload ι α Prf : Type*} {m : ℕ}
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι) {G H : ι → α} (s : Salt)
    (h : ∀ i, embSaltOf emb i = some s → G i = H i) (q1 : Payload)
    (mkQ2 : α → Fin m → Payload) (out : α → (Fin m → α) → Option Prf) :
    twoPhaseRealEval emb G s q1 mkQ2 out = twoPhaseRealEval emb H s q1 mkQ2 out := by
  dsimp only [twoPhaseRealEval]
  rw [h _ (embSaltOf_apply emb _)]
  exact congrArg _ (funext fun k => h _ (embSaltOf_apply emb _))

/-- **Exact two-phase coordinate resampling** over uniform `H` with overlay `ePre` avoiding `s`. -/
theorem twoPhase_expect_resample {Salt Payload ι α Prf : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι) (ePre : List (ι × α)) (s : Salt)
    (hfresh : ∀ e ∈ ePre, embSaltOf emb e.1 ≠ some s) (q1 : Payload)
    (mkQ2 : α → Fin m → Payload) (out : α → (Fin m → α) → Option Prf)
    (F : Option Prf → (ι → α) → ℝ) :
    (𝔼 H : ι → α, F (twoPhaseRealEval emb (reprogList H ePre) s q1 mkQ2 out) H) =
      𝔼 c1 : α, 𝔼 cs : Fin m → α, 𝔼 H : ι → α,
        F (out c1 cs) (reprogList H (twoPhaseEntries emb s q1 mkQ2 c1 cs)) := by
  rcases isEmpty_or_nonempty α with hE | _
  · have : IsEmpty (ι → α) := ⟨fun f => hE.false (f (emb ⟨s, Fin.last m, q1⟩))⟩
    simp only [Finset.univ_eq_empty, expect_empty]
  have hdrop : ∀ H, twoPhaseRealEval emb (reprogList H ePre) s q1 mkQ2 out =
      twoPhaseRealEval emb H s q1 mkQ2 out := fun H =>
    twoPhaseRealEval_congr_of_salt emb s (fun _ hi => reprogList_of_not_mem H ePre
      fun e he heq => hfresh e he (heq ▸ hi)) q1 mkQ2 out
  simp_rw [hdrop]
  dsimp only [twoPhaseRealEval]
  rw [expect_update_swap (emb ⟨s, Fin.last m, q1⟩)
    (fun c1 H => F (out c1 fun k => H (emb ⟨s, k.castSucc, mkQ2 c1 k⟩)) H)]
  refine Finset.expect_congr rfl fun c1 _ => ?_
  have hne : ∀ (H : ι → α) (k : Fin m),
      Function.update H (emb ⟨s, Fin.last m, q1⟩) c1 (emb ⟨s, k.castSucc, mkQ2 c1 k⟩) =
        H (emb ⟨s, k.castSucc, mkQ2 c1 k⟩) := fun H k =>
    Function.update_of_ne (fun heq =>
      Fin.castSucc_ne_last k (congrArg FinMRQuery.round (emb.injective heq))) _ _
  simp_rw [hne]
  have hinj : Function.Injective (fun k : Fin m => emb ⟨s, k.castSucc, mkQ2 c1 k⟩) :=
    fun _ _ heq => Fin.castSucc_injective m (congrArg FinMRQuery.round (emb.injective heq))
  rw [expect_reprog_fin_swap m _ hinj
    (fun cs H => F (out c1 cs) (Function.update H (emb ⟨s, Fin.last m, q1⟩) c1))]
  refine Finset.expect_congr rfl fun cs _ => Finset.expect_congr rfl fun H _ => congrArg _ ?_
  simp only [twoPhaseEntries, reprogList_append, reprogList]
  simpa only [reprogList] using reprogList_comm_of_disjoint H
    (List.ofFn fun k : Fin m => (emb ⟨s, k.castSucc, mkQ2 c1 k⟩, cs k))
    [(emb ⟨s, Fin.last m, q1⟩, c1)] (fun e₁ he₁ e₂ he₂ heq => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he₁
      rw [List.mem_singleton] at he₂
      subst he₂
      exact Fin.castSucc_ne_last k (congrArg FinMRQuery.round (emb.injective heq)))

/-! ### Sequential `Qp`-Proof Adaptive QROM Fiat–Shamir Reprogramming -/

/-- Salted two-phase `(1 + m)`-query FS prover specification whose abort decision depends on
`(r, c1, cs)` (independent of the fresh salt `s`), attaching `s` on non-abort. -/
structure QromTwoPhaseSpec (Salt Payload α Prf : Type*) (m : ℕ) (Rand : Type*) where
  /-- Move-1 payload from prover randomness `r`. -/
  q1 : Rand → Payload
  /-- Move-3 payload for trial `k : Fin m`. -/
  mkQ2 : Rand → α → Fin m → Payload
  /-- Optional proof builder (`none` = abort; `some mkP` yields `mkP s` for salt `s`). -/
  out : Rand → α → (Fin m → α) → Option (Salt → Prf)

universe u₁ u₂ u₃ u₄ u₅ in
/-- Sequential `k`-proof coherent quantum oracle adversary issuing proof requests of type `Req`. -/
inductive MultiStageQromAdv (ι : Type u₁) (V : Type u₂) (W : Type u₃)
    (Req : Type u₄) (Prf : Type u₅) [Fintype ι] [Fintype V] [Fintype W] :
    ℕ → Type (max u₁ u₂ u₃ u₄ u₅) where
  /-- Final post-proof quantum stage and acceptance event. -/
  | done (finalAlg : QuantumOracleAlg ι V W) (acc : Finset (ι × V × W)) :
      MultiStageQromAdv ι V W Req Prf 0
  /-- Run `stageAlg`, request a proof for `req`, and continue adaptively with `next op`. -/
  | step {k : ℕ} (stageAlg : QuantumOracleAlg ι V W) (req : Req)
      (next : Option Prf → MultiStageQromAdv ι V W Req Prf k) :
      MultiStageQromAdv ι V W Req Prf (k + 1)

section MultiProof

variable {Salt Payload ι V W α Prf Req Rand : Type*} {m : ℕ}
variable [Fintype ι] [Fintype V] [Fintype W]

/-- Total superposition oracle-query budget `Q` across all stages of `MultiStageQromAdv`. -/
@[expose] def MultiStageQueryBounded : {k : ℕ} → MultiStageQromAdv ι V W Req Prf k → ℕ → Prop
  | 0, .done finalAlg _, Q => finalAlg.queries ≤ Q
  | _ + 1, .step stageAlg _ next, Q =>
    stageAlg.queries ≤ Q ∧ ∀ op, MultiStageQueryBounded (next op) (Q - stageAlg.queries)

/-- Real `k`-proof QROM game: all stages and all prover calls query the same oracle `H`. -/
@[expose] noncomputable def evalMultiReal [Fintype Salt] [Fintype Rand]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι)
    (prove : Req → QromTwoPhaseSpec Salt Payload α Prf m Rand) :
    {k : ℕ} → MultiStageQromAdv ι V W Req Prf k → (ι → α) → ValueState ι V W → ℝ
  | 0, .done finalAlg acc, H, ψ => measureProb (runStage step finalAlg H ψ) acc
  | _ + 1, .step stageAlg req next, H, ψ =>
    let sp := prove req
    let ψ' := runStage step stageAlg H ψ
    𝔼 s : Salt, 𝔼 r : Rand, evalMultiReal step emb prove
      (next (twoPhaseRealEval emb H s (sp.q1 r) (sp.mkQ2 r)
        (fun c1 cs => (sp.out r c1 cs).map (· s)))) H ψ'

/-- Online-reprogrammed, abort-erasing `k`-proof QROM hybrid game. -/
@[expose] noncomputable def evalMultiErase [DecidableEq ι] [Fintype Salt] [Fintype Rand] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι)
    (prove : Req → QromTwoPhaseSpec Salt Payload α Prf m Rand) :
    {k : ℕ} → MultiStageQromAdv ι V W Req Prf k → (ι → α) → ValueState ι V W → ℝ
  | 0, .done finalAlg acc, H, ψ => measureProb (runStage step finalAlg H ψ) acc
  | _ + 1, .step stageAlg req next, H, ψ =>
    let sp := prove req
    let ψ' := runStage step stageAlg H ψ
    𝔼 s : Salt, 𝔼 r : Rand, 𝔼 c1 : α, 𝔼 cs : Fin m → α,
      match sp.out r c1 cs with
      | some mkP => evalMultiErase step emb prove (next (some (mkP s)))
          (reprogList H (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs)) ψ'
      | none => evalMultiErase step emb prove (next none) H ψ'

/-- Online-reprogrammed `k`-proof QROM game driven by a continuation-form simulator `simStep`. -/
@[expose] noncomputable def evalMultiSim [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (simStep : Req → (Option (List (ι × α) × Prf) → ℝ) → ℝ) :
    {k : ℕ} → MultiStageQromAdv ι V W Req Prf k → (ι → α) → ValueState ι V W → ℝ
  | 0, .done finalAlg acc, H, ψ => measureProb (runStage step finalAlg H ψ) acc
  | _ + 1, .step stageAlg req next, H, ψ =>
    let ψ' := runStage step stageAlg H ψ
    simStep req fun
      | some (es, p) => evalMultiSim step simStep (next (some p)) (reprogList H es) ψ'
      | none => evalMultiSim step simStep (next none) H ψ'

/-- Exact HVZK substitution: if `simStep req` matches the interactive expectation of `prove req`
on every request, then `evalMultiErase = evalMultiSim`. -/
theorem evalMultiErase_eq_sim [DecidableEq ι] [Fintype Salt] [Fintype Rand] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (emb : FinMRQuery Salt Payload (m + 1) ↪ ι)
    (prove : Req → QromTwoPhaseSpec Salt Payload α Prf m Rand)
    (simStep : Req → (Option (List (ι × α) × Prf) → ℝ) → ℝ)
    (hsim : ∀ req (g : Option (List (ι × α) × Prf) → ℝ),
      (𝔼 s : Salt, 𝔼 r : Rand, 𝔼 c1 : α, 𝔼 cs : Fin m → α,
        g (((prove req).out r c1 cs).map fun mkP =>
          (twoPhaseEntries emb s ((prove req).q1 r) ((prove req).mkQ2 r) c1 cs, mkP s))) =
        simStep req g) :
    ∀ {k : ℕ} (A : MultiStageQromAdv ι V W Req Prf k) (H : ι → α) (ψ : ValueState ι V W),
      evalMultiErase step emb prove A H ψ = evalMultiSim step simStep A H ψ
  | 0, .done _ _, _, _ => rfl
  | _ + 1, .step _ req _, _, _ => by
    simp only [evalMultiErase, evalMultiSim]
    rw [← hsim req]
    refine Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
      Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ => ?_
    cases (prove req).out _ _ _ <;> exact evalMultiErase_eq_sim step emb prove simStep hsim _ _ _

private theorem expect_salt_mem_le [Fintype Salt] [DecidableEq Salt] (used : List Salt) :
    (𝔼 s : Salt, if s ∈ used then (1 : ℝ) else 0) ≤ (used.length : ℝ) / Fintype.card Salt := by
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card fun s hs => List.mem_toFinset.mpr (mem_filter.mp hs).2).trans
    used.toFinset_card_le

variable (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
variable (emb : FinMRQuery Salt Payload (m + 1) ↪ ι)
variable (prove : Req → QromTwoPhaseSpec Salt Payload α Prf m Rand)

private theorem evalMultiReal_Icc [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Nonempty Rand] :
    ∀ {k} (A : MultiStageQromAdv ι V W Req Prf k) H (ψ : ValueState ι V W), ‖ψ‖ = 1 →
      0 ≤ evalMultiReal step emb prove A H ψ ∧ evalMultiReal step emb prove A H ψ ≤ 1
  | 0, .done _ acc, _, _, hψ => ⟨measureProb_nonneg _ _, (measureProb_le_measureProb_univ _ acc
      ).trans_eq (by rw [measureProb_univ, norm_runStage, hψ, one_pow])⟩
  | _ + 1, .step sA _ _, H, ψ, hψ => by
    have hψ' : ‖runStage step sA H ψ‖ = 1 := (norm_runStage ..).trans hψ
    exact ⟨expect_nonneg fun _ _ => expect_nonneg fun _ _ => (evalMultiReal_Icc _ H _ hψ').1,
      (expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
        (evalMultiReal_Icc _ H _ hψ').2).trans_eq (by simp only [Fintype.expect_const])⟩

private theorem evalMultiReal_lip [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Nonempty Rand] :
    ∀ {k} (A : MultiStageQromAdv ι V W Req Prf k) H {u v : ValueState ι V W},
      ‖u‖ = 1 → ‖v‖ = 1 →
      |evalMultiReal step emb prove A H u - evalMultiReal step emb prove A H v| ≤ ‖u - v‖
  | 0, .done _ acc, _, _, _, hu, hv =>
    (abs_measureProb_sub_le_norm_sub ((norm_runStage ..).trans hu)
      ((norm_runStage ..).trans hv) acc).trans_eq (norm_runStage_sub ..)
  | _ + 1, .step _ _ _, H, _, _, hu, hv =>
    abs_expect_sub_le_of_forall _ _ fun _ => abs_expect_sub_le_of_forall _ _ fun _ =>
      (evalMultiReal_lip _ H ((norm_runStage ..).trans hu)
        ((norm_runStage ..).trans hv)).trans_eq (norm_runStage_sub ..)

private theorem abs_sub_le_one_of_Icc {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩

/-- **Multi-stage QROM salt-hiding bound**: reprogramming oracle `H` to `G s` inside a random
salt fiber `s` changes `evalMultiReal` for any `k`-proof, `Q`-query adversary by at most
`k / |Salt| + 2 * Q / √|Salt|`. -/
theorem evalMultiReal_salt_hiding_le
    [Fintype Salt] [Nonempty Salt] [Fintype Rand]
    (H : ι → α) (G : Salt → ι → α) (hagree : ∀ s i, embSaltOf emb i ≠ some s → G s i = H i) :
    ∀ {k} (A : MultiStageQromAdv ι V W Req Prf k) {Q : ℕ} (_ : MultiStageQueryBounded A Q)
      (ψ : ValueState ι V W) (_ : ‖ψ‖ = 1),
      |(𝔼 s : Salt, evalMultiReal step emb prove A (G s) ψ) -
          evalMultiReal step emb prove A H ψ| ≤
        (k : ℝ) / Fintype.card Salt + 2 * (Q : ℝ) / Real.sqrt (Fintype.card Salt) := by
  intro k A
  induction A with
  | done fA acc =>
    intro Q hQ ψ hψ
    simp only [evalMultiReal, Nat.cast_zero, zero_div, zero_add]
    rw [← Fintype.expect_const (ι := Salt) (measureProb (runStage step fA H ψ) acc)]
    refine (abs_expect_sub_le_expect_abs _ _).trans ((expect_le_expect fun s _ =>
      abs_measureProb_sub_le_norm_sub ((norm_runStage step fA (G s) ψ).trans hψ)
        ((norm_runStage step fA H ψ).trans hψ) acc).trans
      ((expect_norm_runStage_sub_le_of_salt step (embSaltOf emb) fA H G ψ hψ hagree).trans ?_))
    gcongr
    exact hQ
  | @step k sA req next ih =>
    intro Q ⟨hqle, hqn⟩ ψ hψ
    rcases isEmpty_or_nonempty Rand with _ | _
    · simp only [evalMultiReal, Finset.univ_eq_empty, expect_empty, Fintype.expect_const,
        sub_self, abs_zero]
      positivity
    classical
    simp only [evalMultiReal]
    let sp := prove req
    let ψH := runStage step sA H ψ
    have hψH : ‖ψH‖ = 1 := (norm_runStage step sA H ψ).trans hψ
    let ev (K : ι → α) (s' : Salt) (r : Rand) :=
      twoPhaseRealEval emb K s' (sp.q1 r) (sp.mkQ2 r) (fun c1 cs => (sp.out r c1 cs).map (· s'))
    let m1 (s s' : Salt) (r : Rand) := evalMultiReal step emb prove (next (ev (G s) s' r)) (G s) ψH
    let m2 (s s' : Salt) (r : Rand) := evalMultiReal step emb prove (next (ev H s' r)) (G s) ψH
    have hA : |(𝔼 s, 𝔼 s', 𝔼 r, evalMultiReal step emb prove (next (ev (G s) s' r)) (G s)
        (runStage step sA (G s) ψ)) - (𝔼 s, 𝔼 s', 𝔼 r, m1 s s' r)| ≤
        2 * (sA.queries : ℝ) / Real.sqrt (Fintype.card Salt) := by
      refine (abs_expect_sub_le_expect_abs _ _).trans ((expect_le_expect fun s _ => ?_).trans
        (expect_norm_runStage_sub_le_of_salt step (embSaltOf emb) sA H G ψ hψ hagree))
      exact abs_expect_sub_le_of_forall _ _ fun s' => abs_expect_sub_le_of_forall _ _ fun r =>
        evalMultiReal_lip step emb prove _ (G s) ((norm_runStage ..).trans hψ) hψH
    have hB : |(𝔼 s, 𝔼 s', 𝔼 r, m1 s s' r) - (𝔼 s, 𝔼 s', 𝔼 r, m2 s s' r)| ≤
        (1 : ℝ) / Fintype.card Salt := by
      refine abs_expect_swap_le _ _ fun s' => abs_expect_swap_le _ _ fun r =>
        (abs_expect_sub_le_expect_abs _ _).trans ((expect_le_expect fun s _ => ?_).trans
          (by simpa only [List.length_singleton, Nat.cast_one] using expect_salt_mem_le [s']))
      by_cases hs : s = s'
      · subst hs
        simpa only [List.mem_singleton, ↓reduceIte] using abs_sub_le_one_of_Icc
          (evalMultiReal_Icc step emb prove _ (G s) ψH hψH)
          (evalMultiReal_Icc step emb prove _ (G s) ψH hψH)
      · simp only [List.mem_singleton, hs, ↓reduceIte, m1, m2, ev]
        rw [twoPhaseRealEval_congr_of_salt emb s' (fun i hi => hagree s i fun heq =>
          hs (Option.some.inj (hi.symm.trans heq)).symm), sub_self, abs_zero]
    have hC : |(𝔼 s, 𝔼 s', 𝔼 r, m2 s s' r) - (𝔼 s', 𝔼 r,
        evalMultiReal step emb prove (next (ev H s' r)) H ψH)| ≤
        (k : ℝ) / Fintype.card Salt +
          2 * ((Q - sA.queries : ℕ) : ℝ) / Real.sqrt (Fintype.card Salt) := by
      rw [Finset.expect_comm]
      refine abs_expect_sub_le_of_forall _ _ fun s' => ?_
      rw [Finset.expect_comm]
      exact abs_expect_sub_le_of_forall _ _ fun r => ih (ev H s' r) (hqn _) ψH hψH
    refine ((abs_sub_le _ (𝔼 s, 𝔼 s', 𝔼 r, m1 s s' r) _).trans (add_le_add hA
      ((abs_sub_le _ (𝔼 s, 𝔼 s', 𝔼 r, m2 s s' r) _).trans (add_le_add hB hC)))).trans_eq ?_
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hqle]
    ring

variable [DecidableEq ι]

private theorem multi_hop_resample
    [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Nonempty Rand] [Fintype α] [Nonempty α]
    (ePre : List (ι × α)) (used : List Salt)
    (hused : ∀ e ∈ ePre, ∃ u ∈ used, embSaltOf emb e.1 = some u)
    (ψ : (ι → α) → ValueState ι V W) (hψ : ∀ H, ‖ψ H‖ = 1) {k : ℕ}
    (sp : QromTwoPhaseSpec Salt Payload α Prf m Rand)
    (next : Option Prf → MultiStageQromAdv ι V W Req Prf k) :
    |(𝔼 H : ι → α, 𝔼 s : Salt, 𝔼 r : Rand,
        evalMultiReal step emb prove (next (twoPhaseRealEval emb (reprogList H ePre) s
          (sp.q1 r) (sp.mkQ2 r) (fun c1 cs => (sp.out r c1 cs).map (· s))))
          (reprogList H ePre) (ψ H)) -
      (𝔼 H : ι → α, 𝔼 s : Salt, 𝔼 r : Rand, 𝔼 c1 : α, 𝔼 cs : Fin m → α,
        evalMultiReal step emb prove (next ((sp.out r c1 cs).map (· s)))
          (reprogList (reprogList H ePre) (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs))
          (ψ (reprogList H (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs))))| ≤
      (used.length : ℝ) / Fintype.card Salt := by
  classical
  rw [Finset.expect_comm (s := (univ : Finset (ι → α))) (t := (univ : Finset Salt)),
    Finset.expect_comm (s := (univ : Finset (ι → α))) (t := (univ : Finset Salt))]
  refine (abs_expect_sub_le_expect_abs _ _).trans
    ((expect_le_expect fun s _ => ?_).trans (expect_salt_mem_le used))
  refine abs_expect_swap_le _ _ fun r => ?_
  by_cases hs : s ∈ used
  · simp only [hs, ↓reduceIte]
    exact abs_expect_sub_le_of_forall _ _ fun H => abs_sub_le_one_of_Icc
      (evalMultiReal_Icc step emb prove _ _ (ψ H) (hψ H))
      ⟨expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
          (evalMultiReal_Icc step emb prove _ _ _ (hψ _)).1,
        (expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
          (evalMultiReal_Icc step emb prove _ _ _ (hψ _)).2).trans_eq
          (by simp only [Fintype.expect_const])⟩
  · simp only [hs, ↓reduceIte]
    have hfr : ∀ e ∈ ePre, embSaltOf emb e.1 ≠ some s := fun e he heq =>
      let ⟨u, hu, hse⟩ := hused e he
      hs (Option.some.inj (hse.symm.trans heq) ▸ hu)
    rw [twoPhase_expect_resample emb ePre s hfr (sp.q1 r) (sp.mkQ2 r)
      (fun c1 cs => (sp.out r c1 cs).map (· s))
      (fun op K => evalMultiReal step emb prove (next op) (reprogList K ePre) (ψ K))]
    have hcm : ∀ c1 cs (H : ι → α),
        reprogList (reprogList H (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs)) ePre =
        reprogList (reprogList H ePre) (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs) :=
      fun c1 cs H => reprogList_comm_of_disjoint H _ ePre fun e₁ he₁ e₂ he₂ heq =>
        hfr e₂ he₂ (heq ▸ twoPhaseEntries_salt emb s _ _ c1 cs he₁)
    simp_rw [hcm, Finset.expect_comm (s := (univ : Finset (Fin m → α)))
      (t := (univ : Finset (ι → α)))]
    rw [Finset.expect_comm (s := (univ : Finset α)) (t := (univ : Finset (ι → α))),
      sub_self, abs_zero]

private theorem multi_hop_shift_and_erase
    [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Nonempty Rand] [Fintype α] [Nonempty α]
    (ePre : List (ι × α)) (ψ : (ι → α) → ValueState ι V W) (Qpre : ℕ)
    (hψ : ∀ H, ‖ψ H‖ = 1)
    (hlip : ∀ (H : ι → α) (G : Salt → ι → α),
      (∀ s i, embSaltOf emb i ≠ some s → G s i = H i) →
      (𝔼 s : Salt, ‖ψ (G s) - ψ H‖) ≤ 2 * (Qpre : ℝ) / Real.sqrt (Fintype.card Salt))
    {k Qpost : ℕ} (sp : QromTwoPhaseSpec Salt Payload α Prf m Rand)
    (next : Option Prf → MultiStageQromAdv ι V W Req Prf k)
    (hQpost : ∀ op, MultiStageQueryBounded (next op) Qpost) :
    |(𝔼 H : ι → α, 𝔼 s : Salt, 𝔼 r : Rand, 𝔼 c1 : α, 𝔼 cs : Fin m → α,
        evalMultiReal step emb prove (next ((sp.out r c1 cs).map (· s)))
          (reprogList (reprogList H ePre) (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs))
          (ψ (reprogList H (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs)))) -
      (𝔼 H : ι → α, 𝔼 s : Salt, 𝔼 r : Rand, 𝔼 c1 : α, 𝔼 cs : Fin m → α,
        match sp.out r c1 cs with
        | some mkP => evalMultiReal step emb prove (next (some (mkP s)))
            (reprogList (reprogList H ePre) (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs))
            (ψ H)
        | none => evalMultiReal step emb prove (next none) (reprogList H ePre) (ψ H))| ≤
      (k : ℝ) / Fintype.card Salt +
        2 * ((Qpre + Qpost : ℕ) : ℝ) / Real.sqrt (Fintype.card Salt) := by
  let ent s r c1 cs := twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs
  refine abs_expect_sub_le_of_forall _ _ fun H => abs_expect_swap_le _ _ fun r =>
    abs_expect_swap_le _ _ fun c1 => abs_expect_swap_le _ _ fun cs => ?_
  have hagr : ∀ (K : ι → α) s i, embSaltOf emb i ≠ some s →
      reprogList K (ent s r c1 cs) i = K i := fun K s _ hne =>
    reprogList_of_not_mem K _ fun e he heq => hne (heq ▸ twoPhaseEntries_salt emb s _ _ c1 cs he)
  let mid (s : Salt) := evalMultiReal step emb prove (next ((sp.out r c1 cs).map (· s)))
    (reprogList (reprogList H ePre) (ent s r c1 cs)) (ψ H)
  have hsh : |(𝔼 s, evalMultiReal step emb prove (next ((sp.out r c1 cs).map (· s)))
        (reprogList (reprogList H ePre) (ent s r c1 cs)) (ψ (reprogList H (ent s r c1 cs)))) -
        (𝔼 s, mid s)| ≤ 2 * (Qpre : ℝ) / Real.sqrt (Fintype.card Salt) :=
    (abs_expect_sub_le_expect_abs _ _).trans ((expect_le_expect fun s _ =>
      evalMultiReal_lip step emb prove _ _ (hψ _) (hψ _)).trans (hlip H _ (hagr H)))
  refine ((abs_sub_le _ (𝔼 s, mid s) _).trans (add_le_add hsh
    (show _ ≤ (k : ℝ) / Fintype.card Salt + 2 * (Qpost : ℝ) / Real.sqrt (Fintype.card Salt) from
      ?_))).trans_eq (by rw [Nat.cast_add, mul_add, add_div]; ring)
  cases ho : sp.out r c1 cs with
  | some _ =>
    simp only [mid, ent, ho, Option.map_some, sub_self, abs_zero]
    positivity
  | none =>
    simp only [mid, ho, Option.map_none, Fintype.expect_const]
    exact evalMultiReal_salt_hiding_le step emb prove (reprogList H ePre) _ (hagr _)
      (next none) (hQpost none) (ψ H) (hψ H)

private theorem qrom_multiProof_aux
    [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Nonempty Rand] [Fintype α] [Nonempty α] :
    ∀ {k Q Qpre : ℕ} (A : MultiStageQromAdv ι V W Req Prf k) (_ : MultiStageQueryBounded A Q)
      (ψ : (ι → α) → ValueState ι V W) (_ : ∀ H, ‖ψ H‖ = 1)
      (_ : ∀ (H : ι → α) (G : Salt → ι → α),
        (∀ s i, embSaltOf emb i ≠ some s → G s i = H i) →
        (𝔼 s : Salt, ‖ψ (G s) - ψ H‖) ≤ 2 * (Qpre : ℝ) / Real.sqrt (Fintype.card Salt))
      (ePre : List (ι × α)) (used : List Salt)
      (_ : ∀ e ∈ ePre, ∃ u ∈ used, embSaltOf emb e.1 = some u),
      |(𝔼 H : ι → α, evalMultiReal step emb prove A (reprogList H ePre) (ψ H)) -
        (𝔼 H : ι → α, evalMultiErase step emb prove A (reprogList H ePre) (ψ H))| ≤
        (k : ℝ) * (((used.length + k - 1 : ℕ) : ℝ) / Fintype.card Salt +
          2 * ((Qpre + Q : ℕ) : ℝ) / Real.sqrt (Fintype.card Salt))
  | 0, _, _, .done _ _, _, _, _, _, _, _, _ => by
    simp only [evalMultiReal, evalMultiErase, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_rfl]
  | k + 1, Q, Qpre, .step sA req next, ⟨hqle, hqn⟩, ψ, hψ, hlip, ePre, used, hused => by
    let ψ' (H : ι → α) := runStage step sA (reprogList H ePre) (ψ H)
    have hψ' (H : ι → α) : ‖ψ' H‖ = 1 := (norm_runStage step sA _ (ψ H)).trans (hψ H)
    have hlip' (H : ι → α) (G : Salt → ι → α)
        (hagr : ∀ s i, embSaltOf emb i ≠ some s → G s i = H i) :
        (𝔼 s : Salt, ‖ψ' (G s) - ψ' H‖) ≤
          2 * ((Qpre + sA.queries : ℕ) : ℝ) / Real.sqrt (Fintype.card Salt) := by
      refine (expect_le_expect fun s _ => (norm_sub_le_norm_sub_add_norm_sub _
        (runStage step sA (reprogList (G s) ePre) (ψ H)) _).trans_eq
        (by rw [norm_runStage_sub])).trans ?_
      rw [Finset.expect_add_distrib]
      exact (add_le_add (hlip H G hagr)
        (expect_norm_runStage_sub_le_of_salt step (embSaltOf emb) sA (reprogList H ePre)
          (fun s => reprogList (G s) ePre) (ψ H) (hψ H)
          fun s i hi => reprogList_congr_at ePre (hagr s i hi))).trans_eq
        (by rw [Nat.cast_add, mul_add, add_div])
    let sp := prove req
    simp only [evalMultiReal, evalMultiErase]
    have h1 := multi_hop_resample step emb prove ePre used hused ψ' hψ' sp next
    have h2 := multi_hop_shift_and_erase step emb prove ePre ψ' (Qpre + sA.queries) hψ' hlip'
      sp next hqn
    have hq : Qpre + sA.queries + (Q - sA.queries) = Qpre + Q := by omega
    have hlen : used.length + 1 + k - 1 = used.length + k := by omega
    rw [hq] at h2
    rw [show used.length + (k + 1) - 1 = used.length + k by omega]
    refine ((abs_sub_le _ _ _).trans (add_le_add h1
      ((abs_sub_le _ _ _).trans (add_le_add h2
        (show _ ≤ (k : ℝ) * (((used.length + k : ℕ) : ℝ) / Fintype.card Salt +
          2 * ((Qpre + Q : ℕ) : ℝ) / Real.sqrt (Fintype.card Salt)) from ?_))))).trans_eq
      (by push_cast; rw [add_div (used.length : ℝ) (k : ℝ)]; ring)
    refine abs_expect_swap_le _ _ fun s => abs_expect_swap_le _ _ fun r =>
      abs_expect_swap_le _ _ fun c1 => abs_expect_swap_le _ _ fun cs => ?_
    cases sp.out r c1 cs with
    | none =>
      simpa only [List.length_cons, hlen, hq] using
        qrom_multiProof_aux (next none) (hqn none) ψ' hψ' hlip' ePre (s :: used)
          fun e he => let ⟨u, hu, hs⟩ := hused e he; ⟨u, List.mem_cons_of_mem _ hu, hs⟩
    | some mkP =>
      simp_rw [← reprogList_append]
      simpa only [List.length_cons, hlen, hq] using
        qrom_multiProof_aux (next (some (mkP s))) (hqn _) ψ' hψ' hlip'
          (twoPhaseEntries emb s (sp.q1 r) (sp.mkQ2 r) c1 cs ++ ePre) (s :: used) fun e he =>
            (List.mem_append.mp he).elim
              (fun hl => ⟨s, List.mem_cons_self, twoPhaseEntries_salt emb s _ _ c1 cs hl⟩)
              (fun hr => let ⟨u, hu, hs⟩ := hused e hr; ⟨u, List.mem_cons_of_mem _ hu, hs⟩)

/-- **Sequential `Qp`-proof adaptive QROM Fiat–Shamir reprogramming theorem** (with abort erasure
and zero `m`-blowup): for any `Qp`-proof coherent quantum adversary making at most `Qro` total
superposition queries across all `Qp + 1` stages,
`|Pr[evalMultiReal] - Pr[evalMultiErase]| ≤ Qp * (Qp - 1) / |Salt| + 2 * Qp * Qro / √|Salt|`. -/
theorem qrom_multiProof_fs_reprog_le
    [Fintype Salt] [Nonempty Salt] [Fintype Rand] [Fintype α]
    {Qp Qro : ℕ} (A : MultiStageQromAdv ι V W Req Prf Qp) (hQ : MultiStageQueryBounded A Qro)
    (ψ₀ : ValueState ι V W) (hψ₀ : ‖ψ₀‖ = 1) :
    |(𝔼 H : ι → α, evalMultiReal step emb prove A H ψ₀) -
      (𝔼 H : ι → α, evalMultiErase step emb prove A H ψ₀)| ≤
      (Qp : ℝ) * ((Qp - 1 : ℕ) : ℝ) / Fintype.card Salt +
        2 * (Qp : ℝ) * (Qro : ℝ) / Real.sqrt (Fintype.card Salt) := by
  cases A with
  | done _ _ =>
    simp only [evalMultiReal, evalMultiErase, sub_self, abs_zero]
    positivity
  | step sA req next =>
    rcases isEmpty_or_nonempty Rand with _ | _
    · simp only [evalMultiReal, evalMultiErase, Finset.univ_eq_empty, expect_empty,
        Fintype.expect_const, sub_self, abs_zero]
      positivity
    rcases isEmpty_or_nonempty α with hα | _
    · have hne : Nonempty (ι × V × W) := by
        by_contra h
        have : IsEmpty (ι × V × W) := not_nonempty_iff.mp h
        have : ψ₀ = 0 := Subsingleton.elim _ _
        simp only [this, norm_zero, zero_ne_one] at hψ₀
      have : IsEmpty (ι → α) := ⟨fun f => hα.false (f hne.some.1)⟩
      simp only [Finset.univ_eq_empty, expect_empty, sub_self, abs_zero]
      positivity
    have h := qrom_multiProof_aux step emb prove (Qpre := 0) (MultiStageQromAdv.step sA req next) hQ
      (fun _ => ψ₀) (fun _ => hψ₀)
      (fun _ _ _ => by simp only [sub_self, norm_zero, Fintype.expect_const]; positivity)
      [] [] (fun _ h => by cases h)
    simp only [reprogList, List.length_nil, Nat.zero_add] at h
    exact h.trans_eq (by ring)

end MultiProof

/-! ### Concrete Non-Vacuity Witnesses (`0 < LHS ≤ RHS < 1`) -/

section NonVacuity

private noncomputable def boolXorStep :
    Bool → (EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool) :=
  permStep fun b =>
    { toFun := fun v => xor v b, invFun := fun v => xor v b
      left_inv := fun v => by cases b <;> cases v <;> rfl
      right_inv := fun v => by cases b <;> cases v <;> rfl }

private theorem oneQuery_xor_measureProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : ι) (G : ι → Bool) :
    measureProb (runStage boolXorStep
        ({ queries := 1, init := ket (x₀, false, ()), unitary := fun _ => LinearIsometry.id } :
          QuantumOracleAlg ι Bool Unit) G (ket (x₀, false, ()))) {(x₀, true, ())} =
      if G x₀ = true then (1 : ℝ) else 0 := by
  rw [measureProb, sum_singleton]
  change ‖(valueOracle boolXorStep G (ket (x₀, false, ()))).ofLp (x₀, true, ())‖ ^ 2 = _
  rw [valueOracle_apply, boolXorStep, permStep_apply, ket_apply]
  cases G x₀ <;> simp

-- Two-stage salted adaptive QROM witness (`saltBits = 4`, `q₁ = 1`):
-- `0 < 1/16 = LHS ≤ RHS = 1/2 < 1`.
private example :
    ∃ (A₁ : QuantumOracleAlg (BitString 4) Bool Unit)
      (A₂ : Unit → QuantumOracleAlg (BitString 4) Bool Unit)
      (acc : Unit → Finset (BitString 4 × Bool × Unit))
      (H : BitString 4 → Bool) (H' : BitString 4 → BitString 4 → Bool),
      A₁.queries = 1 ∧ ‖A₁.init‖ = 1 ∧
        (∀ s i, some i ≠ some s → H' s i = H i) ∧
        let lhs := |(𝔼 s : BitString 4,
            measureProb (runStage boolXorStep (A₂ ()) (H' s) (A₁.run boolXorStep H)) (acc ())) -
          (𝔼 s : BitString 4,
            measureProb (runStage boolXorStep (A₂ ()) (H' s)
              (A₁.run boolXorStep (H' s))) (acc ()))|
        let rhs := 2 * (A₁.queries : ℝ) / Real.sqrt ((2 : ℝ) ^ (4 : ℕ))
        lhs = (1 : ℝ) / 16 ∧ rhs = (1 : ℝ) / 2 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  let x₀ : BitString 4 := fun _ => false
  let A₁ : QuantumOracleAlg (BitString 4) Bool Unit :=
    { queries := 1, init := ket (x₀, false, ()), unitary := fun _ => LinearIsometry.id }
  let A₂ : Unit → QuantumOracleAlg (BitString 4) Bool Unit := fun _ =>
    { queries := 0, init := ket (x₀, false, ()), unitary := fun _ => LinearIsometry.id }
  let acc : Unit → Finset (BitString 4 × Bool × Unit) := fun _ => {(x₀, true, ())}
  let H : BitString 4 → Bool := fun _ => false
  let H' : BitString 4 → BitString 4 → Bool := fun s i => decide (i = s)
  have hagree : ∀ s i, some i ≠ some s → H' s i = H i := fun s i hne => by
    simp only [H', H, decide_eq_false_iff_not]
    exact fun h => hne (congrArg some h)
  have hrun0 (K : BitString 4 → Bool) (ψ : ValueState (BitString 4) Bool Unit) :
      runStage boolXorStep (A₂ ()) K ψ = ψ := rfl
  have hL : (𝔼 s : BitString 4,
      measureProb (runStage boolXorStep (A₂ ()) (H' s) (A₁.run boolXorStep H)) (acc ())) = 0 := by
    simp_rw [hrun0]
    have h0 : measureProb (A₁.run boolXorStep H) (acc ()) = 0 := by
      change measureProb (runStage boolXorStep A₁ H (ket (x₀, false, ()))) {(x₀, true, ())} = 0
      simpa only [H, Bool.false_eq_true, ↓reduceIte] using oneQuery_xor_measureProb x₀ H
    simp only [h0, Fintype.expect_const]
  have hR : (𝔼 s : BitString 4,
      measureProb (runStage boolXorStep (A₂ ()) (H' s) (A₁.run boolXorStep (H' s))) (acc ())) =
      (1 : ℝ) / 16 := by
    simp_rw [hrun0]
    rw [Fintype.expect_eq_sum_div_card, BitString.card]
    rw [sum_eq_single x₀
      (fun s _ hs => by
        rw [← runStage_init, oneQuery_xor_measureProb x₀ (H' s)]
        simp only [H', decide_eq_true_eq, Ne.symm hs, ↓reduceIte])
      (fun h => absurd (mem_univ x₀) h)]
    rw [← runStage_init, oneQuery_xor_measureProb x₀ (H' x₀)]
    simp only [H', decide_true, ↓reduceIte]
    norm_num
  have hbound := qrom_twoStage_salted_reprog_le boolXorStep some A₁ (norm_ket _) A₂ acc H
    (fun _ => ()) H' hagree
  have hlhs : |(𝔼 s : BitString 4,
      measureProb (runStage boolXorStep (A₂ ()) (H' s) (A₁.run boolXorStep H)) (acc ())) -
    (𝔼 s : BitString 4,
      measureProb (runStage boolXorStep (A₂ ()) (H' s) (A₁.run boolXorStep (H' s))) (acc ()))| =
      (1 : ℝ) / 16 := by
    rw [hL, hR]
    norm_num
  have hrhs : 2 * (A₁.queries : ℝ) / Real.sqrt ((2 : ℝ) ^ (4 : ℕ)) = (1 : ℝ) / 2 := by
    dsimp only [A₁]
    rw [show ((2 : ℝ) ^ (4 : ℕ)) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨A₁, A₂, acc, H, H', rfl, norm_ket _, hagree, hlhs, hrhs, hlhs ▸ by norm_num,
    hbound, hrhs ▸ by norm_num⟩

private theorem expect_bool_pair_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    (𝔼 H : ι → Bool, if H x = true ∧ H y = true then (1 : ℝ) else 0) =
      if x = y then (1 : ℝ) / 2 else (1 : ℝ) / 4 := by
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
      ← Fintype.expect_expect_update (fun H : ι → Bool =>
        if H x = true ∧ H x = true then (1 : ℝ) else 0) x]
    simp only [Function.update_self, and_self, Fintype.expect_bool, Fintype.expect_const]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hxy),
      Fintype.expect_apply_pair (fun a b => if a = true ∧ b = true then (1 : ℝ) else 0) hxy]
    simp only [Fintype.expect_bool]
    norm_num

-- Multi-proof adaptive QROM FS witness (`Qp = 2`, `Qro = 1`, `|Salt| = 64`):
-- `0 < 1/256 = LHS ≤ RHS = 17/32 < 1`.
private example :
    let ι := FinMRQuery (Fin 64) Unit 1
    let emb : ι ↪ ι := Function.Embedding.refl ι
    let prove : Unit → QromTwoPhaseSpec (Fin 64) Unit Bool Bool 0 Unit := fun _ =>
      { q1 := fun _ => (), mkQ2 := fun _ _ k => k.elim0, out := fun _ c1 _ => some (fun _ => c1) }
    ∃ (A : MultiStageQromAdv ι Bool Unit Unit Bool 2) (ψ₀ : ValueState ι Bool Unit),
      MultiStageQueryBounded A 1 ∧ ‖ψ₀‖ = 1 ∧
        let lhs := |(𝔼 H : ι → Bool, evalMultiReal boolXorStep emb prove A H ψ₀) -
          (𝔼 H : ι → Bool, evalMultiErase boolXorStep emb prove A H ψ₀)|
        let rhs := (2 : ℝ) * ((2 - 1 : ℕ) : ℝ) / Fintype.card (Fin 64) +
          2 * (2 : ℝ) * (1 : ℝ) / Real.sqrt (Fintype.card (Fin 64))
        lhs = (1 : ℝ) / 256 ∧ rhs = (17 : ℝ) / 32 ∧ 0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  let ι := FinMRQuery (Fin 64) Unit 1
  let emb : ι ↪ ι := Function.Embedding.refl ι
  let prove : Unit → QromTwoPhaseSpec (Fin 64) Unit Bool Bool 0 Unit := fun _ =>
    { q1 := fun _ => (), mkQ2 := fun _ _ k => k.elim0, out := fun _ c1 _ => some (fun _ => c1) }
  let x₀ : ι := ⟨0, 0, ()⟩
  let ψ₀ : ValueState ι Bool Unit := ket (x₀, false, ())
  let sA₀ : QuantumOracleAlg ι Bool Unit := ⟨1, ψ₀, fun _ => LinearIsometry.id⟩
  let idAlg : QuantumOracleAlg ι Bool Unit := ⟨0, ψ₀, fun _ => LinearIsometry.id⟩
  let A : MultiStageQromAdv ι Bool Unit Unit Bool 2 :=
    .step sA₀ () fun op₁ => .step idAlg () fun _ =>
      .done idAlg (if op₁ = some true then {(x₀, true, ())} else ∅)
  have hQ : MultiStageQueryBounded A 1 := ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩⟩
  have hid (K : ι → Bool) (ψ : ValueState ι Bool Unit) : runStage boolXorStep idAlg K ψ = ψ := rfl
  have hpt (H : ι → Bool) (b : Bool) :
      measureProb (runStage boolXorStep sA₀ H ψ₀) (if b = true then {(x₀, true, ())} else ∅) =
        if b = true ∧ H x₀ = true then (1 : ℝ) else 0 := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and, measureProb, sum_empty]
    · simpa only [↓reduceIte, true_and] using oneQuery_xor_measureProb x₀ H
  have hreal : (𝔼 H : ι → Bool, evalMultiReal boolXorStep emb prove A H ψ₀) = (65 : ℝ) / 256 := by
    have hsimp (H : ι → Bool) : evalMultiReal boolXorStep emb prove A H ψ₀ =
        𝔼 s : Fin 64, if H ⟨s, 0, ()⟩ = true ∧ H x₀ = true then (1 : ℝ) else 0 := by
      simp only [evalMultiReal, A, prove, twoPhaseRealEval, emb, Fin.last_zero,
        Option.map_some, Option.some.injEq, Fintype.expect_unique, hid]
      exact Finset.expect_congr rfl fun s _ => by rw [Fintype.expect_const]; exact hpt H _
    simp_rw [hsimp]
    rw [Finset.expect_comm]
    simp_rw [expect_bool_pair_eq]
    rw [Fintype.expect_eq_sum_div_card, ← Finset.add_sum_erase _ _ (mem_univ (0 : Fin 64)),
      ite_eq_left_iff.mpr (fun h => absurd rfl h),
      sum_congr rfl (fun s hs => ite_eq_right_iff.mpr (fun h =>
        absurd (congrArg FinMRQuery.salt h) (mem_erase.mp hs).1)),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    norm_num
  have herase : (𝔼 H : ι → Bool, evalMultiErase boolXorStep emb prove A H ψ₀) = (1 : ℝ) / 4 := by
    have hsimp (H : ι → Bool) : evalMultiErase boolXorStep emb prove A H ψ₀ =
        𝔼 c1 : Bool, if c1 = true ∧ H x₀ = true then (1 : ℝ) else 0 := by
      simp only [evalMultiErase, A, prove, Fintype.expect_unique, Option.some.injEq, hid,
        Fintype.expect_const]
      exact Finset.expect_congr rfl fun c1 _ => hpt H c1
    simp_rw [hsimp]
    rw [Finset.expect_comm, Fintype.expect_bool]
    have hbit : (𝔼 H : ι → Bool, if H x₀ = true then (1 : ℝ) else 0) = (1 : ℝ) / 2 := by
      simpa only [and_self, ↓reduceIte] using expect_bool_pair_eq x₀ x₀
    simp only [true_and, Bool.false_eq_true, false_and, ↓reduceIte, Fintype.expect_const, hbit]
    norm_num
  have hrhs : (2 : ℝ) * ((2 - 1 : ℕ) : ℝ) / Fintype.card (Fin 64) +
      2 * (2 : ℝ) * (1 : ℝ) / Real.sqrt (Fintype.card (Fin 64)) = (17 : ℝ) / 32 := by
    rw [Fintype.card_fin, Nat.cast_ofNat, show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨A, ψ₀, hQ, norm_ket _, ?_, hrhs, ?_, ?_, hrhs ▸ by norm_num⟩
  · rw [hreal, herase]; norm_num
  · rw [hreal, herase]; norm_num
  · simpa only [Nat.cast_ofNat, Nat.cast_one] using
      qrom_multiProof_fs_reprog_le boolXorStep emb prove A hQ ψ₀ (norm_ket _)

end NonVacuity

end Cslib.Crypto.QROM
