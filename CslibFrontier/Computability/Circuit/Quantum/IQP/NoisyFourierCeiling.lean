/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.NoisyCircuit
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePart
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Data.Finset.Expect
public import CslibFrontier.Probability.PMF.Simplex
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walsh–Fourier damping and low-degree classical ceilings for noisy IQP circuits

Under independent single-qubit depolarizing noise of rate `γ ∈ [0, 1]` before computational-basis
readout (`depolLayerDensity (3 * γ / 4)` in `Cslib.Quantum.NoisyCircuit`), the computational-basis
diagonal evolves by the Boolean noise operator `Cslib.BitString.noiseOp (1 - γ)`
(`depolLayerDensity_diagProb_eq_noiseOp`), so high-weight Fourier modes decay exponentially in their
size `#S`:

`fourierCoeff p̃ S = (1 - γ) ^ #S · fourierCoeff p S`.

Truncating the Fourier expansion at degree `k` (`Cslib.BitString.lowDegreePart k`, supported on
the `∑_{j = 0}^k C(n, j)` subsets of size at most `k`, cf. `Cslib.BitString.card_filter_weight_le`)
incurs an `ℓ₂` tail bounded via Parseval (`Cslib.BitString.expect_sq_eq_sum_fourierCoeff_sq`) by
`(1 - γ) ^ (2 * (k + 1))` times the ideal second moment (`noiseOp_lowDegree_l2_tail_le`), and an
`ℓ₁` error bounded by `√B · (1 - γ) ^ (k + 1)` whenever the ideal distribution satisfies the
collision-probability bound `∑_x p(x)² ≤ B · 2⁻ⁿ` (`noiseOp_lowDegree_l1_le`). Projecting the
unit-sum low-degree truncation onto the probability simplex via `Cslib.Probability.PMF.projectToPMF`
incurs zero factor-of-2 loss (`Cslib.Probability.PMF.dist_projectToPMF_le_half_of_sum_eq_one`),
yielding genuine `PMF (BitString n)` statistical distance and `Cslib.Probability.CloseTo` ceilings
at degree `k ≥ ln(1 / ε) / γ` in the anti-concentrated regime `B ≤ 4`
([BremnerMontanaroShepherd2017]).

## Main definitions

* `Cslib.Quantum.IQP.diagProb`, `Cslib.Quantum.IQP.idealOutputProb`,
  `Cslib.Quantum.IQP.noisyReadoutProb`, `Cslib.Quantum.IQP.fullNoisyOutputProb`:
  computational-basis diagonal probabilities of density matrices, ideal circuit output
  probabilities, single-layer depolarized readout probabilities, and all-layer noisy circuit
  output probabilities from `Cslib.Quantum.NoisyCircuit`.
* `Cslib.Quantum.IQP.noisyReadoutPMF`, `Cslib.Quantum.IQP.fullNoisyOutputPMF`:
  the noisy circuit output `PMF`s constructed via `Cslib.Probability.PMF.ofRealWeights`.

## Main results

* `Cslib.Quantum.IQP.depolLayerDensity_one_eq_standard`,
  `Cslib.Quantum.IQP.depolLayerDensity_diagProb_eq_noiseOp`,
  `Cslib.Quantum.IQP.depolLayerDensity_fourierCoeff_eq_damped`,
  `Cslib.Quantum.IQP.noisyIQP_fourierCoeff_eq_damped`,
  `Cslib.Quantum.IQP.noisyCircuit_fourierCoeff_eq_damped`:
  exact single-qubit depolarizing equivalence, `Cslib.BitString.noiseOp (1 - γ)` diagonal
  evolution, and Fourier damping `(1 - γ) ^ #S` for canonical `depolLayerDensity (3 * γ / 4)` and
  full all-layer `noisyMeasureProb`.
* `Cslib.Quantum.IQP.noiseOp_lowDegree_l2_tail_le`,
  `Cslib.Quantum.IQP.noiseOp_lowDegree_l1_le`:
  general `ℓ₂` and `ℓ₁` degree-`k` truncation bounds for `Cslib.BitString.noiseOp (1 - γ)`
  ([BremnerMontanaroShepherd2017]; [ODonnell2014], Chapters 1–2).
* `Cslib.Quantum.IQP.noisyIQP_lowDegree_pmf_dist_le`,
  `Cslib.Quantum.IQP.noisyIQP_lowDegree_pmf_closeTo`,
  `Cslib.Quantum.IQP.noisyIQP_ensemble_lowDegree_pmf_dist_le`,
  `Cslib.Quantum.IQP.noisyIQP_ensemble_lowDegree_pmf_dist_le_eps`,
  `Cslib.Quantum.IQP.noisyCircuit_lowDegree_pmf_closeTo`:
  single-circuit, ensemble-averaged, and full all-layer genuine `PMF` low-degree truncation
  ceilings ([BremnerMontanaroShepherd2017]).

## Scope

* This module formalizes the analytic Walsh–Fourier damping and statistical-distance approximation
  bounds paired with the low-degree Fourier support cardinality
  `Cslib.BitString.card_filter_weight_le`; algorithmic realization by a concrete classical Turing
  machine sampler is outside the scope of this file.
* The all-layer bound `noisyCircuit_lowDegree_pmf_closeTo` is parameterized directly by the
  pre-readout `noisyCircuitBodyDensity` collision probability, keeping it valid for arbitrary
  layered circuits without assuming noise monotonicity through intermediate gates.

## References

* [M. J. Bremner, A. Montanaro, D. J. Shepherd, *Average-case complexity versus approximate
  simulation of commuting quantum computations*][BremnerMontanaroShepherd2016]
* [M. J. Bremner, A. Montanaro, D. J. Shepherd, *Achieving quantum supremacy with sparse and
  noisy commuting quantum computations*][BremnerMontanaroShepherd2017]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Chapters 1–2
-/

public section

namespace Cslib.Quantum.IQP

open Matrix Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### Section 1: Canonical `NoisyCircuit` depolarizing bridge to `Cslib.BitString.noiseOp` -/

/-- Computational-basis diagonal probability `(ρ x x).re` of a density matrix `ρ`. -/
@[expose] def diagProb {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x : BitString n) : ℝ :=
  (ρ x x).re

/-- Ideal computational-basis output probability `|⟨x|C|0ⁿ⟩|²` of a quantum circuit `C`. -/
@[expose] noncomputable def idealOutputProb {n : ℕ} (C : Circuit n) (x : BitString n) : ℝ :=
  measureProb (Circuit.run C (fun _ => false)) {x}

/-- Output probability of `C` on `|0ⁿ⟩` after one layer of independent single-qubit depolarizing
noise at rate `γ` (implemented via canonical `depolLayerDensity (3 * γ / 4)`). -/
@[expose] noncomputable def noisyReadoutProb {n : ℕ} (C : Circuit n) (γ : ℝ)
    (x : BitString n) : ℝ :=
  (depolLayerDensity (3 * γ / 4) (pureState (Circuit.run C (fun _ => false))) x x).re

/-- Output probability of a full all-layer noisy layered circuit `L` on initial state `ψ` at
single-qubit depolarizing rate `γ` (canonical `noisyMeasureProb L ψ (3 * γ / 4)`). -/
@[expose] noncomputable def fullNoisyOutputProb {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (γ : ℝ) (x : BitString n) : ℝ :=
  noisyMeasureProb L ψ (3 * γ / 4) {x}

private theorem pauliLayer_conj_diag {n : ℕ} (p : Fin n → PauliError)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y : BitString n) :
    ((Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
      (Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) y y =
      ρ (y + fun q => (p q).x) (y + fun q => (p q).x) := by
  let U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Circuit.matrix (pauliLayer p)
  let z₀ : BitString n := y + fun q => (p q).x
  have hU_entry : ∀ a : BitString n,
      U y a = if a = z₀ then
          ∏ q : Fin n, (if (p q).z && a q then (-1 : ℂ) else 1)
        else 0 := by
    intro a
    change (Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y a = _
    rw [pauliLayer_matrix_apply]
    have hiff : (y = fun q => a q ^^ (p q).x) ↔ a = z₀ := by
      constructor
      · intro h
        funext q
        have hq := congrFun h q
        change a q = (y q ^^ (p q).x)
        rw [hq]
        cases a q <;> cases (p q).x <;> rfl
      · intro h
        funext q
        have hq := congrFun h q
        change a q = (y q ^^ (p q).x) at hq
        rw [hq]
        cases y q <;> cases (p q).x <;> rfl
    exact if_congr hiff rfl rfl
  have hphase :
      (∏ q : Fin n, (if (p q).z && z₀ q then (-1 : ℂ) else 1)) *
        star (∏ q : Fin n, (if (p q).z && z₀ q then (-1 : ℂ) else 1)) = 1 := by
    rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q _ => ?_
    cases (p q).z && z₀ q <;> simp only [Bool.false_eq_true, ↓reduceIte, star_one, mul_one,
      star_neg, mul_neg, neg_neg]
  change (U * ρ * Uᴴ) y y = ρ z₀ z₀
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single z₀]
  · rw [Finset.sum_eq_single z₀]
    · rw [hU_entry z₀, ite_eq_left rfl]
      calc (∏ q : Fin n, if (p q).z && z₀ q then (-1 : ℂ) else 1) * ρ z₀ z₀ *
            star (∏ q : Fin n, if (p q).z && z₀ q then (-1 : ℂ) else 1)
          = ((∏ q : Fin n, if (p q).z && z₀ q then (-1 : ℂ) else 1) *
              star (∏ q : Fin n, if (p q).z && z₀ q then (-1 : ℂ) else 1)) * ρ z₀ z₀ := by ring
        _ = ρ z₀ z₀ := by rw [hphase, one_mul]
    · intro a _ ha
      rw [hU_entry a, ite_eq_right ha, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ z₀) h
  · intro b _ hb
    rw [hU_entry b, ite_eq_right hb, star_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ z₀) h

private theorem sum_depolWeight_snd (γ : ℝ) (bx : Bool) :
    ∑ bz : Bool, depolWeight (3 * γ / 4) ⟨bx, bz⟩ = if bx then γ / 2 else 1 - γ / 2 := by
  rw [Fintype.sum_bool]
  cases bx <;>
    simp only [depolWeight, PauliError.mk.injEq, Bool.true_eq_false, Bool.false_eq_true,
      and_false, false_and, and_self, ↓reduceIte] <;>
    ring

/-- **Exact `Cslib.BitString.noiseOp` bridge for `depolLayerDensity (3 * γ / 4)`**:
setting `lam = 3 * γ / 4` implements the standard single-qubit depolarizing channel
`ρ ↦ (1 - γ) ρ + γ (I / 2)`, whose computational-basis diagonal evolves by the canonical Boolean
noise operator `Cslib.BitString.noiseOp (1 - γ)`. -/
theorem depolLayerDensity_diagProb_eq_noiseOp {n : ℕ} (γ : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    diagProb (depolLayerDensity (3 * γ / 4) ρ) =
      BitString.noiseOp (1 - γ) (diagProb ρ) := by
  funext y
  rw [diagProb, BitString.noiseOp, BitString.bernoulliAverage,
    show (1 - (1 - γ)) / 2 = γ / 2 by ring]
  unfold depolLayerDensity
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hdiag : ∀ p : Fin n → PauliError,
      (((Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
          (Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) y y).re =
        diagProb ρ (y + fun q => (p q).x) := fun p =>
    congrArg Complex.re (pauliLayer_conj_diag p ρ y)
  simp_rw [hdiag]
  let eqv : (BitString n × BitString n) ≃ (Fin n → PauliError) :=
    { toFun := fun ez q => ⟨ez.1 q, ez.2 q⟩
      invFun := fun p => (fun q => (p q).x, fun q => (p q).z)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl rfl
      right_inv := fun _ => funext fun _ => rfl }
  rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [eqv, Equiv.coe_fn_mk, ← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum (fun (q : Fin n) (bz : Bool) => depolWeight (3 * γ / 4) ⟨e q, bz⟩)]
  exact Finset.prod_congr rfl fun q _ => sum_depolWeight_snd γ (e q)

/-- **Exact single-qubit depolarizing channel identity**: on a single qubit (`n = 1`), setting
`lam = 3 * γ / 4` in `depolLayerDensity` yields the standard depolarizing channel
`ρ ↦ (1 - γ) ρ + (γ / 2) (tr ρ) I` (hence `(1 - γ) ρ + γ (I / 2)` on density matrices). -/
theorem depolLayerDensity_one_eq_standard (γ : ℝ)
    (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    depolLayerDensity (3 * γ / 4) ρ =
      ((1 - γ : ℝ) : ℂ) • ρ +
        ((γ / 2 : ℝ) : ℂ) • (ρ.trace • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) := by
  ext y z
  unfold depolLayerDensity
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  let eqv : (Bool × Bool) ≃ (Fin 1 → PauliError) :=
    { toFun := fun e _ => ⟨e.1, e.2⟩
      invFun := fun p => ((p 0).x, (p 0).z)
      left_inv := fun _ => rfl
      right_inv := fun p => funext fun q => by rw [Fin.eq_zero q] }
  rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hentry : ∀ (bx bz : Bool),
      ((Circuit.matrix (pauliLayer (fun _ : Fin 1 => ⟨bx, bz⟩)) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * ρ *
        (Circuit.matrix (pauliLayer (fun _ : Fin 1 => ⟨bx, bz⟩)) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ) y z =
        (if bz && (y 0 ^^ bx) then (-1 : ℂ) else 1) *
          (if bz && (z 0 ^^ bx) then (-1 : ℂ) else 1) *
          ρ (fun _ => y 0 ^^ bx) (fun _ => z 0 ^^ bx) := by
    intro bx bz
    let U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
      Circuit.matrix (pauliLayer (fun _ : Fin 1 => ⟨bx, bz⟩))
    have hU : ∀ w a : Fin 1 → Bool,
        U w a = if a = (fun _ => w 0 ^^ bx) then
            (if bz && a 0 then (-1 : ℂ) else 1) else 0 := by
      intro w a
      change (Circuit.matrix (pauliLayer (fun _ : Fin 1 => ⟨bx, bz⟩)) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) w a = _
      rw [pauliLayer_matrix_apply, Fin.prod_univ_one]
      have hiff : (w = fun q => a q ^^ bx) ↔ a = fun _ => w 0 ^^ bx := by
        constructor
        · intro h
          funext q
          have h0 := congrFun h 0
          rw [Fin.eq_zero q, h0]
          cases a 0 <;> cases bx <;> rfl
        · intro h
          funext q
          have h0 := congrFun h 0
          rw [Fin.eq_zero q, h0]
          cases w 0 <;> cases bx <;> rfl
      exact if_congr hiff rfl rfl
    change (U * ρ * Uᴴ) y z = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (fun _ => z 0 ^^ bx)]
    · rw [Finset.sum_eq_single (fun _ => y 0 ^^ bx)]
      · rw [hU y _, hU z _, ite_eq_left rfl, ite_eq_left rfl]
        have hstar : star (if bz && (z 0 ^^ bx) then (-1 : ℂ) else 1) =
            if bz && (z 0 ^^ bx) then (-1 : ℂ) else 1 := by
          cases bz && (z 0 ^^ bx) <;> simp only [Bool.false_eq_true, ↓reduceIte, star_one, star_neg]
        rw [hstar]
        ring
      · intro a _ ha
        rw [hU y a, ite_eq_right ha, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      rw [hU z b, ite_eq_right hb, star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have htrace : ρ.trace = ρ (fun _ => true) (fun _ => true) +
      ρ (fun _ => false) (fun _ => false) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    let eqb : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv eqb _ _ (fun _ => rfl), Fintype.sum_bool]
    rfl
  simp only [eqv, Equiv.coe_fn_mk, Fin.prod_univ_one, Fintype.sum_bool, hentry, depolWeight,
    htrace, PauliError.mk.injEq, Bool.true_eq_false, and_false, false_and, and_self, ↓reduceIte]
  have hyz : y = z ↔ y 0 = z 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun q => by rw [Fin.eq_zero q]; exact h⟩
  rw [if_congr hyz rfl rfl]
  have hy_eq : y = fun _ => y 0 := funext fun q => by rw [Fin.eq_zero q]
  have hz_eq : z = fun _ => z 0 := funext fun q => by rw [Fin.eq_zero q]
  conv_rhs => rw [hy_eq, hz_eq]
  cases y 0 <;> cases z 0 <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat] <;>
    ring

/-- **Exact Fourier damping of `depolLayerDensity (3 * γ / 4)`**: each Fourier coefficient of the
computational-basis diagonal is multiplied by `(1 - γ) ^ #S`. -/
theorem depolLayerDensity_fourierCoeff_eq_damped {n : ℕ} (γ : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (S : Finset (Fin n)) :
    BitString.fourierCoeff (diagProb (depolLayerDensity (3 * γ / 4) ρ)) S =
      (1 - γ) ^ #S * BitString.fourierCoeff (diagProb ρ) S := by
  rw [depolLayerDensity_diagProb_eq_noiseOp, BitString.fourierCoeff_noiseOp]

private theorem diagProb_pureState_eq_measureProb {n : ℕ} (ψ : Qubits n) (x : BitString n) :
    diagProb (pureState ψ) x = measureProb ψ {x} := by
  unfold diagProb measureProb
  rw [Finset.sum_singleton, pureState_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem idealOutputProb_eq_diagProb {n : ℕ} (C : Circuit n) :
    idealOutputProb C = diagProb (pureState (Circuit.run C (fun _ => false))) := by
  funext x
  exact (diagProb_pureState_eq_measureProb _ x).symm

private theorem noisyReadoutProb_eq_noiseOp {n : ℕ} (C : Circuit n) (γ : ℝ) :
    noisyReadoutProb C γ = BitString.noiseOp (1 - γ) (idealOutputProb C) := by
  rw [idealOutputProb_eq_diagProb]
  exact depolLayerDensity_diagProb_eq_noiseOp γ (pureState (Circuit.run C (fun _ => false)))

theorem idealOutputProb_nonneg {n : ℕ} (C : Circuit n) (x : BitString n) :
    0 ≤ idealOutputProb C x :=
  measureProb_nonneg _ _

theorem sum_idealOutputProb {n : ℕ} (C : Circuit n) :
    ∑ x : BitString n, idealOutputProb C x = 1 := by
  have h : ∑ x : BitString n, idealOutputProb C x =
      measureProb (Circuit.run C (fun _ => false)) Finset.univ := by
    unfold idealOutputProb measureProb
    simp only [Finset.sum_singleton]
  rw [h, measureProb_univ, Circuit.norm_run, one_pow]

theorem noisyReadoutProb_nonneg {n : ℕ} (C : Circuit n) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x : BitString n) : 0 ≤ noisyReadoutProb C γ x := by
  rw [noisyReadoutProb_eq_noiseOp]
  exact BitString.noiseOp_nonneg (by linarith) (by linarith) (idealOutputProb_nonneg C) x

theorem sum_noisyReadoutProb {n : ℕ} (C : Circuit n) (γ : ℝ) :
    ∑ x : BitString n, noisyReadoutProb C γ x = 1 := by
  have h0 : BitString.fourierCoeff (noisyReadoutProb C γ) ∅ =
      BitString.fourierCoeff (idealOutputProb C) ∅ := by
    rw [noisyReadoutProb_eq_noiseOp, BitString.fourierCoeff_noiseOp, Finset.card_empty,
      pow_zero, one_mul]
  simp only [BitString.fourierCoeff_empty, Fintype.expect_eq_sum_div_card] at h0
  have hcard : ((Fintype.card (BitString n) : ℕ) : ℝ) ≠ 0 := by
    rw [BitString.card]; positivity
  exact ((div_left_inj₀ hcard).mp h0).trans (sum_idealOutputProb C)

/-- **Exact Fourier damping for noisy readout of any circuit `C`**
([BremnerMontanaroShepherd2017]):
`fourierCoeff (noisyReadoutProb C γ) S = (1 - γ) ^ #S * fourierCoeff (idealOutputProb C) S`. -/
theorem noisyIQP_fourierCoeff_eq_damped {n : ℕ} (C : Circuit n) (γ : ℝ) (S : Finset (Fin n)) :
    BitString.fourierCoeff (noisyReadoutProb C γ) S =
      (1 - γ) ^ #S * BitString.fourierCoeff (idealOutputProb C) S := by
  rw [noisyReadoutProb_eq_noiseOp, BitString.fourierCoeff_noiseOp]

private theorem fullNoisyOutputProb_eq_noiseOp {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (γ : ℝ) :
    fullNoisyOutputProb L ψ γ =
      BitString.noiseOp (1 - γ)
        (diagProb (noisyCircuitBodyDensity L (pureState ψ) (3 * γ / 4))) := by
  have hdiag : fullNoisyOutputProb L ψ γ =
      diagProb (depolLayerDensity (3 * γ / 4)
        (noisyCircuitBodyDensity L (pureState ψ) (3 * γ / 4))) := by
    funext x
    unfold fullNoisyOutputProb diagProb
    rw [noisyMeasureProb_eq_density_trace, Finset.sum_singleton, noisyCircuitDensity]
  rw [hdiag, depolLayerDensity_diagProb_eq_noiseOp]

theorem fullNoisyOutputProb_nonneg {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : BitString n) :
    0 ≤ fullNoisyOutputProb L ψ γ x :=
  noisyMeasureProb_nonneg L ψ (by linarith) (by linarith) {x}

theorem sum_fullNoisyOutputProb {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ x : BitString n, fullNoisyOutputProb L ψ γ x = 1 := by
  have hdm : IsDensityMatrix (noisyCircuitDensity L (pureState ψ) (3 * γ / 4)) :=
    isDensityMatrix_noisyCircuitDensity L (by linarith) (by linarith)
      (isDensityMatrix_pureState hψ)
  calc ∑ x : BitString n, fullNoisyOutputProb L ψ γ x
      = ∑ x : BitString n, (noisyCircuitDensity L (pureState ψ) (3 * γ / 4) x x).re := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [fullNoisyOutputProb, noisyMeasureProb_eq_density_trace, Finset.sum_singleton]
    _ = (noisyCircuitDensity L (pureState ψ) (3 * γ / 4)).trace.re := by
        rw [Matrix.trace, Complex.re_sum]
        rfl
    _ = 1 := by
        rw [hdm.trace_eq_one, Complex.one_re]

/-- **Exact Fourier damping for full all-layer `NoisyCircuit` execution**:
the final readout depolarizing layer damps the pre-readout `noisyCircuitBodyDensity` Fourier
coefficients by `(1 - γ) ^ #S`. -/
theorem noisyCircuit_fourierCoeff_eq_damped {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    (γ : ℝ) (S : Finset (Fin n)) :
    BitString.fourierCoeff (fullNoisyOutputProb L ψ γ) S =
      (1 - γ) ^ #S *
        BitString.fourierCoeff (diagProb (noisyCircuitBodyDensity L (pureState ψ) (3 * γ / 4))) S :=
  by rw [fullNoisyOutputProb_eq_noiseOp, BitString.fourierCoeff_noiseOp]

/-! ### Section 2: General `noiseOp` low-degree `ℓ₂` and `ℓ₁` truncation bounds -/

private theorem sum_lowDegreePart {n : ℕ} (f : BitString n → ℝ) (k : ℕ) :
    ∑ x : BitString n, BitString.lowDegreePart k f x = ∑ x : BitString n, f x := by
  have h0 : BitString.fourierCoeff (BitString.lowDegreePart k f) ∅ =
      BitString.fourierCoeff f ∅ := by
    rw [BitString.fourierCoeff_lowDegreePart, Finset.card_empty, ite_eq_left (Nat.zero_le k)]
  simp only [BitString.fourierCoeff_empty, Fintype.expect_eq_sum_div_card] at h0
  have hcard : ((Fintype.card (BitString n) : ℕ) : ℝ) ≠ 0 := by
    rw [BitString.card]; positivity
  exact (div_left_inj₀ hcard).mp h0

private theorem expect_sq_sub_lowDegreePart {n : ℕ} (f : BitString n → ℝ) (k : ℕ) :
    𝔼 x : BitString n, (f x - BitString.lowDegreePart k f x) ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k < #S),
        BitString.fourierCoeff f S ^ 2 := by
  rw [BitString.expect_sq_eq_sum_fourierCoeff_sq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [BitString.fourierCoeff_sub, BitString.fourierCoeff_lowDegreePart]
  by_cases h : #S ≤ k
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), sub_self, zero_pow two_ne_zero]
  · rw [ite_eq_right h, ite_eq_left (not_le.mp h), sub_zero]

/-- **General `ℓ₂` truncation tail bound for `Cslib.BitString.noiseOp (1 - γ)`**:
truncating `noiseOp (1 - γ) f` at degree `k` via `BitString.lowDegreePart k` incurs squared `L²`
error at most `(1 - γ) ^ (2 * (k + 1)) * 𝔼_x [f(x)²]` ([BremnerMontanaroShepherd2017];
[ODonnell2014]). -/
theorem noiseOp_lowDegree_l2_tail_le {n : ℕ} (f : BitString n → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    𝔼 x : BitString n,
        (BitString.noiseOp (1 - γ) f x -
          BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x) ^ 2 ≤
      (1 - γ) ^ (2 * (k + 1)) * 𝔼 x : BitString n, f x ^ 2 := by
  rw [expect_sq_sub_lowDegreePart, BitString.expect_sq_eq_sum_fourierCoeff_sq, Finset.mul_sum]
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k < #S),
          BitString.fourierCoeff (BitString.noiseOp (1 - γ) f) S ^ 2
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k < #S),
          (1 - γ) ^ (2 * (k + 1)) * BitString.fourierCoeff f S ^ 2 := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [Finset.mem_filter] at hS
        rw [BitString.fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm #S 2]
        have hpow : (1 - γ) ^ (2 * #S) ≤ (1 - γ) ^ (2 * (k + 1)) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ ≤ ∑ S : Finset (Fin n), (1 - γ) ^ (2 * (k + 1)) * BitString.fourierCoeff f S ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)

/-- **General `ℓ₁` truncation bound for `Cslib.BitString.noiseOp (1 - γ)`**:
under the collision-probability bound `∑_x f(x)² ≤ B · 2⁻ⁿ`, the degree-`k` truncation
`BitString.lowDegreePart k (noiseOp (1 - γ) f)` incurs `ℓ₁` error at most
`√B · (1 - γ) ^ (k + 1)` ([BremnerMontanaroShepherd2017]). -/
theorem noiseOp_lowDegree_l1_le {n : ℕ} (f : BitString n → ℝ) {γ B : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcoll : ∑ x : BitString n, f x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n) (k : ℕ) :
    ∑ x : BitString n,
        |BitString.noiseOp (1 - γ) f x -
          BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x| ≤
      Real.sqrt B * (1 - γ) ^ (k + 1) := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun x _ => sq_nonneg _).trans hcoll) (by positivity)
  have hexp_f : 𝔼 x : BitString n, f x ^ 2 ≤ B * ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, BitString.card, div_eq_inv_mul]
    push_cast
    rw [← inv_pow]
    calc (2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, f x ^ 2
        ≤ (2 : ℝ)⁻¹ ^ n * (B * (2 : ℝ)⁻¹ ^ n) :=
          mul_le_mul_of_nonneg_left hcoll (by positivity)
      _ = B * ((2 : ℝ)⁻¹ ^ n) ^ 2 := by ring
  have hl2 : 𝔼 x : BitString n,
        |BitString.noiseOp (1 - γ) f x -
          BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x| ^ 2 ≤
      B * ((1 - γ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ n) ^ 2 := by
    simp_rw [sq_abs]
    calc 𝔼 x : BitString n,
            (BitString.noiseOp (1 - γ) f x -
              BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x) ^ 2
        ≤ (1 - γ) ^ (2 * (k + 1)) * 𝔼 x : BitString n, f x ^ 2 :=
          noiseOp_lowDegree_l2_tail_le f hγ0 hγ1 k
      _ ≤ (1 - γ) ^ (2 * (k + 1)) * (B * ((2 : ℝ)⁻¹ ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_f (pow_nonneg (by linarith) _)
      _ = B * ((1 - γ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ n) ^ 2 := by
          rw [mul_pow, mul_comm 2 (k + 1), pow_mul]; ring
  have hexp_abs :
      𝔼 x : BitString n,
          |BitString.noiseOp (1 - γ) f x -
            BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x| ≤
        Real.sqrt B * ((1 - γ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ n) := by
    have hcs := Real.expect_le_sqrt_of_expect_sq_le Finset.univ hl2
    rw [Real.sqrt_mul hB, Real.sqrt_sq (mul_nonneg (pow_nonneg (by linarith) _) (by positivity))]
      at hcs
    exact hcs
  have hsum_eq : ∑ x : BitString n,
        |BitString.noiseOp (1 - γ) f x -
          BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x| =
      (2 : ℝ) ^ n * 𝔼 x : BitString n,
        |BitString.noiseOp (1 - γ) f x -
          BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x| := by
    rw [Fintype.expect_eq_sum_div_card, BitString.card]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [hsum_eq]
  calc (2 : ℝ) ^ n * 𝔼 x : BitString n,
          |BitString.noiseOp (1 - γ) f x -
            BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x|
      ≤ (2 : ℝ) ^ n * (Real.sqrt B * ((1 - γ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ n)) :=
        mul_le_mul_of_nonneg_left hexp_abs (by positivity)
    _ = Real.sqrt B * (1 - γ) ^ (k + 1) * ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) := by ring
    _ = Real.sqrt B * (1 - γ) ^ (k + 1) := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]

private theorem one_sub_pow_le_exp {γ : ℝ} (hγ1 : γ ≤ 1) (m : ℕ) :
    (1 - γ) ^ m ≤ Real.exp (-γ * (m : ℝ)) := by
  have h1 : 1 - γ ≤ Real.exp (-γ) := by
    have := Real.add_one_le_exp (-γ)
    linarith
  calc (1 - γ) ^ m ≤ (Real.exp (-γ)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    _ = Real.exp ((m : ℝ) * (-γ)) := (Real.exp_natCast_mul m (-γ)).symm
    _ = Real.exp (-γ * (m : ℝ)) := by ring_nf

private theorem pow_le_eps_of_log_le {γ ε : ℝ} {k : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hk : Real.log (1 / ε) / γ ≤ (k : ℝ)) :
    (1 - γ) ^ (k + 1) ≤ ε := by
  have hlog : Real.log (1 / ε) ≤ γ * ((k + 1 : ℕ) : ℝ) := by
    have h1 : Real.log (1 / ε) ≤ (k : ℝ) * γ := (div_le_iff₀ hγ0).mp hk
    cast_nlinarith
  have hneg : -γ * ((k + 1 : ℕ) : ℝ) ≤ Real.log ε := by
    rw [Real.log_div one_ne_zero hε.ne', Real.log_one, zero_sub] at hlog
    linarith
  calc (1 - γ) ^ (k + 1) ≤ Real.exp (-γ * ((k + 1 : ℕ) : ℝ)) := one_sub_pow_le_exp hγ1 (k + 1)
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hneg
    _ = ε := Real.exp_log hε

private theorem half_sqrt_mul_pow_le_eps_of_le_four {B γ ε : ℝ} {k : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB4 : B ≤ 4) (hε : 0 < ε)
    (hk : Real.log (1 / ε) / γ ≤ (k : ℝ)) :
    (Real.sqrt B / 2) * (1 - γ) ^ (k + 1) ≤ ε := by
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hB2 : Real.sqrt B / 2 ≤ 1 := by
    have hle : Real.sqrt B ≤ 2 := hsqrt4 ▸ Real.sqrt_le_sqrt hB4
    linarith
  calc (Real.sqrt B / 2) * (1 - γ) ^ (k + 1)
      ≤ 1 * (1 - γ) ^ (k + 1) := mul_le_mul_of_nonneg_right hB2 (pow_nonneg (by linarith) _)
    _ = (1 - γ) ^ (k + 1) := one_mul _
    _ ≤ ε := pow_le_eps_of_log_le hγ0 hγ1 hε hk

/-! ### Section 3: Genuine `PMF` low-degree ceilings via `Cslib.Probability.PMF.projectToPMF` -/

/-- The noisy readout output distribution of a circuit `C` at depolarizing rate `γ ∈ [0, 1]`,
packaged as a genuine `PMF (BitString n)` via `Cslib.Probability.PMF.ofRealWeights`. -/
noncomputable def noisyReadoutPMF {n : ℕ} (C : Circuit n) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : PMF (BitString n) :=
  Cslib.Probability.PMF.ofRealWeights
    ⟨noisyReadoutProb_nonneg C hγ0 hγ1, sum_noisyReadoutProb C γ⟩

@[simp] theorem noisyReadoutPMF_apply_toReal {n : ℕ} (C : Circuit n) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : BitString n) :
    (noisyReadoutPMF C γ hγ0 hγ1 x).toReal = noisyReadoutProb C γ x :=
  Cslib.Probability.PMF.ofRealWeights_toReal _ x

/-- The full all-layer noisy circuit output distribution of a layered circuit `L` on unit state `ψ`
at depolarizing rate `γ ∈ [0, 1]`, packaged as a genuine `PMF (BitString n)` via
`Cslib.Probability.PMF.ofRealWeights`. -/
noncomputable def fullNoisyOutputPMF {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : PMF (BitString n) :=
  Cslib.Probability.PMF.ofRealWeights
    ⟨fullNoisyOutputProb_nonneg L ψ hγ0 hγ1, sum_fullNoisyOutputProb L ψ hψ hγ0 hγ1⟩

@[simp] theorem fullNoisyOutputPMF_apply_toReal {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : BitString n) :
    (fullNoisyOutputPMF L ψ hψ γ hγ0 hγ1 x).toReal = fullNoisyOutputProb L ψ γ x :=
  Cslib.Probability.PMF.ofRealWeights_toReal _ x

/-- **Single-circuit `PMF` statistical-distance ceiling** ([BremnerMontanaroShepherd2017]):
under collision bound `∑_x idealOutputProb C x ^ 2 ≤ B · 2⁻ⁿ`, the simplex-projected
degree-`k` Fourier truncation (`BitString.lowDegreePart k`) is within statistical distance
`(√B / 2) · (1 - γ) ^ (k + 1)` of `noisyReadoutPMF C γ`. -/
theorem noisyIQP_lowDegree_pmf_dist_le {n : ℕ} (C : Circuit n) {γ B : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcoll : ∑ x : BitString n, idealOutputProb C x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n) (k : ℕ) :
    dist (noisyReadoutPMF C γ hγ0 hγ1)
      (Cslib.Probability.PMF.projectToPMF (BitString.lowDegreePart k (noisyReadoutProb C γ))) ≤
      (Real.sqrt B / 2) * (1 - γ) ^ (k + 1) := by
  have hsum : ∑ x : BitString n, BitString.lowDegreePart k (noisyReadoutProb C γ) x = 1 := by
    rw [sum_lowDegreePart, sum_noisyReadoutProb]
  have hproj := Cslib.Probability.PMF.dist_projectToPMF_le_half_of_sum_eq_one
    (noisyReadoutPMF C γ hγ0 hγ1) (BitString.lowDegreePart k (noisyReadoutProb C γ)) hsum
  simp_rw [noisyReadoutPMF_apply_toReal] at hproj
  have hl1 := noiseOp_lowDegree_l1_le (idealOutputProb C) hγ0 hγ1 hcoll k
  rw [← noisyReadoutProb_eq_noiseOp C γ] at hl1
  linarith

/-- **Single-circuit `PMF` `CloseTo` ceiling for noisy readout** ([BremnerMontanaroShepherd2017]):
under collision bound `B ≤ 4` and truncation degree `k ≥ ln(1 / ε) / γ`, the
simplex-projected degree-`k` Fourier truncation is `ε`-close (`Cslib.Probability.CloseTo`) to
`noisyReadoutPMF C γ`. -/
theorem noisyIQP_lowDegree_pmf_closeTo {n : ℕ} (C : Circuit n) {γ B ε : ℝ} {k : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB4 : B ≤ 4) (hε : 0 < ε)
    (hcoll : ∑ x : BitString n, idealOutputProb C x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n)
    (hk : Real.log (1 / ε) / γ ≤ (k : ℝ)) :
    Cslib.Probability.CloseTo
      (noisyReadoutPMF C γ hγ0.le hγ1)
      (Cslib.Probability.PMF.projectToPMF (BitString.lowDegreePart k (noisyReadoutProb C γ)))
      (ENNReal.ofReal ε) :=
  Cslib.Probability.closeTo_of_dist_le_ofReal <|
    (noisyIQP_lowDegree_pmf_dist_le C hγ0.le hγ1 hcoll k).trans
      (half_sqrt_mul_pow_le_eps_of_le_four hγ0 hγ1 hB4 hε hk)

/-- **Ensemble-averaged `PMF` statistical-distance ceiling** ([BremnerMontanaroShepherd2017]):
for any finite circuit family `{C ω}_{ω ∈ Ω}` with average collision probability
`𝔼_ω ∑_x p_ω(x)² ≤ B · 2⁻ⁿ`, Jensen's inequality (`Fintype.expect_sqrt_le_sqrt_expect`) bounds the
average statistical distance to the degree-`k` simplex-projected Fourier truncation by
`(√B / 2) · (1 - γ) ^ (k + 1)`. -/
theorem noisyIQP_ensemble_lowDegree_pmf_dist_le {Ω : Type*} [Fintype Ω] {n : ℕ}
    (C : Ω → Circuit n) {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcoll : 𝔼 ω : Ω, ∑ x : BitString n, idealOutputProb (C ω) x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n)
    (k : ℕ) :
    𝔼 ω : Ω, dist (noisyReadoutPMF (C ω) γ hγ0 hγ1)
      (Cslib.Probability.PMF.projectToPMF
        (BitString.lowDegreePart k (noisyReadoutProb (C ω) γ))) ≤
      (Real.sqrt B / 2) * (1 - γ) ^ (k + 1) := by
  let Bω : Ω → ℝ := fun ω => (2 : ℝ) ^ n * ∑ x : BitString n, idealOutputProb (C ω) x ^ 2
  have hBω_nonneg : ∀ ω, 0 ≤ Bω ω := fun ω =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hpt : ∀ ω : Ω,
      dist (noisyReadoutPMF (C ω) γ hγ0 hγ1)
        (Cslib.Probability.PMF.projectToPMF
          (BitString.lowDegreePart k (noisyReadoutProb (C ω) γ))) ≤
        ((1 - γ) ^ (k + 1) / 2) * Real.sqrt (Bω ω) := by
    intro ω
    have hω : ∑ x : BitString n, idealOutputProb (C ω) x ^ 2 ≤ Bω ω * (2 : ℝ)⁻¹ ^ n := by
      dsimp only [Bω]
      rw [mul_assoc, mul_comm (∑ x : BitString n, idealOutputProb (C ω) x ^ 2), ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
    have hdist := noisyIQP_lowDegree_pmf_dist_le (C ω) hγ0 hγ1 hω k
    linarith
  have hBω_avg : 𝔼 ω : Ω, Bω ω ≤ B := by
    calc 𝔼 ω : Ω, Bω ω
        = (2 : ℝ) ^ n * 𝔼 ω : Ω, ∑ x : BitString n, idealOutputProb (C ω) x ^ 2 :=
          (Finset.mul_expect ..).symm
      _ ≤ (2 : ℝ) ^ n * (B * (2 : ℝ)⁻¹ ^ n) :=
          mul_le_mul_of_nonneg_left hcoll (by positivity)
      _ = B * ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) := by ring
      _ = B := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  calc 𝔼 ω : Ω, dist (noisyReadoutPMF (C ω) γ hγ0 hγ1)
        (Cslib.Probability.PMF.projectToPMF
          (BitString.lowDegreePart k (noisyReadoutProb (C ω) γ)))
      ≤ 𝔼 ω : Ω, ((1 - γ) ^ (k + 1) / 2) * Real.sqrt (Bω ω) :=
        Finset.expect_le_expect fun ω _ => hpt ω
    _ = ((1 - γ) ^ (k + 1) / 2) * 𝔼 ω : Ω, Real.sqrt (Bω ω) :=
        (Finset.mul_expect ..).symm
    _ ≤ ((1 - γ) ^ (k + 1) / 2) * Real.sqrt (𝔼 ω : Ω, Bω ω) :=
        mul_le_mul_of_nonneg_left (Fintype.expect_sqrt_le_sqrt_expect Bω hBω_nonneg)
          (div_nonneg (pow_nonneg (by linarith) _) zero_le_two)
    _ ≤ ((1 - γ) ^ (k + 1) / 2) * Real.sqrt B :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBω_avg)
          (div_nonneg (pow_nonneg (by linarith) _) zero_le_two)
    _ = (Real.sqrt B / 2) * (1 - γ) ^ (k + 1) := by ring

/-- **Ensemble-averaged `PMF` ceiling in the anti-concentrated regime (`B ≤ 4`)**
([BremnerMontanaroShepherd2017]): degree `k ≥ ln(1 / ε) / γ` achieves expected
statistical distance at most `ε`. -/
theorem noisyIQP_ensemble_lowDegree_pmf_dist_le_eps {Ω : Type*} [Fintype Ω] {n : ℕ}
    (C : Ω → Circuit n) {γ B ε : ℝ} {k : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB4 : B ≤ 4) (hε : 0 < ε)
    (hcoll : 𝔼 ω : Ω, ∑ x : BitString n, idealOutputProb (C ω) x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n)
    (hk : Real.log (1 / ε) / γ ≤ (k : ℝ)) :
    𝔼 ω : Ω, dist (noisyReadoutPMF (C ω) γ hγ0.le hγ1)
      (Cslib.Probability.PMF.projectToPMF
        (BitString.lowDegreePart k (noisyReadoutProb (C ω) γ))) ≤ ε :=
  (noisyIQP_ensemble_lowDegree_pmf_dist_le C hγ0.le hγ1 hcoll k).trans
    (half_sqrt_mul_pow_le_eps_of_le_four hγ0 hγ1 hB4 hε hk)

/-- **Full all-layer `NoisyCircuit` `PMF` `CloseTo` ceiling** ([BremnerMontanaroShepherd2017]):
for a layered circuit `L` on unit state `ψ` whose pre-readout `noisyCircuitBodyDensity`
satisfies collision bound `B ≤ 4`, degree `k ≥ ln(1 / ε) / γ` yields an `ε`-close simplex-projected
Fourier approximation to `fullNoisyOutputPMF L ψ hψ γ`. -/
theorem noisyCircuit_lowDegree_pmf_closeTo {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) {γ B ε : ℝ} {k : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB4 : B ≤ 4) (hε : 0 < ε)
    (hcoll : ∑ x : BitString n,
      diagProb (noisyCircuitBodyDensity L (pureState ψ) (3 * γ / 4)) x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n)
    (hk : Real.log (1 / ε) / γ ≤ (k : ℝ)) :
    Cslib.Probability.CloseTo
      (fullNoisyOutputPMF L ψ hψ γ hγ0.le hγ1)
      (Cslib.Probability.PMF.projectToPMF (BitString.lowDegreePart k (fullNoisyOutputProb L ψ γ)))
      (ENNReal.ofReal ε) := by
  refine Cslib.Probability.closeTo_of_dist_le_ofReal ?_
  have hsum : ∑ x : BitString n, BitString.lowDegreePart k (fullNoisyOutputProb L ψ γ) x = 1 := by
    rw [sum_lowDegreePart, sum_fullNoisyOutputProb L ψ hψ hγ0.le hγ1]
  have hproj := Cslib.Probability.PMF.dist_projectToPMF_le_half_of_sum_eq_one
    (fullNoisyOutputPMF L ψ hψ γ hγ0.le hγ1)
    (BitString.lowDegreePart k (fullNoisyOutputProb L ψ γ)) hsum
  simp_rw [fullNoisyOutputPMF_apply_toReal] at hproj
  have hl1 := noiseOp_lowDegree_l1_le
    (diagProb (noisyCircuitBodyDensity L (pureState ψ) (3 * γ / 4))) hγ0.le hγ1 hcoll k
  rw [← fullNoisyOutputProb_eq_noiseOp L ψ γ] at hl1
  exact hproj.trans <| (show (1 / 2 : ℝ) * ∑ x : BitString n,
      |fullNoisyOutputProb L ψ γ x -
        BitString.lowDegreePart k (fullNoisyOutputProb L ψ γ) x| ≤
      (Real.sqrt B / 2) * (1 - γ) ^ (k + 1) by linarith).trans
    (half_sqrt_mul_pow_le_eps_of_le_four hγ0 hγ1 hB4 hε hk)

end Cslib.Quantum.IQP
