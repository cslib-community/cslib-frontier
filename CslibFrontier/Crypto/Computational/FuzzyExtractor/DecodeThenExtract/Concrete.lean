/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FuzzyExtractor.DecodeThenExtract.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.HashFamily.Matrix
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.PolyTime

/-!
# Boundary witnesses for the LWE decode-then-extract fuzzy extractor

This module records the concrete uniform-source and zero-entropy boundary results for
`lweFuzzyExtractor` (`CslibFrontier/Crypto/Computational/FuzzyExtractor/DecodeThenExtract.lean`),
complementing the conditional LWE-based security transfers in
`CslibFrontier/Crypto/Computational/FuzzyExtractor/Concrete.lean`.

## Main definitions

* `Cslib.Crypto.FuzzyExtractor.zeroResidualDistinguisher`: linear-consistency distinguisher
  against `lweFuzzyExtractor` on a deterministic source `PMF.pure (w₀ κ)`.

## Main results

* `Cslib.Crypto.FuzzyExtractor.lweFuzzyExtractor_indistinguishableWithin_uniform`: exact
  `0`-error `Game.IndistinguishableWithin` security on the uniform source over any resource class
  `Within`.
* `Cslib.Crypto.FuzzyExtractor.realGame_zeroResidualDistinguisher_eq_pure_true`: real-game
  output `PMF.pure true` for `zeroResidualDistinguisher` on `PMF.pure (w₀ κ)`.
* `Cslib.Crypto.FuzzyExtractor.idealGame_zeroResidualDistinguisher_le`: concrete upper bound
  `((q κ : ℝ≥0) ^ k κ)⁻¹ + (q κ : ℝ≥0) ^ l κ * ((2 : ℝ≥0) ^ m κ)⁻¹` on the ideal-game success
  probability of `zeroResidualDistinguisher`.
* `Cslib.Crypto.FuzzyExtractor.securityAdvantage_zeroResidualDistinguisher_ge`: concrete
  security-advantage lower bound for `zeroResidualDistinguisher` on `PMF.pure (w₀ κ)`.
* `Cslib.Crypto.FuzzyExtractor.isPPT_zeroResidualDistinguisher`: uniform strict PPT certificate
  for `zeroResidualDistinguisher` when `l = fun _ => 0`, `q κ = 2 ^ w κ`, and `w₀ = 0`.
* `Cslib.Crypto.FuzzyExtractor.not_computationallySecure_lweFuzzyExtractor_zero_leftover`:
  asymptotic PPT refutation against `LWEFamily.Distinguisher.IsPPT` for zero-leftover-dimension
  `l = 0` and deterministic source `PMF.pure 0` whenever frequently `1 ≤ w κ`, `1 ≤ k κ`, and
  `1 ≤ m κ`.
-/

public section

namespace Cslib.Crypto.FuzzyExtractor

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### Uniform-source boundary (`advantage = 0`) -/

section UniformBoundary

/-- Concrete `0`-error security of `lweFuzzyExtractor` on the uniform source over any resource
class `Within`. -/
theorem lweFuzzyExtractor_indistinguishableWithin_uniform
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] {Resource : Type*}
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (Within : ℕ → Resource →
      (∀ κ, (Fin (k κ) → ZMod (q κ)) → DecodeHelper (m κ) (k κ + l κ) (q κ) Unit → Experiment) →
      Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).realGame
        (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (D κ))
      (fun D κ => (lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).idealGame
        (PMF.uniformOfFintype (Fin (m κ) → ZMod (q κ))) (D κ))
      Within (fun _ _ => 0) := fun κ _ D _ =>
  le_of_eq (securityAdvantage_eq_zero_of_realDistribution_eq
    (realDistribution_lweFuzzyExtractor_uniform (m κ) (k κ) (l κ) (q κ) (decode κ)) (D κ))

end UniformBoundary

/-! ### Zero-entropy and zero-leftover-dimension concrete and PPT refutations -/

section ZeroEntropyBreak

/-- Linear-consistency distinguisher for zero-entropy deterministic sources `w₀`: checks whether
there exists a residual secret `x₂ : Fin (l κ) → ZMod (q κ)` completing `r` to a preimage
`A *ᵥ (Fin.append r x₂) + w₀ κ = c`. -/
@[expose] noncomputable def zeroResidualDistinguisher (m k l q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (w₀ : ∀ κ, Fin (m κ) → ZMod (q κ)) :
    ∀ κ, (Fin (k κ) → ZMod (q κ)) → DecodeHelper (m κ) (k κ + l κ) (q κ) Unit → Experiment :=
  fun κ r p =>
    pure (decide (∃ x₂ : Fin (l κ) → ZMod (q κ),
      p.matrix.mulVec (Fin.append r x₂) + w₀ κ = p.cipher))

/-- On the deterministic source `PMF.pure (w₀ κ)`, `zeroResidualDistinguisher` always outputs
`true` in the real game, for every decoder and parameters. -/
theorem realGame_zeroResidualDistinguisher_eq_pure_true
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] (w₀ : ∀ κ, Fin (m κ) → ZMod (q κ))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (κ : ℕ) :
    (lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).realGame (PMF.pure (w₀ κ))
      (zeroResidualDistinguisher m k l q w₀ κ) = PMF.pure true := by
  simp only [FuzzyExtractor.realGame, Game.withSetup, FuzzyExtractor.realExperiment,
    lweFuzzyExtractor, decodeThenExtract, zeroResidualDistinguisher, pmf_norm,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_unit]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun A _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s _ => ?_).trans
    (PMF.bind_const _ _)
  have hex : ∃ x₂ : Fin (l κ) → ZMod (q κ),
      Fin.append (fun i => s (Fin.castAdd (l κ) i)) x₂ = s := by
    refine ⟨fun j => s (Fin.natAdd (k κ) j), ?_⟩
    ext idx
    refine Fin.addCases (fun i => by simp) (fun j => by simp) idx
  obtain ⟨x₂, hx₂⟩ := hex
  have hwit : A.mulVec (Fin.append (fun i => s (Fin.castAdd (l κ) i)) x₂) = A.mulVec s := by
    rw [hx₂]
  exact congrArg PMF.pure (decide_eq_true ⟨x₂, by rw [hwit]⟩)

private theorem idealGame_zeroResidual_le_sum_sub {m k l q : ℕ} [NeZero q] (w₀ : Fin m → ZMod q)
    (s : Fin (k + l) → ZMod q) (u : Fin k → ZMod q) :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l)) (ZMod q))).bind fun A =>
      PMF.pure (decide (∃ x₂ : Fin l → ZMod q,
        A.mulVec (Fin.append u x₂) + w₀ = A.mulVec s + w₀))) true ≤
      ∑ x₂ : Fin l → ZMod q, ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l))
        (ZMod q))).bind fun A => PMF.pure (decide (A.mulVec (Fin.append
        (u - fun i => s (Fin.castAdd l i)) (x₂ - fun j => s (Fin.natAdd k j))) = 0))) true := by
  refine Probability.PMF.sum_exists_eq_true_bind_le _ _ _ fun A h => ?_
  rw [decide_eq_true_eq] at h
  obtain ⟨x₂, hx₂⟩ := h
  refine ⟨x₂, decide_eq_true ?_⟩
  have hs : s = Fin.append (fun i => s (Fin.castAdd l i)) (fun j => s (Fin.natAdd k j)) := by
    ext idx
    exact Fin.addCases (fun _ => by simp) (fun _ => by simp) idx
  have hdiff : Fin.append (u - fun i => s (Fin.castAdd l i)) (x₂ - fun j => s (Fin.natAdd k j)) =
      Fin.append u x₂ - Fin.append (fun i => s (Fin.castAdd l i))
        (fun j => s (Fin.natAdd k j)) := by
    ext idx
    exact Fin.addCases (fun _ => by simp) (fun _ => by simp) idx
  rw [add_left_inj, hs] at hx₂
  rw [hdiff, _root_.Matrix.mulVec_sub, sub_eq_zero, hx₂]

private theorem idealGame_zeroResidual_fixed_s
    {m k l q : ℕ} [NeZero q] (w₀ : Fin m → ZMod q)
    (s : Fin (k + l) → ZMod q)
    (u : Fin k → ZMod q) (hne : u ≠ fun i => s (Fin.castAdd l i)) :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l)) (ZMod q))).bind fun A =>
      PMF.pure (decide (∃ x₂ : Fin l → ZMod q,
        A.mulVec (Fin.append u x₂) + w₀ = A.mulVec s + w₀))) true ≤
      (q : ℝ≥0∞) ^ l * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  have hstep (x₂ : Fin l → ZMod q) :
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l)) (ZMod q))).bind fun A =>
        PMF.pure (decide (A.mulVec (Fin.append (u - fun i => s (Fin.castAdd l i))
          (x₂ - fun j => s (Fin.natAdd k j))) = 0))) true ≤
        ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    refine Probability.prob_uniform_matrix_mulVec_eq_le ?_ 0
    intro hzero
    exact hne (funext fun i => by simpa [sub_eq_zero] using congrFun hzero (Fin.castAdd l i))
  have hsum :
      (∑ x₂ : Fin l → ZMod q, ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin (k + l))
        (ZMod q))).bind fun A => PMF.pure (decide (A.mulVec (Fin.append
        (u - fun i => s (Fin.castAdd l i)) (x₂ - fun j => s (Fin.natAdd k j))) = 0))) true) ≤
        (q : ℝ≥0∞) ^ l * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    refine (Finset.sum_le_sum fun x₂ _ => hstep x₂).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, Nat.cast_pow]
  exact (idealGame_zeroResidual_le_sum_sub w₀ s u).trans hsum

private theorem idealGame_zeroResidualDistinguisher_true_le
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] (w₀ : ∀ κ, Fin (m κ) → ZMod (q κ))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (κ : ℕ) :
    ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).idealGame
      (PMF.pure (w₀ κ)) (zeroResidualDistinguisher m k l q w₀ κ)) true ≤
      ((q κ : ℝ≥0∞) ^ k κ)⁻¹ +
        ((q κ ^ k κ - 1 : ℕ) : ℝ≥0∞) * ((q κ : ℝ≥0∞) ^ k κ)⁻¹ *
          ((q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹) := by
  classical
  simp only [FuzzyExtractor.idealGame, Game.withSetup, FuzzyExtractor.idealExperiment,
    lweFuzzyExtractor, decodeThenExtract, zeroResidualDistinguisher, pmf_norm,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_unit]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun s _ => ?_
  rw [PMF.bind_comm, PMF.bind_apply, tsum_fintype]
  let s₁ : Fin (k κ) → ZMod (q κ) := fun i => s (Fin.castAdd (l κ) i)
  let F : (Fin (k κ) → ZMod (q κ)) → ℝ≥0∞ := fun u =>
    ((PMF.uniformOfFintype (_root_.Matrix (Fin (m κ)) (Fin (k κ + l κ))
      (ZMod (q κ)))).bind fun A => PMF.pure (decide (∃ x₂ : Fin (l κ) → ZMod (q κ),
        A.mulVec (Fin.append u x₂) + w₀ κ = A.mulVec s + w₀ κ))) true
  have hcard : Fintype.card (Fin (k κ) → ZMod (q κ)) = q κ ^ k κ := by
    simp [Fintype.card_fin, ZMod.card]
  have hsum : ∑ u ∈ Finset.univ.erase s₁, F u ≤
      ((q κ ^ k κ - 1 : ℕ) : ℝ≥0∞) * ((q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹) := by
    refine (Finset.sum_le_sum (g := fun _ => ((q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹))
      fun u hu => ?_).trans_eq ?_
    · simpa [F] using idealGame_zeroResidual_fixed_s (w₀ κ) s u (Finset.ne_of_mem_erase hu)
    · simp [Finset.sum_const, Finset.card_erase_of_mem, hcard, nsmul_eq_mul]
  have h1 : F s₁ + ∑ u ∈ Finset.univ.erase s₁, F u ≤
      1 + ((q κ ^ k κ - 1 : ℕ) : ℝ≥0∞) * ((q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹) :=
    add_le_add (PMF.coe_le_one _ _) hsum
  calc ∑ u : Fin (k κ) → ZMod (q κ),
        (PMF.uniformOfFintype (Fin (k κ) → ZMod (q κ)) u) * F u
      = ((q κ : ℝ≥0∞) ^ k κ)⁻¹ * (F s₁ + ∑ u ∈ Finset.univ.erase s₁, F u) := by
        simp only [PMF.uniformOfFintype_apply, hcard, Nat.cast_pow, ← Finset.mul_sum]
        rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ s₁)]
    _ ≤ ((q κ : ℝ≥0∞) ^ k κ)⁻¹ *
          (1 + ((q κ ^ k κ - 1 : ℕ) : ℝ≥0∞) *
            ((q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹)) := by gcongr
    _ = ((q κ : ℝ≥0∞) ^ k κ)⁻¹ +
          ((q κ ^ k κ - 1 : ℕ) : ℝ≥0∞) * ((q κ : ℝ≥0∞) ^ k κ)⁻¹ *
            ((q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹) := by ring

/-- In the ideal game on `PMF.pure (w₀ κ)`, `zeroResidualDistinguisher` outputs `true` with
probability at most `((q κ : ℝ≥0) ^ k κ)⁻¹ + (q κ : ℝ≥0) ^ l κ * ((2 : ℝ≥0) ^ m κ)⁻¹`. -/
theorem idealGame_zeroResidualDistinguisher_le
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] (w₀ : ∀ κ, Fin (m κ) → ZMod (q κ))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (κ : ℕ) :
    Game.succProbability
      ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).idealGame (PMF.pure (w₀ κ))
        (zeroResidualDistinguisher m k l q w₀ κ)) ≤
      ((q κ : ℝ≥0) ^ k κ)⁻¹ + (q κ : ℝ≥0) ^ l κ * ((2 : ℝ≥0) ^ m κ)⁻¹ := by
  have hqpos : (0 : ℝ≥0∞) < q κ := Nat.cast_pos.mpr (NeZero.pos (q κ))
  have hne0 : (q κ : ℝ≥0∞) ^ k κ ≠ 0 := pow_ne_zero _ (ne_of_gt hqpos)
  have hsub : ((q κ ^ k κ - 1 : ℕ) : ℝ≥0∞) * ((q κ : ℝ≥0∞) ^ k κ)⁻¹ ≤ 1 := by
    calc ((q κ ^ k κ - 1 : ℕ) : ℝ≥0∞) * ((q κ : ℝ≥0∞) ^ k κ)⁻¹
        ≤ (q κ : ℝ≥0∞) ^ k κ * ((q κ : ℝ≥0∞) ^ k κ)⁻¹ := by
          gcongr
          exact_mod_cast Nat.sub_le (q κ ^ k κ) 1
      _ = 1 := ENNReal.mul_inv_cancel hne0 (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  have hcoe : ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).idealGame
      (PMF.pure (w₀ κ)) (zeroResidualDistinguisher m k l q w₀ κ)) true ≤
      ((q κ : ℝ≥0∞) ^ k κ)⁻¹ + (q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹ :=
    (idealGame_zeroResidualDistinguisher_true_le w₀ decode κ).trans (by
      calc ((q κ : ℝ≥0∞) ^ k κ)⁻¹ + ((q κ ^ k κ - 1 : ℕ) : ℝ≥0∞) * ((q κ : ℝ≥0∞) ^ k κ)⁻¹ *
              ((q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹)
          ≤ ((q κ : ℝ≥0∞) ^ k κ)⁻¹ + 1 * ((q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹) := by
            gcongr
        _ = ((q κ : ℝ≥0∞) ^ k κ)⁻¹ + (q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹ := by
            rw [one_mul])
  have htop1 : ((q κ : ℝ≥0∞) ^ k κ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hne0
  have htop2 : (q κ : ℝ≥0∞) ^ l κ * ((2 : ℝ≥0∞) ^ m κ)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero))
  refine (ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨htop1, htop2⟩) hcoe).trans_eq ?_
  rw [ENNReal.toNNReal_add htop1 htop2]
  simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
    ENNReal.toNNReal_natCast, ENNReal.toNNReal_ofNat]

/-- Concrete security-advantage lower bound for `zeroResidualDistinguisher` on the deterministic
source `PMF.pure (w₀ κ)`. Combine with `Game.IndistinguishableWithin.not_of_lt` to refute concrete
indistinguishability. -/
theorem securityAdvantage_zeroResidualDistinguisher_ge
    {m k l q : ℕ → ℕ} [∀ κ, NeZero (q κ)] (w₀ : ∀ κ, Fin (m κ) → ZMod (q κ))
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + l κ)) (ZMod (q κ)) →
      (Fin (m κ) → ZMod (q κ)) → ProbComp (Option (Fin (k κ + l κ) → ZMod (q κ))))
    (κ : ℕ) :
    1 - ((q κ : ℝ) ^ k κ)⁻¹ - (q κ : ℝ) ^ l κ * ((2 : ℝ) ^ m κ)⁻¹ ≤
      ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).securityAdvantage
        (PMF.pure (w₀ κ)) (zeroResidualDistinguisher m k l q w₀ κ) : ℝ) := by
  have hideal : ((lweFuzzyExtractor (m κ) (k κ) (l κ) (q κ) (decode κ)).idealGame
      (PMF.pure (w₀ κ)) (zeroResidualDistinguisher m k l q w₀ κ) true).toReal ≤
      ((q κ : ℝ) ^ k κ)⁻¹ + (q κ : ℝ) ^ l κ * ((2 : ℝ) ^ m κ)⁻¹ := by
    have h := NNReal.coe_le_coe.mpr (idealGame_zeroResidualDistinguisher_le w₀ decode κ)
    simpa [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)] using h
  rw [FuzzyExtractor.securityAdvantage, realGame_zeroResidualDistinguisher_eq_pure_true,
    Game.coe_advantage_pure_true_left]
  linarith

private def zeroResidualWordCheck (m k w : ℕ) (kword hword : List Bool) : Bool :=
  (List.range m).all fun i =>
    decide
      (((List.range k).map fun j =>
          Cslib.Matrix.binaryEntry (k + 1) w hword i (j + 1) *
            Cslib.Matrix.binaryEntry k w kword 0 j).sum % (2 ^ w) =
        Cslib.Matrix.binaryEntry (k + 1) w hword i 0)

private theorem zeroResidualWordCheck_eq {m k w : ℕ → ℕ}
    (x : LWEFamily.Input m k (fun _ => 0) w) :
    pure (zeroResidualWordCheck (m x.secParam) (k x.secParam) (w x.secParam)
        (LWEFamily.keyWord x.key) (LWEFamily.helperWord x.helper)) =
      zeroResidualDistinguisher m k (fun _ => 0) (fun κ => 2 ^ w κ) (fun _ => 0)
        x.secParam x.key x.helper := by
  obtain ⟨κ, r, ⟨A, c, ⟨⟩⟩⟩ := x
  classical
  have hc (i : Fin (m κ)) := LWE.binaryEntry_toBinary_augmentedMatrix_zero A c i
  have hA (i : Fin (m κ)) (j : Fin (k κ)) := LWE.binaryEntry_toBinary_augmentedMatrix_succ A c i j
  have hr (j : Fin (k κ)) :
      (Cslib.Matrix.binaryEntry (k κ) (w κ) (LWEFamily.keyWord r) 0 j.val : ZMod (2 ^ w κ)) =
        r j := by
    simpa [LWEFamily.keyWord] using Cslib.Matrix.binaryEntry_toBinary
      (_root_.Matrix.of fun _ : Fin 1 => r) 0 j
  have hrow (i : Fin (m κ)) :
      (((List.range (k κ)).map fun j =>
          Cslib.Matrix.binaryEntry (k κ + 1) (w κ) (LWEFamily.helperWord ⟨A, c, ()⟩) i.val (j + 1) *
            Cslib.Matrix.binaryEntry (k κ) (w κ) (LWEFamily.keyWord r) 0 j).sum % (2 ^ w κ) =
        Cslib.Matrix.binaryEntry (k κ + 1) (w κ) (LWEFamily.helperWord ⟨A, c, ()⟩) i.val 0) ↔
        (A.mulVec r) i = c i := by
    have hlt : Cslib.Matrix.binaryEntry (k κ + 1) (w κ)
        (LWEFamily.helperWord ⟨A, c, ()⟩) i.val 0 < 2 ^ w κ :=
      Cslib.Matrix.binaryEntry_lt _ _ _ _ _
    have hcast : ((((List.range (k κ)).map fun j =>
        Cslib.Matrix.binaryEntry (k κ + 1) (w κ) (LWEFamily.helperWord ⟨A, c, ()⟩) i.val (j + 1) *
          Cslib.Matrix.binaryEntry (k κ) (w κ) (LWEFamily.keyWord r) 0 j).sum : ℕ) :
          ZMod (2 ^ w κ)) = (A.mulVec r) i := by
      rw [List.sum_map_range]
      simp only [_root_.Matrix.mulVec, dotProduct, LWEFamily.helperWord, Nat.cast_sum,
        Nat.cast_mul, hA, hr]
      rfl
    rw [← Nat.mod_eq_of_lt hlt, ← ZMod.natCast_eq_natCast_iff', hcast,
      show ((Cslib.Matrix.binaryEntry (k κ + 1) (w κ)
        (LWEFamily.helperWord ⟨A, c, ()⟩) i.val 0 : ℕ) : ZMod (2 ^ w κ)) = c i from hc i]
  have hcheck :
      zeroResidualWordCheck (m κ) (k κ) (w κ) (LWEFamily.keyWord r)
          (LWEFamily.helperWord ⟨A, c, ()⟩) =
        decide (∃ x₂ : Fin 0 → ZMod (2 ^ w κ),
          A.mulVec (Fin.append r x₂) + 0 = c) := by
    have h0 (x₂ : Fin 0 → ZMod (2 ^ w κ)) : Fin.append r x₂ = r := by
      ext idx
      exact Fin.addCases (fun i => Fin.append_left r x₂ i)
        (fun i => absurd i.isLt (Nat.not_lt_zero _)) idx
    have heq : (A.mulVec r = c) ↔
        (∃ x₂ : Fin 0 → ZMod (2 ^ w κ), A.mulVec (Fin.append r x₂) + 0 = c) := by
      simp only [add_zero]
      exact ⟨fun h => ⟨Fin.elim0, by rw [h0, h]⟩, fun ⟨x₂, h⟩ => by rwa [← h0 x₂]⟩
    have hdec_eq : decide (A.mulVec r = c) =
        decide (∃ x₂ : Fin 0 → ZMod (2 ^ w κ), A.mulVec (Fin.append r x₂) + 0 = c) :=
      decide_eq_decide.mpr heq
    rw [← hdec_eq, Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [zeroResidualWordCheck, List.all_eq_true, decide_eq_true_eq, List.mem_range]
    exact ⟨fun h => funext fun i => (hrow i).mp (h i.val i.isLt),
      fun h i hi => (hrow ⟨i, hi⟩).mpr (congrFun h ⟨i, hi⟩)⟩
  simpa only [zeroResidualDistinguisher] using congrArg pure hcheck

/-- `zeroResidualDistinguisher` with zero leftover secret dimension `l = 0`, modulus `2 ^ w`, and
`w₀ = 0` is uniform strict PPT (`LWEFamily.Distinguisher.IsPPT`) whenever `m, k, w` are computable
in polynomial time in unary. -/
theorem isPPT_zeroResidualDistinguisher {m k w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    LWEFamily.Distinguisher.IsPPT
      (zeroResidualDistinguisher m k (fun _ => 0) (fun κ => 2 ^ w κ) (fun _ => 0)) := by
  let encIn := encProd encUnary (encProd encBits encBits)
  have hκ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hsum : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        ((List.range (k q.1.1)).map fun j =>
          Cslib.Matrix.binaryEntry (k q.1.1 + 1) (w q.1.1) q.1.2.2 q.2 (j + 1) *
            Cslib.Matrix.binaryEntry (k q.1.1) (w q.1.1) q.1.2.1 0 j).sum)
      (encProd encIn encUnary) encNat := by
    refine ComputableInPolyTime.matrixBinaryRowDot ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> polytime
  have hmod : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        ((List.range (k q.1.1)).map fun j =>
          Cslib.Matrix.binaryEntry (k q.1.1 + 1) (w q.1.1) q.1.2.2 q.2 (j + 1) *
            Cslib.Matrix.binaryEntry (k q.1.1) (w q.1.1) q.1.2.1 0 j).sum % (2 ^ w q.1.1))
      (encProd encIn encUnary) encNat :=
    ComputableInPolyTime.binary_mod' hsum
      (ComputableInPolyTime.binary_two_pow.comp (hw.comp (hκ.comp (ComputableInPolyTime.fst _ _))))
  have hcent : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        Cslib.Matrix.binaryEntry (k q.1.1 + 1) (w q.1.1) q.1.2.2 q.2 0)
      (encProd encIn encUnary) encNat := by
    refine ComputableInPolyTime.matrixBinaryEntry ?_ ?_ ?_ ?_ ?_ <;> polytime
  have hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        zeroResidualWordCheck (m p.1) (k p.1) (w p.1) p.2.1 p.2.2) encIn encBool :=
    ComputableInPolyTime.allWith (encP := encIn) (encA := encUnary)
      (ComputableInPolyTime.decide_eq' hmod hcent) ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (hm.comp hκ))
  have hwords : ComputableInPolyTime LWEFamily.Input.words
      (LWEFamily.encInput m k (fun _ => 0) w) encIn :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (hdec.comp hwords).isPPTOn.congr fun x => ?_
  simpa only [Function.comp_def, LWEFamily.Input.words] using
    congrArg ProbComp.eval (zeroResidualWordCheck_eq x)

/-- Unconditional asymptotic PPT refutation at the zero-entropy, zero-leftover-dimension boundary:
for `l = fun _ => 0` and deterministic source `PMF.pure 0`, if frequently `1 ≤ w κ`, `1 ≤ k κ`, and
`1 ≤ m κ`, `lweFuzzyExtractor` fails `ComputationallySecure` against
`LWEFamily.Distinguisher.IsPPT`. -/
theorem not_computationallySecure_lweFuzzyExtractor_zero_leftover
    {m k w : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hfreq : ∃ᶠ κ in Filter.atTop, 1 ≤ w κ ∧ 1 ≤ k κ ∧ 1 ≤ m κ)
    (decode : ∀ κ, _root_.Matrix (Fin (m κ)) (Fin (k κ + 0)) (ZMod (2 ^ w κ)) →
      (Fin (m κ) → ZMod (2 ^ w κ)) → ProbComp (Option (Fin (k κ + 0) → ZMod (2 ^ w κ)))) :
    ¬ ComputationallySecure
      (fun κ => lweFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ) (decode κ))
      {fun _ => PMF.pure 0} LWEFamily.Distinguisher.IsPPT := by
  intro hsec
  let D : LWEFamily.Distinguisher m k (fun _ => 0) w :=
    zeroResidualDistinguisher m k (fun _ => 0) (fun κ => 2 ^ w κ) (fun _ => 0)
  have hneg := hsec (fun _ => PMF.pure 0) rfl D (isPPT_zeroResidualDistinguisher hm hk hw)
  refine absurd hneg
    (Cslib.Crypto.not_negligible_of_frequently_ge (by positivity : (1 / 4 : ℝ≥0) ≠ 0) ?_)
  refine hfreq.mono fun κ ⟨hwκ, hkκ, hmκ⟩ => ?_
  have hcoe := idealGame_zeroResidualDistinguisher_true_le (m := m) (k := k) (l := fun _ => 0)
    (q := fun κ => 2 ^ w κ) (fun _ => 0) decode κ
  let N : ℕ := (2 ^ w κ) ^ k κ
  have hN2 : 2 ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) hwκ).trans
    (Nat.le_self_pow (Nat.ne_of_gt hkκ) _)
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have htop1 : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have htop2 : (((N - 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ m κ)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) htop1)
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero))
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop1, htop2⟩)
    (by simpa [N, D] using hcoe)
  rw [ENNReal.toReal_add htop1 htop2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] at hreal
  have h1p : ((N - 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ = 1 - (N : ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp
  have hid : (((lweFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ) (decode κ)).idealGame
      (PMF.pure 0) (D κ)) true).toReal ≤
      (N : ℝ)⁻¹ + (1 - (N : ℝ)⁻¹) * ((2 : ℝ) ^ m κ)⁻¹ := by
    simpa [h1p] using hreal
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hp : (N : ℝ)⁻¹ ≤ 1 / 2 := (inv_anti₀ (by positivity) hN2R).trans_eq (by norm_num)
  have hm2 : (2 : ℝ) ≤ (2 : ℝ) ^ m κ := by
    exact_mod_cast ((by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hmκ)
  have hε : ((2 : ℝ) ^ m κ)⁻¹ ≤ 1 / 2 := (inv_anti₀ (by positivity) hm2).trans_eq (by norm_num)
  have hp0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hε0 : 0 ≤ ((2 : ℝ) ^ m κ)⁻¹ := by positivity
  dsimp only
  rw [← NNReal.coe_le_coe,
    show (lweFuzzyExtractor (m κ) (k κ) 0 (2 ^ w κ) (decode κ)).realGame (PMF.pure 0) (D κ) =
      PMF.pure true from realGame_zeroResidualDistinguisher_eq_pure_true (m := m) (k := k)
        (l := fun _ => 0) (q := fun κ => 2 ^ w κ) (fun _ => 0) decode κ,
    Game.coe_advantage_pure_true_left]
  have hquarter : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  rw [hquarter]
  nlinarith

end ZeroEntropyBreak

end Cslib.Crypto.FuzzyExtractor
