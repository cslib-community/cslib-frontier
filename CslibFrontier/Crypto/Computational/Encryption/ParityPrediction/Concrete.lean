/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.ParityPrediction
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Bounds and Prediction Attacks for Parity Prediction

Quantitative winning-probability bounds and deterministic parity-prediction attacks complementing
`CslibFrontier.Crypto.Computational.Encryption.ParityPrediction` ([BonehShoup2023], Section 2.2.3.2,
Attack Game 2.3, Theorem 2.8, pp. 20–22):

* **Explicit winning-probability bounds** (`succProbability_parityExperiment_le`,
  `succProbability_parityWordExperiment_le`):
  `Pr[W] ≤ Parityadv[A, E] + 1 / 2` via `Game.succProbability_le_add_of_advantage_le`.
* **Deterministic parity-prediction attacks** (`parityPredictor`,
  `succProbability_parityWordExperiment_parityPredictor`, `parityWordAdvantage_parityPredictor`,
  `advantage_demKeyGameOn_parityPredictor`): when a deterministic predictor `pred n` agrees with
  `BitString.wordParity m` on supported ciphertexts, `parityPredictor pred` wins
  `parityWordExperiment` with probability `1` and advantage `1 / 2`, and the Theorem 2.8 reduction
  achieves exact `demKeyGameOn` distinguishing advantage `1` whenever `1 ≤ msgLen n` (yielding
  concrete refutations via `Game.IndistinguishableWithin.not_of_lt`).

## Model notes

Because `parityWordExperiment` runs on non-oracle adversaries (`ProbComp`), meaningful concrete
`Game.IndistinguishableWithin`/`Game.SuccWithin` refutations use bounded-description machine models
(#5285) rather than query-only or time-without-size `Within` predicates.
-/

public section

namespace Cslib.Crypto.Encryption

open Cslib.Probability
open scoped NNReal

section ConcreteBoundsAndAttacks

private theorem succProbability_le_guessingAdvantage_add_half (p : Game) :
    Game.succProbability p ≤ Game.guessingAdvantage p + (1 / 2 : ℝ≥0) := by
  have hle : Game.succProbability p ≤
      Game.succProbability (PMF.uniformOfFintype Bool) + Game.guessingAdvantage p :=
    Game.succProbability_le_add_of_advantage_le
      (g₀ := p) (g₁ := PMF.uniformOfFintype Bool) le_rfl
  have hhalf : Game.succProbability (PMF.uniformOfFintype Bool) = (1 / 2 : ℝ≥0) := by
    apply NNReal.coe_injective
    simp [Game.succProbability, ENNReal.toNNReal_ofNat]
  exact hle.trans_eq (by rw [hhalf, add_comm])

/-- On `BitString L`, parity-prediction winning probability is at most
`parityAdvantage E sampleKey A + 1 / 2`. -/
theorem succProbability_parityExperiment_le {K C : Type} {L : ℕ}
    (E : Cipher K (BitString L) C) (sampleKey : ProbComp K) (A : C → ProbComp Bool) :
    Game.succProbability (ProbComp.eval (parityExperiment E sampleKey A)) ≤
      parityAdvantage E sampleKey A + (1 / 2 : ℝ≥0) :=
  succProbability_le_guessingAdvantage_add_half _

/-- On `{0, 1}^{msgLen n}`, word-level parity-prediction winning probability is at most
`parityWordAdvantage msgLen keyLen encryptSym A n + 1 / 2`. -/
theorem succProbability_parityWordExperiment_le (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym A n)) ≤
      parityWordAdvantage msgLen keyLen encryptSym A n + (1 / 2 : ℝ≥0) :=
  succProbability_le_guessingAdvantage_add_half _

/-- Deterministic parity predictor running `pred n ct`. -/
@[expose] def parityPredictor (pred : ℕ → List Bool → Bool) :
    ℕ → List Bool → ProbComp Bool :=
  fun n ct => pure (pred n ct)

private theorem eval_parityWordExperiment_parityPredictor
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool) {n : ℕ}
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m) :
    ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym
      (parityPredictor pred) n) = PMF.pure true := by
  simp only [parityWordExperiment, parityPredictor, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun m hm => ?_
  have hmLen : m.length = msgLen n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList (msgLen n) ▸ hm)
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  simp [hpar k hk m hmLen ct hct]

/-- Exact winning probability `1` for `parityPredictor pred` whenever `pred n` predicts the
message parity on all supported ciphertexts of `msgLen n`-bit messages. -/
theorem succProbability_parityWordExperiment_parityPredictor
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool) {n : ℕ}
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m) :
    Game.succProbability (ProbComp.eval (parityWordExperiment msgLen keyLen encryptSym
      (parityPredictor pred) n)) = 1 := by
  rw [eval_parityWordExperiment_parityPredictor msgLen keyLen encryptSym pred hpar]
  simp [Game.succProbability]

/-- Exact parity-prediction advantage `1 / 2` for `parityPredictor pred` whenever `pred n`
predicts message parity on supported ciphertexts. -/
theorem parityWordAdvantage_parityPredictor
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool) {n : ℕ}
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m) :
    parityWordAdvantage msgLen keyLen encryptSym (parityPredictor pred) n = (1 / 2 : ℝ≥0) := by
  apply NNReal.eq
  rw [parityWordAdvantage, Game.coe_guessingAdvantage,
    succProbability_parityWordExperiment_parityPredictor msgLen keyLen encryptSym pred hpar]
  norm_num

/-- Exact semantic-security advantage `1` for the Theorem 2.8 reduction on `parityPredictor pred`
whenever `1 ≤ msgLen n` and `pred n` predicts message parity on supported ciphertexts (`hpar`).
Callers obtain concrete `Game.IndistinguishableWithin` refutations directly via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_demKeyGameOn_parityPredictor
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (pred : ℕ → List Bool → Bool) {n : ℕ} (hn : 1 ≤ msgLen n)
    (hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        pred n ct = BitString.wordParity m) :
    Game.advantage
        (ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
          keyLen encryptSym (parityWordToDEMAdversary msgLen (parityPredictor pred)) false n))
        (ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
          keyLen encryptSym (parityWordToDEMAdversary msgLen (parityPredictor pred)) true n)) =
      1 := by
  have hhalf :=
    parityWordAdvantage_eq_half_mul_demKeyGameOn msgLen keyLen encryptSym
      (parityPredictor pred) hn
  rw [parityWordAdvantage_parityPredictor msgLen keyLen encryptSym pred hpar] at hhalf
  apply NNReal.coe_injective
  rw [NNReal.coe_one]
  have h12 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [h12] at hhalf
  linarith

end ConcreteBoundsAndAttacks

end Cslib.Crypto.Encryption
