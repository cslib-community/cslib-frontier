/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.MessageRecovery
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Bounds and Recovery Attacks for Message Recovery

Quantitative bounds and deterministic recovery attacks complementing
`CslibFrontier.Crypto.Computational.Encryption.MessageRecovery` ([BonehShoup2023], Section 2.2.3.1,
Attack Game 2.2, Theorem 2.7, pp. 18–20):

* **Explicit winning-probability bounds** (`succProbability_messageRecoveryExperiment_le`,
  `succProbability_messageRecoveryWordExperiment_le`):
  `Pr[W] ≤ MRadv[A, E] + |M|⁻¹` and the word-level variant with `|M| = 2^(msgLen n)`.
* **Deterministic recovery attacks** (`detRecoveryAdversary`,
  `succProbability_messageRecoveryWordExperiment_detRecoveryAdversary`,
  `messageRecoveryWordAdvantage_detRecoveryAdversary`,
  `advantage_demKeyGameOn_detRecoveryAdversary`): when a deterministic decoder `dec n` recovers
  every `msgLen n`-bit message from supported ciphertexts, `detRecoveryAdversary dec` wins
  `messageRecoveryWordExperiment` with probability `1` and achieves both message-recovery
  advantage and `demKeyGameOn` advantage `1 - 2 ^ (-msgLen n)` (yielding concrete refutations
  via `Game.IndistinguishableWithin.not_of_lt`).

## Model notes

Because `messageRecoveryWordExperiment` runs on non-oracle adversaries (`ProbComp`), meaningful
concrete `Game.IndistinguishableWithin`/`Game.SuccWithin` refutations use bounded-description
machine models (#5285) rather than query-only or time-without-size `Within` predicates.
-/

public section

namespace Cslib.Crypto.Encryption

open Cslib.Probability
open scoped NNReal

section ConcreteBoundsAndAttacks

private theorem succProbability_le_nnDist_add {p : Game} (baseline : ℝ≥0) :
    Game.succProbability p ≤ nnDist (Game.succProbability p) baseline + baseline := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_add, coe_nnDist, NNReal.dist_eq]
  linarith [le_abs_self ((Game.succProbability p : ℝ) - baseline)]

/-- On any finite nonempty message type `M`, message-recovery winning probability is at most
`messageRecoveryAdvantage E sampleKey A + |M|⁻¹`. -/
theorem succProbability_messageRecoveryExperiment_le {K M C : Type} (E : Cipher K M C)
    [Fintype M] [Nonempty M] [DecidableEq M]
    (sampleKey : ProbComp K) (A : C → ProbComp M) :
    Game.succProbability (ProbComp.eval (messageRecoveryExperiment E sampleKey A)) ≤
      messageRecoveryAdvantage E sampleKey A + (Fintype.card M : ℝ≥0)⁻¹ :=
  succProbability_le_nnDist_add _

/-- On `{0, 1}^{msgLen n}`, word-level message-recovery winning probability is at most
`messageRecoveryWordAdvantage msgLen keyLen encryptSym A n + (2 ^ msgLen n)⁻¹`. -/
theorem succProbability_messageRecoveryWordExperiment_le (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym A n)) ≤
      messageRecoveryWordAdvantage msgLen keyLen encryptSym A n +
        (2 ^ msgLen n : ℝ≥0)⁻¹ :=
  succProbability_le_nnDist_add _

/-- Deterministic message-recovery adversary running `dec n ct`. -/
@[expose] def detRecoveryAdversary (dec : ℕ → List Bool → List Bool) :
    ℕ → List Bool → ProbComp (List Bool) :=
  fun n ct => pure (dec n ct)

private theorem eval_messageRecoveryWordExperiment_detRecoveryAdversary
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (dec : ℕ → List Bool → List Bool) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        dec n ct = m) :
    ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym
      (detRecoveryAdversary dec) n) = PMF.pure true := by
  simp only [messageRecoveryWordExperiment, detRecoveryAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun m hm => ?_
  have hmLen : m.length = msgLen n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList (msgLen n) ▸ hm)
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  simp [hrec k hk m hmLen ct hct]

/-- Exact winning probability `1` for `detRecoveryAdversary dec` whenever `dec n` recovers every
`msgLen n`-bit message from supported ciphertexts. -/
theorem succProbability_messageRecoveryWordExperiment_detRecoveryAdversary
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (dec : ℕ → List Bool → List Bool) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        dec n ct = m) :
    Game.succProbability (ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym
      (detRecoveryAdversary dec) n)) = 1 := by
  rw [eval_messageRecoveryWordExperiment_detRecoveryAdversary msgLen keyLen encryptSym dec hrec]
  simp [Game.succProbability]

/-- Exact message-recovery advantage `1 - 2 ^ (-msgLen n)` for `detRecoveryAdversary dec` when
`dec n` recovers every `msgLen n`-bit message from supported ciphertexts. -/
theorem messageRecoveryWordAdvantage_detRecoveryAdversary
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (dec : ℕ → List Bool → List Bool) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        dec n ct = m) :
    messageRecoveryWordAdvantage msgLen keyLen encryptSym (detRecoveryAdversary dec) n =
      1 - (2 ^ msgLen n : ℝ≥0)⁻¹ := by
  rw [messageRecoveryWordAdvantage,
    succProbability_messageRecoveryWordExperiment_detRecoveryAdversary msgLen keyLen encryptSym
      dec hrec]
  apply NNReal.eq
  have hle : ((2 ^ msgLen n : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ msgLen n := one_le_pow₀ (by norm_num)
    simpa using inv_le_one_of_one_le₀ hpow
  push_cast at hle
  rw [NNReal.coe_sub hle, coe_nnDist, NNReal.dist_eq, NNReal.coe_one]
  exact abs_of_nonneg (sub_nonneg.mpr hle)

/-- Exact semantic-security advantage `1 - 2 ^ (-msgLen n)` for the Theorem 2.7 reduction on
`detRecoveryAdversary dec` whenever `dec` outputs `msgLen`-bit strings (`hdec_len`) and `dec n`
recovers every `msgLen n`-bit message from supported ciphertexts (`hrec`). Callers obtain concrete
`Game.IndistinguishableWithin` refutations directly via `Game.IndistinguishableWithin.not_of_lt`.
-/
theorem advantage_demKeyGameOn_detRecoveryAdversary
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (dec : ℕ → List Bool → List Bool)
    (hdec_len : ∀ m ct, (dec m ct).length = msgLen m) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        dec n ct = m) :
    Game.advantage
        (ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
          keyLen encryptSym (messageRecoveryWordToDEMAdversary msgLen (detRecoveryAdversary dec))
          false n))
        (ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
          keyLen encryptSym (messageRecoveryWordToDEMAdversary msgLen (detRecoveryAdversary dec))
          true n)) =
      1 - (2 ^ msgLen n : ℝ≥0)⁻¹ := by
  have hlen : ∀ m ct mHat,
      mHat ∈ (ProbComp.eval (detRecoveryAdversary dec m ct)).support → mHat.length = msgLen m := by
    intro m ct mHat hmHat
    simp only [detRecoveryAdversary, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hmHat
    subst hmHat
    exact hdec_len m ct
  rw [← messageRecoveryWordAdvantage_eq_demKeyGameOn msgLen keyLen encryptSym
    (detRecoveryAdversary dec) hlen n]
  exact messageRecoveryWordAdvantage_detRecoveryAdversary msgLen keyLen encryptSym dec hrec

end ConcreteBoundsAndAttacks

end Cslib.Crypto.Encryption
