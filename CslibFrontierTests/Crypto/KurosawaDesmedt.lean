/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.KurosawaDesmedt
import CslibFrontierTests.Crypto.PrimeFieldGroups

set_option linter.privateModule false

/-!
# Kurosawa–Desmedt KEM: boundary checks on `ZMod 7`

Concrete `decide` and numeric boundary tests in `ZMod 7` (`PrimeFieldGroups.primeFields`, generator
`1`, secondary base `u = 3`, fixed tag function `t(a, b) = a + b`):

1. **KEM encapsulation/decapsulation boundary**: `(kdKEM primeFields d₇ tag₇).decaps` recovers
   the raw encapsulated group key for every `u, r : ZMod 7` (including degenerate `u = 0` and
   `u = 1`); distinct secret keys `sk₁ = (1, 2, 3, 4)` and `sk₂ = (4, 1, 3, 4)` sharing the same
   public key agree on the Diffie–Hellman ciphertext `(2, 6)` but disagree on the non-Diffie–Hellman
   ciphertext `(2, 4)`.
2. **Tag-collision witness and distinct-tag single-input inequality**: `(2, 5) = 2 • (1, 6)`
   collides on tag `0` with `(1, 6)` and doubles its decapsulated key, whereas `(2, 4) = 2 • (1, 2)`
   has a distinct tag (`tag₇ 2 4 = 6 ≠ 3 = tag₇ 1 2`) and satisfies the single-input inequality
   `decaps tag₇ sk₁ (ct 2 4) ≠ 2 • decaps tag₇ sk₁ (ct 1 2)`.
3. **Concrete `< 1` regime check**: instantiating `advantage_kdKEM_cpaExperiment_le` on
   `constFalseAdv` yields the explicit upper bound `ddhAdvantage ... (kdCPAToDDH ...) +
   ddhAdvantage ... (kdCPAToDDHRand ...) + (primeFields.order d₇ : ℝ≥0)⁻¹ = 1 / 7 < 1`.
-/

namespace CslibFrontierTests.Crypto.KurosawaDesmedt

open Cslib Cslib.Crypto Cslib.Crypto.KurosawaDesmedt Probability
  CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal

/-- The prime `7` as group parameters. -/
private abbrev d₇ : PrimeDesc := ⟨7, by decide⟩

/-- The tag function `t(a, b) = a + b`. -/
private def tag₇ (a b : ZMod 7) : ZMod 7 := a + b

/-- The secret key `(1, 2, 3, 4)`. -/
private def sk₁ : SecretKey primeFields d₇ := ⟨1, 2, 3, 4⟩

/-- The secret key `(4, 1, 3, 4)`, with the same public key as `sk₁` for `u = 3`. -/
private def sk₂ : SecretKey primeFields d₇ := ⟨4, 1, 3, 4⟩

/-- A ciphertext in `ZMod 7`. -/
private def ct (a b : ZMod 7) : Ciphertext primeFields d₇ := ⟨a, b⟩

/-- Constant-`false` KEM distinguisher for the concrete `1 / 7 < 1` regime bound. -/
private noncomputable def constFalseAdv :
    KEM.Challenge (PublicKey primeFields d₇) (Ciphertext primeFields d₇) (ZMod 7) →
      ProbComp Bool :=
  fun _ => pure false

/-! ### `kdKEM` round-trip and valid vs. invalid ciphertexts -/

example :
    (∀ u r : ZMod 7,
      (kdKEM primeFields d₇ tag₇).decaps sk₁ (encapsCt (publicKey sk₁ u) r) =
        some (encapsKey tag₇ (publicKey sk₁ u) r)) ∧
    publicKey sk₁ (3 : ZMod 7) = publicKey sk₂ (3 : ZMod 7) ∧
    (kdKEM primeFields d₇ tag₇).decaps sk₁ (ct 2 6) =
      (kdKEM primeFields d₇ tag₇).decaps sk₂ (ct 2 6) ∧
    (kdKEM primeFields d₇ tag₇).decaps sk₁ (ct 2 4) ≠
      (kdKEM primeFields d₇ tag₇).decaps sk₂ (ct 2 4) := by
  simp only [kdKEM, publicKey, PublicKey.mk.injEq]
  decide

/-! ### Tag-collision witness and distinct-tag single-input inequality -/

example :
    tag₇ 2 5 = tag₇ 1 6 ∧
    decaps tag₇ sk₁ (ct 2 5) = 2 • decaps tag₇ sk₁ (ct 1 6) ∧
    tag₇ 2 4 ≠ tag₇ 1 2 ∧
    decaps tag₇ sk₁ (ct 2 4) ≠ 2 • decaps tag₇ sk₁ (ct 1 2) := by
  decide

/-! ### Concrete `ZMod 7` CPA-bound `< 1` regime check -/

example :
    Experiment.advantage
        ((kdKEM primeFields d₇ tag₇).cpaExperiment
          ((fun ζ : ZMod (primeFields.order d₇) => ζ • primeFields.generator d₇) <$>
            ($ᵗ ZMod (primeFields.order d₇))) constFalseAdv false)
        ((kdKEM primeFields d₇ tag₇).cpaExperiment
          ((fun ζ : ZMod (primeFields.order d₇) => ζ • primeFields.generator d₇) <$>
            ($ᵗ ZMod (primeFields.order d₇))) constFalseAdv true) ≤
      ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
        (kdCPAToDDH primeFields d₇ tag₇ constFalseAdv) +
        ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
          (kdCPAToDDHRand primeFields d₇ constFalseAdv) +
        (primeFields.order d₇ : ℝ≥0)⁻¹ ∧
    ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
      (kdCPAToDDH primeFields d₇ tag₇ constFalseAdv) +
      ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
        (kdCPAToDDHRand primeFields d₇ constFalseAdv) +
      (primeFields.order d₇ : ℝ≥0)⁻¹ < 1 := by
  have hle := advantage_kdKEM_cpaExperiment_le tag₇ constFalseAdv
  have hddh1 :
      ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
        (kdCPAToDDH primeFields d₇ tag₇ constFalseAdv) = 0 := by
    simp only [ddhAdvantage, ddhRealExperiment, ddhRandomExperiment, kdCPAToDDH, constFalseAdv,
      sampleSecretKey, Experiment.advantage, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_const, Game.advantage_self]
  have hddh2 :
      ddhAdvantage (primeFields.order d₇) (primeFields.generator d₇)
        (kdCPAToDDHRand primeFields d₇ constFalseAdv) = 0 := by
    simp only [ddhAdvantage, ddhRealExperiment, ddhRandomExperiment, kdCPAToDDHRand, constFalseAdv,
      sampleSecretKey, Experiment.advantage, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_const, Game.advantage_self]
  have hinv : (primeFields.order d₇ : ℝ≥0)⁻¹ = (7 : ℝ≥0)⁻¹ := by
    have hord : primeFields.order d₇ = 7 := rfl
    rw [hord]; norm_num
  refine ⟨hle, ?_⟩
  rw [hddh1, hddh2, hinv, zero_add, zero_add]
  norm_num

end CslibFrontierTests.Crypto.KurosawaDesmedt
