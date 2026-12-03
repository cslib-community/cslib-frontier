/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

/-!
# Compression of trivalent bit networks

[OpenAI2026MatrixExponentNineFourths, §2.1 and Theorem 2.1] counts vertices and exterior
bits in the size of a trivalent network. Its volume also counts the internal wires.
The tensor-power compression property bounds the size of an exact realization over the
same semiring. The saving exponent and the threshold are uniform over input graphs.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open Filter

/-- The conclusion of [OpenAI2026MatrixExponentNineFourths, Theorem 2.1]. For each requested
exterior charge the saving exponent is fixed. The bound `d ≤ n ^ δ` holds at every positive
exponent `δ` for all sufficiently large base sizes, uniformly over networks. The output
realizes the tensor power on independently labeled exterior bits. -/
@[expose] public def HasTensorPowerCompression (K : Type) [CommSemiring K] : Prop :=
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ (I V E : Type) [Fintype I] [Fintype V] [Fintype E] [DecidableEq E]
      (N : OpenBitNetwork K I V E), N.Trivalent → n ≤ Nat.card I →
      (N.size : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ) →
      ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (n : ℝ) ^ δ ∧
        ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq E')
          (M : OpenBitNetwork K (Fin d × I) V' E'), M.Trivalent ∧
          (∀ x, M.contraction x = ∏ i : Fin d, N.contraction (fun a => x (i, a))) ∧
          let h : ℝ := Nat.clog 2 n
          (M.size : ℝ) ≤ d * ((N.size : ℝ) * h ^ (-γ) + Nat.card I * h ^ η)

end Cslib.Circuits.Frontier.OpenBitNetwork
