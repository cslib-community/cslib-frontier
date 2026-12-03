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
import CslibFrontier.Foundations.Data.Set.Card

/-!
# Compression of trivalent bit networks

[OpenAI2026MatrixExponentNineFourths, §2.1 and Theorem 2.1] counts vertices and exterior
bits in the size of a trivalent network. Its volume also counts the internal wires.
The tensor-power compression property bounds the size of an exact realization over the
same semiring. The saving exponent and the threshold are uniform over input graphs.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open Filter

variable {K I V E : Type*} [Finite I] [Finite V] [Finite E]

/-- Number of vertices plus the number of named exterior bits. -/
@[expose] public noncomputable def size (_ : OpenBitNetwork K I V E) : ℕ :=
  Nat.card V + Nat.card I

/-- Adding the internal wires can only increase the cost. -/
public theorem size_le_volume (N : OpenBitNetwork K I V E) : N.size ≤ N.volume := by
  simp only [size, volume]
  lia

private theorem sum_ncard_fiber {A B : Type*} [Finite A] [Fintype B] (f : A → B) :
    ∑ v, {a : A | f a = v}.ncard = Nat.card A := by
  simpa using (Set.ncard_eq_sum_ncard_fiberwise (s := Set.univ) (f := f) (t := Finset.univ)
    Set.finite_univ (fun _ _ => Finset.mem_univ _)).symm

/-- In a trivalent network the volume is at most three times the size. Each internal edge
has both ends in the incidence sum, including when the edge is a loop. -/
public theorem Trivalent.volume_le_three_mul_size
    {N : OpenBitNetwork K I V E} (ht : N.Trivalent) : N.volume ≤ 3 * N.size := by
  classical
  let := Fintype.ofFinite V
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  simp only [Finset.sum_add_distrib, sum_ncard_fiber, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card] at h
  simp only [size, volume]
  lia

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
