/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Coupling
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Distributions of bounded density

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset

variable {X : Type} {K : ℝ} {μ ν : Law X}

/-- The density of `μ` with respect to `ν` is at most `K`. -/
def DensityAtMost (K : ℝ) (μ ν : Law X) : Prop := ∀ x, μ.mass x ≤ K * ν.mass x

namespace DensityAtMost

theorem of_eq (h : μ = ν) : DensityAtMost 1 μ ν := fun x => by rw [h, one_mul]

theorem mono {K' : ℝ} (h : DensityAtMost K μ ν) (hK : K ≤ K') : DensityAtMost K' μ ν := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hK (ν.mass_nonneg x))

theorem ex_le (h : DensityAtMost K μ ν) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : μ.ex f ≤ K * ν.ex f :=
  Law.ex_le_mul_ex_of_mass_le h hf

theorem pi {V : Type} [Fintype V] {X : V → Type} {K : V → ℝ} {μ ν : ∀ u, Law (X u)} (h : ∀ u,
    DensityAtMost (K u) (μ u) (ν u)) :
    DensityAtMost (∏ u, K u) (.pi μ) (.pi ν) := fun x => by
  rw [Law.mass_pi, Law.mass_pi, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun u _ => Law.mass_nonneg _ _) fun u _ => h u (x u)

/-- Functions of independent choices, one at each node. -/
theorem pi_map {V : Type} [Fintype V] {Ω X : V → Type} {ρ : ∀ u, Law (Ω u)} {y : ∀ u,
    Ω u → X u} {ν : ∀ u, Law (X u)}
    (h : ∀ u, DensityAtMost K ((ρ u).map (y u)) (ν u)) :
    DensityAtMost (K ^ Fintype.card V) ((Law.pi ρ).map fun ω u => y u (ω u)) (.pi ν) := by
  simpa only [prod_const, card_univ, Law.pi_map] using pi h

end DensityAtMost

end MonotoneMatching

end Cslib.CryptoNotes
