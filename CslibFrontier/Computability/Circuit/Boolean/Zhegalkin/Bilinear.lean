/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Rank
import CslibFrontier.Tactic.SumRing

/-!
# Bilinear decompositions as shared XOR–AND circuits

A bilinear map `𝔽₂ᵃ × 𝔽₂ᵇ → 𝔽₂ᵐ` is given by its coefficient tensor
`T : Cslib.Tensor Bool (Fin a) (Fin b) (Fin m)`; output `o` at `(x, y)` is `T.bil x y o`. A rank
decomposition `Cslib.Tensor.Rank r T` writes `T` as a restriction of the unit tensor, that is, as
a sum of `r` rank-one tensors `∑ k, α k i * β k j * γ o k`. It computes the whole output vector
with the `r` products `⟨α k, x⟩ * ⟨β k, y⟩`: output `o` is the sum of the products with
`γ o k = 1`. A product used by several outputs is computed once, so the map has multiplicative
complexity at most `r`, and the circuit is quadratic.

The circuit inputs are `Fin (a + b)`, the `x` block followed by the `y` block.

## Main definitions

* `Cslib.Circuits.Boolean.Zhegalkin.bilinearMap`: the bilinear map `Cslib.Tensor.bil` of a tensor
  on the circuit inputs.
* `Cslib.Circuits.Boolean.Zhegalkin.restrictionCircuit`: the quadratic circuit with one AND gate
  per rank-one term of a restriction of the unit tensor.

## Main results

* `Cslib.Circuits.Boolean.Zhegalkin.eval_restrictionCircuit`: the circuit computes every output of
  the bilinear map of the restriction.
* `Cslib.Circuits.Boolean.Zhegalkin.multiplicativeComplexity_bilinearMap_le_rank`,
  `Cslib.Circuits.Boolean.Zhegalkin.quadraticMultiplicativeComplexity_bilinearMap_le_rank`:
  the bilinear rank `Cslib.Tensor.rank T` bounds both costs of the whole output vector.

## References

* [Y. Obuchi, *Bilinear Maps in Fewer AND Gates than Rank*][Obuchi2026Bilinear]
* [J. Boyar, M. G. Find, *Multiplicative complexity of vector valued Boolean
  functions*][BoyarFind2018]
-/

public section

namespace Cslib.Circuits.Boolean.Zhegalkin

open Finset

variable {a b m r : ℕ}

/-- The bilinear map `𝔽₂ᵃ × 𝔽₂ᵇ → 𝔽₂ᵐ` of the tensor `T` on the inputs `Fin (a + b)`: the first
`a` inputs are `x` and the last `b` inputs are `y`, and output `o` is
`T.bil x y o = ∑ i j, T i j o * x i * y j`. -/
@[expose] def bilinearMap (T : Tensor Bool (Fin a) (Fin b) (Fin m)) (z : Fin (a + b) → Bool) :
    Fin m → Bool :=
  T.bil (fun i => z (Fin.castAdd b i)) (fun j => z (Fin.natAdd a j))

/-- The quadratic circuit of the restriction `Tensor.restrict α β γ (Tensor.unit r)`: AND gate `k`
is `⟨α k, x⟩ * ⟨β k, y⟩`, and output `o` adds the gates `k` with `γ o k = 1`. -/
@[expose] def restrictionCircuit (α : Matrix (Fin r) (Fin a) Bool) (β : Matrix (Fin r) (Fin b) Bool)
    (γ : Matrix (Fin m) (Fin r) Bool) : XorAndCircuit (a + b) m :=
  XorAndCircuit.ofProducts (fun k => ⟨false, Fin.append (α k) 0, Fin.elim0⟩)
    (fun k => ⟨false, Fin.append 0 (β k), Fin.elim0⟩) (fun o => ⟨false, 0, γ o⟩)

section RestrictionCircuit

variable (α : Matrix (Fin r) (Fin a) Bool) (β : Matrix (Fin r) (Fin b) Bool)
  (γ : Matrix (Fin m) (Fin r) Bool)

theorem restrictionCircuit_isQuadratic : (restrictionCircuit α β γ).IsQuadratic :=
  XorAndCircuit.ofProducts_isQuadratic _ _ _

@[simp] theorem size_restrictionCircuit : (restrictionCircuit α β γ).size = r := rfl

/-- The circuit of a rank decomposition computes every output of the bilinear map. -/
theorem eval_restrictionCircuit :
    (restrictionCircuit α β γ).eval = bilinearMap (Tensor.restrict α β γ (Tensor.unit r)) := by
  funext z o
  have hf : ∀ y : Bool, false + y = y := fun y => by cases y <;> rfl
  have hg (k : Fin r) : (restrictionCircuit α β γ).gateValues z k =
      (∑ i, α k i * z (Fin.castAdd b i)) * ∑ j, β k j * z (Fin.natAdd a j) :=
    (XorAndCircuit.gateValues_ofProducts z _ _ _ k).trans
      (by simp [AffineForm.eval, Fin.sum_univ_add, hf])
  change (⟨false, 0, γ o⟩ : AffineForm (a + b) r).eval z
    ((restrictionCircuit α β γ).gateValues z) = _
  simp only [AffineForm.eval, hg, bilinearMap, Tensor.bil, Tensor.restrict_unit, Pi.zero_apply,
    zero_mul, sum_const_zero, hf]
  sum_ring

end RestrictionCircuit

/-- The bilinear rank of a tensor bounds the multiplicative complexity of the whole output vector
of its bilinear map. -/
theorem multiplicativeComplexity_bilinearMap_le_rank (T : Tensor Bool (Fin a) (Fin b) (Fin m)) :
    multiplicativeComplexity (bilinearMap T) ≤ T.rank := by
  obtain ⟨α, β, γ, h⟩ := Tensor.rank_spec T
  have := (restrictionCircuit α β γ).multiplicativeComplexity_eval_le
  rwa [eval_restrictionCircuit, h] at this

/-- The bilinear rank of a tensor bounds the quadratic multiplicative complexity of the whole
output vector of its bilinear map. -/
theorem quadraticMultiplicativeComplexity_bilinearMap_le_rank
    (T : Tensor Bool (Fin a) (Fin b) (Fin m)) :
    quadraticMultiplicativeComplexity (bilinearMap T) ≤ T.rank := by
  obtain ⟨α, β, γ, h⟩ := Tensor.rank_spec T
  have := (restrictionCircuit α β γ).quadraticMultiplicativeComplexity_eval_le
    (restrictionCircuit_isQuadratic α β γ)
  rwa [eval_restrictionCircuit, h] at this

/-- The product `x * y` of two bits is one rank-one term, computed with one AND gate. -/
private example :
    multiplicativeComplexity (bilinearMap (Tensor.unit 1 : Tensor Bool _ _ _)) ≤ 1 := by
  have h := multiplicativeComplexity_bilinearMap_le_rank (Tensor.unit 1 : Tensor Bool _ _ _)
  exact h.trans (Tensor.rank_le_iff.mpr (Tensor.IsRestriction.refl _))

end Cslib.Circuits.Boolean.Zhegalkin
