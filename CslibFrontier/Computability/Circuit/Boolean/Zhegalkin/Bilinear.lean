/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity

/-!
# Bilinear decompositions as shared XOR–AND circuits

A bilinear map `𝔽₂ᵃ × 𝔽₂ᵇ → 𝔽₂ᵐ` is given by its coefficient tensor `φ`; output `o` at `(x, y)` is
`∑ i j, φ i j o * x i * y j`. A decomposition of `φ` into `r` rank-one tensors
`u ρ ⊗ v ρ ⊗ w ρ` computes the whole output vector with the `r` products
`⟨u ρ, x⟩ * ⟨v ρ, y⟩`: output `o` is the sum of the products with `w ρ o = 1`. A product used by
several outputs is computed once, so the map has multiplicative complexity at most `r`, and the
circuit is quadratic.

The circuit inputs are `Fin (a + b)`, the `x` block followed by the `y` block.

## Main definitions

* `Cslib.Circuits.Boolean.Zhegalkin.bilinearMap`: the bilinear map with a given coefficient tensor.
* `Cslib.Circuits.Boolean.Zhegalkin.BilinearDecomposition`: a decomposition of a coefficient tensor
  into `r` rank-one tensors.
* `Cslib.Circuits.Boolean.Zhegalkin.BilinearDecomposition.toXorAndCircuit`: the quadratic circuit
  with one AND gate per rank-one term.

## Main results

* `Cslib.Circuits.Boolean.Zhegalkin.BilinearDecomposition.eval_toXorAndCircuit`: the circuit
  computes every output of the bilinear map.
* `Cslib.Circuits.Boolean.Zhegalkin.BilinearDecomposition.multiplicativeComplexity_le`,
  `Cslib.Circuits.Boolean.Zhegalkin.BilinearDecomposition.quadraticMultiplicativeComplexity_le`:
  a decomposition into `r` terms bounds both costs of the whole output vector by `r`.

## References

* [Y. Obuchi, *Bilinear Maps in Fewer AND Gates than Rank*][Obuchi2026Bilinear]
* [J. Boyar, M. G. Find, *Multiplicative complexity of vector valued Boolean
  functions*][BoyarFind2018]
-/

public section

namespace Cslib.Circuits.Boolean.Zhegalkin

open Finset

variable {a b m r : ℕ}

/-- The bilinear map `𝔽₂ᵃ × 𝔽₂ᵇ → 𝔽₂ᵐ` with coefficient tensor `φ`, on the inputs `Fin (a + b)`:
the first `a` inputs are `x` and the last `b` inputs are `y`, and output `o` is
`∑ i j, φ i j o * x i * y j`. -/
@[expose] def bilinearMap (φ : Fin a → Fin b → Fin m → Bool) (z : Fin (a + b) → Bool) :
    Fin m → Bool :=
  fun o => ∑ i, ∑ j, φ i j o * z (Fin.castAdd b i) * z (Fin.natAdd a j)

/-- A decomposition of the coefficient tensor `φ` into `r` rank-one tensors
`left ρ ⊗ right ρ ⊗ output ρ`. -/
structure BilinearDecomposition (φ : Fin a → Fin b → Fin m → Bool) (r : ℕ) where
  /-- The linear form in `x` of each term. -/
  left : Fin r → Fin a → Bool
  /-- The linear form in `y` of each term. -/
  right : Fin r → Fin b → Bool
  /-- The outputs receiving each term. -/
  output : Fin r → Fin m → Bool
  tensor_eq : ∀ i j o, φ i j o = ∑ ρ, left ρ i * right ρ j * output ρ o

namespace BilinearDecomposition

variable {φ : Fin a → Fin b → Fin m → Bool} (D : BilinearDecomposition φ r)

/-- The quadratic circuit with one AND gate `⟨left ρ, x⟩ * ⟨right ρ, y⟩` per term, whose output
`o` adds the gates of the terms with `output ρ o = 1`. -/
@[expose] def toXorAndCircuit : XorAndCircuit (a + b) m :=
  XorAndCircuit.ofProducts (fun ρ => ⟨false, Fin.append (D.left ρ) 0, Fin.elim0⟩)
    (fun ρ => ⟨false, Fin.append 0 (D.right ρ), Fin.elim0⟩)
    (fun o => ⟨false, 0, fun ρ => D.output ρ o⟩)

theorem toXorAndCircuit_isQuadratic : D.toXorAndCircuit.IsQuadratic :=
  XorAndCircuit.ofProducts_isQuadratic _ _ _

@[simp] theorem size_toXorAndCircuit : D.toXorAndCircuit.size = r := rfl

/-- The circuit of a decomposition computes every output of the bilinear map. -/
theorem eval_toXorAndCircuit : D.toXorAndCircuit.eval = bilinearMap φ := by
  funext z o
  have hf : ∀ y : Bool, false + y = y := fun y => by cases y <;> rfl
  have hg (ρ : Fin r) : D.toXorAndCircuit.gateValues z ρ =
      (∑ i, D.left ρ i * z (Fin.castAdd b i)) * ∑ j, D.right ρ j * z (Fin.natAdd a j) :=
    (XorAndCircuit.gateValues_ofProducts z _ _ _ ρ).trans
      (by simp [AffineForm.eval, Fin.sum_univ_add, hf])
  change (⟨false, 0, fun ρ => D.output ρ o⟩ : AffineForm (a + b) r).eval z
    (D.toXorAndCircuit.gateValues z) = _
  simp only [AffineForm.eval, hg, bilinearMap, D.tensor_eq, Pi.zero_apply, zero_mul,
    sum_const_zero, add_zero]
  rw [hf]
  calc ∑ ρ, D.output ρ o * ((∑ i, D.left ρ i * z (Fin.castAdd b i)) *
        ∑ j, D.right ρ j * z (Fin.natAdd a j))
      = ∑ ρ, ∑ i, ∑ j, D.left ρ i * D.right ρ j * D.output ρ o * z (Fin.castAdd b i) *
          z (Fin.natAdd a j) := by
        refine sum_congr rfl fun ρ _ => ?_
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_mul, sum_mul]

/-- A decomposition of a bilinear map into `r` rank-one terms bounds the multiplicative
complexity of its whole output vector by `r`. -/
theorem multiplicativeComplexity_le (D : BilinearDecomposition φ r) :
    multiplicativeComplexity (bilinearMap φ) ≤ r :=
  D.eval_toXorAndCircuit ▸ D.toXorAndCircuit.multiplicativeComplexity_eval_le

/-- A decomposition of a bilinear map into `r` rank-one terms bounds the quadratic
multiplicative complexity of its whole output vector by `r`. -/
theorem quadraticMultiplicativeComplexity_le (D : BilinearDecomposition φ r) :
    quadraticMultiplicativeComplexity (bilinearMap φ) ≤ r :=
  D.eval_toXorAndCircuit ▸ D.toXorAndCircuit.quadraticMultiplicativeComplexity_eval_le
    D.toXorAndCircuit_isQuadratic

end BilinearDecomposition

/-- The product `x * y` of two bits is one rank-one term, computed with one AND gate. -/
private example :
    multiplicativeComplexity (bilinearMap fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => true) ≤ 1 :=
  (⟨fun _ _ => true, fun _ _ => true, fun _ _ => true, by decide⟩ :
    BilinearDecomposition (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => true) 1)
    |>.multiplicativeComplexity_le

end Cslib.Circuits.Boolean.Zhegalkin
