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
import Mathlib.Tactic.LinearCombination

/-!
# Bilinear decompositions as shared XOR–AND circuits

A bilinear map `𝔽₂ᵃ × 𝔽₂ᵇ → 𝔽₂ᵐ` is given by its coefficient tensor
`T : Cslib.Tensor Bool (Fin a) (Fin b) (Fin m)`; output `o` at `(x, y)` is `T.bil x y o`. A rank
decomposition `Cslib.Tensor.Rank r T` writes `T` as a restriction of the unit tensor, that is, as
a sum of `r` rank-one tensors `∑ k, α k i * β k j * γ o k`. It computes the whole output vector
with the `r` products `⟨α k, x⟩ * ⟨β k, y⟩`: output `o` is the sum of the products with
`γ o k = 1`. A product used by several outputs is computed once, so the map has multiplicative
complexity at most `r`, and the circuit is quadratic. Conversely, the mixed part of a product of
two affine forms has rank at most two, so a quadratic circuit with `s` AND gates gives a
decomposition into `2 s` terms.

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
* `Cslib.Circuits.Boolean.Zhegalkin.rank_le_two_mul_quadraticMultiplicativeComplexity`:
  conversely `R(T) ≤ 2 qMC(T)` ([Obuchi2026Bilinear], Lemma 5).
* `Cslib.Circuits.Boolean.Zhegalkin.card_rank_le_mul_two_pow_le`: when `3 r < n²`, at most a
  `2 ^ (-n)` fraction of the tensors `𝔽₂ⁿ ⊗ 𝔽₂ⁿ ⊗ 𝔽₂ⁿ` have rank at most `r`.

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

/-! ### Lower bounds from the rank -/

section Rank

variable {T : Tensor Bool (Fin a) (Fin b) (Fin m)}

private theorem alg_four {ι : Type} [Fintype ι] (c u v : Bool) (g cl al bl cr ar br : ι → Bool) :
    (c + u + v + ∑ j, g j * ((cl j + al j + bl j) * (cr j + ar j + br j)))
    + (c + u + 0 + ∑ j, g j * ((cl j + al j + 0) * (cr j + ar j + 0)))
    + (c + 0 + v + ∑ j, g j * ((cl j + 0 + bl j) * (cr j + 0 + br j)))
    + (c + 0 + 0 + ∑ j, g j * ((cl j + 0 + 0) * (cr j + 0 + 0)))
    = ∑ j, g j * (al j * br j + bl j * ar j) := by
  have two : (2 : Bool) = 0 := rfl
  have hS : (∑ j, g j * ((cl j + al j + bl j) * (cr j + ar j + br j)))
      + (∑ j, g j * ((cl j + al j + 0) * (cr j + ar j + 0)))
      + (∑ j, g j * ((cl j + 0 + bl j) * (cr j + 0 + br j)))
      + (∑ j, g j * ((cl j + 0 + 0) * (cr j + 0 + 0)))
      = ∑ j, g j * (al j * br j + bl j * ar j) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    linear_combination (g j * (2 * cl j * cr j + cl j * ar j + cl j * br j + al j * cr j
      + al j * ar j + bl j * cr j + bl j * br j)) * two
  linear_combination hS + (2 * c + u + v) * two

/-- The part of an affine form read from the `x` block. -/
private def xPart {k : ℕ} (A : AffineForm (a + b) k) (x : Fin a → Bool) : Bool :=
  ∑ i, A.input (Fin.castAdd b i) * x i

/-- The part of an affine form read from the `y` block. -/
private def yPart {k : ℕ} (A : AffineForm (a + b) k) (y : Fin b → Bool) : Bool :=
  ∑ j, A.input (Fin.natAdd a j) * y j

private theorem sum_input_append {k : ℕ} (A : AffineForm (a + b) k) (x : Fin a → Bool)
    (y : Fin b → Bool) :
    ∑ i, A.input i * Fin.append x y i = xPart A x + yPart A y := by
  simp [Fin.sum_univ_add, xPart, yPart]

/-- **A quadratic circuit gives a decomposition with two terms per gate**
([Obuchi2026Bilinear], Lemma 5): the mixed coefficients of a product of two affine forms are the
sum of two rank-one tensors. -/
theorem rank_le_two_mul_size (C : XorAndCircuit (a + b) m) (hq : C.IsQuadratic)
    (hC : C.eval = bilinearMap T) : T.rank ≤ 2 * C.size := by
  have hexp : ∀ x y o, C.eval (Fin.append x y) o =
      (C.output o).const + xPart (C.output o) x + yPart (C.output o) y +
        ∑ r, (C.output o).gate r *
          (((C.left r).const + xPart (C.left r) x + yPart (C.left r) y) *
            ((C.right r).const + xPart (C.right r) x + yPart (C.right r) y)) := by
    intro x y o
    have hg : ∀ r, C.gateValues (Fin.append x y) r =
        ((C.left r).const + xPart (C.left r) x + yPart (C.left r) y) *
          ((C.right r).const + xPart (C.right r) x + yPart (C.right r) y) := fun r => by
      rw [C.gateValues_apply]
      simp only [AffineForm.eval, (hq r).1, (hq r).2, Pi.zero_apply, zero_mul, sum_const_zero,
        add_zero, sum_input_append, add_assoc]
    change (C.output o).eval _ (C.gateValues _) = _
    simp only [AffineForm.eval, sum_input_append, hg, add_assoc]
  have hbil : ∀ i j o, T i j o =
      C.eval (Fin.append (Pi.single i 1) (Pi.single j 1)) o +
        C.eval (Fin.append (Pi.single i 1) 0) o + C.eval (Fin.append 0 (Pi.single j 1)) o +
        C.eval (Fin.append 0 0) o := by
    intro i j o
    simp [hC, bilinearMap, Tensor.bil, Pi.single_apply]
  have hx {k : ℕ} (A : AffineForm (a + b) k) (i : Fin a) : xPart A (Pi.single i 1) =
      A.input (Fin.castAdd b i) := by simp [xPart, Pi.single_apply]
  have hy {k : ℕ} (A : AffineForm (a + b) k) (j : Fin b) : yPart A (Pi.single j 1) =
      A.input (Fin.natAdd a j) := by simp [yPart, Pi.single_apply]
  have h0x {k : ℕ} (A : AffineForm (a + b) k) : xPart A 0 = 0 := by simp [xPart]
  have h0y {k : ℕ} (A : AffineForm (a + b) k) : yPart A 0 = 0 := by simp [yPart]
  refine (Tensor.rank_le_iff.mpr ⟨Matrix.of (Fin.addCases
      (fun r i => (C.left r).input (Fin.castAdd b i))
      (fun r i => (C.right r).input (Fin.castAdd b i)) ∘ Fin.cast (two_mul C.size)),
    Matrix.of (Fin.addCases (fun r j => (C.right r).input (Fin.natAdd a j))
      (fun r j => (C.left r).input (Fin.natAdd a j)) ∘ Fin.cast (two_mul C.size)),
    Matrix.of fun o ρ => Fin.addCases (fun r => (C.output o).gate r)
      (fun r => (C.output o).gate r) (Fin.cast (two_mul C.size) ρ), ?_⟩)
  funext i j o
  rw [Tensor.restrict_unit, hbil, hexp, hexp, hexp, hexp]
  simp only [h0x, h0y]
  rw [alg_four, ← (finCongr (two_mul C.size)).symm.sum_comp, Fin.sum_univ_add]
  simp only [hx, hy, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
    Matrix.of_apply, Function.comp_apply, Fin.addCases_left, Fin.addCases_right,
    ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by ring

/-- Quadratic multiplicative complexity is at least half the bilinear rank
([Obuchi2026Bilinear], Lemma 5); with `quadraticMultiplicativeComplexity_bilinearMap_le_rank`
it lies between `R(T) / 2` and `R(T)`. -/
theorem rank_le_two_mul_quadraticMultiplicativeComplexity
    (T : Tensor Bool (Fin a) (Fin b) (Fin m)) :
    (T.rank : ℕ∞) ≤ 2 * quadraticMultiplicativeComplexity (bilinearMap T) := by
  have h : (((T.rank + 1) / 2 : ℕ) : ℕ∞) ≤ quadraticMultiplicativeComplexity (bilinearMap T) :=
    le_quadraticMultiplicativeComplexity_iff.mpr fun C hq hC => by
      have := rank_le_two_mul_size C hq hC
      omega
  calc (T.rank : ℕ∞) ≤ ((2 * ((T.rank + 1) / 2) : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    _ = 2 * (((T.rank + 1) / 2 : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ 2 * quadraticMultiplicativeComplexity (bilinearMap T) := by gcongr

/-- At most `2 ^ ((a + b + m) * r)` tensors over `𝔽₂` have rank at most `r`: each is determined by
the three matrices of a restriction of the unit tensor. -/
theorem card_rank_le (a b m r : ℕ) :
    (univ.filter fun T : Tensor Bool (Fin a) (Fin b) (Fin m) => T.rank ≤ r).card ≤
      2 ^ ((a + b + m) * r) := by
  classical
  let g : (Fin r → Fin a → Bool) × (Fin r → Fin b → Bool) × (Fin m → Fin r → Bool) →
      Tensor Bool (Fin a) (Fin b) (Fin m) := fun t =>
    Tensor.restrict (Matrix.of t.1) (Matrix.of t.2.1) (Matrix.of t.2.2) (Tensor.unit r)
  have hsub : (univ.filter fun T : Tensor Bool (Fin a) (Fin b) (Fin m) => T.rank ≤ r) ⊆
      univ.image g := by
    intro T hT
    obtain ⟨α, β, γ, h⟩ := Tensor.rank_le_iff.mp (mem_filter.mp hT).2
    exact mem_image.mpr ⟨(α, β, γ), mem_univ _, h⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact le_of_eq (congrArg _ (by ring))

/-- Almost every tensor in `𝔽₂ⁿ ⊗ 𝔽₂ⁿ ⊗ 𝔽₂ⁿ` has rank above `r` when `3 r < n²`: all but a
`2 ^ (-n)` fraction of the `2 ^ (n ^ 3)` tensors. -/
theorem card_rank_le_mul_two_pow_le (n r : ℕ) (h : 3 * r + 1 ≤ n ^ 2) :
    (univ.filter fun T : Tensor Bool (Fin n) (Fin n) (Fin n) => T.rank ≤ r).card * 2 ^ n ≤
      2 ^ (n ^ 3) := by
  have hexp : (n + n + n) * r + n ≤ n ^ 3 := by
    calc (n + n + n) * r + n = n * (3 * r + 1) := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_left _ h
      _ = n ^ 3 := by ring
  calc _ ≤ 2 ^ ((n + n + n) * r) * 2 ^ n := Nat.mul_le_mul_right _ (card_rank_le n n n r)
    _ = 2 ^ ((n + n + n) * r + n) := by rw [pow_add]
    _ ≤ 2 ^ (n ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp

end Rank

/-- The product `x * y` of two bits is one rank-one term, computed with one AND gate. -/
private example :
    multiplicativeComplexity (bilinearMap (Tensor.unit 1 : Tensor Bool _ _ _)) ≤ 1 := by
  have h := multiplicativeComplexity_bilinearMap_le_rank (Tensor.unit 1 : Tensor Bool _ _ _)
  exact h.trans (Tensor.rank_le_iff.mpr (Tensor.IsRestriction.refl _))

end Cslib.Circuits.Boolean.Zhegalkin
