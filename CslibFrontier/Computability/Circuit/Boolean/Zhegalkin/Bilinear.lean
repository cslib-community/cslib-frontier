/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
import Mathlib.Tactic.LinearCombination

/-!
# Bilinear decompositions as shared XOR–AND circuits

A bilinear map `𝔽₂ᵃ × 𝔽₂ᵇ → 𝔽₂ᵐ` is given by its coefficient tensor `φ`; output `o` at `(x, y)` is
`∑ i j, φ i j o * x i * y j`. A decomposition of `φ` into `r` rank-one tensors
`u ρ ⊗ v ρ ⊗ w ρ` computes the whole output vector with the `r` products
`⟨u ρ, x⟩ * ⟨v ρ, y⟩`: output `o` is the sum of the products with `w ρ o = 1`. A product used by
several outputs is computed once, so the map has multiplicative complexity at most `r`, and the
circuit is quadratic. Conversely, the mixed part of a product of two affine forms has rank at most
two, so a quadratic circuit with `s` AND gates gives a decomposition into `2 s` terms.

The circuit inputs are `Fin (a + b)`, the `x` block followed by the `y` block.

## Main definitions

* `Cslib.Circuits.Boolean.Zhegalkin.bilinearMap`: the bilinear map with a given coefficient tensor.
* `Cslib.Circuits.Boolean.Zhegalkin.BilinearDecomposition`: a decomposition of a coefficient tensor
  into `r` rank-one tensors.
* `Cslib.Circuits.Boolean.Zhegalkin.BilinearDecomposition.toXorAndCircuit`: the quadratic circuit
  with one AND gate per rank-one term.
* `Cslib.Circuits.Boolean.Zhegalkin.bilinearRank`: the least number of rank-one terms.

## Main results

* `Cslib.Circuits.Boolean.Zhegalkin.BilinearDecomposition.eval_toXorAndCircuit`: the circuit
  computes every output of the bilinear map.
* `Cslib.Circuits.Boolean.Zhegalkin.BilinearDecomposition.multiplicativeComplexity_le`,
  `Cslib.Circuits.Boolean.Zhegalkin.BilinearDecomposition.quadraticMultiplicativeComplexity_le`:
  a decomposition into `r` terms bounds both costs of the whole output vector by `r`.
* `Cslib.Circuits.Boolean.Zhegalkin.bilinearRank_le_two_mul_quadraticMultiplicativeComplexity`:
  conversely a quadratic circuit with `s` AND gates gives a decomposition into `2 s` terms, so
  `R(φ) / 2 ≤ qMC(φ) ≤ R(φ)` ([Obuchi2026Bilinear], Lemma 5).
* `Cslib.Circuits.Boolean.Zhegalkin.card_bilinearRank_le_mul_two_pow_le`: when `3 r < n²`, at most
  a `2 ^ (-n)` fraction of the tensors `𝔽₂ⁿ ⊗ 𝔽₂ⁿ ⊗ 𝔽₂ⁿ` have rank at most `r`.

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

/-! ### Bilinear rank -/

section Rank

variable {φ : Fin a → Fin b → Fin m → Bool}

/-- Padding a decomposition with zero terms. -/
def BilinearDecomposition.pad (D : BilinearDecomposition φ r) (d : ℕ) :
    BilinearDecomposition φ (r + d) where
  left := Fin.addCases D.left fun _ => 0
  right := Fin.addCases D.right fun _ => 0
  output := Fin.addCases D.output fun _ => 0
  tensor_eq i j o := by
    rw [D.tensor_eq, Fin.sum_univ_add]
    simp

/-- The decomposition of `φ` into one term `eᵢ ⊗ eⱼ ⊗ φ i j` per pair of coordinates. -/
def BilinearDecomposition.entries (φ : Fin a → Fin b → Fin m → Bool) :
    BilinearDecomposition φ (a * b) where
  left ρ := Pi.single (finProdFinEquiv.symm ρ).1 1
  right ρ := Pi.single (finProdFinEquiv.symm ρ).2 1
  output ρ := φ (finProdFinEquiv.symm ρ).1 (finProdFinEquiv.symm ρ).2
  tensor_eq i j o := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [Pi.single_apply]

/-- The *bilinear rank* (tensor rank) of `φ`: the least number of rank-one tensors summing to
`φ`. It is at most `a * b` (`BilinearDecomposition.entries`). -/
noncomputable def bilinearRank (φ : Fin a → Fin b → Fin m → Bool) : ℕ :=
  sInf {r | Nonempty (BilinearDecomposition φ r)}

theorem BilinearDecomposition.bilinearRank_le (D : BilinearDecomposition φ r) :
    bilinearRank φ ≤ r :=
  Nat.sInf_le ⟨D⟩

theorem nonempty_bilinearDecomposition_bilinearRank (φ : Fin a → Fin b → Fin m → Bool) :
    Nonempty (BilinearDecomposition φ (bilinearRank φ)) :=
  Nat.sInf_mem (s := {r | Nonempty (BilinearDecomposition φ r)})
    ⟨a * b, ⟨BilinearDecomposition.entries φ⟩⟩

/-- A bound on the rank gives a decomposition with exactly that many terms. -/
theorem nonempty_bilinearDecomposition_of_bilinearRank_le (h : bilinearRank φ ≤ r) :
    Nonempty (BilinearDecomposition φ r) := by
  obtain ⟨D⟩ := nonempty_bilinearDecomposition_bilinearRank φ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨D.pad d⟩

private theorem two_eq_zero_bool : (2 : Bool) = 0 := rfl

private theorem alg_four {ι : Type} [Fintype ι] (c u v : Bool) (g cl al bl cr ar br : ι → Bool) :
    (c + u + v + ∑ j, g j * ((cl j + al j + bl j) * (cr j + ar j + br j)))
    + (c + u + 0 + ∑ j, g j * ((cl j + al j + 0) * (cr j + ar j + 0)))
    + (c + 0 + v + ∑ j, g j * ((cl j + 0 + bl j) * (cr j + 0 + br j)))
    + (c + 0 + 0 + ∑ j, g j * ((cl j + 0 + 0) * (cr j + 0 + 0)))
    = ∑ j, g j * (al j * br j + bl j * ar j) := by
  have hS : (∑ j, g j * ((cl j + al j + bl j) * (cr j + ar j + br j)))
      + (∑ j, g j * ((cl j + al j + 0) * (cr j + ar j + 0)))
      + (∑ j, g j * ((cl j + 0 + bl j) * (cr j + 0 + br j)))
      + (∑ j, g j * ((cl j + 0 + 0) * (cr j + 0 + 0)))
      = ∑ j, g j * (al j * br j + bl j * ar j) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    linear_combination (g j * (2 * cl j * cr j + cl j * ar j + cl j * br j + al j * cr j
      + al j * ar j + bl j * cr j + bl j * br j)) * two_eq_zero_bool
  linear_combination hS + (2 * c + u + v) * two_eq_zero_bool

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
theorem bilinearRank_le_two_mul_size (C : XorAndCircuit (a + b) m) (hq : C.IsQuadratic)
    (hC : C.eval = bilinearMap φ) : bilinearRank φ ≤ 2 * C.size := by
  have hV : ∀ x y o, C.eval (Fin.append x y) o = ∑ i, ∑ j, φ i j o * x i * y j := by
    intro x y o
    rw [hC]
    simp [bilinearMap]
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
  have hbil : ∀ i j o, φ i j o =
      C.eval (Fin.append (Pi.single i 1) (Pi.single j 1)) o +
        C.eval (Fin.append (Pi.single i 1) 0) o + C.eval (Fin.append 0 (Pi.single j 1)) o +
        C.eval (Fin.append 0 0) o := by
    intro i j o
    simp [hV, Pi.single_apply]
  have hx' {k : ℕ} (A : AffineForm (a + b) k) (i : Fin a) : xPart A (Pi.single i 1) =
      A.input (Fin.castAdd b i) := by simp [xPart, Pi.single_apply]
  have hy' {k : ℕ} (A : AffineForm (a + b) k) (j : Fin b) : yPart A (Pi.single j 1) =
      A.input (Fin.natAdd a j) := by simp [yPart, Pi.single_apply]
  have h0x {k : ℕ} (A : AffineForm (a + b) k) : xPart A 0 = 0 := by simp [xPart]
  have h0y {k : ℕ} (A : AffineForm (a + b) k) : yPart A 0 = 0 := by simp [yPart]
  have key : ∀ i j o, φ i j o = ∑ r, (C.output o).gate r *
      ((C.left r).input (Fin.castAdd b i) * (C.right r).input (Fin.natAdd a j) +
        (C.left r).input (Fin.natAdd a j) * (C.right r).input (Fin.castAdd b i)) := by
    intro i j o
    rw [hbil, hexp, hexp, hexp, hexp]
    simp only [h0x, h0y]
    rw [alg_four]
    simp only [hx', hy']
  let D : BilinearDecomposition φ (C.size + C.size) :=
    { left := Fin.addCases (fun r i => (C.left r).input (Fin.castAdd b i))
        (fun r i => (C.right r).input (Fin.castAdd b i))
      right := Fin.addCases (fun r j => (C.right r).input (Fin.natAdd a j))
        (fun r j => (C.left r).input (Fin.natAdd a j))
      output := Fin.addCases (fun r o => (C.output o).gate r) (fun r o => (C.output o).gate r)
      tensor_eq := fun i j o => by
        rw [key, Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun r _ => ?_
        ring }
  exact (two_mul C.size).symm ▸ D.bilinearRank_le

/-- Quadratic multiplicative complexity is at least half the bilinear rank
([Obuchi2026Bilinear], Lemma 5); with `BilinearDecomposition.quadraticMultiplicativeComplexity_le`
it lies between `R(φ) / 2` and `R(φ)`. -/
theorem bilinearRank_le_two_mul_quadraticMultiplicativeComplexity
    (φ : Fin a → Fin b → Fin m → Bool) :
    (bilinearRank φ : ℕ∞) ≤ 2 * quadraticMultiplicativeComplexity (bilinearMap φ) := by
  have h : (((bilinearRank φ + 1) / 2 : ℕ) : ℕ∞) ≤
      quadraticMultiplicativeComplexity (bilinearMap φ) :=
    le_quadraticMultiplicativeComplexity_iff.mpr fun C hq hC => by
      have := bilinearRank_le_two_mul_size C hq hC
      omega
  calc (bilinearRank φ : ℕ∞) ≤ ((2 * ((bilinearRank φ + 1) / 2) : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr (by omega)
    _ = 2 * (((bilinearRank φ + 1) / 2 : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ 2 * quadraticMultiplicativeComplexity (bilinearMap φ) := by gcongr

/-- At most `2 ^ ((a + b + m) * r)` coefficient tensors have bilinear rank at most `r`: each is
determined by `r` triples of coefficient vectors. -/
theorem card_bilinearRank_le (a b m r : ℕ) :
    (univ.filter fun φ : Fin a → Fin b → Fin m → Bool => bilinearRank φ ≤ r).card ≤
      2 ^ ((a + b + m) * r) := by
  classical
  let g : (Fin r → (Fin a → Bool) × (Fin b → Bool) × (Fin m → Bool)) →
      (Fin a → Fin b → Fin m → Bool) :=
    fun t i j o => ∑ ρ, (t ρ).1 i * (t ρ).2.1 j * (t ρ).2.2 o
  have hsub : (univ.filter fun φ : Fin a → Fin b → Fin m → Bool => bilinearRank φ ≤ r) ⊆
      univ.image g := by
    intro φ hφ
    simp only [mem_filter, mem_univ, true_and] at hφ
    obtain ⟨D⟩ := nonempty_bilinearDecomposition_of_bilinearRank_le hφ
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ρ => (D.left ρ, D.right ρ, D.output ρ), by funext i j o; simp [g, D.tensor_eq]⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  rw [pow_mul, pow_add, pow_add, mul_assoc]

/-- Almost every coefficient tensor `𝔽₂ⁿ × 𝔽₂ⁿ → 𝔽₂ⁿ` has bilinear rank above `r` when
`3 r < n²`: all but a `2 ^ (-n)` fraction of the `2 ^ (n ^ 3)` tensors. -/
theorem card_bilinearRank_le_mul_two_pow_le (n r : ℕ) (h : 3 * r + 1 ≤ n ^ 2) :
    (univ.filter fun φ : Fin n → Fin n → Fin n → Bool => bilinearRank φ ≤ r).card * 2 ^ n ≤
      2 ^ (n ^ 3) := by
  have hc := card_bilinearRank_le n n n r
  have hexp : (n + n + n) * r + n ≤ n ^ 3 := by
    have : n ^ 3 = n * n ^ 2 := by ring
    rw [this]
    calc (n + n + n) * r + n = n * (3 * r + 1) := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_left _ h
  calc _ ≤ 2 ^ ((n + n + n) * r) * 2 ^ n := Nat.mul_le_mul_right _ hc
    _ = 2 ^ ((n + n + n) * r + n) := by rw [pow_add]
    _ ≤ 2 ^ (n ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp

end Rank

/-- The product `x * y` of two bits is one rank-one term, computed with one AND gate. -/
private example :
    multiplicativeComplexity (bilinearMap fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => true) ≤ 1 :=
  (⟨fun _ _ => true, fun _ _ => true, fun _ _ => true, by decide⟩ :
    BilinearDecomposition (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => true) 1)
    |>.multiplicativeComplexity_le

end Cslib.Circuits.Boolean.Zhegalkin
