/-
Copyright (c) 2026 Daniel Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The coset inequality for binary linear codes

For a binary linear code `C ≤ 𝔽₂ⁿ`, a word `y` and a weight `λ ∈ [-1, 1]`, the weight sum over
the coset `y + C` is at most the weight sum over `C` itself:
`∑_{x ∈ y + C} λ ^ |x| ≤ ∑_{x ∈ C} λ ^ |x|` (`Cslib.Code.sum_pow_hammingNorm_add_le`), where
`|x|` is the Hamming weight. For `0 ≤ λ ≤ 1` this is the qualitative form of Sullivan's inequality
[Sullivan1967]: on a binary symmetric channel with flip rate `p ≤ 1 / 2`, a linear code is at
least as probable as any of its cosets, that is, the all-zero syndrome is the most probable one.
Sullivan proves the stronger quantitative bound on the ratio; the q-ary generalization is due to
Kløve [Klove1994]. The proof here is the standard positive-definiteness argument, so it covers
`-1 ≤ λ < 0` too, which Sullivan's probabilistic statement does not.

The argument is abstract: for any real function `h` on a finite abelian group `G` and any
subgroup `T`, the sum over a coset `y + T` of the autocorrelation `z ↦ ∑ u, h u * h (u + z)`
is at most its sum over `T` (`Cslib.Code.sum_autocorr_add_le`). Indeed, with
`K v = ∑_{x ∈ T} h (v + x)`, the inequality `K u * K (u + y) ≤ (K u ^ 2 + K (u + y) ^ 2) / 2`
gives `∑ u, K u * K (u + y) ≤ ∑ u, K u ^ 2`, and the two sides are `|T|` times the two coset
sums. On `𝔽₂ⁿ`, the weight `λ ^ |z|` is the autocorrelation of a product of one-coordinate
functions, which needs `|λ| ≤ 1`.

A consequence is that the normalized weight sum `Z(C) / |C|` of a code does not increase when
the code grows: `|C'| * Z(C) ≤ |C| * Z(C')` for `C' ≤ C`
(`Cslib.Code.card_mul_sum_pow_hammingNorm_le`).

As in `CslibFrontier/Foundations/Data/Code/Linear.lean` and
`CslibFrontier/Foundations/Data/Code/ParityCheck.lean`, a binary linear code is a
`Submodule (ZMod 2) (ι → ZMod 2)`; the two Hamming-weight theorems take one and pass
`C.toAddSubgroup` to the abstract lemmas, which only need a subgroup of a finite abelian group.

## Main results

* `Cslib.Code.sum_filter_mem_add`: translating by an element of a subgroup does not change a sum
  over the subgroup.
* `Cslib.Code.sum_autocorr_add_le`: the coset inequality for autocorrelations on a finite abelian
  group.
* `Cslib.Code.sum_pow_hammingNorm_add_le`: the coset inequality for Hamming weights of binary
  linear codes, for `λ ∈ [-1, 1]` [Sullivan1967].
* `Cslib.Code.card_mul_sum_pow_hammingNorm_le`: monotonicity of `Z(T) / |T|` under inclusion of
  codes.

## References

* [D. Sullivan, *A fundamental inequality between the probabilities of binary subgroups and
  cosets*][Sullivan1967]
* [T. Kløve, *The weight distribution of cosets*][Klove1994]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], Chapter 5
-/

@[expose] public section

namespace Cslib.Code

open Finset

section Autocorrelation

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The autocorrelation `z ↦ ∑ u, h u * h (u + z)` of a real function on a finite abelian group. -/
def autocorr (h : G → ℝ) (z : G) : ℝ := ∑ u, h u * h (u + z)

/-- The sums of `h` over the cosets of the subgroup with underlying finset `Ts`. -/
private def cosetSum (Ts : Finset G) (h : G → ℝ) (v : G) : ℝ := ∑ x ∈ Ts, h (v + x)

/-- Translating by an element of `T` permutes `T`, so it does not change a sum over `T`. -/
theorem sum_filter_mem_add {M : Type*} [AddCommMonoid M] (T : AddSubgroup G)
    [DecidablePred (· ∈ T)] (f : G → M) {x : G} (hx : x ∈ T) :
    ∑ y ∈ univ.filter (· ∈ T), f (y + x) = ∑ y ∈ univ.filter (· ∈ T), f y := by
  rw [Finset.sum_subtype (p := (· ∈ T)) _ (fun _ => by simp) (fun y => f (y + x)),
    Finset.sum_subtype (p := (· ∈ T)) _ (fun _ => by simp) f]
  exact Fintype.sum_equiv (Equiv.addRight (⟨x, hx⟩ : T)) _ _ (fun _ => rfl)

private theorem sum_mul_shift (h : G → ℝ) (x x' y : G) :
    ∑ u, h (u + x) * h (u + y + x') = autocorr h (y + (x' - x)) :=
  Fintype.sum_equiv (Equiv.addRight x) _ _ (fun u => by
    simp only [Equiv.coe_addRight]
    rw [show u + x + (y + (x' - x)) = u + y + x' by abel])

private theorem sum_cosetSum_mul (T : AddSubgroup G) [DecidablePred (· ∈ T)] (h : G → ℝ) (y : G) :
    ∑ u, cosetSum (univ.filter (· ∈ T)) h u * cosetSum (univ.filter (· ∈ T)) h (u + y) =
      (univ.filter (· ∈ T)).card * ∑ z ∈ univ.filter (· ∈ T), autocorr h (y + z) := by
  set Ts := univ.filter (· ∈ T) with hTs
  unfold cosetSum
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have step : ∀ x ∈ Ts, ∑ u, ∑ x' ∈ Ts, h (u + x) * h (u + y + x') =
      ∑ z ∈ Ts, autocorr h (y + z) := by
    intro x hx
    rw [Finset.sum_comm]
    simp_rw [sum_mul_shift]
    simp_rw [sub_eq_add_neg]
    exact sum_filter_mem_add T (fun z => autocorr h (y + z)) (T.neg_mem (Finset.mem_filter.1 hx).2)
  calc ∑ x ∈ Ts, ∑ u, ∑ x' ∈ Ts, h (u + x) * h (u + y + x')
      = ∑ x ∈ Ts, ∑ z ∈ Ts, autocorr h (y + z) := Finset.sum_congr rfl step
    _ = Ts.card * ∑ z ∈ Ts, autocorr h (y + z) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **The coset inequality for autocorrelations.** The sum of the autocorrelation of a real
function `h` over a coset `y + T` of a subgroup is at most its sum over `T`. -/
theorem sum_autocorr_add_le (T : AddSubgroup G) [DecidablePred (· ∈ T)] (h : G → ℝ) (y : G) :
    ∑ z ∈ univ.filter (· ∈ T), autocorr h (y + z) ≤ ∑ z ∈ univ.filter (· ∈ T), autocorr h z := by
  set Ts := univ.filter (· ∈ T) with hTs
  set K := cosetSum Ts h with hK
  have hy := sum_cosetSum_mul T h y
  have h0 := sum_cosetSum_mul T h 0
  simp only [add_zero, zero_add] at h0
  have hsq : ∑ u, K (u + y) ^ 2 = ∑ u, K u ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight y) (fun u => K (u + y) ^ 2) (fun u => K u ^ 2)
      (fun u => rfl)
  have hamgm : ∑ u, K u * K (u + y) ≤ ∑ u, K u * K u := by
    have : ∀ u, K u * K (u + y) ≤ (K u ^ 2 + K (u + y) ^ 2) / 2 := fun u => by
      nlinarith [sq_nonneg (K u - K (u + y))]
    calc ∑ u, K u * K (u + y) ≤ ∑ u, (K u ^ 2 + K (u + y) ^ 2) / 2 :=
          Finset.sum_le_sum (fun u _ => this u)
      _ = ∑ u, K u * K u := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsq]; simp_rw [sq]; ring
  have hcard : (0 : ℝ) < Ts.card := by
    have : (0 : G) ∈ Ts := by simp [hTs, T.zero_mem]
    exact_mod_cast Finset.card_pos.2 ⟨0, this⟩
  rw [hy, h0] at hamgm
  exact le_of_mul_le_mul_left hamgm hcard

end Autocorrelation

section Hamming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The one-coordinate factor `h₀` with `h₀ 0 ^ 2 + h₀ 1 ^ 2 = 1` and `2 * h₀ 0 * h₀ 1 = λ`. -/
private noncomputable def coordFactor (lam : ℝ) : ZMod 2 → ℝ :=
  fun a => if a = 0 then (√(1 + lam) + √(1 - lam)) / 2 else (√(1 + lam) - √(1 - lam)) / 2

private theorem sum_coordFactor_mul (lam : ℝ) (hl0 : -1 ≤ lam) (hl1 : lam ≤ 1) (b : ZMod 2) :
    ∑ a : ZMod 2, coordFactor lam a * coordFactor lam (a + b) = if b = 0 then 1 else lam := by
  have s1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + lam)
  have s2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - lam)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hs : ∀ f : ZMod 2 → ℝ, ∑ a, f a = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hz : coordFactor lam 0 = (√(1 + lam) + √(1 - lam)) / 2 := by simp [coordFactor]
  have ho : coordFactor lam 1 = (√(1 + lam) - √(1 - lam)) / 2 := by simp [coordFactor, h10]
  have r0 : (if (0 : ZMod 2) = 0 then (1 : ℝ) else lam) = 1 := by simp
  have r1 : (if (1 : ZMod 2) = 0 then (1 : ℝ) else lam) = lam := by simp [h10]
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
  · rw [hs, r0]; simp only [add_zero, hz, ho]
    linear_combination (s1 + s2) / 2
  · rw [hs, r1]; simp only [zero_add, h11, hz, ho]
    linear_combination (s1 - s2) / 2

private theorem pow_hammingNorm_eq_autocorr (lam : ℝ) (hl0 : -1 ≤ lam) (hl1 : lam ≤ 1)
    (z : ι → ZMod 2) :
    lam ^ hammingNorm z = autocorr (fun u : ι → ZMod 2 => ∏ i, coordFactor lam (u i)) z := by
  unfold autocorr
  have hprod : ∀ u : ι → ZMod 2,
      (∏ i, coordFactor lam (u i)) * (∏ i, coordFactor lam ((u + z) i)) =
      ∏ i, (coordFactor lam (u i) * coordFactor lam (u i + z i)) := fun u => by
    rw [← Finset.prod_mul_distrib]; rfl
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i a => coordFactor lam a * coordFactor lam (a + z i))]
  simp_rw [sum_coordFactor_mul lam hl0 hl1]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rfl

/-- **The coset inequality for binary linear codes** (Sullivan's inequality, qualitative form
[Sullivan1967]). For a binary linear code `C ≤ 𝔽₂ⁿ`, a word `y` and `λ ∈ [-1, 1]`, the sum of
`λ ^ |x|` over the coset `y + C` is at most the sum over `C`. For `0 ≤ λ ≤ 1` this says that on a
binary symmetric channel the all-zero syndrome is the most probable. -/
theorem sum_pow_hammingNorm_add_le (C : Submodule (ZMod 2) (ι → ZMod 2)) [DecidablePred (· ∈ C)]
    (lam : ℝ) (hl0 : -1 ≤ lam) (hl1 : lam ≤ 1) (y : ι → ZMod 2) :
    ∑ x ∈ univ.filter (· ∈ C), lam ^ hammingNorm (y + x) ≤
      ∑ x ∈ univ.filter (· ∈ C), lam ^ hammingNorm x := by
  let : DecidablePred (· ∈ C.toAddSubgroup) := ‹DecidablePred (· ∈ C)›
  simp_rw [pow_hammingNorm_eq_autocorr lam hl0 hl1]
  exact sum_autocorr_add_le C.toAddSubgroup _ y

end Hamming

section Monotone

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem sum_sum_add_eq (T T' : AddSubgroup G) [DecidablePred (· ∈ T)]
    [DecidablePred (· ∈ T')] (hle : T' ≤ T) (f : G → ℝ) :
    ∑ y ∈ univ.filter (· ∈ T), ∑ x' ∈ univ.filter (· ∈ T'), f (y + x') =
      (univ.filter (· ∈ T')).card * ∑ y ∈ univ.filter (· ∈ T), f y := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x' hx' => sum_filter_mem_add T f (hle (Finset.mem_filter.1 hx').2),
    Finset.sum_const, nsmul_eq_mul]

/-- **Monotonicity of the normalized sum.** If every coset sum of a subgroup `T'` is at most
its sum over `T'`, then for `T' ≤ T` the average of `f` over `T` is at most its average over
`T'`: `|T'| * ∑_{y ∈ T} f y ≤ |T| * ∑_{x ∈ T'} f x`. -/
theorem card_mul_sum_le_card_mul_sum (T T' : AddSubgroup G) [DecidablePred (· ∈ T)]
    [DecidablePred (· ∈ T')] (hle : T' ≤ T) (f : G → ℝ)
    (hcoset : ∀ y, ∑ x' ∈ univ.filter (· ∈ T'), f (y + x') ≤ ∑ x' ∈ univ.filter (· ∈ T'), f x') :
    ((univ.filter (· ∈ T')).card : ℝ) * ∑ y ∈ univ.filter (· ∈ T), f y ≤
      (univ.filter (· ∈ T)).card * ∑ x' ∈ univ.filter (· ∈ T'), f x' := by
  rw [← sum_sum_add_eq T T' hle f]
  calc ∑ y ∈ univ.filter (· ∈ T), ∑ x' ∈ univ.filter (· ∈ T'), f (y + x')
      ≤ ∑ y ∈ univ.filter (· ∈ T), ∑ x' ∈ univ.filter (· ∈ T'), f x' :=
        Finset.sum_le_sum (fun y _ => hcoset y)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Monotone

section HammingMonotone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Monotonicity of the normalized weight sum.** For binary linear codes `C' ≤ C` and
`λ ∈ [-1, 1]`, `Z(C) / |C| ≤ Z(C') / |C'|`, where `Z(C) = ∑_{x ∈ C} λ ^ |x|`. -/
theorem card_mul_sum_pow_hammingNorm_le (C C' : Submodule (ZMod 2) (ι → ZMod 2))
    [DecidablePred (· ∈ C)] [DecidablePred (· ∈ C')] (hle : C' ≤ C) (lam : ℝ) (hl0 : -1 ≤ lam)
    (hl1 : lam ≤ 1) :
    ((univ.filter (· ∈ C')).card : ℝ) * ∑ y ∈ univ.filter (· ∈ C), lam ^ hammingNorm y ≤
      (univ.filter (· ∈ C)).card * ∑ x ∈ univ.filter (· ∈ C'), lam ^ hammingNorm x := by
  let : DecidablePred (· ∈ C.toAddSubgroup) := ‹DecidablePred (· ∈ C)›
  let : DecidablePred (· ∈ C'.toAddSubgroup) := ‹DecidablePred (· ∈ C')›
  exact card_mul_sum_le_card_mul_sum C.toAddSubgroup C'.toAddSubgroup hle _
    (fun y => sum_pow_hammingNorm_add_le C' lam hl0 hl1 y)

end HammingMonotone

end Cslib.Code
