/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SmallBias
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Tactic.NatDegree

/-!
# The powering construction of small-bias spaces

Let `F` be a field with `2 ^ m` elements, written as `m`-bit strings by an additive bijection
`bits : F ≃+ BitString m`. The *powering sample space* of Alon, Goldreich, Håstad and Peralta
[Alon, Goldreich, Håstad and Peralta, §5, Construction 3, p. 10][AlonGoldreichHastadPeralta1992]
(June 14, 1992 version) maps a seed
`(x, y) ∈ F × F`, which is `2 m` bits, to the `n` bits `⟨bits (x ^ i), bits y⟩`, `i < n`, where
`⟨u, v⟩ = u ⬝ᵥ v` is the inner product of bit strings modulo two
(`Cslib.BitString.powering`).

The parity of the bits in a set `S` is `⟨bits (p_S x), bits y⟩` for the polynomial
`p_S = ∑_{i ∈ S} X ^ i`. For a fixed `x` with `p_S x ≠ 0` this is an unbiased bit over the
uniform `y`, and with `p_S x = 0` it is constantly zero, so the bias at `S` is the fraction of roots
of `p_S` in `F` (`Cslib.BitString.bias_powering`). A nonempty `S` gives a nonzero `p_S` of degree
less than `n`, so the powering space is `((n - 1) / 2 ^ m)`-biased
(`Cslib.BitString.isSmallBias_powering`).
Fields with `2 ^ m` elements exist for every `m ≠ 0`, so `2 m` uniform bits can be stretched to
`n` bits with bias at most `(n - 1) / 2 ^ m`
(`Cslib.BitString.exists_isSmallBias_uniformOfFintype_map`).

These are statements about distributions; computing the sample space efficiently needs arithmetic
in `F`, which is not certified here.

## Main definitions

* `Cslib.BitString.powering`: the powering sample space.
* `Cslib.BitString.poweringBits`: the powering sample space on `2 * m`-bit seeds.

## Main results

* `Cslib.BitString.bias_powering`: the bias of the powering space at `S` is the fraction of roots
  of `∑_{i ∈ S} X ^ i`.
* `Cslib.BitString.isSmallBias_powering`: the powering space is `((n - 1) / |F|)`-biased.
* `Cslib.BitString.isSmallBias_poweringBits`: the bit-string powering space is
  `((n - 1) / 2 ^ m)`-biased.
* `Cslib.BitString.exists_isSmallBias_uniformOfFintype_map`: `2 m` uniform bits stretch to `n` bits
  with bias at most `(n - 1) / 2 ^ m`.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
-/

@[expose] public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] {m : ℕ}

/-- The *powering sample space* of Alon, Goldreich, Håstad and Peralta
[Alon, Goldreich, Håstad and Peralta, §5, Construction 3, p. 10][AlonGoldreichHastadPeralta1992]
(June 14, 1992 version): the seed
`(x, y) ∈ F × F` gives the `n` bits `⟨bits (x ^ i), bits y⟩`, `i < n`, inner products of bit
strings modulo two. -/
def powering (bits : F ≃+ BitString m) (n : ℕ) (s : F × F) : BitString n :=
  fun i => bits (s.1 ^ (i : ℕ)) ⬝ᵥ bits s.2

/-- Decoding a `2 * m`-bit seed into a pair of field elements `(r, s) ∈ F × F` via
`Fin.appendEquiv` and `bits : F ≃+ BitString m`. -/
def poweringSeedEquiv (bits : F ≃+ BitString m) : BitString (2 * m) ≃ F × F :=
  ((Equiv.arrowCongr (finCongr (two_mul m)) (Equiv.refl Bool)).trans
    (Fin.appendEquiv m m).symm).trans
    (Equiv.prodCongr bits.toEquiv.symm bits.toEquiv.symm)

/-- The powering sample space taking a `2 * m`-bit seed, split into its first `m` bits and last
`m` bits and decoded through `poweringSeedEquiv bits`. -/
def poweringBits (bits : F ≃+ BitString m) (n : ℕ) (s : BitString (2 * m)) : BitString n :=
  powering bits n (poweringSeedEquiv bits s)

variable (bits : F ≃+ BitString m) {n : ℕ}

omit [Fintype F] in
/-- The character of `S` at a point of the powering space is the sign of the inner product of
`bits (∑_{i ∈ S} x ^ i)` with `bits y`. -/
private theorem chi_powering (S : Finset (Fin n)) (s : F × F) :
    chi ℝ S (powering bits n s) = signVal (bits (∑ i ∈ S, s.1 ^ (i : ℕ)) ⬝ᵥ bits s.2) := by
  rw [chi_eq_signVal_parityOn, parityOn_eq_sum, map_sum, sum_dotProduct]
  rfl

/-- The inner product of `bits a` with the bits of a uniformly random field element is unbiased
unless `a = 0`. -/
theorem expect_signVal_dotProduct [DecidableEq F] (a : F) :
    𝔼 y, signVal (bits a ⬝ᵥ bits y) = if a = 0 then 1 else 0 := by
  rw [Fintype.expect_equiv bits.toEquiv (fun y => signVal (bits a ⬝ᵥ bits y))
    (fun v => signVal (bits a ⬝ᵥ v)) fun _ => rfl]
  simp only [signVal_dotProduct, expect_chi]
  congr 1
  rw [eq_iff_iff, filter_eq_empty_iff, ← map_eq_zero_iff bits bits.injective, funext_iff]
  simp only [mem_univ, true_implies, Bool.not_eq_true, Pi.zero_apply]
  rfl

/-- The bias of the powering space at `S` is the fraction of the roots of `∑_{i ∈ S} X ^ i` in
`F`. -/
theorem bias_powering [DecidableEq F] (S : Finset (Fin n)) :
    bias ((PMF.uniformOfFintype (F × F)).map (powering bits n)) S =
      dens {x : F | ∑ i ∈ S, x ^ (i : ℕ) = 0} := by
  rw [bias_uniformOfFintype_map, Fintype.expect_prod_type]
  simp only [chi_powering, expect_signVal_dotProduct]
  exact Fintype.expect_boole _

/-- A nonzero linear combination `∑ i : Fin n, α i * x ^ i` over a field `F` vanishes at fewer than
`n` points of `F`. -/
theorem card_filter_sum_mul_pow_eq_zero_le [DecidableEq F] {α : Fin n → F} (hα : α ≠ 0) :
    #{x : F | ∑ i : Fin n, α i * x ^ (i : ℕ) = 0} ≤ n - 1 := by
  classical
  set P : Polynomial F := ∑ i : Fin n, Polynomial.C (α i) * Polynomial.X ^ (i : ℕ)
  have hP : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hα
    intro h
    have hcoeff := congrArg (·.coeff (i₀ : ℕ)) h
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Fin.val_inj, Polynomial.coeff_zero, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
      ↓reduceIte] at hcoeff
    exact hi₀ hcoeff
  have hdeg : P.natDegree ≤ n - 1 := by nat_degree
  exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hP fun x hx => by
    simpa [P, Polynomial.eval_finsetSum] using hx).trans hdeg

/-- A nonempty sum of distinct powers `x ^ i`, `i < n`, vanishes at fewer than `n` points of a
field. -/
theorem card_filter_sum_pow_eq_zero_le [DecidableEq F] {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    #{x : F | ∑ i ∈ S, x ^ (i : ℕ) = 0} ≤ n - 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  have hα : (fun i : Fin n => if i ∈ S then (1 : F) else 0) ≠ 0 := fun h => by
    simpa [hi₀] using congrFun h i₀
  simpa [ite_mul, sum_ite_mem] using card_filter_sum_mul_pow_eq_zero_le (F := F) hα

/-- **The powering space has small bias** [Alon, Goldreich, Håstad and Peralta, §5, Proposition 3,
p. 10][AlonGoldreichHastadPeralta1992] (June 14, 1992 version): it is `((n - 1) / |F|)`-biased. -/
theorem isSmallBias_powering :
    IsSmallBias ((n - 1 : ℕ) / Fintype.card F : ℝ)
      ((PMF.uniformOfFintype (F × F)).map (powering bits n)) := fun S hS => by
  classical
  rw [bias_powering, abs_of_nonneg (by positivity), dens, NNRat.cast_div, NNRat.cast_natCast,
    NNRat.cast_natCast]
  gcongr
  exact_mod_cast card_filter_sum_pow_eq_zero_le (F := F) hS

omit [Fintype F] in
/-- Transporting a small-bias bound from `F × F` with `Fintype.card F = 2 ^ m` to uniform
`2 * m`-bit seeds via `poweringSeedEquiv bits` and an output index equivalence `eOut : κ ≃ ι`. -/
theorem isSmallBias_comp_poweringSeedEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ε : ℝ} (bits : F ≃+ BitString m)
    {g : F × F → ι → Bool} (eOut : κ ≃ ι)
    (hg : ∀ [Fintype F], Fintype.card F = 2 ^ m →
      IsSmallBias ε ((PMF.uniformOfFintype (F × F)).map g)) :
    IsSmallBias ε
      ((PMF.uniformOfFintype (BitString (2 * m))).map
        fun s k => g (poweringSeedEquiv bits s) (eOut k)) := by
  let : Fintype F := Fintype.ofEquiv (BitString m) bits.toEquiv.symm
  have hcard : Fintype.card F = 2 ^ m := by
    rw [Fintype.card_congr bits.toEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  intro S hS
  have h := hg hcard (S.map eOut.toEmbedding) hS.map
  rw [bias_uniformOfFintype_map] at h ⊢
  have hchi (x : BitString (2 * m)) :
      chi ℝ S (fun k => g (poweringSeedEquiv bits x) (eOut k)) =
        chi ℝ (S.map eOut.toEmbedding) (g (poweringSeedEquiv bits x)) := by
    simp [chi, prod_map]
  rw [Finset.expect_congr rfl fun x _ => hchi x,
    Fintype.expect_equiv (poweringSeedEquiv bits)
      (fun x => chi ℝ (S.map eOut.toEmbedding) (g (poweringSeedEquiv bits x)))
      (fun s => chi ℝ (S.map eOut.toEmbedding) (g s)) fun _ => rfl]
  exact h

omit [Fintype F] in
/-- **The bit-string powering space has small bias**: mapping uniform `2 * m`-bit seeds through
`poweringBits bits n` yields an `((n - 1) / 2 ^ m)`-biased distribution. -/
theorem isSmallBias_poweringBits (n : ℕ) :
    IsSmallBias (((n - 1 : ℕ) : ℝ) / 2 ^ m)
      ((PMF.uniformOfFintype (BitString (2 * m))).map (poweringBits bits n)) :=
  isSmallBias_comp_poweringSeedEquiv bits (Equiv.refl (Fin n)) fun hcard => by
    simpa [hcard] using isSmallBias_powering bits (n := n)

/-- **Small-bias spaces from the powering construction**: for every `m ≠ 0` there is a map from
`2 m` bits to `n` bits whose image of the uniform distribution is `((n - 1) / 2 ^ m)`-biased. -/
theorem exists_isSmallBias_uniformOfFintype_map (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ∃ g : BitString (2 * m) → BitString n,
      IsSmallBias ((n - 1 : ℕ) / 2 ^ m : ℝ) ((PMF.uniformOfFintype _).map g) := by
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hm
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  exact ⟨poweringBits bits n, isSmallBias_poweringBits bits n⟩

end Cslib.BitString
