/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
public import CslibFrontier.Probability.SmallBias
public import CslibFrontier.Probability.PMF
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact bias of the uniform distribution on the support of `IP_{2m}`

For every positive `m`, the support `{z : BitString (m + m) | fstBits z ⬝ᵥ sndBits z = true}` of
the `2 m`-bit inner product modulo two is nonempty (`BitString.nonempty_innerProductSupport`), so
the uniform distribution on this support (`BitString.uniformInnerProductSupport`) is well-defined.
Every nonempty character `χ_S` has exact bias magnitude
`2⁻ᵐ / (1 - 2⁻ᵐ)` (`BitString.abs_bias_uniformInnerProductSupport`), so this distribution is
`ε`-biased if and only if `2⁻ᵐ / (1 - 2⁻ᵐ) ≤ ε`
(`BitString.isSmallBias_uniformInnerProductSupport_iff`) [O'Donnell, Exercise 6.7][ODonnell2014].

## Main definitions

* `Cslib.BitString.uniformInnerProductSupport`: the uniform `PMF` on the support of `IP_{2m}` for
  `0 < m`.

## Main results

* `Cslib.BitString.abs_bias_uniformInnerProductSupport`: every nonempty set `S` has exact bias
  magnitude `2⁻ᵐ / (1 - 2⁻ᵐ)`.
* `Cslib.BitString.isSmallBias_uniformInnerProductSupport_iff`: `uniformInnerProductSupport m hm`
  is `ε`-biased if and only if `2⁻ᵐ / (1 - 2⁻ᵐ) ≤ ε` [O'Donnell, Exercise 6.7][ODonnell2014].

## Usage

Open `Cslib.BitString`. The dimension is written `m + m` (`n = 2 m`) to match
`CslibFrontier.Foundations.BooleanAnalysis.InnerProduct` (`fstBits` and `sndBits`). The positivity
hypothesis `0 < m` is necessary because on `0` bits `IP_0` is identically `false` (empty support)
and `1 - 2⁻⁰ = 0`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.6, Exercise 6.7, p. 164.
-/

public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

/-- For every `m > 0`, the support of `IP_{2m}` is nonempty (witnessed by the all-`true` string).
-/
theorem nonempty_innerProductSupport {m : ℕ} (hm : 0 < m) :
    Nonempty {z : BitString (m + m) // fstBits z ⬝ᵥ sndBits z = true} := by
  let z : BitString (m + m) := fun i => decide (i.val = 0 ∨ i.val = m)
  refine ⟨⟨z, ?_⟩⟩
  have hdot : fstBits z ⬝ᵥ sndBits z =
      ∑ i : Fin m, (fstBits z i * sndBits z i) := rfl
  rw [hdot, sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp [z, fstBits, sndBits, Bool.mul_eq_and]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hjm : j.val ≠ m := by omega
    have h0 : (0 : Bool) = false := rfl
    simp [z, fstBits, sndBits, hj0, hjm, Bool.mul_eq_and, h0]
  · intro h
    exact absurd (mem_univ _) h

/-- The uniform probability distribution on the support of `IP_{2m}` (`0 < m`)
[O'Donnell, Exercise 6.7][ODonnell2014]. -/
noncomputable def uniformInnerProductSupport (m : ℕ) (hm : 0 < m) : PMF (BitString (m + m)) :=
  letI : Nonempty {z : BitString (m + m) // fstBits z ⬝ᵥ sndBits z = true} :=
    nonempty_innerProductSupport hm
  (PMF.uniformOfFintype {z : BitString (m + m) // fstBits z ⬝ᵥ sndBits z = true}).map Subtype.val

/-- The average of `bitVal ℝ ∘ IP_{2m}` is `(1 - 2⁻ᵐ) / 2`. -/
private theorem expect_bitVal_dotProduct (m : ℕ) :
    𝔼 z : BitString (m + m), bitVal ℝ (fstBits z ⬝ᵥ sndBits z) =
      (1 - 1 / (2 : ℝ) ^ m) / 2 := by
  have hbit (z : BitString (m + m)) :
      bitVal ℝ (fstBits z ⬝ᵥ sndBits z) = (1 - signVal (fstBits z ⬝ᵥ sndBits z)) / 2 := by
    rw [signVal_eq_one_sub_two_mul_bitVal]
    ring
  simp_rw [hbit]
  rw [← expect_div, expect_sub_distrib, Fintype.expect_const, ← fourierCoeff_empty,
    fourierCoeff_signVal_dotProduct_fstBits_sndBits]
  have hzero : (fun _ : Fin m => false) ⬝ᵥ (fun _ : Fin m => false) = false := by
    simp [dotProduct, Bool.mul_eq_and]
  simp only [notMem_empty, decide_false, hzero, signVal_false]

/-- Summing over `{z // f z = true}` equals summing `bitVal ℝ (f z) * g z` over all `z`. -/
private theorem sum_subtype_eq_sum_bitVal_mul {α : Type*} [Fintype α] (f : α → Bool) (g : α → ℝ) :
    ∑ z : {z : α // f z = true}, g z.val = ∑ z : α, bitVal ℝ (f z) * g z := by
  have hbij : ∑ z : {z : α // f z = true}, g z.val = ∑ z with f z = true, g z :=
    sum_bij (fun z _ => z.val) (fun z _ => mem_filter.2 ⟨mem_univ _, z.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun z hz => ⟨⟨z, (mem_filter.1 hz).right⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
  rw [hbij, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  cases f z <;> simp

/-- **Exact bias of the uniform distribution on `supp(IP_{2m})`**
[O'Donnell, Exercise 6.7][ODonnell2014]: for every `m > 0` and every nonempty `S`,
`|bias (uniformInnerProductSupport m hm) S| = 2⁻ᵐ / (1 - 2⁻ᵐ)`. -/
theorem abs_bias_uniformInnerProductSupport {m : ℕ} (hm : 0 < m) {S : Finset (Fin (m + m))}
    (hS : S.Nonempty) :
    |bias (uniformInnerProductSupport m hm) S| =
      (1 / (2 : ℝ) ^ m) / (1 - 1 / (2 : ℝ) ^ m) := by
  let P : BitString (m + m) → Prop := fun z => fstBits z ⬝ᵥ sndBits z = true
  have : Nonempty {z : BitString (m + m) // P z} := nonempty_innerProductSupport hm
  have hbias : bias (uniformInnerProductSupport m hm) S =
      𝔼 z : {z : BitString (m + m) // P z}, chi ℝ S z.val := by
    rw [uniformInnerProductSupport, bias_uniformOfFintype_map]
  rw [hbias, Fintype.expect_eq_sum_div_card]
  have hnum : ∑ z : {z : BitString (m + m) // P z}, chi ℝ S z.val =
      ∑ z : BitString (m + m), bitVal ℝ (fstBits z ⬝ᵥ sndBits z) * chi ℝ S z :=
    sum_subtype_eq_sum_bitVal_mul (fun z => fstBits z ⬝ᵥ sndBits z) (chi ℝ S)
  have hden : (Fintype.card {z : BitString (m + m) // P z} : ℝ) =
      ∑ z : BitString (m + m), bitVal ℝ (fstBits z ⬝ᵥ sndBits z) := by
    have hcard : (Fintype.card {z : BitString (m + m) // P z} : ℝ) =
        ∑ z : {z : BitString (m + m) // P z}, (1 : ℝ) := by simp
    rw [hcard, sum_subtype_eq_sum_bitVal_mul (fun z => fstBits z ⬝ᵥ sndBits z) (fun _ => (1 : ℝ))]
    simp
  rw [hnum, hden]
  have hratio : (∑ z : BitString (m + m), bitVal ℝ (fstBits z ⬝ᵥ sndBits z) * chi ℝ S z) /
      (∑ z : BitString (m + m), bitVal ℝ (fstBits z ⬝ᵥ sndBits z)) =
      fourierCoeff (fun z => bitVal ℝ (fstBits z ⬝ᵥ sndBits z)) S /
        𝔼 z : BitString (m + m), bitVal ℝ (fstBits z ⬝ᵥ sndBits z) := by
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    have hcard_ne : (Fintype.card (BitString (m + m)) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hratio, fourierCoeff_bitVal_of_nonempty _ hS, expect_bitVal_dotProduct, abs_div, abs_div,
    abs_neg, abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits, abs_two]
  have hpos : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ m := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ m := by
      exact_mod_cast (show 1 < 2 ^ m from Nat.one_lt_two_pow hm.ne')
    rw [sub_pos, div_lt_one (by positivity)]
    exact h2
  rw [abs_of_pos (div_pos hpos two_pos)]
  field_simp

/-- **Exact small-bias threshold of `supp(IP_{2m})`**
[O'Donnell, Exercise 6.7][ODonnell2014]: for every `m > 0`, the uniform distribution on the support
of `IP_{2m}` is `ε`-biased if and only if `2⁻ᵐ / (1 - 2⁻ᵐ) ≤ ε`. -/
theorem isSmallBias_uniformInnerProductSupport_iff {m : ℕ} (hm : 0 < m) (ε : ℝ) :
    IsSmallBias ε (uniformInnerProductSupport m hm) ↔
      (1 / (2 : ℝ) ^ m) / (1 - 1 / (2 : ℝ) ^ m) ≤ ε := by
  constructor
  · intro h
    let i0 : Fin (m + m) := ⟨0, by omega⟩
    have h0 := h {i0} (singleton_nonempty i0)
    rwa [abs_bias_uniformInnerProductSupport hm (singleton_nonempty i0)] at h0
  · intro h S hS
    rwa [abs_bias_uniformInnerProductSupport hm hS]

end Cslib.BitString
