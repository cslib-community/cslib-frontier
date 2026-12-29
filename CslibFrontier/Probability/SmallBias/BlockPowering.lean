/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield

/-!
# Refinements of the AGHP powering small-bias construction

Two refinements of the Alon–Goldreich–Håstad–Peralta powering sample space
(`Cslib.BitString.powering` in `CslibFrontier/Probability/SmallBias/Powering.lean`), following
[O'Donnell, Exercise 6.23][ODonnell2014]:

1. **Degree `n - 1` sharpens the bias to `2⁻ᵗ - 2⁻ˡ`**
   (`Cslib.BitString.isSmallBias_poweringBits_sub_two_zpow`,
   `Cslib.BitString.exists_isSmallBias_sub_two_zpow`, Exercise 6.23(a)): because `powering` indexes
   powers `r ^ 0, …, r ^ (n - 1)` of degree at most `n - 1`, its bias `(n - 1) / 2 ^ ℓ` is at most
   `2 ^ (-t) - 2 ^ (-ℓ)` whenever `n ≤ 2 ^ (ℓ - t)` with `t ≤ ℓ` (including `n = 0`).
2. **Basis-block powering expands the output length to `n * ℓ` without losing bias**
   (`Cslib.BitString.blockPowering`, `Cslib.BitString.isSmallBias_blockPowering`,
   `Cslib.BitString.isSmallBias_blockPoweringBits`,
   `Cslib.BitString.exists_isSmallBias_blockPowering`,
   `Cslib.BitString.exists_isSmallBias_blockPowering_sub_two_zpow`, Exercise 6.23(b)): given an
   additive encoding `bits : F ≃+ BitString ℓ` and any `𝔽₂`-linearly independent family
   `v : Fin ℓ → F` (such as a basis of `F` over `𝔽₂`), the `n * ℓ`-bit sample space
   `y_{i,j} = ⟨bits (v j * r ^ i), bits s⟩` still has bias at most `(n - 1) / |F|` (hence at most
   `2 ^ (-t) - 2 ^ (-ℓ) ≤ 2 ^ (-t)` when `n ≤ 2 ^ (ℓ - t)`), because any nonempty subset of
   `Fin n × Fin ℓ` produces a nonzero coefficient `∑_{j} v j` at some degree `i < n`.

## Main definitions

* `Cslib.BitString.blockPowering`: the basis-block powering sample space
  `F × F → Fin n × Fin ℓ → Bool`.
* `Cslib.BitString.blockPoweringBits`: the `2 * ℓ`-bit-seed, `n * ℓ`-bit-output version.

## Main results

* `Cslib.BitString.isSmallBias_poweringBits_sub_two_zpow`,
  `Cslib.BitString.exists_isSmallBias_sub_two_zpow`: Exercise 6.23(a).
* `Cslib.BitString.bias_blockPowering`, `Cslib.BitString.isSmallBias_blockPowering`,
  `Cslib.BitString.isSmallBias_blockPoweringBits`,
  `Cslib.BitString.exists_isSmallBias_blockPowering`,
  `Cslib.BitString.exists_isSmallBias_blockPowering_sub_two_zpow`: Exercise 6.23(b).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercise 6.23][ODonnell2014]
-/

@[expose] public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

section SharpBias

private theorem nat_sub_one_div_two_pow_le {n t ℓ : ℕ} (ht : t ≤ ℓ) (hle : n ≤ 2 ^ (ℓ - t)) :
    ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-(t : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  rcases n with _ | n
  · simp only [Nat.zero_sub, Nat.cast_zero, zero_div, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · have hcast : ((n + 1 - 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - 1 := by
      simp
    have hn_real : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ - t) := by exact_mod_cast hle
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hpow : (2 : ℝ) ^ (ℓ - t) / (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (-(t : ℤ)) := by
      rw [zpow_neg, zpow_natCast, div_eq_iff hpos.ne', eq_comm,
        inv_mul_eq_iff_eq_mul₀ (by positivity), ← pow_add, Nat.add_sub_of_le ht]
    rw [hcast, sub_div, zpow_neg (2 : ℝ) (ℓ : ℤ), zpow_natCast, ← one_div]
    refine sub_le_sub_right ?_ _
    rw [← hpow]
    exact div_le_div_of_nonneg_right hn_real hpos.le

/-- **Sharpened `(2⁻ᵗ - 2⁻ˡ)`-bias of degree-`(n - 1)` powering**
[O'Donnell, Exercise 6.23(a)][ODonnell2014]: if `n ≤ 2 ^ (ℓ - t)` with `t ≤ ℓ`, then
`poweringBits bits n` is `(2 ^ (-t) - 2 ^ (-ℓ))`-biased. -/
theorem isSmallBias_poweringBits_sub_two_zpow {F : Type*} [Field F] {n t ℓ : ℕ}
    (bits : F ≃+ BitString ℓ) (ht : t ≤ ℓ) (hle : n ≤ 2 ^ (ℓ - t)) :
    IsSmallBias ((2 : ℝ) ^ (-(t : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))
      ((PMF.uniformOfFintype (BitString (2 * ℓ))).map (poweringBits bits n)) :=
  (isSmallBias_poweringBits bits n).mono (nat_sub_one_div_two_pow_le ht hle)

/-- **Existence of a `(2⁻ᵗ - 2⁻ˡ)`-biased powering space**
[O'Donnell, Exercise 6.23(a)][ODonnell2014]: for `ℓ ≠ 0`, `t ≤ ℓ`, and `n ≤ 2 ^ (ℓ - t)`,
there is a map `BitString (2 * ℓ) → BitString n` whose image of uniform is
`(2 ^ (-t) - 2 ^ (-ℓ))`-biased. -/
theorem exists_isSmallBias_sub_two_zpow {n t ℓ : ℕ} (hℓ : ℓ ≠ 0) (ht : t ≤ ℓ)
    (hle : n ≤ 2 ^ (ℓ - t)) :
    ∃ g : BitString (2 * ℓ) → BitString n,
      IsSmallBias ((2 : ℝ) ^ (-(t : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))
        ((PMF.uniformOfFintype _).map g) := by
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hℓ
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  exact ⟨poweringBits bits n, isSmallBias_poweringBits_sub_two_zpow bits ht hle⟩

end SharpBias

section BlockPowering

variable {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}

/-- The **basis-block powering sample space** [O'Donnell, Exercise 6.23(b)][ODonnell2014]:
from a seed `(r, s) ∈ F × F` and a family `v : Fin ℓ → F`, output the `n × ℓ` bits
`y_{i, j} = ⟨bits (v j * r ^ i), bits s⟩`. -/
def blockPowering (bits : F ≃+ BitString ℓ) (v : Fin ℓ → F) (n : ℕ) (s : F × F) :
    Fin n × Fin ℓ → Bool :=
  fun p => bits (v p.snd * s.fst ^ (p.fst : ℕ)) ⬝ᵥ bits s.snd

/-- The bit-string version of `blockPowering`, stretching `2 * ℓ` uniform bits to `n * ℓ` bits
via `finProdFinEquiv : Fin n × Fin ℓ ≃ Fin (n * ℓ)`. -/
def blockPoweringBits (bits : F ≃+ BitString ℓ) (v : Fin ℓ → F) (n : ℕ)
    (s : BitString (2 * ℓ)) : BitString (n * ℓ) :=
  fun k =>
    blockPowering bits v n
      (bits.symm fun i : Fin ℓ => s ⟨i.val, by omega⟩,
       bits.symm fun i : Fin ℓ => s ⟨ℓ + i.val, by omega⟩)
      (finProdFinEquiv.symm k)

omit [Fintype F] in
private theorem chi_blockPowering (bits : F ≃+ BitString ℓ) (v : Fin ℓ → F) {n : ℕ}
    (S : Finset (Fin n × Fin ℓ)) (s : F × F) :
    chi ℝ S (blockPowering bits v n s) =
      signVal (bits (∑ i : Fin n, (∑ j : Fin ℓ with (i, j) ∈ S, v j) * s.fst ^ (i : ℕ)) ⬝ᵥ
        bits s.snd) := by
  rw [chi_eq_signVal_parityOn, parityOn_eq_sum]
  have hsum : ∑ p ∈ S, v p.snd * s.fst ^ (p.fst : ℕ) =
      ∑ i : Fin n, (∑ j : Fin ℓ with (i, j) ∈ S, v j) * s.fst ^ (i : ℕ) := by
    calc ∑ p ∈ S, v p.snd * s.fst ^ (p.fst : ℕ)
        = ∑ p : Fin n × Fin ℓ, if p ∈ S then v p.snd * s.fst ^ (p.fst : ℕ) else 0 := by
            rw [sum_ite_mem, univ_inter]
      _ = ∑ i : Fin n, ∑ j : Fin ℓ, if (i, j) ∈ S then v j * s.fst ^ (i : ℕ) else 0 :=
            Fintype.sum_prod_type _
      _ = ∑ i : Fin n, (∑ j : Fin ℓ with (i, j) ∈ S, v j) * s.fst ^ (i : ℕ) := by
            refine sum_congr rfl fun i _ => ?_
            rw [sum_mul, sum_filter]
  rw [← hsum, map_sum, sum_dotProduct]
  rfl

/-- The bias of `blockPowering bits v n` at `S ⊆ Fin n × Fin ℓ` is the fraction of roots of
`∑ i, (∑_{(i, j) ∈ S} v j) * X ^ i` in `F`. -/
theorem bias_blockPowering [DecidableEq F] (bits : F ≃+ BitString ℓ) (v : Fin ℓ → F) {n : ℕ}
    (S : Finset (Fin n × Fin ℓ)) :
    bias ((PMF.uniformOfFintype (F × F)).map (blockPowering bits v n)) S =
      dens {r : F | ∑ i : Fin n, (∑ j : Fin ℓ with (i, j) ∈ S, v j) * r ^ (i : ℕ) = 0} := by
  rw [bias_uniformOfFintype_map, Fintype.expect_prod_type]
  simp only [chi_blockPowering, expect_signVal_dotProduct]
  exact Fintype.expect_boole _

/-- **Basis-block powering has bias at most `(n - 1) / |F|`**
[O'Donnell, Exercise 6.23(b)][ODonnell2014]: if every nonempty subset sum of `v : Fin ℓ → F` is
nonzero (e.g., `v` is an `𝔽₂`-basis of `F`), then `blockPowering bits v n` is
`((n - 1) / |F|)`-biased. -/
theorem isSmallBias_blockPowering (bits : F ≃+ BitString ℓ) {v : Fin ℓ → F}
    (hv : ∀ T : Finset (Fin ℓ), T.Nonempty → ∑ j ∈ T, v j ≠ 0) {n : ℕ} :
    IsSmallBias ((n - 1 : ℕ) / Fintype.card F : ℝ)
      ((PMF.uniformOfFintype (F × F)).map (blockPowering bits v n)) := fun S hS => by
  classical
  rw [bias_blockPowering, abs_of_nonneg (by positivity), dens, NNRat.cast_div, NNRat.cast_natCast,
    NNRat.cast_natCast]
  gcongr
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hS
  have hα : (fun i : Fin n => ∑ j : Fin ℓ with (i, j) ∈ S, v j) ≠ 0 := by
    intro hzero
    have hi₀ := congrFun hzero i₀
    exact hv _ ⟨j₀, mem_filter.2 ⟨mem_univ j₀, hij₀⟩⟩ hi₀
  exact_mod_cast card_filter_sum_mul_pow_eq_zero_le (F := F) hα

omit [Fintype F] in
/-- **Bit-string basis-block powering has bias at most `(n - 1) / 2 ^ ℓ`**
[O'Donnell, Exercise 6.23(b)][ODonnell2014]: mapping uniform `2 * ℓ`-bit seeds through
`blockPoweringBits bits v n` stretches `2 * ℓ` bits to `n * ℓ` bits with bias at most
`(n - 1) / 2 ^ ℓ`. -/
theorem isSmallBias_blockPoweringBits (bits : F ≃+ BitString ℓ) {v : Fin ℓ → F}
    (hv : ∀ T : Finset (Fin ℓ), T.Nonempty → ∑ j ∈ T, v j ≠ 0) (n : ℕ) :
    IsSmallBias (((n - 1 : ℕ) : ℝ) / 2 ^ ℓ)
      ((PMF.uniformOfFintype (BitString (2 * ℓ))).map (blockPoweringBits bits v n)) := by
  let : Fintype F := Fintype.ofEquiv (BitString ℓ) bits.toEquiv.symm
  have hcard : Fintype.card F = 2 ^ ℓ := by
    rw [Fintype.card_congr bits.toEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let e : BitString (2 * ℓ) ≃ F × F :=
    ((Equiv.arrowCongr (finCongr (two_mul ℓ)) (Equiv.refl Bool)).trans
      ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _))).trans
      (Equiv.prodCongr bits.toEquiv.symm bits.toEquiv.symm)
  intro S hS
  let S' : Finset (Fin n × Fin ℓ) := S.map finProdFinEquiv.symm.toEmbedding
  have hS' : S'.Nonempty := hS.map
  have h := isSmallBias_blockPowering bits hv (n := n) S' hS'
  rw [bias_uniformOfFintype_map, hcard] at h
  push_cast at h
  have hchi_eq : ∀ x : BitString (2 * ℓ),
      chi ℝ S (blockPoweringBits bits v n x) = chi ℝ S' (blockPowering bits v n (e x)) := by
    intro x
    simp only [chi, S', prod_map, Equiv.toEmbedding_apply, blockPoweringBits]
    refine prod_congr rfl fun k _ => ?_
    rfl
  rw [bias_uniformOfFintype_map, Finset.expect_congr rfl fun x _ => hchi_eq x,
    Fintype.expect_equiv e (fun x => chi ℝ S' (blockPowering bits v n (e x)))
      (fun s => chi ℝ S' (blockPowering bits v n s)) fun _ => rfl]
  exact h

/-- **Existence of an `n * ℓ`-bit block-powering small-bias space**
[O'Donnell, Exercise 6.23(b)][ODonnell2014]: for every `n` and `ℓ`, there is a map
`BitString (2 * ℓ) → BitString (n * ℓ)` whose image of uniform is `((n - 1) / 2 ^ ℓ)`-biased. -/
theorem exists_isSmallBias_blockPowering (n ℓ : ℕ) :
    ∃ g : BitString (2 * ℓ) → BitString (n * ℓ),
      IsSmallBias (((n - 1 : ℕ) : ℝ) / 2 ^ ℓ) ((PMF.uniformOfFintype _).map g) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    exact ⟨fun _ _ => false, fun S ⟨k, _⟩ => Fin.elim0 (by simpa using k)⟩
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hℓ
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  let v : Fin ℓ → F := fun j => bits.symm (fun r => decide (r = j))
  have hv : ∀ T : Finset (Fin ℓ), T.Nonempty → ∑ j ∈ T, v j ≠ 0 := by
    intro T hT hzero
    obtain ⟨j₀, hj₀⟩ := hT
    have hbits : bits (∑ j ∈ T, v j) = 0 := by rw [hzero, map_zero]
    have hj := congrFun hbits j₀
    rw [map_sum, Finset.sum_apply, Pi.zero_apply] at hj
    have hval : ∑ j ∈ T, bits (v j) j₀ = true := by
      rw [sum_eq_single j₀]
      · simp [v]
      · intro j _ hne; simp [v, hne.symm, Bool.zero_eq_false]
      · intro h; exact absurd hj₀ h
    rw [hval] at hj
    exact Bool.noConfusion hj
  exact ⟨blockPoweringBits bits v n, isSmallBias_blockPoweringBits bits hv n⟩

/-- **Existence of an `n * ℓ`-bit `(2⁻ᵗ - 2⁻ˡ)`-biased space from `2 * ℓ` random bits**
[O'Donnell, Exercise 6.23(b)][ODonnell2014]: for `t ≤ ℓ` and `n ≤ 2 ^ (ℓ - t)`,
basis-block powering produces a `(2 ^ (-t) - 2 ^ (-ℓ))`-biased (hence `2 ^ (-t)`-biased) sample
space over `n * ℓ` bits from a `2 * ℓ`-bit seed. -/
theorem exists_isSmallBias_blockPowering_sub_two_zpow {n t ℓ : ℕ} (ht : t ≤ ℓ)
    (hle : n ≤ 2 ^ (ℓ - t)) :
    ∃ g : BitString (2 * ℓ) → BitString (n * ℓ),
      IsSmallBias ((2 : ℝ) ^ (-(t : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))
        ((PMF.uniformOfFintype _).map g) :=
  let ⟨g, hg⟩ := exists_isSmallBias_blockPowering n ℓ
  ⟨g, hg.mono (nat_sub_one_div_two_pow_le ht hle)⟩

end BlockPowering

end Cslib.BitString
