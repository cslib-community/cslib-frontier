/-
Copyright (c) 2026 Anthropic, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ImpagliazzoPaturiSaks.Subcube
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ThresholdCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Threshold.CommonSubcube.Candidates
import CslibFrontier.Probability.PMF.WithoutReplacement
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Threshold functions are constant on a common subcube of dimension `Ω(n / m)`

**Theorem 1.2** of the note on threshold circuits for parity
[AnthropicCryptoNotes2026ParityThreshold]: let `m` and `k` be positive integers with
`k ≥ log² (32 m)`. If `n ≥ 10⁵ m k`, then any `m` threshold functions on `n` bits, with arbitrary
real weights, are constant on a common subcube of dimension `k`
(`CommonSubcube.exists_constOn_of_isLTF`).

The most profitable allocation of bits to dials gives an input at which half of the bits take small
shares of every margin (`CommonSubcube.exists_candidates`). A uniformly random set of `k`
candidates then uses up half a margin on average, and by the exponential-moment bound for sampling
without replacement (`Cslib.Probability.PMF.mgf_without_replacement_le`) it rarely uses up a whole
one; a union bound over the fewer than `2 ^ L` gates leaves `k` bits whose shares add up to less
than one for every gate (`CommonSubcube.exists_free_bits`). No gate changes sign on that subcube.
The paper takes one bit from each of `k` parts; as in the Lean that accompanies it, a uniform
`k`-element set is taken instead, for which the same bound holds.

Applied inside a subcube (`CommonSubcube.exists_refines_constOn_of_isLTF`), the theorem removes
one layer of a threshold circuit at a time, as in the proof of Theorem 1.1.

Subcubes and constancy are those of `ImpagliazzoPaturiSaks.ConstOn`, and threshold functions are
`WeightedThreshold.IsLTF`: `f x = decide (θ ≤ ∑ i, a i x_i)` for real `a` and `θ`.

## Main results

* `Cslib.Circuits.Boolean.CommonSubcube.exists_free_bits`: the free bits.
* `Cslib.Circuits.Boolean.CommonSubcube.exists_constOn_of_isLTF`: Theorem 1.2.
* `Cslib.Circuits.Boolean.CommonSubcube.exists_refines_constOn_of_isLTF`: Theorem 1.2 inside a
  subcube.

## References

* [Anthropic, *How Many Threshold Gates Parity Needs*, Theorem 1.2 and Section 3.3]
  [AnthropicCryptoNotes2026ParityThreshold]
* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*]
  [ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.CommonSubcube

open Finset Real
open Cslib.Circuits.Boolean.WeightedThreshold (IsLTF ltfEval embedUpdate
  isLTF_ltfEval_embedUpdate)
open Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks (ConstOn AgreesOff Refines lift embed)

variable {ι γ : Type*} [Fintype γ] {L : ℝ} {k : ℕ}

/-- The `k`-sets of candidates on which the shares `z` add up to at least one. -/
private noncomputable def overloaded (z : ι → ℝ) (C : Finset ι) (k : ℕ) : Finset (Finset C) :=
  ((univ : Finset C).powersetCard k).filter fun R => 1 ≤ ∑ i ∈ R, z (i : ι)

/-- A single gate is overloaded by at most a `2 ^ (-L)` fraction of the `k`-sets of
candidates. -/
private theorem card_overloaded_mul_le (z : ι → ℝ) (C : Finset ι) (hk : k < #C) (hL : 0 < L)
    (nonneg : ∀ i, 0 ≤ z i) (each : ∀ i ∈ C, z i ≤ 1 / (4 * L))
    (total : k * ∑ i ∈ C, z i ≤ #C / 2) :
    (#(overloaded z C k) : ℝ) * 2 ^ L ≤ (Fintype.card C).choose k := by
  classical
  have : Nonempty C := (card_pos.1 (Nat.zero_lt_of_lt hk)).to_subtype
  have cardC : Fintype.card C = #C := Fintype.card_coe C
  have hkC : k ≤ Fintype.card C := cardC ▸ hk.le
  have choose_pos : (0 : ℝ) < (Fintype.card C).choose k := Nat.cast_pos.2 (Nat.choose_pos hkC)
  let sets : Finset (Finset C) := (univ : Finset C).powersetCard k
  let F (i : C) : ℝ := 4 * L * z i
  have hF (i : C) : F i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by positivity) (nonneg i), by
      have := each i i.property
      rw [le_div_iff₀ (by positivity)] at this
      simp only [F]; linarith⟩
  have mgf := Cslib.Probability.PMF.mgf_without_replacement_le F hF hkC (log 2)
  have mean : (univ.expect fun i : C => F i) * k ≤ 2 * L := by
    rw [Fintype.expect_eq_sum_div_card, cardC]
    simp only [F, ← mul_sum]
    rw [sum_coe_sort C z, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.2
      (Nat.zero_lt_of_lt hk))]
    nlinarith [total]
  have heavy (R : Finset C) (hR : 1 ≤ ∑ i ∈ R, z (i : ι)) :
      (2 : ℝ) ^ (4 * L) ≤ exp (log 2 * ∑ i ∈ R, F i) := by
    rw [rpow_def_of_pos two_pos, exp_le_exp]
    refine mul_le_mul_of_nonneg_left ?_ (log_nonneg one_le_two)
    simp only [F, ← mul_sum]
    nlinarith
  have count : (#(overloaded z C k) : ℝ) * 2 ^ (4 * L) ≤
      ∑ R ∈ sets, exp (log 2 * ∑ i ∈ R, F i) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
    refine (sum_le_sum fun R hR => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ sets) fun R _ _ => (exp_pos _).le)
    rw [Nat.cast_one, one_mul]
    exact heavy R (mem_filter.1 hR).2
  rw [div_le_iff₀ choose_pos, exp_log two_pos] at mgf
  have small : exp ((univ.expect fun i : C => F i) * k * (2 - 1)) ≤ 2 ^ (3 * L) := by
    rw [rpow_def_of_pos two_pos, exp_le_exp]
    nlinarith [Real.log_two_gt_d9]
  have split : (2 : ℝ) ^ (4 * L) = 2 ^ L * 2 ^ (3 * L) := by
    rw [← rpow_add two_pos]; ring_nf
  rw [split, ← mul_assoc] at count
  have h3 : (0 : ℝ) < 2 ^ (3 * L) := by positivity
  exact le_of_mul_le_mul_right (count.trans (mgf.trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left small choose_pos.le))) h3

/-- **The free bits**: suppose that there are fewer than `2 ^ L` gates, that every share
`y g i` of a bit of `C` is at most `1 / (4 L)`, and that `k` average shares of the bits of `C` add
up to at most a half, for every gate. Then some `k` bits have shares that add up to less than one,
for every gate. -/
theorem exists_free_bits (y : γ → ι → ℝ) (C : Finset ι) (hk : k < #C) (hL : 0 < L)
    (gates : (Fintype.card γ : ℝ) < 2 ^ L) (nonneg : ∀ g i, 0 ≤ y g i)
    (each : ∀ g, ∀ i ∈ C, y g i ≤ 1 / (4 * L)) (total : ∀ g, k * ∑ i ∈ C, y g i ≤ #C / 2) :
    ∃ S : Finset ι, #S = k ∧ ∀ g, ∑ i ∈ S, y g i < 1 := by
  classical
  have : Nonempty C := (card_pos.1 (Nat.zero_lt_of_lt hk)).to_subtype
  have cardC : Fintype.card C = #C := Fintype.card_coe C
  have hkC : k ≤ Fintype.card C := cardC ▸ hk.le
  let sets : Finset (Finset C) := (univ : Finset C).powersetCard k
  have choose_pos : (0 : ℝ) < (Fintype.card C).choose k := Nat.cast_pos.2 (Nat.choose_pos hkC)
  let bad (g : γ) : Finset (Finset C) := sets.filter fun R => 1 ≤ ∑ i ∈ R, y g (i : ι)
  -- Each gate is overloaded by at most a `2 ^ (-L)` fraction of the `k`-sets.
  have rare (g : γ) : (#(bad g) : ℝ) * 2 ^ L ≤ (Fintype.card C).choose k :=
    card_overloaded_mul_le (y g) C hk hL (nonneg g) (each g) (total g)
  -- A union bound over the gates.
  have union : #(univ.biUnion bad) < #sets := by
    have h1 : (0 : ℝ) < 2 ^ L := by positivity
    have total : (#(univ.biUnion bad) : ℝ) * 2 ^ L ≤ Fintype.card γ * (Fintype.card C).choose k :=
      calc (#(univ.biUnion bad) : ℝ) * 2 ^ L ≤ (∑ g, #(bad g) : ℕ) * 2 ^ L :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 card_biUnion_le) h1.le
        _ = ∑ g, (#(bad g) : ℝ) * 2 ^ L := by rw [Nat.cast_sum, sum_mul]
        _ ≤ ∑ _g : γ, ((Fintype.card C).choose k : ℝ) := sum_le_sum fun g _ => rare g
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hsets : #sets = (Fintype.card C).choose k := by
      rw [card_powersetCard, card_univ]
    rw [hsets]
    have : (#(univ.biUnion bad) : ℝ) < (Fintype.card C).choose k := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_right h h1.le]
    exact_mod_cast this
  obtain ⟨R, hR, good⟩ : ∃ R ∈ sets, R ∉ univ.biUnion bad := by
    by_contra! h
    exact absurd (card_le_card h) (not_le.2 union)
  have good (g : γ) : ¬1 ≤ ∑ i ∈ R, y g (i : ι) := fun h =>
    good (mem_biUnion.2 ⟨g, mem_univ g, mem_filter.2 ⟨hR, h⟩⟩)
  refine ⟨R.map (Function.Embedding.subtype _), (card_map _).trans (mem_powersetCard.1 hR).2,
    fun g => ?_⟩
  rw [sum_map]
  exact not_le.1 (good g)

/-- Theorem 1.2 for any finite sets of bits and gates, with constancy written pointwise. -/
private theorem exists_common_subcube [Fintype ι] (m_pos : 0 < Fintype.card γ)
    (k_large : logb 2 (32 * Fintype.card γ) ^ 2 ≤ k)
    (n_large : 10 ^ 5 * Fintype.card γ * k ≤ Fintype.card ι) {f : γ → (ι → Bool) → Bool}
    (hf : ∀ g, IsLTF (f g)) :
    ∃ (a : ι → Bool) (S : Finset ι), #S = k ∧ ∀ g x, (∀ i ∉ S, x i = a i) → f g x = f g a := by
  classical
  obtain ⟨P, hn, hm, rfl⟩ : ∃ P : Parameters, Fintype.card ι = P.n ∧ Fintype.card γ = P.m ∧
      P.k = k :=
    ⟨⟨_, _, k, m_pos, k_large, n_large⟩, rfl, rfl, rfl⟩
  have k_pos : (0 : ℝ) < P.k := by linarith [P.one_le_k]
  choose G hG using fun g => exists_strictGate_of_isLTF (hf g)
  obtain ⟨a, C, half, small⟩ := exists_candidates P G hn hm
  obtain ⟨S, card, shares⟩ := exists_free_bits (k := P.k) (L := P.L) (fun g => (G g).share a) C
    (Nat.cast_lt (α := ℝ).1 (by linarith [P.k_le])) (by linarith [P.five_le_L])
    (hm ▸ P.m_lt_two_rpow_L)
    (fun g => (G g).share_nonneg a) (fun g => (small g).each)
    (fun g => by
      have := (small g).total
      rw [le_div_iff₀ (by linarith)] at this
      nlinarith)
  exact ⟨a, S, card, fun g x hx => by
    rw [Bool.eq_iff_iff, hG, hG, (G g).pos_iff_of_sum_share_lt_one a (shares g) hx]⟩

/-- **Theorem 1.2 (a common subcube)**: let `m` and `k` be positive integers with
`k ≥ log² (32 m)`. If `n ≥ 10⁵ m k`, then any `m` threshold functions on `n` bits, with arbitrary
real weights, are constant on a common subcube of dimension `k`
[AnthropicCryptoNotes2026ParityThreshold]. -/
theorem exists_constOn_of_isLTF {n m k : ℕ} (hm : 0 < m) (hk : logb 2 (32 * m) ^ 2 ≤ k)
    (hn : 10 ^ 5 * m * k ≤ n) (f : Fin m → BitString n → Bool) (hf : ∀ g, IsLTF (f g)) :
    ∃ (a : BitString n) (S : Finset (Fin n)), #S = k ∧ ∀ g, ConstOn (f g) a S := by
  obtain ⟨a, S, card, h⟩ := exists_common_subcube (ι := Fin n) (γ := Fin m)
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, Fintype.card_fin]) hf
  exact ⟨a, S, card, fun g x y hx hy => (h g x hx).trans (h g y hy).symm⟩

/-- A subcube lifts into the cube. -/
private theorem lift_eq_embedUpdate {n : ℕ} (z : BitString n) (F : Finset (Fin n))
    (c : BitString F.card) : lift z F c = embedUpdate (embed F) z c := by
  funext i
  by_cases hi : i ∈ F
  · rw [← ImpagliazzoPaturiSaks.embed_equivFin F hi, WeightedThreshold.embedUpdate_emb
      (embed F).injective, ImpagliazzoPaturiSaks.embed_equivFin F hi]
    simp [lift, hi]
  · have : i ∉ univ.image (embed F) := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      exact fun j hj => hi (hj ▸ ImpagliazzoPaturiSaks.embed_mem F j)
    rw [WeightedThreshold.embedUpdate_of_notMem z c this]
    simp [lift, hi]

/-- **Theorem 1.2 inside a subcube**: if the subcube `(z, F)` has dimension `#F ≥ 10⁵ m k`, with
`k ≥ log² (32 m)`, then any `m` threshold functions are constant on a common subcube of dimension
`k` that refines it. -/
theorem exists_refines_constOn_of_isLTF {n m k : ℕ} (hm : 0 < m) (hk : logb 2 (32 * m) ^ 2 ≤ k)
    (z : BitString n) (F : Finset (Fin n)) (hF : 10 ^ 5 * m * k ≤ #F)
    (f : Fin m → BitString n → Bool) (hf : ∀ g, IsLTF (f g)) :
    ∃ (z' : BitString n) (F' : Finset (Fin n)), Refines z F z' F' ∧ #F' = k ∧
      ∀ g, ConstOn (f g) z' F' := by
  have restrict (g : Fin m) : IsLTF fun c : BitString F.card => f g (lift z F c) := by
    obtain ⟨a, θ, h⟩ := hf g
    have := isLTF_ltfEval_embedUpdate (κ := Fin F.card) (embed F).injective a θ z
    simpa only [lift_eq_embedUpdate, h] using this
  obtain ⟨zk, Fk, card, hk⟩ := exists_constOn_of_isLTF hm hk hF _ restrict
  exact ⟨_, _, ImpagliazzoPaturiSaks.refines_lift z F zk Fk, by rwa [card_map],
    fun g => ImpagliazzoPaturiSaks.ConstOn.of_lift z F (hk g)⟩

/-! ### Examples -/

/-- Theorem 1.2 at concrete parameters: a single threshold function on `2.5 · 10⁶` bits is
constant on a subcube of dimension `25 = log² 32`. -/
private example (f : Fin 1 → BitString 2500000 → Bool) (hf : ∀ g, IsLTF (f g)) :
    ∃ a S, #S = 25 ∧ ∀ g, ConstOn (f g) a S := by
  refine exists_constOn_of_isLTF (m := 1) (k := 25) one_pos ?_ (by norm_num) f hf
  rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, mul_one, show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num,
    logb_pow, logb_self_eq_one one_lt_two]
  norm_num

end Cslib.Circuits.Boolean.CommonSubcube
