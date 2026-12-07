/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.AverageCase
public import CslibFrontier.Computability.Communication.TopDown.Majority
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.Circuit.Boolean.HardCore
import CslibFrontier.Computability.Circuit.Boolean.XorLemma
import CslibFrontier.Computability.Communication.TopDown.Adversary
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Purely top-down average-case correlation bounds for round protocols

This module extends Korten's top-down Karchmer–Wigderson adversary [Korten2026]
(`TopDown.Adversary`, `TopDown.Majority`) to purely top-down near-agreement and correlation-decay
lower bounds, measuring agreement via the canonical `Cslib.Circuits.Frontier.agreement` from
`CslibFrontier.Computability.Circuit.Frontier.AverageCase`:

1. **Purely top-down error-tolerant hardness for parity and majority** (via
   `RoundProtocol.not_solves_bilateral_split` in `TopDown.Adversary`):
   - Any `(d + 1)`-round `KWRoundProtocol` solving `KW(g)` under the triangular parity budget
     `128 * 194 ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d ≤ n` satisfies
     `agreement {x | parity n x = true} {x | g x = true} < 127 / 128`
     (`RoundProtocol.agreement_parity_lt_of_triangular`).
   - Any `(d + 1)`-round `KWRoundProtocol` solving `KW(g)` under the triangular majority budget
     cannot agree with `strictMajority n` on `39 / 40` of both middle Hamming layers
     (`RoundProtocol.not_agree_middleLayers_strictMajority_of_triangular`), hence satisfies
     `agreement {x | strictMajority n x = true} {x | g x = true} < 1 - 1 / (80 * (n + 1))`.
2. **Purely top-down correlation amplification for parity via protocol hard-core + Yao XOR lemma**:
   using only protocol-level combinators (`RoundProtocol.restrictBlock`,
   `RoundProtocol.restrictSuffix`, `RoundProtocol.strictMajorityProtocol`), Impagliazzo's hard-core
   lemma [Impagliazzo1995]
   (`Cslib.Circuits.Boolean.exists_hardCoreMeasure_of_strictMajority_closed`) instantiated on
   `KWRoundProtocol`s (`exists_hardCoreMeasure_kwRoundProtocol`), and Yao's XOR lemma [Yao1982]
   (`Cslib.Circuits.Boolean.card_eq_sum_le`), with **zero switching lemma**, any
   `d`-round `KWRoundProtocol` solving `KW(g)` has
   `|agreement {x | parity n x = true} {x | g x = true} - 1 / 2| ≤
     ε₀ + (1 / 2 - ε₀) * (127 / 128) ^ r` whenever the `(d + 2)`-round boosted protocol fits within
   the triangular parity budget on blocks of size `n / r`
   (`RoundProtocol.abs_agreement_parity_sub_half_le`).

## Main definitions

* `Cslib.Communication.RoundProtocol.restrictBlock`: restrict a multi-block KW protocol to one
  block.
* `Cslib.Communication.RoundProtocol.restrictSuffix`: fix the trailing bits of a KW protocol.
* `Cslib.Communication.RoundProtocol.strictMajorityProtocol`: combine `T` KW protocols into a
  `(d + 2)`-round KW protocol for their strict majority.

## Main results

* `Cslib.Communication.RoundProtocol.agreement_parity_lt_of_triangular`,
  `Cslib.Communication.RoundProtocol.abs_agreement_parity_sub_half_lt_of_triangular`:
  purely top-down `127 / 128` agreement bound for parity with exact `1 / (d - 1)` exponent.
* `Cslib.Communication.RoundProtocol.not_agree_middleLayers_strictMajority_of_triangular`,
  `Cslib.Communication.RoundProtocol.agreement_strictMajority_lt_of_triangular`,
  `Cslib.Communication.RoundProtocol.agreement_majority_lt_of_triangular`:
  purely top-down middle-layer error-tolerant hardness for strict majority and majority.
* `Cslib.Communication.exists_hardCoreMeasure_kwRoundProtocol`: Impagliazzo's hard-core lemma for
  `KWRoundProtocol`s.
* `Cslib.Communication.RoundProtocol.abs_agreement_parity_sub_half_le`: purely top-down
  correlation decay for `KWRoundProtocol`s against parity.

## References

* [O. Korten, *Top-Down Lower Bounds for All Depths*][Korten2026]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.Circuits.Frontier Finset
open scoped BigOperators

/-! ### Section 1: Internal Boolean-function bridges for `Frontier.agreement` -/

section Agreement

private theorem agreement_eq_card_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → Bool) :
    agreement {x | f x = true} {x | g x = true} =
      (#{x : ι → Bool | g x = f x} : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  unfold agreement
  have hset : {x : ι → Bool | x ∈ {x | f x = true} ↔ x ∈ {x | g x = true}} =
      {x : ι → Bool | g x = f x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    cases f x <;> cases g x <;> simp
  rw [hset, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

private theorem agreement_eq_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → Bool) :
    agreement {x | f x = true} {x | g x = true} =
      𝔼 x : ι → Bool, if g x = f x then (1 : ℝ) else 0 := by
  rw [agreement_eq_card_div]
  simp [Fintype.expect_eq_sum_div_card]

private theorem agreement_not_right {ι : Type*} [Finite ι] (f g : (ι → Bool) → Bool) :
    agreement {x | f x = true} {x | (!g x) = true} =
      1 - agreement {x | f x = true} {x | g x = true} := by
  have hcompl : {x : ι → Bool | (!g x) = true} = {x : ι → Bool | g x = true}ᶜ := by
    ext x; simp
  rw [hcompl]
  linarith [agreement_add_agreement_compl {x | f x = true} {x | g x = true}]

private theorem agreement_reindex {ι κ : Type*} [Finite ι] [Finite κ] (e : ι ≃ κ)
    (f g : (κ → Bool) → Bool) :
    agreement {x | f (x ∘ e.symm) = true} {x | g (x ∘ e.symm) = true} =
      agreement {x | f x = true} {x | g x = true} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  rw [agreement_eq_expect, agreement_eq_expect]
  exact Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun _ => rfl

private theorem mul_div_le_quarter {A c n : ℝ} (hn : 0 < n) (h : 4 * c * A ≤ n) :
    A * (c / n) ≤ 1 / 4 := by
  rw [← mul_div_assoc, div_le_iff₀ hn]
  linarith

end Agreement

/-! ### Section 2: Purely top-down constant-error hardness for parity -/

section ParityNearAgreement

private theorem expect_coordinateDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Finset (ι → Bool)) (S : ι → Bool) :
    (𝔼 x, coordinateDensity E S x) = (E.card : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  simp_rw [coordinateDensity_eq_expect]
  rw [expect_resample (fun z => if z ∈ E then (1 : ℝ) else 0) S]
  simp [Fintype.expect_eq_sum_div_card]

private theorem coordinateDensity_union_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Finset (ι → Bool)} (hdisj : Disjoint A B) (S x : ι → Bool) :
    coordinateDensity (A ∪ B) S x = coordinateDensity A S x + coordinateDensity B S x := by
  simp_rw [coordinateDensity_eq_expect]
  rw [← expect_add_distrib]
  refine expect_congr rfl fun y _ => ?_
  by_cases ha : resample S x y ∈ A
  · have hb : resample S x y ∉ B := Finset.disjoint_left.mp hdisj ha
    simp [ha, hb]
  · by_cases hb : resample S x y ∈ B <;> simp [ha, hb]

private theorem parity_near_agreement_card_bounds {n : ℕ} (hn1 : 1 ≤ n)
    {g : BitString n → Bool}
    (hagree : 127 / 128 ≤ agreement {x | parity n x = true} {x | g x = true}) (b : Bool) :
    (63 / 128 : ℝ) * (2 : ℝ) ^ n ≤
        ((univ.filter fun x : Fin n → Bool => parity n x = b ∧ g x = b).card : ℝ) ∧
      ((univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = b).card : ℝ) ≤
        (1 / 128 : ℝ) * (2 : ℝ) ^ n := by
  let A := univ.filter fun x : Fin n → Bool => parity n x = b ∧ g x = b
  let Eb := univ.filter fun x : Fin n → Bool => parity n x = b ∧ g x = !b
  let Enb := univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = b
  have hPcard :
      ((univ.filter fun x : Fin n → Bool => parity n x = b).card : ℝ) = (2 : ℝ) ^ n / 2 := by
    have hnat : #{x : Fin n → Bool | parity n x = b} = 2 ^ (n - 1) := by
      cases b
      · exact card_filter_parity_eq_false hn1
      · exact card_filter_parity_eq_true hn1
    rw [hnat, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    linarith
  have hsplit_b : A.card + Eb.card = (univ.filter fun x : Fin n → Bool => parity n x = b).card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1.2] at h2)]
    congr 1; ext x
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases g x <;> cases b <;> simp
  have hdisagree : Eb.card + Enb.card = #{x : Fin n → Bool | g x ≠ parity n x} := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1.1] at h2)]
    congr 1; ext x
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases parity n x <;> cases g x <;> cases b <;> simp
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
    fun x => g x = parity n x
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  have hag : (127 / 128 : ℝ) * (2 : ℝ) ^ n ≤ #{x : BitString n | g x = parity n x} := by
    have h := hagree
    rwa [agreement_eq_card_div, Fintype.card_fin, le_div_iff₀ (by positivity)] at h
  have hEbound : (Eb.card : ℝ) + (Enb.card : ℝ) ≤ (1 / 128 : ℝ) * (2 : ℝ) ^ n := by
    cast_linarith
  have hEb_le : (Eb.card : ℝ) ≤ (1 / 128 : ℝ) * (2 : ℝ) ^ n := by
    linarith [show (0 : ℝ) ≤ Enb.card from Nat.cast_nonneg _]
  have hEnb_le : (Enb.card : ℝ) ≤ (1 / 128 : ℝ) * (2 : ℝ) ^ n := by
    linarith [show (0 : ℝ) ≤ Eb.card from Nat.cast_nonneg _]
  refine ⟨?_, hEnb_le⟩
  cast_linarith

private theorem expect_bad_parity_density_le {n : ℕ} (hn : 32 ≤ n)
    {g : BitString n → Bool} (b : Bool)
    (hEnb_le : ((univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = b).card : ℝ) ≤
      (1 / 128 : ℝ) * (2 : ℝ) ^ n) :
    let B := univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = !b
    (𝔼 x : Fin n → Bool, bernoulliAverage (32 / n)
      (fun S => if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then 1 else 0)) ≤ 1 / 16 := by
  intro B
  let p : ℝ := 32 / n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hn)
  let Pnb := univ.filter fun x : Fin n → Bool => parity n x = !b
  let Enb := univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = b
  have hPnb_eq : B ∪ Enb = Pnb := by
    ext x
    simp only [B, Enb, Pnb, mem_union, mem_filter, mem_univ, true_and]
    cases g x <;> cases b <;> simp
  have hdisjB : Disjoint B Enb :=
    disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1.2] at h2
  have hpoint (x S : Fin n → Bool) :
      (if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then (1 : ℝ) else 0) ≤
        (if ¬ ∃ i, S i = true then (1 : ℝ) else 0) + 4 * coordinateDensity Enb S x := by
    have hEnb_nn := coordinateDensity_nonneg Enb S x
    by_cases hne : ∃ i, S i = true
    · obtain ⟨i, hi⟩ := hne
      have hhalf : coordinateDensity Pnb S x = 1 / 2 :=
        coordinateDensity_filter_eq_one_half_of_update_not (parity n) i
          (fun z => parity_update_not z i) S x hi (!b)
      have hsum : coordinateDensity B S x + coordinateDensity Enb S x = 1 / 2 := by
        rw [← coordinateDensity_union_disjoint hdisjB, hPnb_eq, hhalf]
      simp only [show ∃ i, S i = true from ⟨i, hi⟩, not_true_eq_false, ↓reduceIte, zero_add]
      split_ifs with hlt
      · have h22 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
        rw [h22] at hlt
        linarith
      · positivity
    · simp only [hne, not_false_eq_true, ↓reduceIte]
      split_ifs <;> linarith
  have hstep1 :
      (𝔼 x : Fin n → Bool, bernoulliAverage p
        (fun S => if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then 1 else 0)) ≤
        bernoulliAverage p (fun S : Fin n → Bool => if ¬ ∃ i, S i = true then (1 : ℝ) else 0) +
          4 * bernoulliAverage p (fun S => 𝔼 x, coordinateDensity Enb S x) := by
    have h1 := expect_le_expect fun x (_ : x ∈ univ) => bernoulliAverage_mono hp0 hp1 (hpoint x)
    simp_rw [bernoulliAverage_add, bernoulliAverage_const_mul, expect_add_distrib,
      Fintype.expect_const, ← mul_expect] at h1
    rw [← bernoulliAverage_expect_comm (f := fun S x => coordinateDensity Enb S x)] at h1
    exact h1
  have hterm1 : bernoulliAverage p
      (fun S : Fin n → Bool => if ¬ ∃ i, S i = true then (1 : ℝ) else 0) = (1 - p) ^ n := by
    have hcompl (S : Fin n → Bool) :
        (if ¬ ∃ i, S i = true then (1 : ℝ) else 0) =
          1 - (if ∃ i, S i = true then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    simp_rw [hcompl, bernoulliAverage_sub, bernoulliAverage_const]
    have hne : bernoulliAverage p (fun S : Fin n → Bool =>
        if ∃ i, S i = true then (1 : ℝ) else 0) = 1 - (1 - p) ^ n := by
      convert bernoulliAverage_nonempty (ι := Fin n) p using 1
      · congr 1 with S : 1; split_ifs <;> rfl
      · simp
    rw [hne]; ring
  have hterm1_le : (1 - p) ^ n ≤ 1 / 33 := by
    have ht := Real.one_sub_pow_mul_one_add_mul_le_one hp1 n
    dsimp only [p] at ht ⊢
    rw [mul_div_cancel₀ _ hnpos.ne'] at ht
    linarith
  have hterm2 : bernoulliAverage p (fun S => 𝔼 x, coordinateDensity Enb S x) ≤ 1 / 128 := by
    simp_rw [expect_coordinateDensity, Fintype.card_fin, bernoulliAverage_const]
    exact (div_le_iff₀ (by positivity)).mpr hEnb_le
  dsimp only [p] at hstep1 hterm1 hterm1_le hterm2
  linarith

/-- For a Boolean function `g` agreeing with `parity n` on at least `127 / 128` of inputs (with
`32 ≤ n`), each agreement class `A_b = {x | parity n x = b ∧ g x = b}` contains a subset of deficit
at most `3` all of whose points are `(32 / n, 3)`-limits of the opposite agreement class. -/
private theorem parity_near_agreement_density_limits {n : ℕ} (hn : 32 ≤ n)
    {g : BitString n → Bool}
    (hagree : 127 / 128 ≤ agreement {x | parity n x = true} {x | g x = true}) (b : Bool) :
    let A := univ.filter fun x : Fin n → Bool => parity n x = b ∧ g x = b
    let B := univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = !b
    ∃ X : Finset (Fin n → Bool), X ⊆ A ∧ X.Nonempty ∧ uniformDeficit X ≤ 3 ∧
      ∀ x ∈ X, IsDensityLimit B (32 / n) 3 x := by
  classical
  intro A B
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let p : ℝ := 32 / n
  have hp0 : 0 ≤ p := by
    dsimp [p]
    positivity
  have hp1 : p ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hn)
  obtain ⟨hAcard_ge, hEnb_le⟩ := parity_near_agreement_card_bounds (by omega) hagree b
  let bad (x : Fin n → Bool) : ℝ :=
    bernoulliAverage p (fun S => if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then 1 else 0)
  have hbad_nn (x : Fin n → Bool) : 0 ≤ bad x := by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp1 (f := fun _ => 0) fun _ => by split_ifs <;> norm_num
  have hexp_bad : (𝔼 x, bad x) ≤ 1 / 16 := expect_bad_parity_density_le hn b hEnb_le
  let X := A.filter (IsDensityLimit B p 2)
  have hnot_lim_iff (x : Fin n → Bool) : ¬ IsDensityLimit B p 2 x ↔ 1 / 4 < bad x := by
    have hcompl : bad x = 1 - bernoulliAverage p
        (fun S => if (2 : ℝ) ^ (-(2 : ℝ)) ≤ coordinateDensity B S x then (1 : ℝ) else 0) := by
      have he (S : Fin n → Bool) :
          (if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then (1 : ℝ) else 0) =
            1 - (if (2 : ℝ) ^ (-(2 : ℝ)) ≤ coordinateDensity B S x then (1 : ℝ) else 0) := by
        split_ifs <;> linarith
      dsimp only [bad]
      simp_rw [he, bernoulliAverage_sub, bernoulliAverage_const]
    rw [IsDensityLimit, hcompl]
    constructor <;> intro h <;> linarith
  have hbad_count : ((univ.filter fun x : Fin n → Bool => ¬ IsDensityLimit B p 2 x).card : ℝ) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ n := by
    have hmarkov : (𝔼 x, if ¬ IsDensityLimit B p 2 x then (1 : ℝ) else 0) ≤ 4 * 𝔼 x, bad x := by
      rw [mul_expect]
      refine expect_le_expect fun x _ => ?_
      by_cases hx : ¬ IsDensityLimit B p 2 x
      · rw [ite_eq_left hx]
        linarith [(hnot_lim_iff x).mp hx]
      · rw [ite_eq_right hx]
        linarith [hbad_nn x]
    have hlhs : (𝔼 x : Fin n → Bool, if ¬ IsDensityLimit B p 2 x then (1 : ℝ) else 0) =
        ((univ.filter fun x : Fin n → Bool => ¬ IsDensityLimit B p 2 x).card : ℝ) /
          (2 : ℝ) ^ n := by
      rw [Fintype.expect_eq_sum_div_card]
      simp only [sum_boole, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [hlhs, div_le_iff₀ (by positivity)] at hmarkov
    exact hmarkov.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hXcard_ge : (31 / 128 : ℝ) * (2 : ℝ) ^ n ≤ (X.card : ℝ) := by
    have hsp := card_filter_add_card_filter_not (s := A) (IsDensityLimit B p 2)
    have hle : (A.filter fun x => ¬ IsDensityLimit B p 2 x).card ≤
        (univ.filter fun x => ¬ IsDensityLimit B p 2 x).card :=
      card_le_card (filter_subset_filter _ (subset_univ A))
    have hsub : A.card ≤ X.card +
        (univ.filter fun x : Fin n → Bool => ¬ IsDensityLimit B p 2 x).card := by
      dsimp only [X]
      omega
    cast_linarith
  have hXne : X.Nonempty := card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (31 / 128 : ℝ) * (2 : ℝ) ^ n) hXcard_ge
  have htwo3 : (2 : ℝ) ^ ((n : ℝ) - 3) = (1 / 8 : ℝ) * (2 : ℝ) ^ n := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast]
    norm_num
    ring
  have hXdef : uniformDeficit X ≤ 3 := by
    rw [uniformDeficit_le_iff hXne, Fintype.card_fin, htwo3]
    linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  exact ⟨X, filter_subset _ _, hXne, hXdef, fun x hx =>
    ((mem_filter.mp hx).2).mono_right hp0 hp1 (by norm_num)⟩

namespace RoundProtocol

variable {M : Type*} [Fintype M]

/-- **Purely top-down constant-error hardness for parity**: any `(d + 1)`-round protocol over an
alphabet of size at most `2 ^ m` solving `KW(g)` agrees with `parity n` on strictly less than
`127 / 128` of inputs whenever `128 * 194 ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d ≤ n`. -/
theorem agreement_parity_lt_of_triangular {n d : ℕ}
    (P : KWRoundProtocol (Fin n) M (d + 1)) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m)
    (hsize : 128 * (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d ≤ (n : ℝ)) :
    agreement {x | parity n x = true} {x | g x = true} < 127 / 128 := by
  by_contra hge
  push Not at hge
  have h194 : (1 : ℝ) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) := one_le_pow₀ (by norm_num)
  have hC : (1 : ℝ) ≤ (32768 * (m + 3)) ^ d := one_le_pow₀ (by linarith)
  have hn128 : (128 : ℝ) ≤ n := by
    have hprod : (128 : ℝ) ≤ 128 * (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d := by
      calc (128 : ℝ) = 128 * 1 * 1 := by ring
        _ ≤ 128 * (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d := by gcongr
    exact hprod.trans hsize
  have hn32 : 32 ≤ n := by exact_mod_cast (show (32 : ℝ) ≤ n by linarith)
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨X, hXA₀, hXne, hXdef, hXlim⟩ := parity_near_agreement_density_limits hn32 hge false
  obtain ⟨Y, hYA₁, hYne, hYdef, hYlim⟩ := parity_near_agreement_density_limits hn32 hge true
  simp only [Bool.not_false, Bool.not_true] at hXlim hYlim
  exact P.not_solves_bilateral_split hM hm (show (0 : ℝ) < 32 / n by positivity)
    hXA₀ hYA₁ hXne hYne hXdef hYdef hXlim hYlim (mul_div_le_quarter hnpos (by linarith))
    (fun x hx y hy => hsol x y (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2)

/-- Two-sided constant-error hardness for parity: under the triangular budget, the agreement of `g`
with `parity n` stays strictly within `63 / 128` of `1 / 2`. -/
theorem abs_agreement_parity_sub_half_lt_of_triangular {n d : ℕ}
    (P : KWRoundProtocol (Fin n) M (d + 1)) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m)
    (hsize : 128 * (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d ≤ (n : ℝ)) :
    |agreement {x | parity n x = true} {x | g x = true} - 1 / 2| < 63 / 128 := by
  have h1 := P.agreement_parity_lt_of_triangular hsol hM hm hsize
  have h2 := P.swapPlayers.agreement_parity_lt_of_triangular hsol.swapPlayers hM hm hsize
  rw [agreement_not_right] at h2
  rw [abs_lt]
  constructor <;> linarith

end RoundProtocol

end ParityNearAgreement

/-! ### Section 3: Purely top-down middle-layer error-tolerant hardness for majority -/

section MajorityNearAgreement

/-- Single-bit-neighbor density limit at rate `18 / n` whenever a point has at least
`(11 / 24) * n` single-bit neighbors in `X`. -/
private theorem isDensityLimit_of_many_neighbors_eighteen {n : ℕ} (hn : 18 ≤ n)
    (X : Finset (Fin n → Bool)) (x s : Fin n → Bool) (hs : 11 * n ≤ 24 * weight s)
    (hneighbor : ∀ i, s i = true → Function.update x i (!x i) ∈ X) :
    IsDensityLimit X (18 / n) 128 x := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcn : (18 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (18 : ℝ) / n ≤ 1 := (div_le_one hnpos).mpr hcn
  have hhit : 33 / 4 ≤ (weight s : ℝ) * (18 / n) := by
    have h1 : (11 : ℝ) * n ≤ 24 * weight s := by exact_mod_cast hs
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 18 / n)
    have hmean : (n : ℝ) * (18 / n) = 18 := by field_simp
    rw [mul_assoc, hmean] at h2
    linarith
  have hnone : (1 - (18 : ℝ) / n) ^ weight s ≤ 4 / 37 := by
    have ht := Real.one_sub_pow_mul_one_add_mul_le_one hp' (weight s)
    have hmul : (1 - (18 : ℝ) / n) ^ weight s * (37 / 4) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (sub_nonneg.mpr hp') _)).trans ht
    linarith
  exact isDensityLimit_of_many_neighbors_rate (by norm_num) hcn X x s (by linarith) hneighbor

/-- Symmetric double-counting of `b → !b` single-bit flip edges between `A` and `B`. -/
private theorem sum_flip_neighbors_comm {n : ℕ} (A B : Finset (Fin n → Bool)) (b : Bool) :
    ∑ x ∈ A, #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ B} =
      ∑ y ∈ B, #{i : Fin n | y i = !b ∧ Function.update y i b ∈ A} := by
  classical
  let E₁ := (A ×ˢ (univ : Finset (Fin n))).filter fun p =>
    p.1 p.2 = b ∧ Function.update p.1 p.2 (!b) ∈ B
  let E₂ := (B ×ˢ (univ : Finset (Fin n))).filter fun p =>
    p.1 p.2 = !b ∧ Function.update p.1 p.2 b ∈ A
  have hcard1 : E₁.card = ∑ x ∈ A, #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ B} := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun x _ => (card_filter _ _).symm
  have hcard2 : E₂.card = ∑ y ∈ B, #{i : Fin n | y i = !b ∧ Function.update y i b ∈ A} := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun y _ => (card_filter _ _).symm
  have hflip (x : Fin n → Bool) (i : Fin n) (c : Bool) (h : x i = c) :
      Function.update (Function.update x i (!c)) i c = x := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [h]
    · simp [hj]
  rw [← hcard1, ← hcard2]
  refine card_bij (fun p _ => (Function.update p.1 p.2 (!b), p.2)) ?_ ?_ ?_
  · rintro ⟨x, i⟩ hp
    simp only [E₁, E₂, mem_filter, mem_product, mem_univ, and_true] at hp ⊢
    exact ⟨hp.2.2, Function.update_self i (!b) x, (hflip x i b hp.2.1).symm ▸ hp.1⟩
  · rintro ⟨x₁, i₁⟩ hp₁ ⟨x₂, i₂⟩ hp₂ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hx, rfl⟩
    simp only [E₁, mem_filter] at hp₁ hp₂
    have h1 := hflip x₁ i₁ b hp₁.2.1
    have h2 := hflip x₂ i₁ b hp₂.2.1
    rw [hx] at h1
    exact Prod.ext (h1.symm.trans h2) rfl
  · rintro ⟨y, i⟩ hp
    simp only [E₁, E₂, mem_filter, mem_product, mem_univ, and_true] at hp ⊢
    have hback := hflip y i (!b) hp.2.1
    rw [Bool.not_not] at hback
    exact ⟨(Function.update y i b, i),
      ⟨hp.2.2, Function.update_self i b y, hback.symm ▸ hp.1⟩,
      Prod.ext hback rfl⟩

private theorem sum_false_neighbors_in_upper {n r : ℕ} (E : Finset (Fin n → Bool))
    (hE : E ⊆ weightLayer n (r + 1)) :
    ∑ x ∈ weightLayer n r, #{i : Fin n | x i = false ∧ Function.update x i true ∈ E} =
      (r + 1) * E.card := by
  have hcomm := sum_flip_neighbors_comm (weightLayer n r) E false
  simp only [Bool.not_false] at hcomm
  rw [hcomm]
  have hdeg : ∀ y ∈ E,
      #{i : Fin n | y i = true ∧ Function.update y i false ∈ weightLayer n r} = r + 1 := by
    intro y hy
    have hw : weight y = r + 1 := mem_weightLayer.mp (hE hy)
    have heq : (univ.filter fun i : Fin n =>
        y i = true ∧ Function.update y i false ∈ weightLayer n r) =
        univ.filter fun i : Fin n => y i = true :=
      filter_congr fun i _ => ⟨fun h => h.1, fun hi =>
        ⟨hi, mem_weightLayer.mpr (by have := weight_update_false hi; omega)⟩⟩
    rw [heq]
    exact hw
  rw [sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm]

private theorem sum_true_neighbors_in_lower {n r : ℕ} (E : Finset (Fin n → Bool))
    (hE : E ⊆ weightLayer n r) :
    ∑ y ∈ weightLayer n (r + 1), #{i : Fin n | y i = true ∧ Function.update y i false ∈ E} =
      (n - r) * E.card := by
  have hcomm := sum_flip_neighbors_comm (weightLayer n (r + 1)) E true
  simp only [Bool.not_true] at hcomm
  rw [hcomm]
  have hdeg : ∀ x ∈ E,
      #{i : Fin n | x i = false ∧ Function.update x i true ∈ weightLayer n (r + 1)} = n - r := by
    intro x hx
    have hw : weight x = r := mem_weightLayer.mp (hE hx)
    have heq : (univ.filter fun i : Fin n =>
        x i = false ∧ Function.update x i true ∈ weightLayer n (r + 1)) =
        univ.filter fun i : Fin n => x i = false :=
      filter_congr fun i _ => ⟨fun h => h.1, fun hi =>
        ⟨hi, mem_weightLayer.mpr (by rw [weight_update_true hi, hw])⟩⟩
    rw [heq]
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => x i = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at hsplit
    change #{i : Fin n | x i = false} = n - r
    have : weight x = #{i : Fin n | x i = true} := rfl
    omega
  rw [sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm]

private theorem uniformDeficit_le_add_one_of_two_mul_card {n : ℕ}
    {L X : Finset (Fin n → Bool)} (hL : L.Nonempty) (hcard : L.card ≤ 2 * X.card) :
    X.Nonempty ∧ uniformDeficit X ≤ uniformDeficit L + 1 := by
  have hX : X.Nonempty := card_pos.mp (by have := hL.card_pos; omega)
  refine ⟨hX, (uniformDeficit_le_iff hX).mpr ?_⟩
  have hLcard := card_eq_rpow_sub_uniformDeficit hL
  have hsub : (Fintype.card (Fin n) : ℝ) - (uniformDeficit L + 1) =
      ((Fintype.card (Fin n) : ℝ) - uniformDeficit L) - 1 := by ring
  rw [hsub, Real.rpow_sub two_pos, Real.rpow_one, ← hLcard, div_le_iff₀ two_pos]
  exact_mod_cast (mul_comm X.card 2 ▸ hcard)

/-- One-sided near-layer limit extraction shared by both middle Hamming layers. -/
private theorem exists_near_layer_limits_one_side {n d d' : ℕ} (hn : 18 ≤ n)
    (b : Bool) {L L' A A' : Finset (Fin n → Bool)}
    (hLne : L.Nonempty) (hLdef : uniformDeficit L ≤ strictMajorityDeficitBound n)
    (hAsub : A ⊆ L) (hA'sub : A' ⊆ L')
    (hAcard : 39 * L.card ≤ 40 * A.card) (hA'card : 39 * L'.card ≤ 40 * A'.card)
    (hd : 0 < d) (hdn : n ≤ 2 * d) (hreg : d' * L'.card = d * L.card)
    (hsum : ∑ x ∈ L, #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ L' \ A'} =
      d' * (L' \ A').card)
    (hdeg : ∀ x ∈ L, #{i : Fin n | x i = b} = d)
    (hstep : ∀ x ∈ L, ∀ i : Fin n, x i = b → Function.update x i (!b) ∈ L') :
    ∃ X ⊆ A, X.Nonempty ∧ uniformDeficit X ≤ strictMajorityDeficitBound n + 1 ∧
      ∀ x ∈ X, IsDensityLimit A' (18 / n) (strictMajorityDeficitBound n + 1) x := by
  classical
  let E' := L' \ A'
  have hE'card : 40 * E'.card ≤ L'.card := by
    have hs : E'.card + A'.card = L'.card := card_sdiff_add_card_eq_card hA'sub
    omega
  let bad := L.filter fun x => d < 12 * #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'}
  have hbad_card : 10 * bad.card ≤ 3 * L.card := by
    have hsum1 : bad.card * d ≤
        12 * ∑ x ∈ L, #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'} := by
      calc bad.card * d
          = ∑ _x ∈ bad, d := by simp
        _ ≤ ∑ x ∈ bad, 12 * #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'} :=
            sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2
        _ = 12 * ∑ x ∈ bad, #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'} :=
            (mul_sum _ _ _).symm
        _ ≤ 12 * ∑ x ∈ L, #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'} :=
            Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
    rw [hsum] at hsum1
    have hmul : 40 * (bad.card * d) ≤ 12 * (L.card * d) := by
      calc 40 * (bad.card * d)
          ≤ 40 * (12 * (d' * E'.card)) := Nat.mul_le_mul_left 40 hsum1
        _ = 12 * (d' * (40 * E'.card)) := by ring
        _ ≤ 12 * (d' * L'.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE'card)
        _ = 12 * (L.card * d) := by rw [hreg]; ring
    have hcancel : 40 * bad.card ≤ 12 * L.card :=
      Nat.le_of_mul_le_mul_right (by linarith) hd
    omega
  let X := A \ bad
  have hXhalf : L.card ≤ 2 * X.card := by
    have hle : A.card ≤ X.card + bad.card :=
      (card_le_card fun x hx => by
        by_cases hb : x ∈ bad
        · exact mem_union_right _ hb
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hb⟩)).trans (card_union_le X bad)
    omega
  obtain ⟨hXne, hXd⟩ := uniformDeficit_le_add_one_of_two_mul_card hLne hXhalf
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp1 : (18 : ℝ) / n ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hn)
  have hbound128 : 128 ≤ strictMajorityDeficitBound n + 1 := by
    linarith [le_strictMajorityDeficitBound n]
  refine ⟨X, sdiff_subset, hXne, hXd.trans (by linarith), fun x hx => ?_⟩
  have hxL : x ∈ L := hAsub (mem_sdiff.mp hx).1
  have hbad_le : 12 * #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'} ≤ d :=
    not_lt.mp <| mt (fun h => mem_filter.mpr ⟨hxL, h⟩) (mem_sdiff.mp hx).2
  let s : Fin n → Bool := fun i => decide (x i = b ∧ Function.update x i (!b) ∈ A')
  have hws : 11 * n ≤ 24 * weight s := by
    have hpart : #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ A'} +
        #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'} = #{i : Fin n | x i = b} := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 =>
        (mem_sdiff.mp h2.2).2 h1.2)]
      congr 1; ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, E', mem_sdiff]
      refine ⟨fun h => h.elim (·.1) (·.1), fun hi => ?_⟩
      by_cases hA' : Function.update x i (!b) ∈ A'
      · exact Or.inl ⟨hi, hA'⟩
      · exact Or.inr ⟨hi, hstep x hxL i hi, hA'⟩
    have hws_eq : weight s = #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ A'} := by
      simp [weight, s]
    have hdx := hdeg x hxL
    omega
  refine (isDensityLimit_of_many_neighbors_eighteen hn A' x s hws fun i hi => ?_).mono_right
    (by positivity) hp1 hbound128
  have hcond : x i = b ∧ Function.update x i (!b) ∈ A' := by simpa [s] using hi
  simpa [hcond.1] using hcond.2

/-- If `A₀ ⊆ weightLayer n (n / 2)` and `A₁ ⊆ weightLayer n (n / 2 + 1)` each retain at least
`39 / 40` of their Hamming layer (with `18 ≤ n`), then each contains a subset of deficit at most
`strictMajorityDeficitBound n + 1` whose points are `(18 / n, strictMajorityDeficitBound n + 1)`-
limits of the other. -/
private theorem majority_near_layers_limits {n : ℕ} (hn : 18 ≤ n)
    {A₀ A₁ : Finset (Fin n → Bool)}
    (hA₀sub : A₀ ⊆ weightLayer n (n / 2)) (hA₁sub : A₁ ⊆ weightLayer n (n / 2 + 1))
    (hA₀card : 39 * (weightLayer n (n / 2)).card ≤ 40 * A₀.card)
    (hA₁card : 39 * (weightLayer n (n / 2 + 1)).card ≤ 40 * A₁.card) :
    (∃ X ⊆ A₀, X.Nonempty ∧ uniformDeficit X ≤ strictMajorityDeficitBound n + 1 ∧
      ∀ x ∈ X, IsDensityLimit A₁ (18 / n) (strictMajorityDeficitBound n + 1) x) ∧
    (∃ Y ⊆ A₁, Y.Nonempty ∧ uniformDeficit Y ≤ strictMajorityDeficitBound n + 1 ∧
      ∀ y ∈ Y, IsDensityLimit A₀ (18 / n) (strictMajorityDeficitBound n + 1) y) := by
  have ⟨⟨hL₀ne, hL₀def⟩, ⟨hL₁ne, hL₁def⟩⟩ := majority_layers_deficit (show 2 ≤ n by omega)
  have hreg : (n / 2 + 1) * (weightLayer n (n / 2 + 1)).card =
      (n - n / 2) * (weightLayer n (n / 2)).card := by
    simp only [card_weightLayer]
    linarith [Nat.choose_succ_right_eq n (n / 2)]
  refine ⟨?_, ?_⟩
  · exact exists_near_layer_limits_one_side hn false hL₀ne hL₀def hA₀sub hA₁sub hA₀card hA₁card
      (by omega) (by omega) hreg (sum_false_neighbors_in_upper _ sdiff_subset)
      (fun x hx => by
        have hw : weight x = n / 2 := mem_weightLayer.mp hx
        have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (fun i => x i = true)
        simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at hsp
        change #{i : Fin n | x i = false} = n - n / 2
        have : weight x = #{i : Fin n | x i = true} := rfl
        omega)
      (fun x hx i hi => mem_weightLayer.mpr (by
        simp only [Bool.not_false]
        rw [weight_update_true hi, mem_weightLayer.mp hx]))
  · exact exists_near_layer_limits_one_side hn true hL₁ne hL₁def hA₁sub hA₀sub hA₁card hA₀card
      (Nat.succ_pos _) (by omega) hreg.symm (sum_true_neighbors_in_lower _ sdiff_subset)
      (fun y hy => mem_weightLayer.mp hy)
      (fun y hy i hi => mem_weightLayer.mpr (by
        simp only [Bool.not_true]
        have := weight_update_false hi
        have := mem_weightLayer.mp hy
        omega))

private theorem seventyTwo_le_of_majority_triangular_budget {n d : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (hsize : 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ)) :
    (72 : ℝ) ≤ n := by
  have hk := le_strictMajorityDeficitBound n
  have h194 : (1 : ℝ) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) := one_le_pow₀ (by norm_num)
  have hC : (1 : ℝ) ≤ (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d :=
    one_le_pow₀ (by linarith)
  have hprod : (72 : ℝ) ≤ 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d := by
    calc (72 : ℝ) = 72 * 1 * 1 := by ring
      _ ≤ 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
          (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d := by gcongr
  exact hprod.trans hsize

namespace RoundProtocol

variable {M : Type*} [Fintype M]

/-- **Purely top-down middle-layer error-tolerant hardness for strict majority**: under the
triangular budget
`72 * 194 ^ (d * (d - 1) / 2) * (32768 * (m + strictMajorityDeficitBound n + 1)) ^ d ≤ n`,
no `(d + 1)`-round protocol solving `KW(g)` can agree with `strictMajority n` on `39 / 40` of both
middle Hamming layers `weightLayer n (n / 2)` and `weightLayer n (n / 2 + 1)`. -/
theorem not_agree_middleLayers_strictMajority_of_triangular {n d : ℕ}
    (P : KWRoundProtocol (Fin n) M (d + 1)) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m)
    (hsize : 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ)) :
    ¬ (39 * (weightLayer n (n / 2)).card ≤
          40 * ((weightLayer n (n / 2)).filter fun x => g x = false).card ∧
       39 * (weightLayer n (n / 2 + 1)).card ≤
          40 * ((weightLayer n (n / 2 + 1)).filter fun y => g y = true).card) := by
  rintro ⟨h0, h1⟩
  have hn72 : (72 : ℝ) ≤ n := seventyTwo_le_of_majority_triangular_budget hm hsize
  have hn18 : 18 ≤ n := by exact_mod_cast (show (18 : ℝ) ≤ n by linarith)
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨⟨X, hXA₀, hXne, hXdef, hXlim⟩, ⟨Y, hYA₁, hYne, hYdef, hYlim⟩⟩ :=
    majority_near_layers_limits hn18 (filter_subset _ _) (filter_subset _ _) h0 h1
  exact P.not_solves_bilateral_split hM hm (show (0 : ℝ) < 18 / n by positivity)
    hXA₀ hYA₁ hXne hYne hXdef hYdef hXlim hYlim (mul_div_le_quarter hnpos (by linarith))
    (fun x hx y hy => hsol x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)

/-- **Purely top-down uniform agreement upper bound for strict majority**: under the triangular
budget, any `g` with a `(d + 1)`-round `KWRoundProtocol` satisfies
`agreement {x | strictMajority n x = true} {x | g x = true} < 1 - 1 / (80 * (n + 1))`. -/
theorem agreement_strictMajority_lt_of_triangular {n d : ℕ}
    (P : KWRoundProtocol (Fin n) M (d + 1)) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m)
    (hsize : 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ)) :
    agreement {x | strictMajority n x = true} {x | g x = true} < 1 - 1 / (80 * ((n : ℝ) + 1)) := by
  by_contra hge
  push Not at hge
  have hn72 : (72 : ℝ) ≤ n := seventyTwo_le_of_majority_triangular_budget hm hsize
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hdis_le : (#{x : BitString n | g x ≠ strictMajority n x} : ℝ) ≤
      (2 : ℝ) ^ n / (80 * ((n : ℝ) + 1)) := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      fun x => g x = strictMajority n x
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
    have hag := hge
    rw [agreement_eq_card_div, Fintype.card_fin, le_div_iff₀ (by positivity)] at hag
    have hrhs : (1 - 1 / (80 * ((n : ℝ) + 1))) * (2 : ℝ) ^ n =
        (2 : ℝ) ^ n - (2 : ℝ) ^ n / (80 * ((n : ℝ) + 1)) := by ring
    cast_linarith
  obtain ⟨hL₀nat, hL₁nat⟩ := majority_layers_card_ge hn2
  have hlayer_agree {r : ℕ} {b : Bool}
      (hb : ∀ x ∈ weightLayer n r, strictMajority n x = b)
      (hLnat : 2 ^ n ≤ 2 * (n + 1) * (weightLayer n r).card) :
      39 * (weightLayer n r).card ≤ 40 * ((weightLayer n r).filter fun x => g x = b).card := by
    have hLge : (2 : ℝ) ^ n / (2 * ((n : ℝ) + 1)) ≤ ((weightLayer n r).card : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (mul_comm (2 * (n + 1)) _ ▸ hLnat))
    have herr_sub : ((weightLayer n r).filter fun x => g x ≠ b).card ≤
        #{x : BitString n | g x ≠ strictMajority n x} :=
      card_le_card fun x hx =>
        let ⟨hxL, hgx⟩ := mem_filter.mp hx
        mem_filter.mpr ⟨mem_univ _, by rwa [hb x hxL]⟩
    have hsp := card_filter_add_card_filter_not (s := weightLayer n r) (fun x => g x = b)
    have h2 : (2 : ℝ) ^ n / (80 * ((n : ℝ) + 1)) = ((2 : ℝ) ^ n / (2 * ((n : ℝ) + 1))) / 40 := by
      field_simp; ring
    have hreal : (39 : ℝ) * (weightLayer n r).card ≤
        40 * ((weightLayer n r).filter fun x => g x = b).card := by cast_linarith
    exact_mod_cast hreal
  refine P.not_agree_middleLayers_strictMajority_of_triangular hsol hM hm hsize ⟨?_, ?_⟩
  · exact hlayer_agree (fun x hx => strictMajority_eq_false_iff.mpr (mem_weightLayer.mp hx).le)
      hL₀nat
  · exact hlayer_agree (fun y hy => strictMajority_eq_true_iff.mpr (by
      have := mem_weightLayer.mp hy; omega)) hL₁nat

/-- **Purely top-down uniform agreement upper bound for majority**: under the triangular budget,
any `g` with a `(d + 1)`-round `KWRoundProtocol` satisfies
`agreement {x | majority n x = true} {x | g x = true} < 1 - 1 / (80 * (n + 1))`. -/
theorem agreement_majority_lt_of_triangular {n d : ℕ}
    (P : KWRoundProtocol (Fin n) M (d + 1)) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m)
    (hsize : 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ)) :
    agreement {x | majority n x = true} {x | g x = true} < 1 - 1 / (80 * ((n : ℝ) + 1)) := by
  let g' : BitString n → Bool := fun x => !g xᶜ
  have hsol' : (P.swapPlayers.comap compl compl).SolvesKW g' := by
    simpa [g'] using hsol.swapPlayers.comap_compl
  have hlt := (P.swapPlayers.comap compl compl).agreement_strictMajority_lt_of_triangular
    hsol' hM hm hsize
  have heq : agreement {x | majority n x = true} {x | g x = true} =
      agreement {x | strictMajority n x = true} {x | g' x = true} := by
    rw [agreement_eq_expect, agreement_eq_expect]
    let eCompl : BitString n ≃ BitString n :=
      ⟨compl, compl, fun x => compl_compl x, fun x => compl_compl x⟩
    refine (Fintype.expect_equiv eCompl _ _ fun x => ?_).symm
    have hsm : strictMajority n x = !majority n xᶜ := by simpa using strictMajority_not xᶜ
    simp only [g', eCompl, Equiv.coe_fn_mk, hsm]
    cases g xᶜ <;> cases majority n xᶜ <;> rfl
  rwa [heq]

end RoundProtocol

end MajorityNearAgreement

/-! ### Section 4: Purely top-down protocol hard-core lemma and Yao XOR correlation decay -/

namespace RoundProtocol

variable {M : Type*}

/-- Restrict a multi-block KW protocol `P` on `r * m` bits to block `i` by fixing all other blocks
to `t` and optionally negating the output when `b = true`. Preserves both rounds and alphabet. -/
@[expose] def restrictBlock {r m d : ℕ} (P : KWRoundProtocol (Fin (r * m)) M d)
    (i : Fin r) (t : Fin r → BitString m) (b : Bool) : KWRoundProtocol (Fin m) M d :=
  let φ : BitString m → BitString (r * m) :=
    fun y => BitString.blocksEquiv.symm (Function.update t i y)
  let Q := (P.comap φ φ).mapOutput fun p => (finProdFinEquiv.symm p).2
  if b then Q.swapPlayers else Q

/-- Restricting a multi-block KW protocol for `g` to block `i` solves the restricted KW game. -/
theorem restrictBlock_solvesKW {r m d : ℕ} {g : BitString (r * m) → Bool}
    {P : KWRoundProtocol (Fin (r * m)) M d} (hP : P.SolvesKW g)
    (i : Fin r) (t : Fin r → BitString m) (b : Bool) :
    (P.restrictBlock i t b).SolvesKW
      (fun y => g (BitString.blocksEquiv.symm (Function.update t i y)) ^^ b) := by
  let φ : BitString m → BitString (r * m) :=
    fun y => BitString.blocksEquiv.symm (Function.update t i y)
  have hbase : ((P.comap φ φ).mapOutput fun p => (finProdFinEquiv.symm p).2).SolvesKW
      (fun y => g (φ y)) := by
    intro x y hx hy
    rw [run_mapOutput, run_comap]
    have hdiff : φ x (P.run (φ x) (φ y)) ≠ φ y (P.run (φ x) (φ y)) := hP (φ x) (φ y) hx hy
    set p := P.run (φ x) (φ y)
    have hcoord : (finProdFinEquiv.symm p).1 = i := by
      by_contra hne
      apply hdiff
      simp only [φ, BitString.blocksEquiv_symm_apply, Function.update_of_ne hne]
    simpa only [DiffersAt, φ, BitString.blocksEquiv_symm_apply, hcoord,
      Function.update_self] using hdiff
  cases b
  · simpa [restrictBlock, φ] using hbase
  · simpa [restrictBlock, φ] using hbase.swapPlayers

/-- Restrict a KW protocol on `a + b` bits by fixing the last `b` bits to `z` and optionally
negating when `flip = true`. Preserves both rounds and alphabet. -/
@[expose] def restrictSuffix {a b d : ℕ} (ha : 0 < a)
    (P : KWRoundProtocol (Fin (a + b)) M d) (z : BitString b) (flip : Bool) :
    KWRoundProtocol (Fin a) M d :=
  let φ : BitString a → BitString (a + b) := fun y => Fin.append y z
  let proj : Fin (a + b) → Fin a := fun p =>
    if h : p.val < a then ⟨p.val, h⟩ else ⟨0, ha⟩
  let Q := (P.comap φ φ).mapOutput proj
  if flip then Q.swapPlayers else Q

/-- Restricting the trailing `b` bits of a KW protocol for `g` solves the prefix KW game. -/
theorem restrictSuffix_solvesKW {a b d : ℕ} (ha : 0 < a) {g : BitString (a + b) → Bool}
    {P : KWRoundProtocol (Fin (a + b)) M d} (hP : P.SolvesKW g)
    (z : BitString b) (flip : Bool) :
    (P.restrictSuffix ha z flip).SolvesKW (fun y => g (Fin.append y z) ^^ flip) := by
  let φ : BitString a → BitString (a + b) := fun y => Fin.append y z
  let proj : Fin (a + b) → Fin a := fun p =>
    if h : p.val < a then ⟨p.val, h⟩ else ⟨0, ha⟩
  have hbase : ((P.comap φ φ).mapOutput proj).SolvesKW (fun y => g (φ y)) := by
    intro x y hx hy
    rw [run_mapOutput, run_comap]
    have hdiff : φ x (P.run (φ x) (φ y)) ≠ φ y (P.run (φ x) (φ y)) := hP (φ x) (φ y) hx hy
    set p := P.run (φ x) (φ y)
    have hlt : p.val < a := by
      by_contra hge
      have hge' : a ≤ p.val := not_lt.mp hge
      let q : Fin b := ⟨p.val - a, by omega⟩
      have hp : p = Fin.natAdd a q := Fin.ext (by simp [q]; omega)
      apply hdiff
      dsimp only [φ]
      rw [hp, Fin.append_right, Fin.append_right]
    have hp : p = Fin.castAdd b ⟨p.val, hlt⟩ := Fin.ext rfl
    simp only [DiffersAt, proj, hlt, ↓reduceDIte]
    dsimp only [φ] at hdiff
    rw [hp, Fin.append_left, Fin.append_left] at hdiff
    exact hdiff
  cases flip
  · simpa [restrictSuffix, φ, proj] using hbase
  · simpa [restrictSuffix, φ, proj] using hbase.swapPlayers

/-- **Two-round strict-majority protocol combinator**: given `T` Boolean functions `g : Fin T →
BitString m → Bool` and `d`-round KW protocols `P l` for each `g l`, Alice first sends the
`T`-bit evaluation vector `fun l => g l x`, Bob responds with an index `l : Fin T` where
`g l x = false` and `g l y = true`, and both then run `P l`. Uses `d + 2` rounds and alphabet
`(Fin T → Bool) ⊕ Fin T ⊕ M`. -/
@[expose] def strictMajorityProtocol {m T d : ℕ} (hT : 0 < T)
    (g : Fin T → BitString m → Bool)
    (P : (l : Fin T) → KWRoundProtocol (Fin m) M d) :
    KWRoundProtocol (Fin m) ((Fin T → Bool) ⊕ Fin T ⊕ M) (d + 2) :=
  let liftM : ∀ {k : ℕ}, KWRoundProtocol (Fin m) M k →
      KWRoundProtocol (Fin m) ((Fin T → Bool) ⊕ Fin T ⊕ M) k
    | _, .output i => .output i
    | _, .alice send next =>
      (RoundProtocol.alice send next).embedAlphabet (fun a => Sum.inr (Sum.inr a)) fun
        | Sum.inr (Sum.inr a) => a
        | _ => send (fun _ => false)
    | _, .bob send next =>
      (RoundProtocol.bob send next).embedAlphabet (fun a => Sum.inr (Sum.inr a)) fun
        | Sum.inr (Sum.inr a) => a
        | _ => send (fun _ => false)
  .alice (fun x => Sum.inl (fun l => g l x)) fun
    | Sum.inl v =>
      .bob (fun y =>
          match Fin.find? fun l => (!v l) && g l y with
          | some l => Sum.inr (Sum.inl l)
          | none => Sum.inr (Sum.inl ⟨0, hT⟩)) fun
        | Sum.inr (Sum.inl l) => liftM (P l)
        | _ => liftM (P ⟨0, hT⟩)
    | _ =>
      .bob (fun _ => Sum.inr (Sum.inl ⟨0, hT⟩)) fun _ => liftM (P ⟨0, hT⟩)

/-- `strictMajorityProtocol` solves the KW game of the pointwise strict majority of `g`. -/
theorem strictMajorityProtocol_solvesKW {m T d : ℕ} (hT : 0 < T)
    {g : Fin T → BitString m → Bool}
    {P : (l : Fin T) → KWRoundProtocol (Fin m) M d}
    (hP : ∀ l, (P l).SolvesKW (g l)) :
    (strictMajorityProtocol hT g P).SolvesKW (fun x => strictMajority T (fun l => g l x)) := by
  intro x y hx hy
  have hx' : weight (fun l => g l x) ≤ T / 2 := strictMajority_eq_false_iff.mp hx
  have hy' : T / 2 < weight (fun l => g l y) := strictMajority_eq_true_iff.mp hy
  have hex : ∃ l : Fin T, g l x = false ∧ g l y = true := by
    by_contra! hall
    have hsub : (univ.filter fun l : Fin T => g l y = true) ⊆
        (univ.filter fun l : Fin T => g l x = true) := by
      intro l hl
      have hly : g l y = true := (mem_filter.mp hl).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      cases hlx : g l x with
      | true => rfl
      | false => exact absurd hly (hall l hlx)
    have hle := card_le_card hsub
    change weight (fun l => g l y) ≤ weight (fun l => g l x) at hle
    omega
  simp only [strictMajorityProtocol, run_alice, run_bob]
  cases hf : Fin.find? (fun l : Fin T => (!g l x) && g l y) with
  | none =>
    obtain ⟨l, hlx, hly⟩ := hex
    have := Fin.find?_eq_none_iff.mp hf l
    simp [hlx, hly] at this
  | some l =>
    have hcond : (!g l x) && g l y = true := Fin.eq_true_of_find?_eq_some hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have hPl := hP l x y hcond.1 hcond.2
    dsimp only
    generalize P l = Q at hPl ⊢
    cases Q with
    | output _ => exact hPl
    | alice _ _ | bob _ _ => rwa [run_embedAlphabet _ _ (fun _ => rfl)]

end RoundProtocol

section HardCoreAndXor

/-- **Impagliazzo's hard-core lemma for `KWRoundProtocol`s** [Impagliazzo1995]: if every Boolean
function admitting a `(d + 2)`-round KW protocol over `(Fin T → Bool) ⊕ Fin T ⊕ M` agrees with `f`
on at most a `1 - δ` fraction of inputs (with `0 < δ ≤ 1`, `0 < ε`, and
`1 ≤ 3 * ε ^ 2 * δ ^ 2 * T`), then there exists a measure `μ` of density at least `δ` on which
every Boolean function admitting a `d`-round KW protocol over `M` agrees with `f` on at most a
`1 / 2 + ε` fraction of `μ`. -/
theorem exists_hardCoreMeasure_kwRoundProtocol {n d T : ℕ} {M : Type*}
    {f : BooleanFunction n} {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T)
    (hf : ∀ (h : BooleanFunction n)
      (P : KWRoundProtocol (Fin n) ((Fin T → Bool) ⊕ Fin T ⊕ M) (d + 2)),
      P.SolvesKW h → agreement {x | f x = true} {x | h x = true} ≤ 1 - δ) :
    ∃ μ : BitString n → ℝ,
      (∀ x, μ x ∈ Set.Icc (0 : ℝ) 1) ∧
      δ * 2 ^ n ≤ ∑ x, μ x ∧
      ∀ (g : BooleanFunction n) (P : KWRoundProtocol (Fin n) M d),
        P.SolvesKW g → ∑ x with g x = f x, μ x ≤ (1 / 2 + ε) * ∑ x, μ x := by
  obtain ⟨μ, hμIcc, hμmass, hμhard⟩ :=
    Cslib.Circuits.Boolean.exists_hardCoreMeasure_of_strictMajority_closed (f := f)
      (Small := fun g => ∃ P : KWRoundProtocol (Fin n) M d, P.SolvesKW g)
      (Large := fun h =>
        ∃ P : KWRoundProtocol (Fin n) ((Fin T → Bool) ⊕ Fin T ⊕ M) (d + 2), P.SolvesKW h)
      hδ hε hT
      (fun j hjpos_imp hjT gs hgs => by
        have hjpos : 0 < j := hjpos_imp hδ1
        choose Ps hPs using hgs
        let emb : ((Fin j → Bool) ⊕ Fin j ⊕ M) → ((Fin T → Bool) ⊕ Fin T ⊕ M)
          | Sum.inl v => Sum.inl fun l => if h : l.val < j then v ⟨l.val, h⟩ else false
          | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl (Fin.castLE hjT.le l))
          | Sum.inr (Sum.inr a) => Sum.inr (Sum.inr a)
        let ret : ((Fin T → Bool) ⊕ Fin T ⊕ M) → ((Fin j → Bool) ⊕ Fin j ⊕ M)
          | Sum.inl v => Sum.inl fun l => v (Fin.castLE hjT.le l)
          | Sum.inr (Sum.inl l) =>
            if h : l.val < j then Sum.inr (Sum.inl ⟨l.val, h⟩) else Sum.inr (Sum.inl ⟨0, hjpos⟩)
          | Sum.inr (Sum.inr a) => Sum.inr (Sum.inr a)
        have hret_emb (u : (Fin j → Bool) ⊕ Fin j ⊕ M) : ret (emb u) = u := by
          rcases u with v | l | a
          · simp only [emb, ret, Sum.inl.injEq]
            funext l
            simp [l.isLt]
          · simp [emb, ret, l.isLt]
          · rfl
        exact ⟨(RoundProtocol.strictMajorityProtocol hjpos gs Ps).embedAlphabet emb ret,
          (RoundProtocol.strictMajorityProtocol_solvesKW hjpos hPs).embedAlphabet emb ret hret_emb⟩)
      (fun h ⟨P, hP⟩ => by
        have hb := hf h P hP
        rwa [agreement_eq_card_div, Fintype.card_fin] at hb)
  exact ⟨μ, hμIcc, hμmass, fun g P hP => hμhard g ⟨P, hP⟩⟩

private theorem parity_mul_eq_xorPower (r m : ℕ) :
    parity (r * m) = Cslib.Circuits.Boolean.xorPower (parity m) r := by
  funext x
  change parityOn univ x = parityOn univ fun i : Fin r => parityOn univ (BitString.block x i)
  simp only [parityOn_eq_sum, BitString.block_apply]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin r × Fin m => x (finProdFinEquiv p)) x fun _ => rfl).symm

private theorem parity_append {a b : ℕ} (y : BitString a) (z : BitString b) :
    parity (a + b) (Fin.append y z) = (parity a y ^^ parity b z) := by
  simp only [parity, parityOn_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Bool.add_eq_xor]

private theorem exists_suffix_agreement_parity_le {a b : ℕ} (g : BitString (a + b) → Bool) :
    ∃ z : BitString b,
      agreement {x | parity (a + b) x = true} {x | g x = true} ≤
        agreement {y | parity a y = true} {y | (g (Fin.append y z) ^^ parity b z) = true} := by
  have havg : agreement {x | parity (a + b) x = true} {x | g x = true} =
      𝔼 z : BitString b,
        agreement {y | parity a y = true} {y | (g (Fin.append y z) ^^ parity b z) = true} := by
    simp_rw [agreement_eq_expect]
    rw [← Fintype.expect_equiv (Fin.appendEquiv a b)
      (fun p : BitString a × BitString b =>
        if g (Fin.append p.1 p.2) = parity (a + b) (Fin.append p.1 p.2) then (1 : ℝ) else 0)
      (fun x => if g x = parity (a + b) x then (1 : ℝ) else 0) (fun _ => rfl),
      Fintype.expect_prod_type, Finset.expect_comm]
    refine expect_congr rfl fun z _ => expect_congr rfl fun y _ => ?_
    rw [parity_append]
    cases g (Fin.append y z) <;> cases parity a y <;> cases parity b z <;> rfl
  by_contra! hall
  have hlt : (𝔼 z : BitString b,
      agreement {y | parity a y = true} {y | (g (Fin.append y z) ^^ parity b z) = true}) <
      𝔼 _z : BitString b, agreement {x | parity (a + b) x = true} {x | g x = true} :=
    Finset.expect_lt_expect (fun z _ => (hall z).le) ⟨fun _ => false, mem_univ _, hall _⟩
  rw [Fintype.expect_const] at hlt
  linarith

namespace RoundProtocol

variable {M : Type*} [Fintype M]

private theorem nonneg_mBits_of_alphabet_bound {T : ℕ} {mBits : ℝ}
    (hM : ((2 : ℝ) ^ T + T + Fintype.card M) ≤ (2 : ℝ) ^ mBits) : 0 ≤ mBits := by
  have h1 : (2 : ℝ) ^ (0 : ℝ) ≤ (2 : ℝ) ^ mBits := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ T := one_le_pow₀ (by norm_num)
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hM0 : (0 : ℝ) ≤ Fintype.card M := Nat.cast_nonneg _
    rw [Real.rpow_zero]
    linarith
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h1

private theorem agreement_parity_mul_le {d r m T : ℕ}
    (P : KWRoundProtocol (Fin (r * m)) M d) {g : BitString (r * m) → Bool} (hsol : P.SolvesKW g)
    {mBits ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀' : ε₀ ≤ 1 / 2)
    (hT : 1 ≤ 3 * ε₀ ^ 2 * (1 / 128) ^ 2 * T)
    (hM : ((2 : ℝ) ^ T + T + Fintype.card M) ≤ (2 : ℝ) ^ mBits)
    (hbudget : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤ (m : ℝ)) :
    agreement {x | parity (r * m) x = true} {x | g x = true} ≤
      1 / 2 + ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r := by
  have hmBits : 0 ≤ mBits := nonneg_mBits_of_alphabet_bound hM
  have hcardM : (Fintype.card ((Fin T → Bool) ⊕ Fin T ⊕ M) : ℝ) ≤ (2 : ℝ) ^ mBits := by
    simpa only [Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_assoc] using hM
  obtain ⟨μ, hμIcc, hμmass, hμhard⟩ :=
    exists_hardCoreMeasure_kwRoundProtocol (n := m) (d := d) (T := T) (M := M)
      (f := parity m) (δ := 1 / 128) (ε := ε₀) (by norm_num) (by norm_num) hε₀ hT
      fun h Q hQ => (Q.agreement_parity_lt_of_triangular hQ hcardM hmBits
        (by simpa [Nat.succ_sub_one] using hbudget)).le.trans_eq (by norm_num)
  let G : (Fin r → BitString m) → Bool := fun t => g (BitString.blocksEquiv.symm t)
  have hG (i : Fin r) (t : Fin r → BitString m) (b : Bool) :
      ∑ y with (G (Function.update t i y) ^^ b) = parity m y, μ y ≤ (1 / 2 + ε₀) * ∑ y, μ y :=
    hμhard _ (P.restrictBlock i t b) (P.restrictBlock_solvesKW hsol i t b)
  have hbound := Cslib.Circuits.Boolean.card_eq_sum_le (parity m) hμIcc r G hG
  have hcard : #{x : BitString (r * m) | g x = parity (r * m) x} =
      #{t : Fin r → BitString m | G t = ∑ i, parity m (t i)} := by
    rw [parity_mul_eq_xorPower]
    exact card_equiv BitString.blocksEquiv fun x => by
      simp only [mem_filter, mem_univ, true_and, G, Equiv.symm_apply_apply]
      rw [Cslib.Circuits.Boolean.xorPower_apply]
      rfl
  rw [← hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbound
  push_cast at hbound
  have hsum_le : ∑ y : BitString m, μ y ≤ (2 : ℝ) ^ m := by
    calc ∑ y : BitString m, μ y ≤ ∑ _y : BitString m, (1 : ℝ) :=
          sum_le_sum fun y _ => (hμIcc y).2
      _ = (2 : ℝ) ^ m := by simp
  have hpow : ((2 : ℝ) ^ m - ∑ y : BitString m, μ y) ^ r ≤ ((127 / 128 : ℝ) * 2 ^ m) ^ r :=
    pow_le_pow_left₀ (sub_nonneg.2 hsum_le) (by linarith) r
  rw [agreement_eq_card_div, Fintype.card_fin,
    show (2 : ℝ) ^ (r * m) = ((2 : ℝ) ^ m) ^ r by rw [mul_comm, pow_mul],
    div_le_iff₀ (by positivity)]
  calc (#{x : BitString (r * m) | g x = parity (r * m) x} : ℝ)
      ≤ (1 / 2 + ε₀) * ((2 : ℝ) ^ m) ^ r +
          (1 / 2 - ε₀) * ((2 : ℝ) ^ m - ∑ y : BitString m, μ y) ^ r := hbound
    _ ≤ (1 / 2 + ε₀) * ((2 : ℝ) ^ m) ^ r +
          (1 / 2 - ε₀) * ((127 / 128 : ℝ) * 2 ^ m) ^ r := by
        linarith [mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ 1 / 2 - ε₀)]
    _ = (1 / 2 + ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r) * ((2 : ℝ) ^ m) ^ r := by
        rw [mul_pow]; ring

/-- **Purely top-down two-sided correlation bound for `KWRoundProtocol`s on arbitrary `n` bits**:
splits `n = r * (n / r) + n % r`, averages out the trailing `n % r` bits, and applies
`agreement_parity_mul_le` to both `P` and `P.swapPlayers`. -/
theorem abs_agreement_parity_sub_half_le {n d r T : ℕ} (hr : 0 < r)
    (P : KWRoundProtocol (Fin n) M d) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {mBits ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hT : 1 ≤ 3 * ε₀ ^ 2 * (1 / 128) ^ 2 * T)
    (hM : ((2 : ℝ) ^ T + T + Fintype.card M) ≤ (2 : ℝ) ^ mBits)
    (hbudget : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤
      ((n / r : ℕ) : ℝ)) :
    |agreement {x | parity n x = true} {x | g x = true} - 1 / 2| ≤
      ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r := by
  by_cases hε₀' : ε₀ ≤ 1 / 2
  · have hmBits : 0 ≤ mBits := nonneg_mBits_of_alphabet_bound hM
    have h194 : (1 : ℝ) ≤ (194 : ℝ) ^ ((d + 1) * d / 2) := one_le_pow₀ (by norm_num)
    have hC : (1 : ℝ) ≤ (32768 * (mBits + 3)) ^ (d + 1) := one_le_pow₀ (by linarith)
    have hdiv_ge : (128 : ℝ) ≤ (n / r : ℕ) := by
      have hprod : (128 : ℝ) ≤
          128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) := by
        calc (128 : ℝ) = 128 * 1 * 1 := by ring
          _ ≤ 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) := by gcongr
      exact hprod.trans hbudget
    have hdiv_pos : 0 < n / r := by
      have : 128 ≤ n / r := by exact_mod_cast hdiv_ge
      omega
    have hrm_pos : 0 < r * (n / r) := Nat.mul_pos hr hdiv_pos
    have heq : r * (n / r) + n % r = n := Nat.div_add_mod n r
    let e : Fin (r * (n / r) + n % r) ≃ Fin n := finCongr heq
    have hone (Q : KWRoundProtocol (Fin n) M d) {h : BitString n → Bool} (hQ : Q.SolvesKW h) :
        agreement {x | parity n x = true} {x | h x = true} ≤
          1 / 2 + ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r := by
      let h' : BitString (r * (n / r) + n % r) → Bool := fun x => h (x ∘ e.symm)
      have hpar_e (x : BitString (r * (n / r) + n % r)) :
          parity n (x ∘ e.symm) = parity (r * (n / r) + n % r) x := by
        simp only [parity, parityOn_eq_sum]
        exact Equiv.sum_comp e.symm x
      have hag_eq : agreement {x | parity n x = true} {x | h x = true} =
          agreement {x | parity (r * (n / r) + n % r) x = true} {x | h' x = true} := by
        rw [← agreement_reindex e (parity n) h]
        simp only [hpar_e, h']
      let Q' : KWRoundProtocol (Fin (r * (n / r) + n % r)) M d :=
        (Q.comap (fun x => x ∘ e.symm) (fun y => y ∘ e.symm)).mapOutput e.symm
      have hQ' : Q'.SolvesKW h' := by
        intro x y hx hy
        rw [run_mapOutput, run_comap]
        exact hQ (x ∘ e.symm) (y ∘ e.symm) hx hy
      obtain ⟨z, hz⟩ := exists_suffix_agreement_parity_le h'
      have hstep := (Q'.restrictSuffix hrm_pos z (parity (n % r) z)).agreement_parity_mul_le
        (Q'.restrictSuffix_solvesKW hrm_pos hQ' z (parity (n % r) z))
        hε₀ hε₀' hT hM hbudget
      linarith
    have h1 := hone P hsol
    have h2 := hone P.swapPlayers hsol.swapPlayers
    rw [agreement_not_right] at h2
    rw [abs_le]
    constructor <;> linarith
  · have hcorr := abs_correlation_le_one {x | parity n x = true} {x | g x = true}
    rw [correlation_eq_two_mul_agreement_sub_one, abs_le] at hcorr
    have hpow : (127 / 128 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hgt : (1 / 2 : ℝ) < ε₀ := not_le.mp hε₀'
    rw [abs_le]
    constructor <;> nlinarith

end RoundProtocol

end HardCoreAndXor

end Cslib.Communication
