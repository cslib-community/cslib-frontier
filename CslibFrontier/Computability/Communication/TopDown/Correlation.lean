/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.AverageCase
public import CslibFrontier.Computability.Communication.TopDown.Adversary
public import CslibFrontier.Computability.Communication.TopDown.Parity
public import CslibFrontier.Computability.Communication.TopDown.Majority
public import CslibFrontier.Computability.Circuit.Boolean.XorLemma
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Potential
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Purely top-down average-case correlation bounds for round protocols

This module extends Korten's top-down Karchmer–Wigderson adversary [Korten2026]
(`TopDown.Adversary`, `TopDown.Parity`, `TopDown.Majority`) to purely top-down near-agreement
and correlation-decay lower bounds, measuring agreement and correlation via the canonical
`Cslib.Circuits.Frontier.agreement` and `Cslib.Circuits.Frontier.correlation` from
`CslibFrontier.Computability.Circuit.Frontier.AverageCase`:

1. **Purely top-down error-tolerant hardness for parity and majority** (via
   `RoundProtocol.not_solves_bilateral_split`):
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
   `RoundProtocol.strictMajorityProtocol`), Impagliazzo's hard-core boosting lemma
   [Impagliazzo1995] specialized to strict-majority-closed protocol classes
   (`exists_hardCoreMeasure_kwRoundProtocol`), and Yao's XOR lemma [Yao1982]
   (`parity (r * m) = xorPower (parity m) r`), with **zero switching lemma**, any `d`-round
   `KWRoundProtocol` solving `KW(g)` has
   `|agreement {x | parity n x = true} {x | g x = true} - 1 / 2| ≤
     ε₀ + (1 / 2 - ε₀) * (127 / 128) ^ r` whenever the `(d + 2)`-round boosted protocol fits within
   the triangular parity budget on blocks of size `n / r`
   (`RoundProtocol.abs_agreement_parity_sub_half_le`).

## Main definitions

* `Cslib.Communication.RoundProtocol.mapOutput`: post-process the output of a round protocol.
* `Cslib.Communication.RoundProtocol.embedAlphabet`: embed a round protocol's message alphabet.
* `Cslib.Communication.RoundProtocol.restrictBlock`: restrict a multi-block KW protocol to one
  block.
* `Cslib.Communication.RoundProtocol.restrictSuffix`: fix the trailing bits of a KW protocol.
* `Cslib.Communication.RoundProtocol.strictMajorityProtocol`: combine `T` KW protocols into a
  `(d + 2)`-round KW protocol for their strict majority.

## Main results

* `Cslib.Communication.RoundProtocol.not_solves_bilateral_split`: Korten's bilateral adversary
  with split limit subsets and triangular `194 ^ (d * (d - 1) / 2)` exponent.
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

/-! ### Section 1: Boolean-function bridge lemmas for `Frontier.agreement` -/

section Agreement

/-- Agreement of two Boolean-function acceptance sets as a cardinality ratio over `ι → Bool`. -/
theorem agreement_eq_card_div {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : (ι → Bool) → Bool) :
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

/-- Agreement of two Boolean functions equals the uniform expectation of the agreement indicator. -/
theorem agreement_eq_expect {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : (ι → Bool) → Bool) :
    agreement {x | f x = true} {x | g x = true} =
      𝔼 x : ι → Bool, if g x = f x then (1 : ℝ) else 0 := by
  rw [agreement_eq_card_div]
  simp [Fintype.expect_eq_sum_div_card]

/-- Negating the second Boolean function complements its agreement. -/
theorem agreement_not_right {ι : Type*} [Finite ι] (f g : (ι → Bool) → Bool) :
    agreement {x | f x = true} {x | (!g x) = true} =
      1 - agreement {x | f x = true} {x | g x = true} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [agreement_eq_expect, agreement_eq_expect]
  have hpoint (x : ι → Bool) :
      (if (!g x) = f x then (1 : ℝ) else 0) = 1 - (if g x = f x then (1 : ℝ) else 0) := by
    cases g x <;> cases f x <;> norm_num
  simp_rw [hpoint, expect_sub_distrib, Fintype.expect_const]

/-- Reindexing coordinates preserves Boolean-function agreement. -/
theorem agreement_reindex {ι κ : Type*} [Finite ι] [Finite κ] (e : ι ≃ κ)
    (f g : (κ → Bool) → Bool) :
    agreement {x | f (x ∘ e.symm) = true} {x | g (x ∘ e.symm) = true} =
      agreement {x | f x = true} {x | g x = true} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  rw [agreement_eq_expect, agreement_eq_expect]
  exact Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun _ => rfl

/-- Any constant function agrees with `parity n` (`1 ≤ n`) on exactly half of all inputs. -/
theorem agreement_parity_const {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    agreement {x | parity n x = true} {_x | b = true} = 1 / 2 := by
  rw [agreement_eq_expect (parity n) (fun _ => b)]
  have hbal := expect_ite_eq_one_half_of_update_not (parity n) ⟨0, hn⟩
    (fun x => parity_update_not x _) b
  refine (expect_congr rfl fun x _ => ?_).trans hbal
  simp only [eq_comm]

/-- Any constant function has zero correlation with `parity n` (`1 ≤ n`). -/
theorem correlation_parity_const {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    correlation {x | parity n x = true} {_x | b = true} = 0 := by
  rw [correlation_eq_two_mul_agreement_sub_one, agreement_parity_const hn b]
  norm_num

end Agreement

/-! ### Section 2: Bilateral adversary with split limit subsets -/

section BilateralSplit

private theorem tri_succ (i : ℕ) : (i + 1) * i / 2 = i * (i - 1) / 2 + i := by
  cases i with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem tri_mono {i j : ℕ} (h : i ≤ j) : i * (i - 1) / 2 ≤ j * (j - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

namespace RoundProtocol

private theorem not_solves_triangular_density {ι M : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype M] {d : ℕ} (P : KWRoundProtocol ι M d)
    {X Y : Finset (ι → Bool)} {m k p : ℝ}
    (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hk : 1 ≤ k) (hmk : m + 1 ≤ k)
    (hbudget : (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * k) ^ d * p ≤ 1 / 4)
    (h : DensityRectangle X Y p k) : ¬ P.Solves DiffersAt X Y := by
  let K (i : ℕ) : ℝ := (194 : ℝ) ^ i * k
  let B (i : ℕ) : ℝ := (194 : ℝ) ^ (i * (i - 1) / 2) * (32768 * k) ^ i * p
  have hp : 0 ≤ p := let ⟨_, hr, hrp, _⟩ := h.2.2.2.2; hr.le.trans hrp
  have hK (i : ℕ) : k ≤ K i := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have hKsucc (i : ℕ) : K (i + 1) = 194 * K i := by dsimp [K]; rw [pow_succ]; ring
  have hBsucc (i : ℕ) : B (i + 1) = 32768 * K i * B i := by
    dsimp [B, K]
    rw [tri_succ, pow_add, pow_succ]
    ring
  apply P.not_solves_density hM K B
  · intro i _
    refine ⟨hk.trans (hK i), (hKsucc i).ge, by linarith [hKsucc i, hK i], (hBsucc i).ge⟩
  · intro i hi
    have h1 : (194 : ℝ) ^ (i * (i - 1) / 2) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) :=
      pow_le_pow_right₀ (by norm_num) (tri_mono hi)
    have h2 : (32768 * k) ^ i ≤ (32768 * k) ^ d :=
      pow_le_pow_right₀ (by linarith) hi
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (by positivity) (by positivity)) hp).trans hbudget
  · simpa only [K, B, zero_mul, Nat.zero_div, pow_zero, one_mul] using h

/-- **Korten's bilateral adversary with split limit subsets and triangular exponent**:
if `X ⊆ A₀` and `Y ⊆ A₁` are nonempty sets of deficit at most `k ≥ 1` such that every point of
`X` is a `(p, k)`-limit of `A₁` and every point of `Y` is a `(p, k)`-limit of `A₀` (with `p > 0`),
then no `(d + 1)`-round protocol over an alphabet of size at most `2 ^ m` (`m ≥ 0`) separates
`A₀ × A₁` whenever `194 ^ (d * (d - 1) / 2) * (32768 * (m + k)) ^ d * p ≤ 1 / 4`. -/
theorem not_solves_bilateral_split {ι M : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype M] {d : ℕ} (P : KWRoundProtocol ι M (d + 1))
    {A₀ A₁ X Y : Finset (ι → Bool)} {m p k : ℝ}
    (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m) (hk : 1 ≤ k) (hp : 0 < p)
    (hXA₀ : X ⊆ A₀) (hYA₁ : Y ⊆ A₁)
    (hA₀ne : A₀.Nonempty) (hA₁ne : A₁.Nonempty) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hA₀def : uniformDeficit A₀ ≤ k) (hA₁def : uniformDeficit A₁ ≤ k)
    (hXdef : uniformDeficit X ≤ k) (hYdef : uniformDeficit Y ≤ k)
    (hXlim : ∀ x ∈ X, IsDensityLimit A₁ p k x) (hYlim : ∀ y ∈ Y, IsDensityLimit A₀ p k y)
    (hbudget : (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + k)) ^ d * p ≤ 1 / 4) :
    ¬ P.Solves DiffersAt A₀ A₁ := by
  classical
  have h194 : (1 : ℝ) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) := one_le_pow₀ (by norm_num)
  have hC : (1 : ℝ) ≤ (32768 * (m + k)) ^ d := one_le_pow₀ (by linarith)
  have hcap : p ≤ 1 / 4 := by
    have hprod : (1 : ℝ) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + k)) ^ d :=
      one_le_mul_of_one_le_of_one_le h194 hC
    exact (le_mul_of_one_le_left hp.le hprod).trans hbudget
  intro hsol
  cases P with
  | output i =>
    exact DensityRectangle.not_separated ⟨hXne, hA₁ne, hXdef, hA₁def, p, hp, le_rfl, Or.inl hXlim⟩
      (by linarith) i fun x hx y hy => hsol x (hXA₀ hx) y hy
  | alice send next =>
    obtain ⟨a, hne, hdef⟩ := exists_uniformDeficit_fiber_le X hXne send hM
    exact (next a).not_solves_triangular_density hM (k := m + k) (by linarith) (by linarith) hbudget
      ⟨hne, hA₁ne, by linarith, by linarith, p, hp, le_rfl, Or.inl fun x hx =>
        (hXlim x (Finset.mem_filter.mp hx).1).mono_right hp.le (by linarith) (by linarith)⟩
      fun x hx y hy => by
        simpa only [run, (Finset.mem_filter.mp hx).2] using
          hsol x (hXA₀ (Finset.mem_filter.mp hx).1) y hy
  | bob send next =>
    obtain ⟨a, hne, hdef⟩ := exists_uniformDeficit_fiber_le Y hYne send hM
    exact (next a).not_solves_triangular_density hM (k := m + k) (by linarith) (by linarith) hbudget
      ⟨hA₀ne, hne, by linarith, by linarith, p, hp, le_rfl, Or.inr fun y hy =>
        (hYlim y (Finset.mem_filter.mp hy).1).mono_right hp.le (by linarith) (by linarith)⟩
      fun x hx y hy => by
        simpa only [run, (Finset.mem_filter.mp hy).2] using
          hsol x hx y (hYA₁ (Finset.mem_filter.mp hy).1)

end RoundProtocol

end BilateralSplit

/-! ### Section 3: Purely top-down constant-error hardness for parity -/

section ParityNearAgreement

/-- The average over `x` of `coordinateDensity E S x` equals the cube density of `E`. -/
private theorem expect_coordinateDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Finset (ι → Bool)) (S : ι → Bool) :
    (𝔼 x, coordinateDensity E S x) = (E.card : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  simp_rw [coordinateDensity_eq_expect]
  rw [expect_resample (fun z => if z ∈ E then (1 : ℝ) else 0) S]
  simp [Fintype.expect_eq_sum_div_card]

/-- Fiber density splits additively across disjoint subsets. -/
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

/-- For a Boolean function `g` agreeing with `parity n` on at least `127 / 128` of inputs (with
`32 ≤ n`), each agreement class `A_b = {x | parity n x = b ∧ g x = b}` has deficit at most `3`, and
contains a subset of deficit at most `3` all of whose points are `(32 / n, 3)`-limits of the
opposite agreement class. -/
private theorem parity_near_agreement_density_limits {n : ℕ} (hn : 32 ≤ n)
    {g : BitString n → Bool}
    (hagree : 127 / 128 ≤ agreement {x | parity n x = true} {x | g x = true}) (b : Bool) :
    let A := univ.filter fun x : Fin n → Bool => parity n x = b ∧ g x = b
    let B := univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = !b
    A.Nonempty ∧ uniformDeficit A ≤ 3 ∧
      ∃ X : Finset (Fin n → Bool), X ⊆ A ∧ X.Nonempty ∧ uniformDeficit X ≤ 3 ∧
        ∀ x ∈ X, IsDensityLimit B (32 / n) 3 x := by
  classical
  intro A B
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 1 ≤ n := by omega
  let p : ℝ := 32 / n
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hn)
  let Pb := univ.filter fun x : Fin n → Bool => parity n x = b
  let Pnb := univ.filter fun x : Fin n → Bool => parity n x = !b
  let Eb := univ.filter fun x : Fin n → Bool => parity n x = b ∧ g x = !b
  let Enb := univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = b
  have hPcard (c : Bool) :
      ((univ.filter fun x : Fin n → Bool => parity n x = c).card : ℝ) = (2 : ℝ) ^ n / 2 := by
    have hnat : #{x : Fin n → Bool | parity n x = c} = 2 ^ (n - 1) := by
      cases c
      · exact card_filter_parity_eq_false hn1
      · exact card_filter_parity_eq_true hn1
    rw [hnat, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    linarith
  have hsplit_b : A.card + Eb.card = Pb.card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1.2] at h2)]
    congr 1
    ext x
    simp only [Pb, mem_union, mem_filter, mem_univ, true_and]
    cases g x <;> cases b <;> simp
  have hsplit_nb : B.card + Enb.card = Pnb.card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1.2] at h2)]
    congr 1
    ext x
    simp only [Pnb, mem_union, mem_filter, mem_univ, true_and]
    cases g x <;> cases b <;> simp
  have hdisagree_card : Eb.card + Enb.card = #{x : Fin n → Bool | g x ≠ parity n x} := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1.1] at h2)]
    congr 1
    ext x
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases parity n x <;> cases g x <;> cases b <;> simp
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
    fun x => g x = parity n x
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  have hEbound : ((Eb.card : ℝ) + (Enb.card : ℝ)) ≤ (1 / 128 : ℝ) * (2 : ℝ) ^ n := by
    have hag : (127 / 128 : ℝ) * (2 : ℝ) ^ n ≤ #{x : BitString n | g x = parity n x} := by
      have h := hagree
      rw [agreement_eq_card_div, Fintype.card_fin, le_div_iff₀ (by positivity)] at h
      exact h
    have htot' : (#{x : BitString n | g x = parity n x} : ℝ) +
        (#{x : BitString n | g x ≠ parity n x} : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast htot
    have hdis' : (Eb.card : ℝ) + (Enb.card : ℝ) = #{x : BitString n | g x ≠ parity n x} := by
      exact_mod_cast hdisagree_card
    linarith
  have hEb_le : (Eb.card : ℝ) ≤ (1 / 128 : ℝ) * (2 : ℝ) ^ n := by
    linarith [show (0 : ℝ) ≤ Enb.card from Nat.cast_nonneg _]
  have hEnb_le : (Enb.card : ℝ) ≤ (1 / 128 : ℝ) * (2 : ℝ) ^ n := by
    linarith [show (0 : ℝ) ≤ Eb.card from Nat.cast_nonneg _]
  have hAcard_ge : (63 / 128 : ℝ) * (2 : ℝ) ^ n ≤ (A.card : ℝ) := by
    have hs : (A.card : ℝ) + (Eb.card : ℝ) = (2 : ℝ) ^ n / 2 := by
      have := hPcard b
      exact_mod_cast (show (A.card : ℝ) + Eb.card = Pb.card by exact_mod_cast hsplit_b).trans this
    linarith
  have hAne : A.Nonempty := card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (63 / 128 : ℝ) * (2 : ℝ) ^ n) hAcard_ge
  have htwo3 : (2 : ℝ) ^ ((n : ℝ) - 3) = (1 / 8 : ℝ) * (2 : ℝ) ^ n := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast]
    norm_num
    ring
  have hAdef : uniformDeficit A ≤ 3 := by
    rw [uniformDeficit_le_iff hAne, Fintype.card_fin, htwo3]
    linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  -- Bound the fraction of points `x` failing to be `(p, 2)`-limits of `B`.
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
  let bad (x : Fin n → Bool) : ℝ :=
    bernoulliAverage p (fun S => if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then 1 else 0)
  have hbad_nn (x : Fin n → Bool) : 0 ≤ bad x := by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp1 (f := fun _ => 0) fun _ => by split_ifs <;> norm_num
  have hexp_bad : (𝔼 x, bad x) ≤ 1 / 16 := by
    have hstep1 : (𝔼 x, bad x) ≤
        bernoulliAverage p (fun S : Fin n → Bool => if ¬ ∃ i, S i = true then (1 : ℝ) else 0) +
          4 * bernoulliAverage p (fun S => 𝔼 x, coordinateDensity Enb S x) := by
      have h1 : (𝔼 x, bad x) ≤ 𝔼 x, bernoulliAverage p
          (fun S => (if ¬ ∃ i, S i = true then (1 : ℝ) else 0) +
            4 * coordinateDensity Enb S x) :=
        expect_le_expect fun x _ => bernoulliAverage_mono hp0 hp1 (hpoint x)
      simp_rw [bernoulliAverage_add, bernoulliAverage_const_mul, expect_add_distrib,
        Fintype.expect_const, ← mul_expect, ← bernoulliAverage_expect_comm] at h1
      exact h1
    have hterm1 : bernoulliAverage p
        (fun S : Fin n → Bool => if ¬ ∃ i, S i = true then (1 : ℝ) else 0) = (1 - p) ^ n := by
      have hcompl : ∀ S : Fin n → Bool,
          (if ¬ ∃ i, S i = true then (1 : ℝ) else 0) =
            1 - (if ∃ i, S i = true then (1 : ℝ) else 0) := by
        intro S; split_ifs <;> norm_num
      simp_rw [hcompl, bernoulliAverage_sub, bernoulliAverage_const]
      have hne : bernoulliAverage p (fun S : Fin n → Bool =>
          if ∃ i, S i = true then (1 : ℝ) else 0) = 1 - (1 - p) ^ n := by
        convert bernoulliAverage_nonempty (ι := Fin n) p using 1
        · congr 1 with S : 1; split_ifs <;> rfl
        · simp
      rw [hne]
      ring
    have hterm1_le : (1 - p) ^ n ≤ 1 / 33 := by
      have ht := Real.one_sub_pow_mul_one_add_mul_le_one hp1 n
      dsimp only [p] at ht ⊢
      rw [mul_div_cancel₀ _ hnpos.ne'] at ht
      linarith
    have hterm2 : bernoulliAverage p (fun S => 𝔼 x, coordinateDensity Enb S x) ≤ 1 / 128 := by
      simp_rw [expect_coordinateDensity, Fintype.card_fin, bernoulliAverage_const]
      rw [div_le_iff₀ (by positivity)]
      exact hEnb_le
    linarith
  let X := A.filter (IsDensityLimit B p 2)
  have hnot_lim_iff (x : Fin n → Bool) : ¬ IsDensityLimit B p 2 x ↔ 1 / 4 < bad x := by
    have hcompl : bad x = 1 - bernoulliAverage p
        (fun S => if (2 : ℝ) ^ (-(2 : ℝ)) ≤ coordinateDensity B S x then (1 : ℝ) else 0) := by
      dsimp only [bad]
      have he (S : Fin n → Bool) :
          (if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then (1 : ℝ) else 0) =
            1 - (if (2 : ℝ) ^ (-(2 : ℝ)) ≤ coordinateDensity B S x then (1 : ℝ) else 0) := by
        split_ifs <;> linarith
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
        have hgt := (hnot_lim_iff x).mp hx
        linarith
      · rw [ite_eq_right hx]
        linarith [hbad_nn x]
    have hlhs : (𝔼 x : Fin n → Bool, if ¬ IsDensityLimit B p 2 x then (1 : ℝ) else 0) =
        ((univ.filter fun x : Fin n → Bool => ¬ IsDensityLimit B p 2 x).card : ℝ) /
          (2 : ℝ) ^ n := by
      rw [Fintype.expect_eq_sum_div_card]
      simp only [sum_boole, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [hlhs, div_le_iff₀ (by positivity)] at hmarkov
    have h4 : 4 * 𝔼 x, bad x ≤ 1 / 4 := by linarith
    exact hmarkov.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have hXcard_ge : (31 / 128 : ℝ) * (2 : ℝ) ^ n ≤ (X.card : ℝ) := by
    have hsub : A.card ≤ X.card +
        (univ.filter fun x : Fin n → Bool => ¬ IsDensityLimit B p 2 x).card := by
      have hsp := card_filter_add_card_filter_not (s := A) (IsDensityLimit B p 2)
      have hle : (A.filter fun x => ¬ IsDensityLimit B p 2 x).card ≤
          (univ.filter fun x => ¬ IsDensityLimit B p 2 x).card :=
        card_le_card (filter_subset_filter _ (subset_univ A))
      dsimp only [X]
      omega
    have hsub' : (A.card : ℝ) ≤ (X.card : ℝ) +
        (univ.filter fun x : Fin n → Bool => ¬ IsDensityLimit B p 2 x).card := by
      exact_mod_cast hsub
    linarith
  have hXne : X.Nonempty := card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (31 / 128 : ℝ) * (2 : ℝ) ^ n) hXcard_ge
  have hXdef : uniformDeficit X ≤ 3 := by
    rw [uniformDeficit_le_iff hXne, Fintype.card_fin, htwo3]
    linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  refine ⟨hAne, hAdef, X, filter_subset _ _, hXne, hXdef, fun x hx => ?_⟩
  exact ((mem_filter.mp hx).2).mono_right hp0 hp1 (by norm_num)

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
  obtain ⟨hA₀ne, hA₀def, X, hXA₀, hXne, hXdef, hXlim⟩ :=
    parity_near_agreement_density_limits hn32 hge false
  obtain ⟨hA₁ne, hA₁def, Y, hYA₁, hYne, hYdef, hYlim⟩ :=
    parity_near_agreement_density_limits hn32 hge true
  simp only [Bool.not_false, Bool.not_true] at hXlim hYlim
  refine P.not_solves_bilateral_split hM hm (by norm_num) (show (0 : ℝ) < 32 / n by positivity)
    hXA₀ hYA₁ hA₀ne hA₁ne hXne hYne hA₀def hA₁def hXdef hYdef hXlim hYlim ?_
    (fun x hx y hy => hsol x y (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2)
  rw [← mul_div_assoc, div_le_iff₀ hnpos]
  linarith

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

/-! ### Section 4: Purely top-down middle-layer error-tolerant hardness for majority -/

section MajorityNearAgreement

private theorem le_strictMajorityDeficitBound (n : ℕ) : 128 ≤ strictMajorityDeficitBound n :=
  le_add_of_nonneg_right <| Real.logb_nonneg (by norm_num)
    (one_le_mul_of_one_le_of_one_le one_le_two (le_add_of_nonneg_left (Nat.cast_nonneg n)))

private theorem majority_layers_card_ge {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n ≤ 2 * (n + 1) * (weightLayer n (n / 2)).card ∧
    2 ^ n ≤ 2 * (n + 1) * (weightLayer n (n / 2 + 1)).card := by
  have hmid : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
    calc 2 ^ n = ∑ r ∈ range (n + 1), n.choose r := (Nat.sum_range_choose n).symm
      _ ≤ ∑ _r ∈ range (n + 1), n.choose (n / 2) :=
        sum_le_sum fun r _ => Nat.choose_le_middle r n
      _ = (n + 1) * n.choose (n / 2) := by simp
  have hstep : n.choose (n / 2) ≤ 2 * n.choose (n / 2 + 1) := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < n - n / 2 by omega)
    calc n.choose (n / 2) * (n - n / 2)
        = n.choose (n / 2 + 1) * (n / 2 + 1) := (Nat.choose_succ_right_eq n (n / 2)).symm
      _ ≤ n.choose (n / 2 + 1) * (2 * (n - n / 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * n.choose (n / 2 + 1) * (n - n / 2) := by ring
  rw [card_weightLayer, card_weightLayer]
  refine ⟨hmid.trans ?_, hmid.trans ?_⟩
  · rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
  · calc (n + 1) * n.choose (n / 2)
        ≤ (n + 1) * (2 * n.choose (n / 2 + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (n + 1) * n.choose (n / 2 + 1) := by ring

private theorem majority_layers_deficit {n : ℕ} (hn : 2 ≤ n) :
    ((weightLayer n (n / 2)).Nonempty ∧
      uniformDeficit (weightLayer n (n / 2)) ≤ strictMajorityDeficitBound n) ∧
    ((weightLayer n (n / 2 + 1)).Nonempty ∧
      uniformDeficit (weightLayer n (n / 2 + 1)) ≤ strictMajorityDeficitBound n) := by
  have hdef {r : ℕ} (hr : r ≤ n) (hcard : 2 ^ n ≤ 2 * (n + 1) * (weightLayer n r).card) :
      (weightLayer n r).Nonempty ∧
        uniformDeficit (weightLayer n r) ≤ strictMajorityDeficitBound n := by
    have hne : (weightLayer n r).Nonempty := weightLayer_nonempty hr
    refine ⟨hne, ((uniformDeficit_le_iff hne).mpr ?_).trans (le_add_of_nonneg_left (by norm_num))⟩
    simp only [Fintype.card_fin]
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), div_le_iff₀ (by positivity)]
    exact_mod_cast (mul_comm (2 * (n + 1)) _ ▸ hcard)
  obtain ⟨h0, h1⟩ := majority_layers_card_ge hn
  exact ⟨hdef (by omega) h0, hdef (by omega) h1⟩

private theorem coordinateDensity_of_neighbor {n : ℕ} (X : Finset (Fin n → Bool))
    (P x : Fin n → Bool) (i : Fin n) (hi : P i = true)
    (hx : Function.update x i (!x i) ∈ X) (hsmall : weight P ≤ 128) :
    (2 : ℝ) ^ (-(128 : ℝ)) ≤ coordinateDensity X P x := by
  have he : completePattern P x (fun j => Function.update x i (!x i) j) =
      Function.update x i (!x i) := funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp [completePattern, hi]
    · by_cases hP : P j = true <;> simp [completePattern, hP, Function.update_of_ne hj]
  have hc : (1 : ℝ) ≤ (coordinateFiber X P x).card :=
    Nat.one_le_cast.mpr (card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, he ▸ hx⟩⟩)
  rw [coordinateDensity, Fintype.card_subtype]
  change (2 : ℝ) ^ (-(128 : ℝ)) ≤ (coordinateFiber X P x).card / (2 : ℝ) ^ weight P
  rw [le_div_iff₀ (by positivity)]
  have hpw := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsmall
  calc _ ≤ (2 : ℝ) ^ (-(128 : ℝ)) * (2 : ℝ) ^ (128 : ℕ) := by gcongr
    _ = 1 := by rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; norm_num
    _ ≤ _ := hc

/-- Generalized single-bit-neighbor density limit at rate `18 / n` whenever a point has at least
`(11 / 24) * n` single-bit neighbors in `X`. -/
private theorem isDensityLimit_of_many_neighbors_eighteen {n : ℕ} (hn : 18 ≤ n)
    (X : Finset (Fin n → Bool)) (x s : Fin n → Bool) (hs : 11 * n ≤ 24 * weight s)
    (hneighbor : ∀ i, s i = true → Function.update x i (!x i) ∈ X) :
    IsDensityLimit X (18 / n) 128 x := by
  let p : ℝ := 18 / n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hn)
  have hmean : (n : ℝ) * p = 18 := by dsimp [p]; field_simp
  have hhit : 33 / 4 ≤ (weight s : ℝ) * p := by
    have h1 : (11 : ℝ) * n ≤ 24 * weight s := by exact_mod_cast hs
    have h2 := mul_le_mul_of_nonneg_right h1 hp
    rw [mul_assoc, hmean] at h2
    linarith
  have hnone : (1 - p) ^ weight s ≤ 4 / 37 := by
    have ht := Real.one_sub_pow_mul_one_add_mul_le_one hp' (weight s)
    have hpos : (0 : ℝ) < 37 / 4 := by norm_num
    have hmul : (1 - p) ^ weight s * (37 / 4) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (sub_nonneg.mpr hp') _)).trans ht
    linarith
  have hpoint (P : Fin n → Bool) :
      (if ∃ i, s i = true ∧ P i = true then (1 : ℝ) else 0) -
        (1 / 128) * (weight P : ℝ) ≤
      if (2 : ℝ) ^ (-(128 : ℝ)) ≤ coordinateDensity X P x then 1 else 0 := by
    have hw : (0 : ℝ) ≤ weight P := Nat.cast_nonneg _
    split_ifs with h1 h2 h2
    any_goals linarith
    obtain ⟨i, hi, hPi⟩ := h1
    have hgt : 128 < weight P := not_le.mp fun hle =>
      h2 (coordinateDensity_of_neighbor X P x i hPi (hneighbor i hi) hle)
    linarith [show (128 : ℝ) < weight P by exact_mod_cast hgt]
  have hh := bernoulliAverage_mono hp hp' hpoint
  have hhits : bernoulliAverage p (fun P : Fin n → Bool =>
      if ∃ i, s i = true ∧ P i = true then (1 : ℝ) else 0) = 1 - (1 - p) ^ weight s := by
    convert bernoulliAverage_hits p s
  rw [bernoulliAverage_sub, hhits, bernoulliAverage_const_mul, bernoulliAverage_weight,
    Fintype.card_fin, hmean] at hh
  dsimp only [IsDensityLimit, p] at hh ⊢
  linarith

/-- Bipartite double-counting between `weightLayer n r` and `weightLayer n (r + 1)`: the sum over
`x ∈ weightLayer n r` of the number of false coordinates of `x` flipping into a subset `E` of
`weightLayer n (r + 1)` equals `(r + 1) * E.card`. -/
private theorem sum_false_neighbors_in_upper {n r : ℕ} (E : Finset (Fin n → Bool))
    (hE : E ⊆ weightLayer n (r + 1)) :
    ∑ x ∈ weightLayer n r, #{i : Fin n | x i = false ∧ Function.update x i true ∈ E} =
      (r + 1) * E.card := by
  classical
  have h1 : ∑ x ∈ weightLayer n r, #{i : Fin n | x i = false ∧ Function.update x i true ∈ E} =
      ∑ y ∈ E, #{i : Fin n | y i = true ∧ Function.update y i false ∈ weightLayer n r} := by
    simp_rw [card_filter]
    rw [sum_comm]
    trans ∑ i : Fin n, ∑ y ∈ E,
        if y i = true ∧ Function.update y i false ∈ weightLayer n r then 1 else 0
    · refine sum_congr rfl fun i _ => ?_
      refine sum_bij_ne_zero (fun x _ _ => Function.update x i true) ?_ ?_ ?_ ?_
      · intro x _ hne
        have hcond : x i = false ∧ Function.update x i true ∈ E := by
          by_contra hc; simp [hc] at hne
        exact hcond.2
      · intro x₁ _ hne₁ x₂ _ hne₂ heq
        have hc₁ : x₁ i = false ∧ Function.update x₁ i true ∈ E := by
          by_contra hc; simp [hc] at hne₁
        have hc₂ : x₂ i = false ∧ Function.update x₂ i true ∈ E := by
          by_contra hc; simp [hc] at hne₂
        funext j
        by_cases hj : j = i
        · subst hj; rw [hc₁.1, hc₂.1]
        · have := congrFun heq j
          simpa [Function.update_of_ne hj] using this
      · intro y hy hne
        have hc : y i = true ∧ Function.update y i false ∈ weightLayer n r := by
          by_contra hc
          exact hne (ite_eq_right hc)
        refine ⟨Function.update y i false, hc.2, ?_, ?_⟩
        · have hupd : Function.update (Function.update y i false) i true = y := by
            funext j; by_cases hj : j = i <;> simp [hj, hc.1]
          simp [hupd, hy]
        · funext j; by_cases hj : j = i <;> simp [hj, hc.1]
      · intro x hx hne
        have hc : x i = false ∧ Function.update x i true ∈ E := by
          by_contra h; simp [h] at hne
        have hupd : Function.update (Function.update x i true) i false = x := by
          funext j; by_cases hj : j = i <;> simp [hj, hc.1]
        simp [hc, hupd, hx]
    · rw [sum_comm]
  rw [h1]
  have hdeg : ∀ y ∈ E,
      #{i : Fin n | y i = true ∧ Function.update y i false ∈ weightLayer n r} = r + 1 := by
    intro y hy
    have hw : weight y = r + 1 := mem_weightLayer.mp (hE hy)
    have heq : (univ.filter fun i : Fin n =>
        y i = true ∧ Function.update y i false ∈ weightLayer n r) =
        univ.filter fun i : Fin n => y i = true := by
      refine filter_congr fun i _ => ⟨fun h => h.1, fun hi => ⟨hi, ?_⟩⟩
      rw [mem_weightLayer]
      have hdec := weight_update_false hi
      omega
    rw [heq]
    exact hw
  rw [sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm]

/-- Bipartite double-counting in the reverse direction: the sum over `y ∈ weightLayer n (r + 1)` of
the number of true coordinates of `y` flipping into a subset `E ⊆ weightLayer n r` equals
`(n - r) * E.card`. -/
private theorem sum_true_neighbors_in_lower {n r : ℕ} (E : Finset (Fin n → Bool))
    (hE : E ⊆ weightLayer n r) :
    ∑ y ∈ weightLayer n (r + 1), #{i : Fin n | y i = true ∧ Function.update y i false ∈ E} =
      (n - r) * E.card := by
  classical
  have h1 : ∑ y ∈ weightLayer n (r + 1),
        #{i : Fin n | y i = true ∧ Function.update y i false ∈ E} =
      ∑ x ∈ E, #{i : Fin n | x i = false ∧ Function.update x i true ∈ weightLayer n (r + 1)} := by
    simp_rw [card_filter]
    rw [sum_comm]
    trans ∑ i : Fin n, ∑ x ∈ E,
        if x i = false ∧ Function.update x i true ∈ weightLayer n (r + 1) then 1 else 0
    · refine sum_congr rfl fun i _ => ?_
      refine sum_bij_ne_zero (fun y _ _ => Function.update y i false) ?_ ?_ ?_ ?_
      · intro y _ hne
        have hc : y i = true ∧ Function.update y i false ∈ E := by
          by_contra h; simp [h] at hne
        exact hc.2
      · intro y₁ _ hne₁ y₂ _ hne₂ heq
        have hc₁ : y₁ i = true ∧ Function.update y₁ i false ∈ E := by
          by_contra h; simp [h] at hne₁
        have hc₂ : y₂ i = true ∧ Function.update y₂ i false ∈ E := by
          by_contra h; simp [h] at hne₂
        funext j
        by_cases hj : j = i
        · subst hj; rw [hc₁.1, hc₂.1]
        · have := congrFun heq j
          simpa [Function.update_of_ne hj] using this
      · intro x hx hne
        have hc : x i = false ∧ Function.update x i true ∈ weightLayer n (r + 1) := by
          by_contra hc
          exact hne (ite_eq_right hc)
        refine ⟨Function.update x i true, hc.2, ?_, ?_⟩
        · have hupd : Function.update (Function.update x i true) i false = x := by
            funext j; by_cases hj : j = i <;> simp [hj, hc.1]
          simp [hupd, hx]
        · funext j; by_cases hj : j = i <;> simp [hj, hc.1]
      · intro y hy hne
        have hc : y i = true ∧ Function.update y i false ∈ E := by
          by_contra h; simp [h] at hne
        have hupd : Function.update (Function.update y i false) i true = y := by
          funext j; by_cases hj : j = i <;> simp [hj, hc.1]
        simp [hc, hupd, hy]
    · rw [sum_comm]
  rw [h1]
  have hdeg : ∀ x ∈ E,
      #{i : Fin n | x i = false ∧ Function.update x i true ∈ weightLayer n (r + 1)} = n - r := by
    intro x hx
    have hw : weight x = r := mem_weightLayer.mp (hE hx)
    have heq : (univ.filter fun i : Fin n =>
        x i = false ∧ Function.update x i true ∈ weightLayer n (r + 1)) =
        univ.filter fun i : Fin n => x i = false := by
      refine filter_congr fun i _ => ⟨fun h => h.1, fun hi => ⟨hi, ?_⟩⟩
      rw [mem_weightLayer, weight_update_true hi, hw]
    rw [heq]
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => x i = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at hsplit
    change #{i : Fin n | x i = false} = n - r
    have : weight x = #{i : Fin n | x i = true} := rfl
    omega
  rw [sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm]

/-- A subset of `weightLayer n r` of size at least half the layer has deficit at most
`uniformDeficit (weightLayer n r) + 1`. -/
private theorem uniformDeficit_le_add_one_of_two_mul_card {n : ℕ}
    {L X : Finset (Fin n → Bool)} (hL : L.Nonempty) (hcard : L.card ≤ 2 * X.card) :
    X.Nonempty ∧ uniformDeficit X ≤ uniformDeficit L + 1 := by
  have hXpos : 0 < X.card := by have := hL.card_pos; omega
  have hX : X.Nonempty := card_pos.mp hXpos
  refine ⟨hX, (uniformDeficit_le_iff hX).mpr ?_⟩
  have hLcard := card_eq_rpow_sub_uniformDeficit hL
  have hsub : (Fintype.card (Fin n) : ℝ) - (uniformDeficit L + 1) =
      ((Fintype.card (Fin n) : ℝ) - uniformDeficit L) - 1 := by ring
  rw [hsub, Real.rpow_sub two_pos, Real.rpow_one, ← hLcard, div_le_iff₀ two_pos]
  exact_mod_cast (mul_comm X.card 2 ▸ hcard)

/-- If `A₀ ⊆ weightLayer n (n / 2)` and `A₁ ⊆ weightLayer n (n / 2 + 1)` each retain at least
`39 / 40` of their Hamming layer (with `18 ≤ n`), then each contains a subset of deficit at most
`strictMajorityDeficitBound n + 1` whose points are `(18 / n, strictMajorityDeficitBound n + 1)`-
limits of the other. -/
private theorem majority_near_layers_limits {n : ℕ} (hn : 18 ≤ n)
    {A₀ A₁ : Finset (Fin n → Bool)}
    (hA₀sub : A₀ ⊆ weightLayer n (n / 2)) (hA₁sub : A₁ ⊆ weightLayer n (n / 2 + 1))
    (hA₀card : 39 * (weightLayer n (n / 2)).card ≤ 40 * A₀.card)
    (hA₁card : 39 * (weightLayer n (n / 2 + 1)).card ≤ 40 * A₁.card) :
    A₀.Nonempty ∧ A₁.Nonempty ∧
      uniformDeficit A₀ ≤ strictMajorityDeficitBound n + 1 ∧
      uniformDeficit A₁ ≤ strictMajorityDeficitBound n + 1 ∧
      (∃ X ⊆ A₀, X.Nonempty ∧ uniformDeficit X ≤ strictMajorityDeficitBound n + 1 ∧
        ∀ x ∈ X, IsDensityLimit A₁ (18 / n) (strictMajorityDeficitBound n + 1) x) ∧
      (∃ Y ⊆ A₁, Y.Nonempty ∧ uniformDeficit Y ≤ strictMajorityDeficitBound n + 1 ∧
        ∀ y ∈ Y, IsDensityLimit A₀ (18 / n) (strictMajorityDeficitBound n + 1) y) := by
  classical
  set L₀ := weightLayer n (n / 2)
  set L₁ := weightLayer n (n / 2 + 1)
  have ⟨⟨hL₀ne, hL₀def⟩, ⟨hL₁ne, hL₁def⟩⟩ := majority_layers_deficit (show 2 ≤ n by omega)
  have hA₀half : L₀.card ≤ 2 * A₀.card := by omega
  have hA₁half : L₁.card ≤ 2 * A₁.card := by omega
  obtain ⟨hA₀ne, hA₀d⟩ := uniformDeficit_le_add_one_of_two_mul_card hL₀ne hA₀half
  obtain ⟨hA₁ne, hA₁d⟩ := uniformDeficit_le_add_one_of_two_mul_card hL₁ne hA₁half
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp1 : (18 : ℝ) / n ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hn)
  have hbound128 : 128 ≤ strictMajorityDeficitBound n + 1 := by
    linarith [le_strictMajorityDeficitBound n]
  have hreg : (n / 2 + 1) * L₁.card = (n - n / 2) * L₀.card := by
    simp only [L₀, L₁, card_weightLayer]
    have := Nat.choose_succ_right_eq n (n / 2)
    linarith
  -- Part 1: good subset `X ⊆ A₀` of limits of `A₁`.
  let E₁ := L₁ \ A₁
  have hE₁sub : E₁ ⊆ L₁ := sdiff_subset
  have hE₁card : 40 * E₁.card ≤ L₁.card := by
    have hs : E₁.card + A₁.card = L₁.card := card_sdiff_add_card_eq_card hA₁sub
    omega
  let bad₀ := L₀.filter fun x =>
    n - n / 2 < 12 * #{i : Fin n | x i = false ∧ Function.update x i true ∈ E₁}
  have hbad₀_card : 10 * bad₀.card ≤ 3 * L₀.card := by
    have hsum1 : bad₀.card * (n - n / 2) ≤
        12 * ∑ x ∈ L₀, #{i : Fin n | x i = false ∧ Function.update x i true ∈ E₁} := by
      calc bad₀.card * (n - n / 2)
          = ∑ _x ∈ bad₀, (n - n / 2) := by simp
        _ ≤ ∑ x ∈ bad₀, 12 * #{i : Fin n | x i = false ∧ Function.update x i true ∈ E₁} :=
            sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2
        _ = 12 * ∑ x ∈ bad₀, #{i : Fin n | x i = false ∧ Function.update x i true ∈ E₁} :=
            (mul_sum _ _ _).symm
        _ ≤ 12 * ∑ x ∈ L₀, #{i : Fin n | x i = false ∧ Function.update x i true ∈ E₁} :=
            Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
    rw [sum_false_neighbors_in_upper E₁ hE₁sub] at hsum1
    have hmul : 40 * (bad₀.card * (n - n / 2)) ≤ 12 * (L₀.card * (n - n / 2)) := by
      calc 40 * (bad₀.card * (n - n / 2))
          ≤ 40 * (12 * ((n / 2 + 1) * E₁.card)) := Nat.mul_le_mul_left 40 hsum1
        _ = 12 * ((n / 2 + 1) * (40 * E₁.card)) := by ring
        _ ≤ 12 * ((n / 2 + 1) * L₁.card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE₁card)
        _ = 12 * (L₀.card * (n - n / 2)) := by rw [hreg]; ring
    have hstep : 40 * bad₀.card ≤ 12 * L₀.card :=
      Nat.le_of_mul_le_mul_right (by linarith) (show 0 < n - n / 2 by omega)
    omega
  let X := A₀ \ bad₀
  have hXhalf : L₀.card ≤ 2 * X.card := by
    have hle : A₀.card ≤ X.card + bad₀.card := by
      have h1 : A₀ ⊆ X ∪ bad₀ := fun x hx => by
        by_cases hb : x ∈ bad₀
        · exact mem_union_right _ hb
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hb⟩)
      exact (card_le_card h1).trans (card_union_le X bad₀)
    omega
  obtain ⟨hXne, hXd⟩ := uniformDeficit_le_add_one_of_two_mul_card hL₀ne hXhalf
  have hXlim : ∀ x ∈ X, IsDensityLimit A₁ (18 / n) (strictMajorityDeficitBound n + 1) x := by
    intro x hx
    have hxA₀ : x ∈ A₀ := (mem_sdiff.mp hx).1
    have hxL₀ : x ∈ L₀ := hA₀sub hxA₀
    have hxnotbad : x ∉ bad₀ := (mem_sdiff.mp hx).2
    have hbad_le : 12 * #{i : Fin n | x i = false ∧ Function.update x i true ∈ E₁} ≤ n - n / 2 := by
      have := mt (fun h => mem_filter.mpr ⟨hxL₀, h⟩) hxnotbad
      exact not_lt.mp this
    let s : Fin n → Bool := fun i => decide (x i = false ∧ Function.update x i true ∈ A₁)
    have hws : 11 * n ≤ 24 * weight s := by
      have htot_false : #{i : Fin n | x i = false} = n - n / 2 := by
        have hw : weight x = n / 2 := mem_weightLayer.mp hxL₀
        have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (fun i => x i = true)
        simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at hsp
        change #{i : Fin n | x i = false} = n - n / 2
        have : weight x = #{i : Fin n | x i = true} := rfl
        omega
      have hpart : #{i : Fin n | x i = false ∧ Function.update x i true ∈ A₁} +
          #{i : Fin n | x i = false ∧ Function.update x i true ∈ E₁} =
          #{i : Fin n | x i = false} := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 =>
          (mem_sdiff.mp h2.2).2 h1.2)]
        congr 1; ext i
        simp only [mem_union, mem_filter, mem_univ, true_and, E₁, mem_sdiff]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hi
          have hmemL₁ : Function.update x i true ∈ L₁ := by
            rw [mem_weightLayer, weight_update_true hi, mem_weightLayer.mp hxL₀]
          by_cases hA : Function.update x i true ∈ A₁
          · exact Or.inl ⟨hi, hA⟩
          · exact Or.inr ⟨hi, hmemL₁, hA⟩
      have hws_eq : weight s = #{i : Fin n | x i = false ∧ Function.update x i true ∈ A₁} := by
        simp [weight, s]
      omega
    refine (isDensityLimit_of_many_neighbors_eighteen hn A₁ x s hws fun i hi => ?_).mono_right
      (by positivity) hp1 hbound128
    have hcond : x i = false ∧ Function.update x i true ∈ A₁ := by simpa [s] using hi
    simpa [hcond.1] using hcond.2
  -- Part 2: good subset `Y ⊆ A₁` of limits of `A₀`.
  let E₀ := L₀ \ A₀
  have hE₀sub : E₀ ⊆ L₀ := sdiff_subset
  have hE₀card : 40 * E₀.card ≤ L₀.card := by
    have hs : E₀.card + A₀.card = L₀.card := card_sdiff_add_card_eq_card hA₀sub
    omega
  let bad₁ := L₁.filter fun y =>
    n / 2 + 1 < 12 * #{i : Fin n | y i = true ∧ Function.update y i false ∈ E₀}
  have hbad₁_card : 10 * bad₁.card ≤ 3 * L₁.card := by
    have hsum1 : bad₁.card * (n / 2 + 1) ≤
        12 * ∑ y ∈ L₁, #{i : Fin n | y i = true ∧ Function.update y i false ∈ E₀} := by
      calc bad₁.card * (n / 2 + 1)
          = ∑ _y ∈ bad₁, (n / 2 + 1) := by simp
        _ ≤ ∑ y ∈ bad₁, 12 * #{i : Fin n | y i = true ∧ Function.update y i false ∈ E₀} :=
            sum_le_sum fun y hy => le_of_lt (mem_filter.mp hy).2
        _ = 12 * ∑ y ∈ bad₁, #{i : Fin n | y i = true ∧ Function.update y i false ∈ E₀} :=
            (mul_sum _ _ _).symm
        _ ≤ 12 * ∑ y ∈ L₁, #{i : Fin n | y i = true ∧ Function.update y i false ∈ E₀} :=
            Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
    rw [sum_true_neighbors_in_lower E₀ hE₀sub] at hsum1
    have hmul : 40 * (bad₁.card * (n / 2 + 1)) ≤ 12 * (L₁.card * (n / 2 + 1)) := by
      calc 40 * (bad₁.card * (n / 2 + 1))
          ≤ 40 * (12 * ((n - n / 2) * E₀.card)) := Nat.mul_le_mul_left 40 hsum1
        _ = 12 * ((n - n / 2) * (40 * E₀.card)) := by ring
        _ ≤ 12 * ((n - n / 2) * L₀.card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE₀card)
        _ = 12 * (L₁.card * (n / 2 + 1)) := by rw [← hreg]; ring
    have hstep : 40 * bad₁.card ≤ 12 * L₁.card :=
      Nat.le_of_mul_le_mul_right (by linarith) (Nat.succ_pos (n / 2))
    omega
  let Y := A₁ \ bad₁
  have hYhalf : L₁.card ≤ 2 * Y.card := by
    have hle : A₁.card ≤ Y.card + bad₁.card := by
      have h1 : A₁ ⊆ Y ∪ bad₁ := fun y hy => by
        by_cases hb : y ∈ bad₁
        · exact mem_union_right _ hb
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hb⟩)
      exact (card_le_card h1).trans (card_union_le Y bad₁)
    omega
  obtain ⟨hYne, hYd⟩ := uniformDeficit_le_add_one_of_two_mul_card hL₁ne hYhalf
  have hYlim : ∀ y ∈ Y, IsDensityLimit A₀ (18 / n) (strictMajorityDeficitBound n + 1) y := by
    intro y hy
    have hyA₁ : y ∈ A₁ := (mem_sdiff.mp hy).1
    have hyL₁ : y ∈ L₁ := hA₁sub hyA₁
    have hynotbad : y ∉ bad₁ := (mem_sdiff.mp hy).2
    have hbad_le : 12 * #{i : Fin n | y i = true ∧ Function.update y i false ∈ E₀} ≤ n / 2 + 1 := by
      have := mt (fun h => mem_filter.mpr ⟨hyL₁, h⟩) hynotbad
      exact not_lt.mp this
    let s : Fin n → Bool := fun i => decide (y i = true ∧ Function.update y i false ∈ A₀)
    have hws : 11 * n ≤ 24 * weight s := by
      have hw : weight y = n / 2 + 1 := mem_weightLayer.mp hyL₁
      have hpart : #{i : Fin n | y i = true ∧ Function.update y i false ∈ A₀} +
          #{i : Fin n | y i = true ∧ Function.update y i false ∈ E₀} =
          #{i : Fin n | y i = true} := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 =>
          (mem_sdiff.mp h2.2).2 h1.2)]
        congr 1; ext i
        simp only [mem_union, mem_filter, mem_univ, true_and, E₀, mem_sdiff]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hi
          have hmemL₀ : Function.update y i false ∈ L₀ := by
            rw [mem_weightLayer]
            have hdec := weight_update_false hi
            omega
          by_cases hA : Function.update y i false ∈ A₀
          · exact Or.inl ⟨hi, hA⟩
          · exact Or.inr ⟨hi, hmemL₀, hA⟩
      have hws_eq : weight s = #{i : Fin n | y i = true ∧ Function.update y i false ∈ A₀} := by
        simp [weight, s]
      have : weight y = #{i : Fin n | y i = true} := rfl
      omega
    refine (isDensityLimit_of_many_neighbors_eighteen hn A₀ y s hws fun i hi => ?_).mono_right
      (by positivity) hp1 hbound128
    have hcond : y i = true ∧ Function.update y i false ∈ A₀ := by simpa [s] using hi
    simpa [hcond.1] using hcond.2
  exact ⟨hA₀ne, hA₁ne, hA₀d.trans (by linarith), hA₁d.trans (by linarith),
    ⟨X, sdiff_subset, hXne, hXd.trans (by linarith), hXlim⟩,
    ⟨Y, sdiff_subset, hYne, hYd.trans (by linarith), hYlim⟩⟩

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
  have hk := le_strictMajorityDeficitBound n
  have h194 : (1 : ℝ) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) := one_le_pow₀ (by norm_num)
  have hC : (1 : ℝ) ≤ (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d :=
    one_le_pow₀ (by linarith)
  have hn72 : (72 : ℝ) ≤ n := by
    have hprod : (72 : ℝ) ≤ 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
        (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d := by
      calc (72 : ℝ) = 72 * 1 * 1 := by ring
        _ ≤ 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
            (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d := by gcongr
    exact hprod.trans hsize
  have hn18 : 18 ≤ n := by exact_mod_cast (show (18 : ℝ) ≤ n by linarith)
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨hA₀ne, hA₁ne, hA₀def, hA₁def, ⟨X, hXA₀, hXne, hXdef, hXlim⟩,
      ⟨Y, hYA₁, hYne, hYdef, hYlim⟩⟩ :=
    majority_near_layers_limits hn18 (filter_subset _ _) (filter_subset _ _) h0 h1
  refine P.not_solves_bilateral_split hM hm (by linarith) (show (0 : ℝ) < 18 / n by positivity)
    hXA₀ hYA₁ hA₀ne hA₁ne hXne hYne hA₀def hA₁def hXdef hYdef hXlim hYlim ?_
    (fun x hx y hy => hsol x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  rw [← mul_div_assoc, div_le_iff₀ hnpos]
  linarith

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
  have hk := le_strictMajorityDeficitBound n
  have h194 : (1 : ℝ) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) := one_le_pow₀ (by norm_num)
  have hC : (1 : ℝ) ≤ (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d :=
    one_le_pow₀ (by linarith)
  have hn72 : (72 : ℝ) ≤ n := by
    have hprod : (72 : ℝ) ≤ 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
        (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d := by
      calc (72 : ℝ) = 72 * 1 * 1 := by ring
        _ ≤ 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
            (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d := by gcongr
    exact hprod.trans hsize
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hdis_le : (#{x : BitString n | g x ≠ strictMajority n x} : ℝ) ≤
      (2 : ℝ) ^ n / (80 * ((n : ℝ) + 1)) := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      fun x => g x = strictMajority n x
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
    have htot' : (#{x : BitString n | g x = strictMajority n x} : ℝ) +
        (#{x : BitString n | g x ≠ strictMajority n x} : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast htot
    have hag := hge
    rw [agreement_eq_card_div, Fintype.card_fin, le_div_iff₀ (by positivity)] at hag
    have hrhs : (1 - 1 / (80 * ((n : ℝ) + 1))) * (2 : ℝ) ^ n =
        (2 : ℝ) ^ n - (2 : ℝ) ^ n / (80 * ((n : ℝ) + 1)) := by ring
    linarith
  obtain ⟨hL₀nat, hL₁nat⟩ := majority_layers_card_ge hn2
  have hL₀_ge : (2 : ℝ) ^ n / (2 * ((n : ℝ) + 1)) ≤ ((weightLayer n (n / 2)).card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (mul_comm (2 * (n + 1)) _ ▸ hL₀nat)
  have hL₁_ge : (2 : ℝ) ^ n / (2 * ((n : ℝ) + 1)) ≤ ((weightLayer n (n / 2 + 1)).card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (mul_comm (2 * (n + 1)) _ ▸ hL₁nat)
  have herr_sub {r : ℕ} {b : Bool}
      (hb : ∀ x ∈ weightLayer n r, strictMajority n x = b) :
      ((weightLayer n r).filter fun x => g x ≠ b).card ≤
        #{x : BitString n | g x ≠ strictMajority n x} := by
    refine card_le_card fun x hx => ?_
    obtain ⟨hxL, hgx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, by rwa [hb x hxL]⟩
  have hlayer_agree {r : ℕ} {b : Bool}
      (hb : ∀ x ∈ weightLayer n r, strictMajority n x = b)
      (hLge : (2 : ℝ) ^ n / (2 * ((n : ℝ) + 1)) ≤ ((weightLayer n r).card : ℝ)) :
      39 * (weightLayer n r).card ≤ 40 * ((weightLayer n r).filter fun x => g x = b).card := by
    have hsp := card_filter_add_card_filter_not (s := weightLayer n r) (fun x => g x = b)
    have herr_r : (((weightLayer n r).filter fun x => g x ≠ b).card : ℝ) ≤
        ((weightLayer n r).card : ℝ) / 40 := by
      have h1 : (((weightLayer n r).filter fun x => g x ≠ b).card : ℝ) ≤
          (#{x : BitString n | g x ≠ strictMajority n x} : ℝ) := by
        exact_mod_cast herr_sub hb
      have h2 : (2 : ℝ) ^ n / (80 * ((n : ℝ) + 1)) =
          ((2 : ℝ) ^ n / (2 * ((n : ℝ) + 1))) / 40 := by
        field_simp
        ring
      linarith
    have hsp' : (((weightLayer n r).filter fun x => g x = b).card : ℝ) +
        (((weightLayer n r).filter fun x => g x ≠ b).card : ℝ) = ((weightLayer n r).card : ℝ) := by
      exact_mod_cast hsp
    have hreal : (39 : ℝ) * (weightLayer n r).card ≤
        40 * ((weightLayer n r).filter fun x => g x = b).card := by linarith
    exact_mod_cast hreal
  refine P.not_agree_middleLayers_strictMajority_of_triangular hsol hM hm hsize ⟨?_, ?_⟩
  · exact hlayer_agree (fun x hx => strictMajority_eq_false_iff.mpr (mem_weightLayer.mp hx).le)
      hL₀_ge
  · exact hlayer_agree (fun y hy => strictMajority_eq_true_iff.mpr (by
      have := mem_weightLayer.mp hy; omega)) hL₁_ge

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
    have hsm : strictMajority n x = !majority n xᶜ := by
      have := strictMajority_not xᶜ
      simpa using this
    simp only [g', eCompl, Equiv.coe_fn_mk, hsm]
    cases g xᶜ <;> cases majority n xᶜ <;> rfl
  rwa [heq]

end RoundProtocol

end MajorityNearAgreement

/-! ### Section 5: Purely top-down protocol hard-core lemma and Yao XOR correlation decay -/

namespace RoundProtocol

/-- Post-process the output of a round protocol by `f`. -/
@[expose] def mapOutput {X Y M Z Z' : Type*} (f : Z → Z') :
    {d : ℕ} → RoundProtocol X Y M Z d → RoundProtocol X Y M Z' d
  | _, .output z => .output (f z)
  | _, .alice send next => .alice send fun a => (next a).mapOutput f
  | _, .bob send next => .bob send fun a => (next a).mapOutput f

/-- Post-processing the output applies `f` to `run`. -/
@[simp] theorem run_mapOutput {X Y M Z Z' : Type*} (f : Z → Z') :
    ∀ {d : ℕ} (P : RoundProtocol X Y M Z d) (x : X) (y : Y),
      (P.mapOutput f).run x y = f (P.run x y)
  | _, .output _, _, _ => rfl
  | _, .alice send next, x, y => run_mapOutput f (next (send x)) x y
  | _, .bob send next, x, y => run_mapOutput f (next (send y)) x y

/-- Embed the message alphabet `M` into `M'` via `emb` with retraction `ret`. -/
@[expose] def embedAlphabet {X Y M M' Z : Type*} (emb : M → M') (ret : M' → M) :
    {d : ℕ} → RoundProtocol X Y M Z d → RoundProtocol X Y M' Z d
  | _, .output z => .output z
  | _, .alice send next => .alice (emb ∘ send) fun a' => (next (ret a')).embedAlphabet emb ret
  | _, .bob send next => .bob (emb ∘ send) fun a' => (next (ret a')).embedAlphabet emb ret

/-- Embedding the alphabet with a left inverse `ret ∘ emb = id` preserves `run`. -/
theorem run_embedAlphabet {X Y M M' Z : Type*} (emb : M → M') (ret : M' → M)
    (hret : ∀ a, ret (emb a) = a) :
    ∀ {d : ℕ} (P : RoundProtocol X Y M Z d) (x : X) (y : Y),
      (P.embedAlphabet emb ret).run x y = P.run x y
  | _, .output _, _, _ => rfl
  | _, .alice send next, x, y => by
    simp only [embedAlphabet, run_alice, Function.comp_apply, hret]
    exact run_embedAlphabet emb ret hret (next (send x)) x y
  | _, .bob send next, x, y => by
    simp only [embedAlphabet, run_bob, Function.comp_apply, hret]
    exact run_embedAlphabet emb ret hret (next (send y)) x y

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
@[expose] noncomputable def strictMajorityProtocol {m T d : ℕ} (hT : 0 < T) [Nonempty M]
    (g : Fin T → BitString m → Bool)
    (P : (l : Fin T) → KWRoundProtocol (Fin m) M d) :
    KWRoundProtocol (Fin m) ((Fin T → Bool) ⊕ Fin T ⊕ M) (d + 2) :=
  let liftM (Q : KWRoundProtocol (Fin m) M d) :
      KWRoundProtocol (Fin m) ((Fin T → Bool) ⊕ Fin T ⊕ M) d :=
    Q.embedAlphabet (fun a => Sum.inr (Sum.inr a)) fun
      | Sum.inr (Sum.inr a) => a
      | _ => Classical.arbitrary M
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
theorem strictMajorityProtocol_solvesKW {m T d : ℕ} (hT : 0 < T) [Nonempty M]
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
    rw [run_embedAlphabet _ _ (fun _ => rfl)]
    exact hP l x y hcond.1 hcond.2

end RoundProtocol

section HardCoreAndXor

private def boostVote {n : ℕ} (f g : BooleanFunction n) (x : BitString n) : ℝ :=
  if g x = f x then 1 else -1

private theorem boostVote_sq {n : ℕ} (f g : BooleanFunction n) (x : BitString n) :
    boostVote f g x ^ 2 = 1 := by
  unfold boostVote
  split_ifs <;> norm_num

private theorem sum_mul_boostVote {n : ℕ} (f : BooleanFunction n) (w : BitString n → ℝ)
    (g : BooleanFunction n) :
    ∑ x, w x * boostVote f g x = 2 * ∑ x with g x = f x, w x - ∑ x, w x := by
  have hsplit := sum_filter_add_sum_filter_not univ (fun x => g x = f x) w
  have hvote : ∑ x, w x * boostVote f g x =
      ∑ x with g x = f x, w x - ∑ x with ¬g x = f x, w x := by
    simp only [boostVote, mul_ite, mul_one, mul_neg, sum_ite, sum_neg_distrib, sub_eq_add_neg]
  linarith

private theorem sum_ite_boostVote {j : ℕ} (v : Fin j → Bool) (b : Bool) :
    ∑ l, (if v l = b then (1 : ℝ) else -1) = j - 2 * #{l | v l ≠ b} := by
  have hsplit := card_filter_add_card_filter_not (s := univ) fun l => v l = b
  simp only [card_univ, Fintype.card_fin] at hsplit
  have hsplit' : (#{l | v l = b} : ℝ) + #{l | ¬v l = b} = j := by exact_mod_cast hsplit
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  change (#{l | v l = b} : ℝ) * 1 + #{l | ¬v l = b} * -1 = j - 2 * #{l | ¬v l = b}
  linarith

private def boostMargin {n : ℕ} (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) : ℕ → BitString n → ℝ
  | 0 => 0
  | j + 1 => fun x => boostMargin f next j x + boostVote f (next (boostMargin f next j)) x

private theorem boostMargin_eq_sum {n : ℕ} (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) (j : ℕ) (x : BitString n) :
    boostMargin f next j x = ∑ l : Fin j, boostVote f (next (boostMargin f next l)) x := by
  induction j with
  | zero => simp [boostMargin]
  | succ j ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ← ih]
    rfl

private theorem sum_boostWeight_mul_vote_le {n : ℕ} {f : BooleanFunction n} {rate : ℝ}
    (hrate : 0 < rate) (next : (BitString n → ℝ) → BooleanFunction n) (x : BitString n) (j : ℕ) :
    ∑ l ∈ range j,
      Cslib.Crypto.Pseudoentropy.Boosting.weight rate (boostMargin f next l x) *
        boostVote f (next (boostMargin f next l)) x ≤
      1 / (2 * rate) + j * (rate / 2) := by
  suffices h : ∑ l ∈ range j,
      Cslib.Crypto.Pseudoentropy.Boosting.weight rate (boostMargin f next l x) *
        boostVote f (next (boostMargin f next l)) x ≤
      1 / (2 * rate) - Cslib.Crypto.Pseudoentropy.Boosting.potential rate (boostMargin f next j x) +
        j * (rate / 2) by
    linarith [Cslib.Crypto.Pseudoentropy.Boosting.potential_nonneg hrate (boostMargin f next j x)]
  induction j with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, zero_mul, add_zero]
    rw [show boostMargin f next 0 x = 0 from rfl,
      Cslib.Crypto.Pseudoentropy.Boosting.potential_of_nonpos rate le_rfl]
    linarith
  | succ j ih =>
    rw [sum_range_succ]
    have hq := Cslib.Crypto.Pseudoentropy.Boosting.potential_le_quadratic hrate
      (boostMargin f next j x) (boostMargin f next (j + 1) x)
    have hstep : boostMargin f next (j + 1) x - boostMargin f next j x =
        boostVote f (next (boostMargin f next j)) x := add_sub_cancel_left _ _
    rw [hstep, boostVote_sq] at hq
    push_cast
    linarith

private theorem exists_hardCoreMeasure_of_strictMajority_closed {n T : ℕ}
    {f : BooleanFunction n} {Small Large : BooleanFunction n → Prop} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T)
    (hclose : ∀ j, (δ ≤ 1 → 0 < j) → j < T → ∀ gs : Fin j → BooleanFunction n,
      (∀ l, Small (gs l)) → Large fun x => strictMajority j fun l => gs l x)
    (hf : ∀ h : BooleanFunction n, Large h → (#{x | h x = f x} : ℝ) / 2 ^ n ≤ 1 - δ) :
    ∃ μ : BitString n → ℝ,
      (∀ x, μ x ∈ Set.Icc (0 : ℝ) 1) ∧
      δ * 2 ^ n ≤ ∑ x, μ x ∧
      ∀ g : BooleanFunction n, Small g → ∑ x with g x = f x, μ x ≤ (1 / 2 + ε) * ∑ x, μ x := by
  by_contra hno
  set rate := ε * δ with hrate_def
  have hrate : 0 < rate := mul_pos hε hδ
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have key (N : BitString n → ℝ) : ∃ g : BooleanFunction n,
      δ * 2 ^ n ≤ ∑ x, Cslib.Crypto.Pseudoentropy.Boosting.weight rate (N x) →
        Small g ∧
          (1 / 2 + ε) * ∑ x, Cslib.Crypto.Pseudoentropy.Boosting.weight rate (N x) <
            ∑ x with g x = f x, Cslib.Crypto.Pseudoentropy.Boosting.weight rate (N x) := by
    by_cases hd : δ * 2 ^ n ≤ ∑ x, Cslib.Crypto.Pseudoentropy.Boosting.weight rate (N x)
    · by_contra! hall
      exact hno ⟨fun x => Cslib.Crypto.Pseudoentropy.Boosting.weight rate (N x),
        fun x => Cslib.Crypto.Pseudoentropy.Boosting.weight_mem_Icc rate (N x), hd,
        fun g hg => (hall g).2 hg⟩
    · exact ⟨fun _ => false, fun h => absurd h hd⟩
  choose next hnext using key
  let dense (j : ℕ) : Prop :=
    δ * 2 ^ n ≤ ∑ x, Cslib.Crypto.Pseudoentropy.Boosting.weight rate (boostMargin f next j x)
  have hex : ∃ j, j < T ∧ ¬dense j := by
    by_contra! hall
    have hT1 : 0 < T := Nat.pos_of_ne_zero fun h => by norm_num [h] at hT
    have hT' : 1 ≤ 3 * rate ^ 2 * T := by grind
    have hround (j : ℕ) (hj : j ∈ range T) : 2 * rate * 2 ^ n <
        ∑ x, Cslib.Crypto.Pseudoentropy.Boosting.weight rate (boostMargin f next j x) *
          boostVote f (next (boostMargin f next j)) x := by
      have hd := hall j (mem_range.1 hj)
      have hgood := (hnext (boostMargin f next j) hd).2
      rw [sum_mul_boostVote, hrate_def]
      nlinarith
    have hlower := sum_lt_sum_of_nonempty (nonempty_range_iff.2 hT1.ne') hround
    rw [sum_comm] at hlower
    have hupper : ∑ x : BitString n, ∑ j ∈ range T,
        Cslib.Crypto.Pseudoentropy.Boosting.weight rate (boostMargin f next j x) *
          boostVote f (next (boostMargin f next j)) x ≤
          ∑ _x : BitString n, (1 / (2 * rate) + T * (rate / 2)) :=
      sum_le_sum fun x _ => sum_boostWeight_mul_vote_le hrate next x T
    simp only [sum_const, card_range, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul] at hlower hupper
    push_cast at hlower hupper
    have h1 : T * (2 * rate) < 1 / (2 * rate) + T * (rate / 2) :=
      lt_of_mul_lt_mul_right (by linarith [hlower.trans_le hupper]) hN.le
    have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 * rate)
    rw [add_mul, one_div_mul_cancel (by positivity : (2 * rate) ≠ 0)] at h2
    nlinarith
  classical
  obtain ⟨j₁, hj₁T, hj₁⟩ := hex
  let j := Nat.find (⟨j₁, hj₁⟩ : ∃ j, ¬dense j)
  have hjT : j < T := (Nat.find_min' _ hj₁).trans_lt hj₁T
  have hjsparse : ¬dense j := Nat.find_spec (⟨j₁, hj₁⟩ : ∃ j, ¬dense j)
  have hdense (l : ℕ) (hl : l < j) : dense l := not_not.1 (Nat.find_min _ hl)
  have hjpos_imp : δ ≤ 1 → 0 < j := fun hδ1 => by
    refine Nat.pos_of_ne_zero fun hj0 => hjsparse ?_
    have hsum : ∑ x : BitString n,
        Cslib.Crypto.Pseudoentropy.Boosting.weight rate (boostMargin f next j x) = 2 ^ n := by
      rw [hj0]
      simp [boostMargin, Cslib.Crypto.Pseudoentropy.Boosting.weight_of_nonpos hrate.le le_rfl]
    dsimp only [dense]
    rw [hsum]
    nlinarith
  let g : BooleanFunction n :=
    fun x => strictMajority j fun l : Fin j => next (boostMargin f next l) x
  have hgLarge : Large g :=
    hclose j hjpos_imp hjT (fun l : Fin j => next (boostMargin f next l))
      fun l => (hnext (boostMargin f next l) (hdense l l.isLt)).1
  have herr (x : BitString n) (hx : g x ≠ f x) : boostMargin f next j x ≤ 0 := by
    have hcount := le_card_ne_of_strictMajority_ne hx
    have hcount' : (j : ℝ) ≤ 2 * #{l : Fin j | next (boostMargin f next l) x ≠ f x} := by
      exact_mod_cast (show j ≤ 2 * #{l : Fin j | next (boostMargin f next l) x ≠ f x} by omega)
    rw [boostMargin_eq_sum]
    simp only [boostVote]
    rw [sum_ite_boostVote (fun l : Fin j => next (boostMargin f next l) x) (f x)]
    linarith
  have hfew : (#{x | g x ≠ f x} : ℝ) < δ * 2 ^ n := by
    calc (#{x | g x ≠ f x} : ℝ) = ∑ x with g x ≠ f x, (1 : ℝ) := by simp
      _ = ∑ x with g x ≠ f x,
            Cslib.Crypto.Pseudoentropy.Boosting.weight rate (boostMargin f next j x) :=
          sum_congr rfl fun x hx =>
            (Cslib.Crypto.Pseudoentropy.Boosting.weight_of_nonpos hrate.le
              (herr x (mem_filter.1 hx).2)).symm
      _ ≤ ∑ x, Cslib.Crypto.Pseudoentropy.Boosting.weight rate (boostMargin f next j x) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun x _ _ => (Cslib.Crypto.Pseudoentropy.Boosting.weight_mem_Icc rate _).1
      _ < δ * 2 ^ n := not_le.1 hjsparse
  have hsplit := card_filter_add_card_filter_not (s := univ) fun x => g x = f x
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
  have hsplit' : (#{x | g x = f x} : ℝ) + #{x | g x ≠ f x} = 2 ^ n := by exact_mod_cast hsplit
  have hbound := hf g hgLarge
  rw [div_le_iff₀ hN] at hbound
  linarith

/-- **Impagliazzo's hard-core lemma for `KWRoundProtocol`s** [Impagliazzo1995]: if every Boolean
function admitting a `(d + 2)`-round KW protocol over `(Fin T → Bool) ⊕ Fin T ⊕ M` agrees with `f`
on at most a `1 - δ` fraction of inputs (with `0 < δ ≤ 1`, `0 < ε`, and
`1 ≤ 3 * ε ^ 2 * δ ^ 2 * T`), then there exists a measure `μ` of density at least `δ` on which
every Boolean function admitting a `d`-round KW protocol over `M` agrees with `f` on at most a
`1 / 2 + ε` fraction of `μ`. -/
theorem exists_hardCoreMeasure_kwRoundProtocol {n d T : ℕ} {M : Type*} [Nonempty M]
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
    exists_hardCoreMeasure_of_strictMajority_closed (f := f)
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
        refine ⟨(RoundProtocol.strictMajorityProtocol hjpos gs Ps).embedAlphabet emb ret, ?_⟩
        intro x y hx hy
        rw [RoundProtocol.run_embedAlphabet emb ret hret_emb]
        exact RoundProtocol.strictMajorityProtocol_solvesKW hjpos hPs x y hx hy)
      (fun h ⟨P, hP⟩ => by
        have hb := hf h P hP
        rwa [agreement_eq_card_div, Fintype.card_fin] at hb)
  exact ⟨μ, hμIcc, hμmass, fun g P hP => hμhard g ⟨P, hP⟩⟩

/-- Parity on `r * m` bits equals the `r`-fold XOR power of parity on `m` bits. -/
theorem parity_mul_eq_xorPower (r m : ℕ) :
    parity (r * m) = Cslib.Circuits.Boolean.xorPower (parity m) r := by
  funext x
  unfold parity Cslib.Circuits.Boolean.xorPower
  have huniv : (univ : Finset (Fin (r * m))) = univ.biUnion (BitString.blockBits m) := by
    ext p
    simp only [mem_univ, mem_biUnion, true_and, BitString.mem_blockBits, true_iff]
    exact ⟨(finProdFinEquiv.symm p).1, rfl⟩
  rw [huniv, parityOn_biUnion (BitString.pairwiseDisjoint_blockBits m)]
  congr 1 with i : 1
  simp only [parityOn_eq_sum]
  refine (Finset.sum_bij (fun (j : Fin m) _ => finProdFinEquiv (i, j)) ?_ ?_ ?_ ?_).symm
  · intro j _
    simp [BitString.mem_blockBits]
  · intro j₁ _ j₂ _ h
    have := congrArg Prod.snd (finProdFinEquiv.injective h)
    simpa using this
  · intro p hp
    refine ⟨(finProdFinEquiv.symm p).2, mem_univ _, ?_⟩
    have hi : (finProdFinEquiv.symm p).1 = i := BitString.mem_blockBits.mp hp
    rw [← hi, Prod.mk.eta, Equiv.apply_symm_apply]
  · intro j _
    rfl

/-- Parity of a concatenated bit string is the XOR of the parities of its two halves. -/
theorem parity_append {a b : ℕ} (y : BitString a) (z : BitString b) :
    parity (a + b) (Fin.append y z) = (parity a y ^^ parity b z) := by
  simp only [parity, parityOn_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Bool.add_eq_xor]

/-- Equivalence splitting `BitString (a + b)` into its prefix and suffix. -/
private def appendEquiv (a b : ℕ) : (BitString a × BitString b) ≃ BitString (a + b) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j))
  left_inv p := by
    ext i
    · exact Fin.append_left p.1 p.2 i
    · exact Fin.append_right p.1 p.2 i
  right_inv x := by
    funext p
    refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j

/-- Averaging over the last `b` bits preserves parity agreement, so some suffix fixing preserves or
improves agreement. -/
private theorem exists_suffix_agreement_parity_le {a b : ℕ} (g : BitString (a + b) → Bool) :
    ∃ z : BitString b,
      agreement {x | parity (a + b) x = true} {x | g x = true} ≤
        agreement {y | parity a y = true} {y | (g (Fin.append y z) ^^ parity b z) = true} := by
  have havg : agreement {x | parity (a + b) x = true} {x | g x = true} =
      𝔼 z : BitString b,
        agreement {y | parity a y = true} {y | (g (Fin.append y z) ^^ parity b z) = true} := by
    simp_rw [agreement_eq_expect]
    rw [← Fintype.expect_equiv (appendEquiv a b)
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

/-- **Purely top-down correlation amplification for `KWRoundProtocol`s on `r * m` bits**:
combining `agreement_parity_lt_of_triangular` (`127 / 128` constant-error hardness),
`exists_hardCoreMeasure_kwRoundProtocol`, and Yao's XOR lemma (`card_eq_sum_le`), with zero
switching lemma. -/
theorem agreement_parity_mul_le {d r m T : ℕ} [Nonempty M]
    (P : KWRoundProtocol (Fin (r * m)) M d) {g : BitString (r * m) → Bool} (hsol : P.SolvesKW g)
    {mBits ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀' : ε₀ ≤ 1 / 2)
    (hT : 1 ≤ 3 * ε₀ ^ 2 * (1 / 128) ^ 2 * T)
    (hM : ((2 : ℝ) ^ T + T + Fintype.card M) ≤ (2 : ℝ) ^ mBits) (hmBits : 0 ≤ mBits)
    (hbudget : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤ (m : ℝ)) :
    agreement {x | parity (r * m) x = true} {x | g x = true} ≤
      1 / 2 + ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r := by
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
theorem abs_agreement_parity_sub_half_le {n d r T : ℕ} (hr : 0 < r) [Nonempty M]
    (P : KWRoundProtocol (Fin n) M d) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {mBits ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀' : ε₀ ≤ 1 / 2)
    (hT : 1 ≤ 3 * ε₀ ^ 2 * (1 / 128) ^ 2 * T)
    (hM : ((2 : ℝ) ^ T + T + Fintype.card M) ≤ (2 : ℝ) ^ mBits) (hmBits : 0 ≤ mBits)
    (hbudget : 128 * (194 : ℝ) ^ ((d + 1) * d / 2) * (32768 * (mBits + 3)) ^ (d + 1) ≤
      ((n / r : ℕ) : ℝ)) :
    |agreement {x | parity n x = true} {x | g x = true} - 1 / 2| ≤
      ε₀ + (1 / 2 - ε₀) * (127 / 128 : ℝ) ^ r := by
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
      hε₀ hε₀' hT hM hmBits hbudget
    linarith
  have h1 := hone P hsol
  have h2 := hone P.swapPlayers hsol.swapPlayers
  rw [agreement_not_right] at h2
  rw [abs_le]
  constructor <;> linarith

end RoundProtocol

end HardCoreAndXor

end Cslib.Communication
