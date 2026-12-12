/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Labrador.RingLs18
public import CslibFrontier.Crypto.Protocols.Labrador.RingParams
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pure-`ℓ₁` `T = 59` Challenge Set `C(19, 31, 14)` and CRT-Idempotent Exclusion

Constructs the finite LaBRADOR-style challenge set `ChallengeC193114 ⊆ Fin 64 → ℤ` (19 zeros,
31 entries in `{±1}`, 14 entries in `{±2}`), proves its exact cardinality
`51196699025941805241384822681211659878400 > 2^135` combinatorially (without `native_decide`),
derives `‖c‖₁ = 59`, `‖c‖₂² = 87`, `‖c‖_∞ ≤ 2`, `ℓ_∞` and `ℓ₂` operator-norm bounds (via
`Cslib.abs_negacyclicMul_le_sum_abs_mul` and `Cslib.sum_sq_negacyclicMul_le`), difference
invertibility in `lab62Q` and `lab93Q` via `RingLs18`, and CRT-idempotent exclusion ruling out
non-binary `{0, 1}` roots of `x(x - 1) ≡ 0`.

**Source note:** `labQ1..3`, `lab62Q`, and `lab93Q` are example 31-bit `q ≡ 9 (mod 16)` splitting
moduli matching the 2- and 3-prime CRT ring shape of LaBRADOR; exact concrete parameter choices
and theorem locators in [BeullensSeiler2023] and [LyubashevskySeiler2018] were not verified
against the paper texts locally.

## Main definitions

* `Cslib.Crypto.Protocols.Labrador.ChallengeC193114`: finite pure-`ℓ₁` `T = 59` challenge set
  `C(19, 31, 14)`.

## Main results

* `Cslib.Crypto.Protocols.Labrador.challengeC19_31_14_card`: exact cardinality
  `C(64, 31) * C(33, 14) * 2^45 > 2^135`.
* `Cslib.Crypto.Protocols.Labrador.challengeC19_31_14_norms`: `‖c‖₁ = 59`, `‖c‖₂² = 87`,
  `‖c‖_∞ ≤ 2`.
* `Cslib.Crypto.Protocols.Labrador.negacyclicMul_linf_le_of_challenge`,
  `negacyclicMul_l2_le_of_challenge`: `ℓ_∞` and `ℓ₂` operator-norm bounds (`59`).
* `Cslib.Crypto.Protocols.Labrador.challengeC19_31_14_diff_isUnit`: difference invertibility in
  `lab62Q` and `lab93Q`.
* `Cslib.Crypto.Protocols.Labrador.crt_idempotent_exclusion_of_dvd`,
  `lab62_idempotent_exclusion`, `lab93_idempotent_exclusion`: `{0, 1}` idempotent exclusion.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
* [V. Lyubashevsky and G. Seiler, *Short, Invertible Elements in Partially Splitting Cyclotomic
  Rings and Applications to Lattice-Based Zero-Knowledge Proofs*][LyubashevskySeiler2018],
  EUROCRYPT 2018 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib
open scoped BigOperators

section ChallengeSet

private def challengeSet : Set (Fin 64 → ℤ) :=
  {c | (∀ i, c i ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) ∧
    (Finset.univ.filter fun i => c i = 0).card = 19 ∧
    (Finset.univ.filter fun i => |c i| = 1).card = 31 ∧
    (Finset.univ.filter fun i => |c i| = 2).card = 14}

private theorem challengeSet_finite : challengeSet.Finite :=
  Set.finite_coe_iff.mp <| Finite.of_injective
    (fun c : challengeSet => (fun i => ⟨c.val i, c.prop.1 i⟩ :
      Fin 64 → ({-2, -1, 0, 1, 2} : Finset ℤ)))
    fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

/-- The pure-`ℓ₁` `T = 59` challenge set `C(19, 31, 14)` inside `Fin 64 → ℤ`:
vectors with 19 zeros, 31 entries in `{-1, 1}`, and 14 entries in `{-2, 2}`. -/
noncomputable def ChallengeC193114 : Finset (Fin 64 → ℤ) :=
  challengeSet_finite.toFinset

/-- Characterization of membership in `ChallengeC193114`. -/
theorem mem_challengeC19_31_14_iff (c : Fin 64 → ℤ) :
    c ∈ ChallengeC193114 ↔
      (∀ i, c i ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) ∧
      (Finset.univ.filter fun i => c i = 0).card = 19 ∧
      (Finset.univ.filter fun i => |c i| = 1).card = 31 ∧
      (Finset.univ.filter fun i => |c i| = 2).card = 14 :=
  Set.Finite.mem_toFinset challengeSet_finite

private abbrev ChallengeCode : Type :=
  Σ S₁ : (Finset.univ : Finset (Fin 64)).powersetCard 31,
    Σ S₂ : (Finset.univ \ S₁.val).powersetCard 14,
      (S₁.val ∪ S₂.val).powerset

private def challengeDecode (x : ChallengeCode) : Fin 64 → ℤ := fun i =>
  if i ∈ x.1.val then if i ∈ x.2.2.val then 1 else -1
  else if i ∈ x.2.1.val then if i ∈ x.2.2.val then 2 else -2
  else 0

private theorem challengeDecode_filters (x : ChallengeCode) :
    (Finset.univ.filter fun i => |challengeDecode x i| = 1) = x.1.val ∧
    (Finset.univ.filter fun i => |challengeDecode x i| = 2) = x.2.1.val ∧
    (Finset.univ.filter fun i => 0 < challengeDecode x i) = x.2.2.val := by
  rcases x with ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩, ⟨P, hP⟩⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 =>
    (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hS₂).1 hi2)).2 hi1
  have hPsub : P ⊆ S₁ ∪ S₂ := Finset.mem_powerset.mp hP
  refine ⟨Finset.ext fun i => ?_, Finset.ext fun i => ?_, Finset.ext fun i => ?_⟩ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, challengeDecode]
  · by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> by_cases hp : i ∈ P <;>
      simp only [h1, h2, hp, ↓reduceIte] <;> decide
  · by_cases h1 : i ∈ S₁
    · have h2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj h1
      by_cases hp : i ∈ P <;> simp only [h1, h2, hp, ↓reduceIte] <;> decide
    · by_cases h2 : i ∈ S₂ <;> by_cases hp : i ∈ P <;>
        simp only [h1, h2, hp, ↓reduceIte] <;> decide
  · by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> by_cases hp : i ∈ P
    all_goals simp only [h1, h2, hp, ↓reduceIte]
    all_goals first
      | decide
      | exact absurd (Finset.mem_union.mp (hPsub hp)) (by simp [h1, h2])

private theorem challengeDecode_mem (x : ChallengeCode) :
    challengeDecode x ∈ ChallengeC193114 := by
  obtain ⟨hf1, hf2, _⟩ := challengeDecode_filters x
  rcases x with ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩, ⟨P, _⟩⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 =>
    (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hS₂).1 hi2)).2 hi1
  have hf0 : (Finset.univ.filter fun i =>
      challengeDecode ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩, ⟨P, ‹_›⟩⟩ i = 0) = Finset.univ \ (S₁ ∪ S₂) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, Finset.mem_union,
      true_and, not_or, challengeDecode]
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> by_cases hp : i ∈ P <;>
      simp only [h1, h2, hp, ↓reduceIte] <;> decide
  rw [mem_challengeC19_31_14_iff]
  refine ⟨fun i => ?_, ?_, by rw [hf1, (Finset.mem_powersetCard.mp hS₁).2],
    by rw [hf2, (Finset.mem_powersetCard.mp hS₂).2]⟩
  · dsimp only [challengeDecode]
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> by_cases hp : i ∈ P <;>
      simp only [h1, h2, hp, ↓reduceIte] <;> decide
  · rw [hf0, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.mp hS₁).2,
      (Finset.mem_powersetCard.mp hS₂).2]

private theorem challengeCode_ext {x y : ChallengeCode}
    (h1 : x.1.val = y.1.val) (h2 : x.2.1.val = y.2.1.val) (hP : x.2.2.val = y.2.2.val) :
    x = y := by
  rcases x with ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩, ⟨P, hP'⟩⟩
  rcases y with ⟨⟨S₁', hS₁'⟩, ⟨S₂', hS₂'⟩, ⟨P', hP''⟩⟩
  dsimp only at h1 h2 hP
  subst h1
  subst h2
  subst hP
  rfl

private noncomputable def challengeEquivCode :
    {c : Fin 64 → ℤ // c ∈ ChallengeC193114} ≃ ChallengeCode where
  toFun c :=
    let hc := (mem_challengeC19_31_14_iff c.val).mp c.prop
    let S₁ : Finset (Fin 64) := Finset.univ.filter fun i => |c.val i| = 1
    let S₂ : Finset (Fin 64) := Finset.univ.filter fun i => |c.val i| = 2
    let P : Finset (Fin 64) := Finset.univ.filter fun i => 0 < c.val i
    ⟨⟨S₁, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc.2.2.1⟩⟩,
     ⟨S₂, Finset.mem_powersetCard.mpr
       ⟨fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h1 => by
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hi
          omega⟩,
        hc.2.2.2⟩⟩,
     ⟨P, Finset.mem_powerset.mpr fun i hi => by
        simp only [P, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi ⊢
        have hci := hc.1 i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hci
        rcases hci with h | h | h | h | h <;> rw [h] at hi ⊢ <;>
          first | decide | exact absurd hi (by decide)⟩⟩
  invFun x := ⟨challengeDecode x, challengeDecode_mem x⟩
  left_inv c := by
    apply Subtype.ext
    ext i
    have hci := ((mem_challengeC19_31_14_iff c.val).mp c.prop).1 i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hci
    simp only [challengeDecode, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hci with h | h | h | h | h <;> rw [h] <;> decide
  right_inv x :=
    let ⟨hf1, hf2, hfP⟩ := challengeDecode_filters x
    challengeCode_ext hf1 hf2 hfP

/-- Exact cardinality of `ChallengeC193114` (`> 2^135`, proved combinatorially without
`native_decide`, step toward #640 / [BeullensSeiler2023], locator not verified). -/
theorem challengeC19_31_14_card :
    ChallengeC193114.card = 51196699025941805241384822681211659878400 ∧
    2 ^ 135 < ChallengeC193114.card := by
  have hcard_eq : ChallengeC193114.card = Nat.choose 64 31 * Nat.choose 33 14 * 2 ^ 45 := by
    rw [← Fintype.card_coe ChallengeC193114, Fintype.card_congr challengeEquivCode,
      Fintype.card_sigma]
    have hinner (S₁ : (Finset.univ : Finset (Fin 64)).powersetCard 31) :
        Fintype.card (Σ S₂ : (Finset.univ \ S₁.val).powersetCard 14,
          (S₁.val ∪ S₂.val).powerset) = Nat.choose 33 14 * 2 ^ 45 := by
      rw [Fintype.card_sigma]
      have hpow (S₂ : (Finset.univ \ S₁.val).powersetCard 14) :
          Fintype.card (S₁.val ∪ S₂.val).powerset = 2 ^ 45 := by
        have hdisj : Disjoint S₁.val S₂.val := Finset.disjoint_left.mpr fun i hi1 hi2 =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp S₂.prop).1 hi2)).2 hi1
        rw [Fintype.card_coe, Finset.card_powerset, Finset.card_union_of_disjoint hdisj,
          (Finset.mem_powersetCard.mp S₁.prop).2, (Finset.mem_powersetCard.mp S₂.prop).2]
      simp only [hpow, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe,
        Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Fintype.card_fin,
        (Finset.mem_powersetCard.mp S₁.prop).2]
    have houter : Fintype.card ((Finset.univ : Finset (Fin 64)).powersetCard 31) =
        Nat.choose 64 31 := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    simp only [hinner, Finset.sum_const, Finset.card_univ, houter, smul_eq_mul, mul_assoc]
  have hchoose (n k v : ℕ) (hv : Nat.descFactorial n k = Nat.factorial k * v) :
      Nat.choose n k = v :=
    (Nat.mul_left_cancel (Nat.factorial_pos k)
      (hv.symm.trans (Nat.descFactorial_eq_factorial_mul_choose n k))).symm
  rw [hcard_eq, hchoose 64 31 1777090076065542336 (by decide),
    hchoose 33 14 818809200 (by decide)]
  constructor <;> norm_num

private theorem challenge_sum_abs_eq {c : Fin 64 → ℤ} (hc : c ∈ ChallengeC193114) (g : ℤ → ℤ) :
    (∑ i : Fin 64, g |c i|) = 19 * g 0 + 31 * g 1 + 14 * g 2 := by
  obtain ⟨hvals, h0c, h1c, h2c⟩ := (mem_challengeC19_31_14_iff c).mp hc
  let S0 := Finset.univ.filter fun i : Fin 64 => c i = 0
  let S1 := Finset.univ.filter fun i : Fin 64 => |c i| = 1
  let S2 := Finset.univ.filter fun i : Fin 64 => |c i| = 2
  have huniv : Finset.univ = S0 ∪ S1 ∪ S2 := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S0, S1, S2, true_iff]
    have hci := hvals i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hci
    rcases hci with h | h | h | h | h <;> rw [h] <;> decide
  have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun i h0 h1 => by
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0, abs_zero] at h1
    cases h1
  have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun i h01 h2 => by
    simp only [Finset.mem_union, S0, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2
    rcases h01 with h | h
    · rw [h, abs_zero] at h2
      cases h2
    · rw [h] at h2
      cases h2
  rw [huniv, Finset.sum_union hd012, Finset.sum_union hd01]
  have hs0 : ∑ i ∈ S0, g |c i| = 19 * g 0 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, abs_zero],
      Finset.sum_const, nsmul_eq_mul, h0c, Nat.cast_ofNat]
  have hs1 : ∑ i ∈ S1, g |c i| = 31 * g 1 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
      Finset.sum_const, nsmul_eq_mul, h1c, Nat.cast_ofNat]
  have hs2 : ∑ i ∈ S2, g |c i| = 14 * g 2 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
      Finset.sum_const, nsmul_eq_mul, h2c, Nat.cast_ofNat]
  rw [hs0, hs1, hs2]

/-- Every `c ∈ ChallengeC193114` has `‖c‖₁ = 59`, `‖c‖₂² = 87`, and `‖c‖_∞ ≤ 2`. -/
theorem challengeC19_31_14_norms {c : Fin 64 → ℤ} (hc : c ∈ ChallengeC193114) :
    (∑ i : Fin 64, |c i|) = 59 ∧
    (∑ i : Fin 64, c i ^ 2) = 87 ∧
    (∀ i : Fin 64, |c i| ≤ 2) := by
  refine ⟨(challenge_sum_abs_eq hc id).trans (by decide), ?_, fun i => ?_⟩
  · simp_rw [← sq_abs (c _)]
    exact (challenge_sum_abs_eq hc fun x => x ^ 2).trans (by decide)
  · have hci := ((mem_challengeC19_31_14_iff c).mp hc).1 i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hci
    rcases hci with h | h | h | h | h <;> rw [h] <;> decide

/-- `ℓ_∞` operator-norm bound for `ChallengeC193114`: `‖negacyclicMul c s‖_∞ ≤ 59 * ‖s‖_∞`. -/
theorem negacyclicMul_linf_le_of_challenge {c s : Fin 64 → ℤ} (hc : c ∈ ChallengeC193114)
    {B : ℕ} (hs : ∀ i : Fin 64, |s i| ≤ B) (i : Fin 64) :
    |negacyclicMul c s i| ≤ 59 * B := by
  have h1 := Cslib.abs_negacyclicMul_le_sum_abs_mul (a := c) (b := s) hs i
  rw [(challengeC19_31_14_norms hc).1] at h1
  exact h1

/-- `ℓ₂` operator-norm bound for `ChallengeC193114`:
`‖negacyclicMul c s‖₂ ≤ 59 * ‖s‖₂` and `∑ i, (negacyclicMul c s i)^2 ≤ 59^2 * ∑ j, s j ^ 2`. -/
theorem negacyclicMul_l2_le_of_challenge {c s : Fin 64 → ℤ} (hc : c ∈ ChallengeC193114) :
    ‖WithLp.toLp 2 (fun i => ((negacyclicMul c s i : ℤ) : ℝ))‖ ≤
      59 * ‖WithLp.toLp 2 (fun j => (s j : ℝ))‖ ∧
    (∑ i : Fin 64, negacyclicMul c s i ^ 2) ≤ 59 ^ 2 * ∑ j : Fin 64, s j ^ 2 := by
  have hsqZ : (∑ i : Fin 64, negacyclicMul c s i ^ 2) ≤ 59 ^ 2 * ∑ j : Fin 64, s j ^ 2 := by
    simpa only [(challengeC19_31_14_norms hc).1] using Cslib.sum_sq_negacyclicMul_le c s
  refine ⟨?_, hsqZ⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)),
    mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact_mod_cast hsqZ

/-- Any nonzero difference `c₁ - c₂` of two challenges in `ChallengeC193114` is a unit in both
`Negacyclic (ZMod lab62Q) 64` and `Negacyclic (ZMod lab93Q) 64`. -/
theorem challengeC19_31_14_diff_isUnit {c₁ c₂ : Fin 64 → ℤ}
    (hc₁ : c₁ ∈ ChallengeC193114) (hc₂ : c₂ ∈ ChallengeC193114) (hne : c₁ ≠ c₂) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ (c₁ - c₂)) : Negacyclic (ZMod lab62Q) 64) ∧
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ (c₁ - c₂)) : Negacyclic (ZMod lab93Q) 64) := by
  have hbd : ∀ i : Fin 64, |(c₁ - c₂) i| ≤ ((4 : ℕ) : ℤ) := fun i => by
    rw [Pi.sub_apply, Nat.cast_ofNat]
    exact (abs_sub (c₁ i) (c₂ i)).trans
      (by linarith [(challengeC19_31_14_norms hc₁).2.2 i, (challengeC19_31_14_norms hc₂).2.2 i])
  exact ⟨ls18_isUnit_lab62 (by decide) (sub_ne_zero.mpr hne) hbd,
    ls18_isUnit_lab93 (by decide) (sub_ne_zero.mpr hne) hbd⟩

end ChallengeSet

section CrtIdempotentExclusion

/-- **CRT-Idempotent Exclusion**: if distinct primes `p₁ ≠ p₂` satisfy `p₁ * p₂ ∣ M` and `x : ℤ`
satisfies `((x * (x - 1) : ℤ) : ZMod M) = 0` with `|x| < min p₁ p₂`, then `x = 0 ∨ x = 1`.
(Both two distinct primes and the strict bound `< min p₁ p₂` are sharp: `x = 1 - p` satisfies
`x(x - 1) ≡ 0 (mod p)` with `|x| < p`, and `x = -2` satisfies `x(x - 1) ≡ 0 (mod 2 * 3)` with
`|x| = min 2 3`.) -/
theorem crt_idempotent_exclusion_of_dvd {p₁ p₂ M : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (hdvd : p₁ * p₂ ∣ M) {x : ℤ}
    (hx : ((x * (x - 1) : ℤ) : ZMod M) = 0)
    (hbd : |x| < min (p₁ : ℤ) (p₂ : ℤ)) : x = 0 ∨ x = 1 := by
  have hM : (M : ℤ) ∣ x * (x - 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  have hd12 : ((p₁ * p₂ : ℕ) : ℤ) ∣ x * (x - 1) := dvd_trans (Int.ofNat_dvd.mpr hdvd) hM
  have hd1 : (p₁ : ℤ) ∣ x * (x - 1) :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_right p₁ p₂)) hd12
  have hd2 : (p₂ : ℤ) ∣ x * (x - 1) :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left p₂ p₁)) hd12
  have hp1Z : Prime (p₁ : ℤ) := Nat.prime_iff_prime_int.mp hp₁
  have hp2Z : Prime (p₂ : ℤ) := Nat.prime_iff_prime_int.mp hp₂
  rcases hp1Z.dvd_or_dvd hd1 with h1 | h1'
  · exact Or.inl (Int.eq_zero_of_abs_lt_dvd h1 (lt_of_lt_of_le hbd (min_le_left _ _)))
  · rcases hp2Z.dvd_or_dvd hd2 with h2 | h2'
    · exact Or.inl (Int.eq_zero_of_abs_lt_dvd h2 (lt_of_lt_of_le hbd (min_le_right _ _)))
    · right
      have hcop : IsCoprime (p₁ : ℤ) (p₂ : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr ((Nat.coprime_primes hp₁ hp₂).mpr hne)
      have hmul : (p₁ : ℤ) * p₂ ∣ x - 1 := hcop.mul_dvd h1' h2'
      have hp1_ge2 : (2 : ℤ) ≤ p₁ := by exact_mod_cast hp₁.two_le
      have hp2_ge2 : (2 : ℤ) ≤ p₂ := by exact_mod_cast hp₂.two_le
      have hxm1_lt : |x - 1| < (p₁ : ℤ) * p₂ := by
        have htri : |x - 1| ≤ |x| + 1 := abs_sub x 1
        have hx1 : |x| < p₁ := lt_of_lt_of_le hbd (min_le_left _ _)
        nlinarith
      exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hmul hxm1_lt)

/-- CRT-idempotent exclusion specialized to `lab62Q = labQ1 * labQ2` (`|x| < labQ2`). -/
theorem lab62_idempotent_exclusion {x : ℤ}
    (hx : ((x * (x - 1) : ℤ) : ZMod lab62Q) = 0) (hbd : |x| < labQ2) :
    x = 0 ∨ x = 1 :=
  crt_idempotent_exclusion_of_dvd labQ1_prime labQ2_prime (by unfold labQ1 labQ2; decide)
    dvd_rfl hx (lt_min (lt_trans hbd (by unfold labQ1 labQ2; decide)) hbd)

/-- CRT-idempotent exclusion specialized to `lab93Q = labQ1 * labQ2 * labQ3` (`|x| < labQ2`). -/
theorem lab93_idempotent_exclusion {x : ℤ}
    (hx : ((x * (x - 1) : ℤ) : ZMod lab93Q) = 0) (hbd : |x| < labQ2) :
    x = 0 ∨ x = 1 :=
  crt_idempotent_exclusion_of_dvd labQ1_prime labQ2_prime (by unfold labQ1 labQ2; decide)
    (dvd_mul_right lab62Q labQ3) hx (lt_min (lt_trans hbd (by unfold labQ1 labQ2; decide)) hbd)

-- Sharpness witnesses for `crt_idempotent_exclusion_of_dvd` (single-prime and `|x| = min p₁ p₂`
-- counterexamples) plus non-vacuity of `ChallengeC193114`.
private example :
    (((-4) * (-4 - 1) : ℤ) : ZMod 5) = 0 ∧ |(-4 : ℤ)| < 5 ∧
    (((-2) * (-2 - 1) : ℤ) : ZMod (2 * 3)) = 0 ∧ |(-2 : ℤ)| = min (2 : ℤ) 3 := by
  decide

end CrtIdempotentExclusion

end Cslib.Crypto.Protocols.Labrador
