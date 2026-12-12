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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pure-`ℓ₁` `T = 59` Challenge Set `C(19, 31, 14)`

Constructs the finite LaBRADOR-style challenge set `challengeC19_31_14 ⊆ Fin 64 → ℤ` (19 zeros,
31 entries in `{±1}`, 14 entries in `{±2}`), proves its exact cardinality
`51196699025941805241384822681211659878400 > 2^135` combinatorially (without `native_decide`),
derives `‖c‖₁ = 59`, `‖c‖₂² = 87`, `‖c‖_∞ ≤ 2`, the `ℓ₂` operator-norm bound `59` (via
`Cslib.sum_sq_negacyclicMul_le`), and difference invertibility in the example CRT rings `lab62Q`
and `lab93Q` via `RingLs18`.

**Source note:** `labQ1..3`, `lab62Q`, and `lab93Q` are example 31-bit `q ≡ 9 (mod 16)` splitting
moduli matching the 2- and 3-prime CRT ring shape of LaBRADOR; exact concrete parameter choices
and theorem locators in [BeullensSeiler2023] and [LyubashevskySeiler2018] were not verified
against the paper texts locally.

## Main definitions

* `Cslib.Crypto.Protocols.Labrador.challengeC19_31_14`: finite pure-`ℓ₁` `T = 59` challenge set
  `C(19, 31, 14)`.

## Main results

* `Cslib.Crypto.Protocols.Labrador.challengeC19_31_14_card`: exact cardinality
  `C(64, 31) * C(33, 14) * 2^45 > 2^135`.
* `Cslib.Crypto.Protocols.Labrador.challengeC19_31_14_norms`: `‖c‖₁ = 59`, `‖c‖₂² = 87`,
  `‖c‖_∞ ≤ 2`.
* `Cslib.Crypto.Protocols.Labrador.negacyclicMul_l2_le_of_challenge`: `ℓ₂` operator-norm bound
  (`59`) for negacyclic multiplication by `c ∈ challengeC19_31_14`.
* `Cslib.Crypto.Protocols.Labrador.challengeC19_31_14_diff_isUnit`: difference invertibility in
  the example CRT moduli `lab62Q` and `lab93Q`.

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
noncomputable def challengeC19_31_14 : Finset (Fin 64 → ℤ) :=
  challengeSet_finite.toFinset

/-- Characterization of membership in `challengeC19_31_14`. -/
theorem mem_challengeC19_31_14_iff (c : Fin 64 → ℤ) :
    c ∈ challengeC19_31_14 ↔
      (∀ i, c i ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) ∧
      (Finset.univ.filter fun i => c i = 0).card = 19 ∧
      (Finset.univ.filter fun i => |c i| = 1).card = 31 ∧
      (Finset.univ.filter fun i => |c i| = 2).card = 14 :=
  Set.Finite.mem_toFinset challengeSet_finite

private def challengeDecode (S₁ S₂ P : Finset (Fin 64)) (i : Fin 64) : ℤ :=
  if i ∈ S₁ then if i ∈ P then 1 else -1
  else if i ∈ S₂ then if i ∈ P then 2 else -2
  else 0

private theorem challengeDecode_spec {S₁ S₂ P : Finset (Fin 64)}
    (hd : Disjoint S₁ S₂) (hP : P ⊆ S₁ ∪ S₂) (i : Fin 64) :
    challengeDecode S₁ S₂ P i ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) ∧
    (challengeDecode S₁ S₂ P i = 0 ↔ i ∉ S₁ ∪ S₂) ∧
    (|challengeDecode S₁ S₂ P i| = 1 ↔ i ∈ S₁) ∧
    (|challengeDecode S₁ S₂ P i| = 2 ↔ i ∈ S₂) ∧
    (0 < challengeDecode S₁ S₂ P i ↔ i ∈ P) := by
  dsimp only [challengeDecode]
  by_cases h1 : i ∈ S₁
  · have h2 : i ∉ S₂ := Finset.disjoint_left.mp hd h1
    by_cases hp : i ∈ P <;> simp [h1, h2, hp]
  · by_cases h2 : i ∈ S₂
    · by_cases hp : i ∈ P <;> simp [h1, h2, hp]
    · have hp : i ∉ P := fun h => (by simp [h1, h2] : i ∉ S₁ ∪ S₂) (hP h)
      simp [h1, h2, hp]

/-- Exact cardinality of `challengeC19_31_14` (`> 2^135`, proved combinatorially without
`native_decide`, after [BeullensSeiler2023], locator not verified). -/
theorem challengeC19_31_14_card :
    challengeC19_31_14.card = 51196699025941805241384822681211659878400 ∧
    2 ^ 135 < challengeC19_31_14.card := by
  let codes (U : Finset (Fin 64)) :=
    ((U.powersetCard 31).sigma fun S₁ => (U \ S₁).powersetCard 14).sigma fun p =>
      (p.1 ∪ p.2).powerset
  let dec : (Σ _ : (Σ _ : Finset (Fin 64), Finset (Fin 64)), Finset (Fin 64)) → Fin 64 → ℤ
    | ⟨⟨S₁, S₂⟩, P⟩ => challengeDecode S₁ S₂ P
  have hdisj {U S₁ S₂ : Finset (Fin 64)} (h2 : S₂ ⊆ U \ S₁) : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun _ h1 h2m => (Finset.mem_sdiff.mp (h2 h2m)).2 h1
  have hEq : challengeC19_31_14 = (codes Finset.univ).image dec := by
    ext c
    simp only [codes, mem_challengeC19_31_14_iff, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_powersetCard, Finset.mem_powerset]
    constructor
    · rintro ⟨hvals, _, h1c, h2c⟩
      refine ⟨⟨⟨Finset.univ.filter (|c ·| = 1), Finset.univ.filter (|c ·| = 2)⟩,
        Finset.univ.filter (0 < c ·)⟩, ⟨⟨⟨Finset.subset_univ _, h1c⟩,
          fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h1 => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 hi
            omega⟩, h2c⟩, fun i hi => ?_⟩, funext fun i => ?_⟩
      · have hci := hvals i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hci
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hci with h | h | h | h | h <;> rw [h] at hi ⊢ <;>
          first | decide | exact absurd hi (by decide)
      · have hci := hvals i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hci
        simp only [dec, challengeDecode, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hci with h | h | h | h | h <;> rw [h] <;> decide
    · rintro ⟨⟨⟨S₁, S₂⟩, P⟩, ⟨⟨⟨_, h1c⟩, hS₂s, h2c⟩, hP⟩, rfl⟩
      have hd := hdisj hS₂s
      have hsp (i : Fin 64) := challengeDecode_spec hd hP i
      refine ⟨fun i => (hsp i).1, ?_, ?_, ?_⟩
      · rw [show (Finset.univ.filter fun i => dec ⟨⟨S₁, S₂⟩, P⟩ i = 0) =
              Finset.univ \ (S₁ ∪ S₂) from Finset.ext fun i => by simpa [dec] using (hsp i).2.1,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint hd, h1c, h2c]
      · rw [show (Finset.univ.filter fun i => |dec ⟨⟨S₁, S₂⟩, P⟩ i| = 1) = S₁ from
            Finset.ext fun i => by simpa [dec] using (hsp i).2.2.1, h1c]
      · rw [show (Finset.univ.filter fun i => |dec ⟨⟨S₁, S₂⟩, P⟩ i| = 2) = S₂ from
            Finset.ext fun i => by simpa [dec] using (hsp i).2.2.2.1, h2c]
  have hcard_of (U : Finset (Fin 64)) (hU : U.card = 64) :
      ((codes U).image dec).card = Nat.choose 64 31 * Nat.choose 33 14 * 2 ^ 45 := by
    rw [Finset.card_image_of_injOn fun ⟨⟨S₁, S₂⟩, P⟩ hx ⟨⟨S₁', S₂'⟩, P'⟩ hy heq => by
      simp only [codes, Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.mem_powerset] at hx hy
      have ha (i : Fin 64) := challengeDecode_spec (hdisj hx.1.2.1) hx.2 i
      have hb (i : Fin 64) := challengeDecode_spec (hdisj hy.1.2.1) hy.2 i
      have h1 : S₁ = S₁' := Finset.ext fun i => by
        rw [← (ha i).2.2.1, ← (hb i).2.2.1, show challengeDecode S₁ S₂ P i =
          challengeDecode S₁' S₂' P' i from congrFun heq i]
      have h2 : S₂ = S₂' := Finset.ext fun i => by
        rw [← (ha i).2.2.2.1, ← (hb i).2.2.2.1, show challengeDecode S₁ S₂ P i =
          challengeDecode S₁' S₂' P' i from congrFun heq i]
      have hP : P = P' := Finset.ext fun i => by
        rw [← (ha i).2.2.2.2, ← (hb i).2.2.2.2, show challengeDecode S₁ S₂ P i =
          challengeDecode S₁' S₂' P' i from congrFun heq i]
      simp only [h1, h2, hP]]
    simp only [codes, Finset.card_sigma]
    have hpow (p : Σ _ : Finset (Fin 64), Finset (Fin 64))
        (hp : p ∈ (U.powersetCard 31).sigma fun S₁ => (U \ S₁).powersetCard 14) :
        (p.1 ∪ p.2).powerset.card = 2 ^ 45 := by
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      rw [Finset.card_powerset, Finset.card_union_of_disjoint (hdisj hp.2.1), hp.1.2, hp.2.2]
    rw [Finset.sum_congr rfl hpow, Finset.sum_const, smul_eq_mul, Finset.card_sigma,
      Finset.sum_congr rfl fun S₁ hS₁ => by
        rw [Finset.card_powersetCard, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.mem_powersetCard.mp hS₁).1, hU,
          (Finset.mem_powersetCard.mp hS₁).2],
      Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hU]
  have hchoose (n k v : ℕ) (hv : Nat.descFactorial n k = Nat.factorial k * v) :
      Nat.choose n k = v :=
    (Nat.mul_left_cancel (Nat.factorial_pos k)
      (hv.symm.trans (Nat.descFactorial_eq_factorial_mul_choose n k))).symm
  rw [hEq, hcard_of Finset.univ (by simp), hchoose 64 31 1777090076065542336 (by decide),
    hchoose 33 14 818809200 (by decide)]
  constructor <;> norm_num

private theorem challenge_sum_abs_eq {c : Fin 64 → ℤ} (hc : c ∈ challengeC19_31_14) (g : ℤ → ℤ) :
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

/-- Every `c ∈ challengeC19_31_14` has `‖c‖₁ = 59`, `‖c‖₂² = 87`, and `‖c‖_∞ ≤ 2`. -/
theorem challengeC19_31_14_norms {c : Fin 64 → ℤ} (hc : c ∈ challengeC19_31_14) :
    (∑ i : Fin 64, |c i|) = 59 ∧
    (∑ i : Fin 64, c i ^ 2) = 87 ∧
    (∀ i : Fin 64, |c i| ≤ 2) := by
  refine ⟨(challenge_sum_abs_eq hc id).trans (by decide), ?_, fun i => ?_⟩
  · simp_rw [← sq_abs (c _)]
    exact (challenge_sum_abs_eq hc fun x => x ^ 2).trans (by decide)
  · have hci := ((mem_challengeC19_31_14_iff c).mp hc).1 i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hci
    rcases hci with h | h | h | h | h <;> rw [h] <;> decide

/-- `ℓ₂` operator-norm bound for `challengeC19_31_14`:
`‖negacyclicMul c s‖₂ ≤ 59 * ‖s‖₂` and `∑ i, (negacyclicMul c s i)^2 ≤ 59^2 * ∑ j, s j ^ 2`. -/
theorem negacyclicMul_l2_le_of_challenge {c s : Fin 64 → ℤ} (hc : c ∈ challengeC19_31_14) :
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

/-- Any nonzero difference `c₁ - c₂` of two challenges in `challengeC19_31_14` is a unit in both
`Negacyclic (ZMod lab62Q) 64` and `Negacyclic (ZMod lab93Q) 64`. -/
theorem challengeC19_31_14_diff_isUnit {c₁ c₂ : Fin 64 → ℤ}
    (hc₁ : c₁ ∈ challengeC19_31_14) (hc₂ : c₂ ∈ challengeC19_31_14) (hne : c₁ ≠ c₂) :
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ (c₁ - c₂)) : Negacyclic (ZMod lab62Q) 64) ∧
    IsUnit (Negacyclic.ofCoeffs (Int.cast ∘ (c₁ - c₂)) : Negacyclic (ZMod lab93Q) 64) := by
  have hbd : ∀ i : Fin 64, |(c₁ - c₂) i| ≤ ((4 : ℕ) : ℤ) := fun i => by
    rw [Pi.sub_apply, Nat.cast_ofNat]
    exact (abs_sub (c₁ i) (c₂ i)).trans
      (by linarith [(challengeC19_31_14_norms hc₁).2.2 i, (challengeC19_31_14_norms hc₂).2.2 i])
  exact ⟨ls18_isUnit_lab62 (by decide) (sub_ne_zero.mpr hne) hbd,
    ls18_isUnit_lab93 (by decide) (sub_ne_zero.mpr hne) hbd⟩

end ChallengeSet

end Cslib.Crypto.Protocols.Labrador
