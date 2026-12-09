/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Frobenius Divisibility, Schur Center Transfer, Wielandt Nilpotency, and Burnside Basis

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of four pillars of finite and infinite group theory:

1. **Frobenius's solution-count divisibility theorem (`frobenius_dvd_card_pow_eq_one`,
   `isCyclic_iff_forall_dvd_card_pow_eq_one_le`, `IsCyclic.card_pow_eq_one_eq_of_dvd`):**
   Character-free proof of `n ∣ #{g ∈ G : g ^ n = 1}` for every finite group `G` and `n ∣ |G|`
   (Frobenius 1895; Isaacs–Robinson 1992), together with the cyclic-group characterization and
   exact solution count for cyclic groups.
2. **Schur's commutator exponent and Dietzmann–Schur cardinality bound
   (`schur_commutator_pow_eq_one`, `schur_finite_and_card_commutator_le`):**
   Building directly on Mathlib's `MonoidHom.transferCenterPow` for arbitrary (finite or infinite)
   groups `G` with `[Finite (G ⧸ Subgroup.center G)]`, proves `d ^ m = 1` for every `d ∈ ⁅⊤, ⊤⁆`
   and the explicit quadratic-exponent lexicographic-word bound
   `Nat.card ⁅⊤, ⊤⁆ ≤ m ^ (m * (m - 1))` (Schur 1904; Dietzmann 1937), strengthening Mathlib's
   cubic-exponent `Schreier` bound.
3. **Frattini non-generator corollary and Wielandt's Frattini nilpotency criterion
   (`frattini_closure_union_eq_top_iff`, `wielandt_isNilpotent_iff_commutator_le_frattini`):**
   Building directly on Mathlib's `frattini` (`Mathlib.GroupTheory.Frattini`), gives the
   set-union form of Frattini's non-generator theorem over `[IsCoatomic (Subgroup G)]` and proves
   Wielandt's criterion `Group.IsNilpotent G ↔ ⁅⊤, ⊤⁆ ≤ frattini G` (Wielandt 1936), complementing
   Mathlib's `Group.isNilpotent_of_finite_tfae` and `Sylow.normalizer_sup_eq_top`.
4. **Burnside's `p`-group basis theorem and Hall–Burnside automorphism divisibility
   (`burnsideRank`, `frattiniQuotAutHom`, `frattiniQuotAutHom_apply`,
   `frattiniQuotAutHom_mem_ker_iff`, `frattini_eq_closure_pow_sup_commutator`,
   `frattiniQuot_mul_comm`, `frattiniQuot_pow_eq_one`, `card_frattiniQuot_eq_pow_burnsideRank`,
   `burnsideRank_le`, `exists_finset_closure_eq_top_card_eq_burnsideRank`,
   `card_eq_burnsideRank_of_minimal_generating`, `isCyclic_iff_burnsideRank_le_one`,
   `hall_burnside_card_mulAut_dvd`):**
   Identifies `frattini P = closure ({x ^ p} ∪ ⁅⊤, ⊤⁆)`, proves every minimal generating set has
   exact cardinality `burnsideRank p P`, characterizes cyclic `p`-groups by `d ≤ 1`, and proves
   `IsPGroup p K` and `Nat.card (MulAut P) ∣ p ^ (d * (n - d)) * ∏_{j < d} (p ^ d - p ^ j)`
   (Burnside 1911, 1913; Hall 1933).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.FrobeniusSchurWielandt

open scoped BigOperators commutatorElement

universe u

/-! ### 1. G. Frobenius's (1895) solution-count divisibility theorem (`n ∣ #{g : g^n = 1}`) -/

private theorem pow_eq_of_modEq {G : Type*} [Group G] {g : G} {m a b : ℕ}
    (hgm : g ^ m = 1) (hab : a ≡ b [MOD m]) : g ^ a = g ^ b := by
  rw [Nat.ModEq] at hab
  have h1 : g ^ a = g ^ (a % m) := by
    conv_lhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, hgm, one_pow, one_mul]
  have h2 : g ^ b = g ^ (b % m) := by
    conv_lhs => rw [← Nat.div_add_mod b m, pow_add, pow_mul, hgm, one_pow, one_mul]
  rw [h1, h2, hab]

private theorem exists_mul_modEq_one {a b : ℕ} (hcop : Nat.Coprime a b) :
    ∃ u : ℕ, u * a ≡ 1 [MOD b] := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Nat.coprime_zero_right] at hcop
    exact ⟨1, by simp [hcop]⟩
  · have : NeZero b := ⟨hb.ne'⟩
    refine ⟨((a : ZMod b)⁻¹).val, ?_⟩
    rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit _ (ZMod.isUnit_iff_coprime a b |>.mpr hcop)]

private theorem card_pow_eq_one_gcd {G : Type*} [Group G] [Fintype G] [DecidableEq G] (n : ℕ) :
    (Finset.univ.filter fun g : G => g ^ n = 1).card =
      (Finset.univ.filter fun g : G => g ^ Nat.gcd (Fintype.card G) n = 1).card := by
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hgn
    have h1 : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one hgn
    have h2 : orderOf g ∣ Fintype.card G := orderOf_dvd_card
    exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd h2 h1)
  · intro hgd
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one hgd).trans (Nat.gcd_dvd_right _ _))

private theorem card_zpowers_generators {G : Type*} [Group G] [Fintype G]
    (y : G) [DecidablePred fun y' : G => Subgroup.zpowers y' = Subgroup.zpowers y] :
    (Finset.univ.filter fun y' : G => Subgroup.zpowers y' = Subgroup.zpowers y).card =
      (orderOf y).totient := by
  set m := orderOf y
  have hm_pos : 0 < m := orderOf_pos y
  have hmem_zpow : ∀ y' : G, y' ∈ Subgroup.zpowers y ↔ ∃ k < m, y ^ k = y' := fun y' => by
    constructor
    · intro hy'
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy'
      refine ⟨(j % (m : ℤ)).toNat, ?_, ?_⟩
      · have hlt := Int.emod_lt_of_pos j (by exact_mod_cast hm_pos : (0 : ℤ) < m)
        have hnn := Int.emod_nonneg j (by exact_mod_cast hm_pos.ne' : (m : ℤ) ≠ 0)
        omega
      · rw [← zpow_natCast, Int.toNat_of_nonneg
          (Int.emod_nonneg j (by exact_mod_cast hm_pos.ne' : (m : ℤ) ≠ 0)),
          zpow_mod_orderOf]
    · rintro ⟨k, _, rfl⟩
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers y) k
  have hcop_iff : ∀ k < m,
      Subgroup.zpowers (y ^ k) = Subgroup.zpowers y ↔ Nat.Coprime k m := fun k hk => by
    constructor
    · intro heq
      have hord : orderOf (y ^ k) = m := by
        rw [← Nat.card_zpowers, heq, Nat.card_zpowers]
      rw [orderOf_pow] at hord
      have hdiv : m / Nat.gcd m k = m := hord
      have hg_pos : 0 < Nat.gcd m k := Nat.gcd_pos_of_pos_left k hm_pos
      have hg1 : Nat.gcd m k = 1 := by
        have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left m k)
        rw [hdiv] at hmul
        nlinarith
      exact Nat.coprime_comm.mp hg1
    · intro hcop
      apply le_antisymm
      · rw [Subgroup.zpowers_le]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers y) k
      · obtain ⟨u, hu⟩ := exists_mul_modEq_one hcop
        rw [Subgroup.zpowers_le]
        have hy_eq : (y ^ k) ^ u = y := by
          rw [← pow_mul, mul_comm]
          exact (pow_eq_of_modEq (pow_orderOf_eq_one y) hu).trans (pow_one y)
        have hmem : (y ^ k) ^ u ∈ Subgroup.zpowers (y ^ k) :=
          Subgroup.pow_mem (Subgroup.zpowers (y ^ k)) (Subgroup.mem_zpowers (y ^ k)) u
        rw [hy_eq] at hmem
        exact hmem
  rw [Nat.totient_eq_card_coprime]
  symm
  refine Finset.card_bij (fun k _ => y ^ k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, (hcop_iff k (Finset.mem_range.mp hk.left)).mpr hk.right.symm⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp hk₁).left
    have h2 : k₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).left
    exact (pow_injOn_Iio_orderOf h1 h2 heq)
  · intro y' hy'
    have heq := (Finset.mem_filter.mp hy').right
    have hy'_mem : y' ∈ Subgroup.zpowers y := by rw [← heq]; exact Subgroup.mem_zpowers y'
    obtain ⟨k, hk, rfl⟩ := (hmem_zpow y').mp hy'_mem
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,
      ((hcop_iff k hk).mp heq).symm⟩, rfl⟩

private theorem centralizer_eq_of_zpowers_eq {G : Type*} [Group G] {y₁ y₂ : G}
    (h : Subgroup.zpowers y₁ = Subgroup.zpowers y₂) :
    Subgroup.centralizer ({y₁} : Set G) = Subgroup.centralizer ({y₂} : Set G) := by
  have h1 : ∀ a b : G, Subgroup.zpowers a ≤ Subgroup.zpowers b →
      Subgroup.centralizer ({b} : Set G) ≤ Subgroup.centralizer ({a} : Set G) := fun a b hle => by
    intro z hz
    rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
    have ha : a ∈ Subgroup.zpowers b := hle (Subgroup.mem_zpowers a)
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact (Commute.zpow_left hz.symm j).symm
  exact le_antisymm (h1 y₂ y₁ h.symm.le) (h1 y₁ y₂ h.le)

private theorem card_pow_eq_one_centralizer_conj {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (x y : G) (k : ℕ) :
    (Finset.univ.filter fun z : G => (x * y * x⁻¹) * z = z * (x * y * x⁻¹) ∧ z ^ k = 1).card =
      (Finset.univ.filter fun z : G => y * z = z * y ∧ z ^ k = 1).card := by
  refine Finset.card_bij (fun z _ => x⁻¹ * z * x) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hcomm, hzk⟩ := (Finset.mem_filter.mp hz).right
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · calc y * (x⁻¹ * z * x) = x⁻¹ * ((x * y * x⁻¹) * z) * x := by group
        _ = x⁻¹ * (z * (x * y * x⁻¹)) * x := by rw [hcomm]
        _ = (x⁻¹ * z * x) * y := by group
    · rw [show x⁻¹ * z * x = x⁻¹ * z * (x⁻¹)⁻¹ by group, conj_pow, hzk]; group
  · intro z₁ _ z₂ _ heq
    calc z₁ = x * (x⁻¹ * z₁ * x) * x⁻¹ := by group
      _ = x * (x⁻¹ * z₂ * x) * x⁻¹ := by rw [heq]
      _ = z₂ := by group
  · intro w hw
    obtain ⟨hcomm, hwk⟩ := (Finset.mem_filter.mp hw).right
    refine ⟨x * w * x⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by group⟩
    · calc (x * y * x⁻¹) * (x * w * x⁻¹) = x * (y * w) * x⁻¹ := by group
        _ = x * (w * y) * x⁻¹ := by rw [hcomm]
        _ = (x * w * x⁻¹) * (x * y * x⁻¹) := by group
    · rw [conj_pow, hwk]; group

private theorem card_conj_orbit_mul_centralizer {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (y : G) :
    ((Finset.univ : Finset G).image (fun x => x * y * x⁻¹)).card *
        (Finset.univ.filter fun z : G => y * z = z * y).card = Fintype.card G := by
  have hfib : (Finset.univ : Finset G).card =
      ∑ y' ∈ (Finset.univ : Finset G).image (fun x => x * y * x⁻¹),
        ((Finset.univ : Finset G).filter fun x => x * y * x⁻¹ = y').card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hconst : ∀ y' ∈ (Finset.univ : Finset G).image (fun x => x * y * x⁻¹),
      ((Finset.univ : Finset G).filter fun x => x * y * x⁻¹ = y').card =
        (Finset.univ.filter fun z : G => y * z = z * y).card := by
    intro y' hy'
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy'
    symm
    refine Finset.card_bij (fun z _ => x₀ * z) ?_ ?_ ?_
    · intro z hz
      have hcomm : y * z = z * y := (Finset.mem_filter.mp hz).right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      calc x₀ * z * y * (x₀ * z)⁻¹ = x₀ * (z * y) * z⁻¹ * x₀⁻¹ := by group
        _ = x₀ * (y * z) * z⁻¹ * x₀⁻¹ := by rw [← hcomm]
        _ = x₀ * y * x₀⁻¹ := by group
    · intro z₁ _ z₂ _ heq; exact mul_left_cancel heq
    · intro x hx
      have heq := (Finset.mem_filter.mp hx).right
      refine ⟨x₀⁻¹ * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
      have h1 : x * y = x₀ * y * x₀⁻¹ * x := by rw [← heq]; group
      calc y * (x₀⁻¹ * x) = x₀⁻¹ * (x₀ * y * x₀⁻¹ * x) := by group
        _ = x₀⁻¹ * (x * y) := by rw [← h1]
        _ = (x₀⁻¹ * x) * y := by group
  rw [Finset.card_univ, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hfib
  exact hfib.symm

private theorem frobenius_strong_aux :
    ∀ N : ℕ, ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = N → ∀ n : ℕ, n ∣ N →
        n ∣ (Finset.univ.filter fun g : G => g ^ n = 1).card := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro G _ _ _ hcardG
    have hN_pos : 0 < N := by rw [← hcardG]; exact Fintype.card_pos
    -- Downward strong induction on `N - n`
    suffices hdown : ∀ k n : ℕ, n ∣ N → N - n = k →
        n ∣ (Finset.univ.filter fun g : G => g ^ n = 1).card by
      intro n hn; exact hdown (N - n) n hn rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro n hn hsub
      have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hn hN_pos
      have hn_le : n ≤ N := Nat.le_of_dvd hN_pos hn
      by_cases hEq : n = N
      · subst hEq
        have hall : (Finset.univ.filter fun g : G => g ^ n = 1) = Finset.univ := by
          ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [← hcardG]; exact pow_card_eq_one
        rw [hall, Finset.card_univ, hcardG]
      · have hlt : n < N := lt_of_le_of_ne hn_le hEq
        have hq_gt1 : 1 < N / n := by
          have := Nat.div_mul_cancel hn
          nlinarith
        set p := (N / n).minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd_q : p ∣ N / n := Nat.minFac_dvd _
        have hnp_dvd : n * p ∣ N := by
          obtain ⟨t, ht⟩ := hp_dvd_q
          refine ⟨t, ?_⟩
          have h1 := Nat.mul_div_cancel' hn
          calc N = n * (N / n) := h1.symm
            _ = n * (p * t) := by rw [ht]
            _ = n * p * t := by ring
        have hnp_gt : n < n * p := by nlinarith [hp.two_le]
        have hnp_le : n * p ≤ N := Nat.le_of_dvd hN_pos hnp_dvd
        have hih_np : n * p ∣ (Finset.univ.filter fun g : G => g ^ (n * p) = 1).card :=
          ihk (N - n * p) (by omega) (n * p) hnp_dvd rfl
        have hn_dvd_np : n ∣ (Finset.univ.filter fun g : G => g ^ (n * p) = 1).card :=
          dvd_trans (dvd_mul_right n p) hih_np
        set S := Finset.univ.filter fun g : G => g ^ (n * p) = 1 ∧ g ^ n ≠ 1
        have hsplit : (Finset.univ.filter fun g : G => g ^ (n * p) = 1).card =
            (Finset.univ.filter fun g : G => g ^ n = 1).card + S.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext g
            simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            constructor
            · intro h1
              by_cases h2 : g ^ n = 1
              · exact Or.inl h2
              · exact Or.inr ⟨h1, h2⟩
            · rintro (h2 | ⟨h1, _⟩)
              · rw [pow_mul, h2, one_pow]
              · exact h1
          · rw [Finset.disjoint_left]; intro g h1 h2
            simp only [S, Finset.mem_filter] at h1 h2
            exact h2.right.right h1.right
        suffices hn_dvd_S : n ∣ S.card by
          rw [hsplit] at hn_dvd_np
          exact (Nat.dvd_add_left hn_dvd_S).mp hn_dvd_np
        -- Factor `n = p ^ r * n'` with `¬ p ∣ n'`
        set r := n.factorization p
        have hpr_dvd : p ^ r ∣ n := Nat.ordProj_dvd n p
        set n' := n / p ^ r
        have hn_eq : p ^ r * n' = n := Nat.mul_div_cancel' hpr_dvd
        have hp_not_dvd_n' : ¬ p ∣ n' := by
          intro hdiv
          have h1 : p ^ (r + 1) ∣ n := by
            rw [← hn_eq, pow_succ]
            exact mul_dvd_mul_left (p ^ r) hdiv
          have hle := (hp.pow_dvd_iff_le_factorization hn_pos.ne').mp h1
          omega
        have hcop_r : Nat.Coprime (p ^ r) n' :=
          (hp.coprime_iff_not_dvd.mpr hp_not_dvd_n').pow_left r
        have hcop_r1 : Nat.Coprime (p ^ (r + 1)) n' :=
          (hp.coprime_iff_not_dvd.mpr hp_not_dvd_n').pow_left (r + 1)
        have hnp_eq : p ^ (r + 1) * n' = n * p := by
          rw [pow_succ, ← hn_eq]; ring
        -- Primary decomposition bijection: `S ≃ Σ y ∈ Y, {z : G | y * z = z * y ∧ z ^ n' = 1}`
        set Y := Finset.univ.filter fun y : G => orderOf y = p ^ (r + 1)
        let cPow (y : G) : Finset G := Finset.univ.filter fun z : G => y * z = z * y ∧ z ^ n' = 1
        have hS_card : S.card = ∑ y ∈ Y, (cPow y).card := by
          obtain ⟨u, hu⟩ := exists_mul_modEq_one hcop_r1
          obtain ⟨v, hv⟩ := exists_mul_modEq_one hcop_r1.symm
          have huv_mod : u * p ^ (r + 1) + v * n' ≡ 1 [MOD p ^ (r + 1) * n'] := by
            rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop_r1]
            constructor
            · have h1 : u * p ^ (r + 1) ≡ 0 [MOD p ^ (r + 1)] :=
                Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
              simpa using h1.add hv
            · have h2 : v * n' ≡ 0 [MOD n'] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
              simpa using hu.add h2
          rw [← Finset.card_sigma]
          symm
          refine Finset.card_bij (fun q _ => q.fst * q.snd) ?_ ?_ ?_
          · intro q hq
            rw [Finset.mem_sigma] at hq
            have hy_ord : orderOf q.fst = p ^ (r + 1) := (Finset.mem_filter.mp hq.left).right
            obtain ⟨hcomm_eq, hz_pow⟩ := (Finset.mem_filter.mp hq.right).right
            have hcomm : Commute q.fst q.snd := hcomm_eq
            have hy_pow : q.fst ^ (p ^ (r + 1)) = 1 := by
              rw [← hy_ord]; exact pow_orderOf_eq_one q.fst
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · rw [← hnp_eq, hcomm.mul_pow, pow_mul, hy_pow, one_pow, one_mul,
                mul_comm, pow_mul, hz_pow, one_pow]
            · intro hgn
              rw [← hn_eq, hcomm.mul_pow] at hgn
              have hzn : q.snd ^ (p ^ r * n') = 1 := by
                rw [mul_comm, pow_mul, hz_pow, one_pow]
              rw [hzn, mul_one] at hgn
              have hdiv : orderOf q.fst ∣ p ^ r * n' := orderOf_dvd_of_pow_eq_one hgn
              rw [hy_ord] at hdiv
              have hdiv2 : p ^ (r + 1) ∣ p ^ r := hcop_r1.dvd_of_dvd_mul_right hdiv
              have hle := Nat.le_of_dvd (pow_pos hp.pos r) hdiv2
              have hlt' : p ^ r < p ^ (r + 1) :=
                Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
              omega
          · intro q₁ hq₁ q₂ hq₂ heq
            rw [Finset.mem_sigma] at hq₁ hq₂
            have hy1 : q₁.fst ^ (p ^ (r + 1)) = 1 := by
              rw [← (Finset.mem_filter.mp hq₁.left).right]; exact pow_orderOf_eq_one _
            have hy2 : q₂.fst ^ (p ^ (r + 1)) = 1 := by
              rw [← (Finset.mem_filter.mp hq₂.left).right]; exact pow_orderOf_eq_one _
            obtain ⟨hc1_eq, hz1⟩ := (Finset.mem_filter.mp hq₁.right).right
            obtain ⟨hc2_eq, hz2⟩ := (Finset.mem_filter.mp hq₂.right).right
            have hc1 : Commute q₁.fst q₁.snd := hc1_eq
            have hc2 : Commute q₂.fst q₂.snd := hc2_eq
            have hfst : q₁.fst = q₂.fst := by
              have hpow := congrArg (· ^ (v * n')) heq
              have h1 : (q₁.fst * q₁.snd) ^ (v * n') = q₁.fst := by
                have hpow1 : q₁.snd ^ (v * n') = (q₁.snd ^ n') ^ v := by rw [← pow_mul, mul_comm]
                rw [hc1.mul_pow, hpow1, hz1, one_pow, mul_one, pow_eq_of_modEq hy1 hv, pow_one]
              have h2 : (q₂.fst * q₂.snd) ^ (v * n') = q₂.fst := by
                have hpow2 : q₂.snd ^ (v * n') = (q₂.snd ^ n') ^ v := by rw [← pow_mul, mul_comm]
                rw [hc2.mul_pow, hpow2, hz2, one_pow, mul_one, pow_eq_of_modEq hy2 hv, pow_one]
              rw [h1, h2] at hpow
              exact hpow
            have hsnd : q₁.snd = q₂.snd := by
              rw [hfst] at heq; exact mul_left_cancel heq
            rcases q₁ with ⟨y₁, z₁⟩
            rcases q₂ with ⟨y₂, z₂⟩
            dsimp only at hfst hsnd
            subst hfst; subst hsnd; rfl
          · intro g hg
            obtain ⟨hgnp, hgn⟩ := (Finset.mem_filter.mp hg).right
            rw [← hnp_eq] at hgnp
            set y := g ^ (v * n')
            set z := g ^ (u * p ^ (r + 1))
            have hy_pow : y ^ (p ^ (r + 1)) = 1 := by
              dsimp only [y]
              rw [← pow_mul, show v * n' * p ^ (r + 1) = p ^ (r + 1) * n' * v by ring,
                pow_mul, hgnp, one_pow]
            have hz_pow : z ^ n' = 1 := by
              dsimp only [z]
              rw [← pow_mul, show u * p ^ (r + 1) * n' = p ^ (r + 1) * n' * u by ring,
                pow_mul, hgnp, one_pow]
            have hyz : y * z = g := by
              dsimp only [y, z]
              rw [← pow_add, add_comm]
              exact (pow_eq_of_modEq hgnp huv_mod).trans (pow_one g)
            have hy_ord : orderOf y = p ^ (r + 1) := by
              have hdvd : orderOf y ∣ p ^ (r + 1) := orderOf_dvd_of_pow_eq_one hy_pow
              obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
              by_cases hltj : j ≤ r
              · exfalso
                apply hgn
                have hyr : y ^ (p ^ r) = 1 := by
                  apply orderOf_dvd_iff_pow_eq_one.mp
                  rw [hj_eq]
                  exact Nat.pow_dvd_pow p hltj
                have hcomm : Commute y z := Commute.pow_pow_self g _ _
                rw [← hyz, ← hn_eq, hcomm.mul_pow, pow_mul, hyr, one_pow, one_mul,
                  mul_comm (p ^ r), pow_mul, hz_pow, one_pow]
              · have : j = r + 1 := by omega
                rwa [this] at hj_eq
            have hcomm_yz : y * z = z * y := Commute.pow_pow_self g _ _
            refine ⟨⟨y, z⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hy_ord⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hcomm_yz, hz_pow⟩⟩, hyz⟩
        -- Step A: `p ^ r ∣ S.card` via `Subgroup.zpowers` fiber partition of `Y`
        have hpr_dvd_S : p ^ r ∣ S.card := by
          rw [hS_card]
          let := Classical.decEq (Subgroup G)
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun y : G => Subgroup.zpowers y)
            (t := Y.image fun y : G => Subgroup.zpowers y)
            (fun y hy => Finset.mem_image_of_mem _ hy)]
          refine Finset.dvd_sum fun C hC => ?_
          obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hC
          have hord0 : orderOf y₀ = p ^ (r + 1) := (Finset.mem_filter.mp hy₀).right
          have hfib_eq : Y.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers y₀) =
              Finset.univ.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers y₀) := by
            ext y
            simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro heq
            rw [← Nat.card_zpowers, heq, Nat.card_zpowers, hord0]
          have hconst : ∀ y ∈ Y.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers y₀),
              (cPow y).card = (cPow y₀).card := by
            intro y hy
            have heq := centralizer_eq_of_zpowers_eq (Finset.mem_filter.mp hy).right
            congr 1; ext z
            simp only [cPow, Finset.mem_filter, Finset.mem_univ, true_and]
            have hmem_iff : y * z = z * y ↔ y₀ * z = z * y₀ := by
              have h1 : z ∈ Subgroup.centralizer ({y} : Set G) ↔
                  z ∈ Subgroup.centralizer ({y₀} : Set G) := by rw [heq]
              simpa only [Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy,
                eq_comm] using h1
            rw [hmem_iff]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hfib_eq,
            card_zpowers_generators, hord0, Nat.totient_prime_pow hp (Nat.succ_pos r),
            Nat.succ_sub_one]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        -- Step B: `n' ∣ S.card` via central vs non-central split of `Y`
        have hn'_dvd_S : n' ∣ S.card := by
          rw [hS_card]
          let := Classical.decPred (fun y : G => y ∈ Subgroup.center G)
          set Yc := Y.filter (fun y => y ∈ Subgroup.center G)
          set Ync := Y.filter (fun y => y ∉ Subgroup.center G)
          have hY_split : Y = Yc ∪ Ync := by
            ext y; simp only [Yc, Ync, Finset.mem_union, Finset.mem_filter]
            tauto
          have hY_disj : Disjoint Yc Ync := by
            rw [Finset.disjoint_left]; intro y h1 h2
            simp only [Yc, Ync, Finset.mem_filter] at h1 h2
            exact h2.right h1.right
          rw [hY_split, Finset.sum_union hY_disj]
          refine dvd_add ?_ ?_
          · -- Central part `Yc`
            by_cases hYc_empty : Yc = ∅
            · simp [hYc_empty]
            · obtain ⟨y₀, hy₀⟩ := Finset.ne_empty_iff_nonempty.mp hYc_empty
              have hy₀_ord : orderOf y₀ = p ^ (r + 1) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hy₀).left).right
              have hy₀_cen : y₀ ∈ Subgroup.center G := (Finset.mem_filter.mp hy₀).right
              set z₀ := y₀ ^ (p ^ r)
              set Z₀ := Subgroup.zpowers z₀
              have hZ₀_le_cen : Z₀ ≤ Subgroup.center G := by
                rw [Subgroup.zpowers_le]
                exact Subgroup.pow_mem _ hy₀_cen _
              have : Z₀.Normal := Subgroup.normal_of_le_center hZ₀_le_cen
              have hz₀_ord : orderOf z₀ = p := by
                dsimp only [z₀]
                rw [orderOf_pow, hy₀_ord]
                have hdvd : p ^ r ∣ p ^ (r + 1) := Nat.pow_dvd_pow p (Nat.le_succ r)
                rw [Nat.gcd_eq_right hdvd, pow_succ, Nat.mul_div_cancel_left p (pow_pos hp.pos r)]
              have hZ₀_card : Nat.card Z₀ = p := by rw [Nat.card_zpowers, hz₀_ord]
              let := Classical.decEq (G ⧸ Z₀)
              have : Fintype (G ⧸ Z₀) := Fintype.ofFinite (G ⧸ Z₀)
              have hQ_card_mul : Fintype.card (G ⧸ Z₀) * p = N := by
                have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z₀
                rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hZ₀_card, hcardG] at h
                exact h.symm
              have hQ_lt : Fintype.card (G ⧸ Z₀) < N := by nlinarith [hp.two_le]
              have hn'_dvd_Q : n' ∣ Fintype.card (G ⧸ Z₀) := by
                have hn'_dvd_N : n' ∣ N := dvd_trans ⟨p ^ r, by rw [← hn_eq, mul_comm]⟩ hn
                rw [← hQ_card_mul] at hn'_dvd_N
                exact (hp.coprime_iff_not_dvd.mpr hp_not_dvd_n').symm.dvd_of_dvd_mul_right hn'_dvd_N
              have hih_Q : n' ∣ (Finset.univ.filter fun q : G ⧸ Z₀ => q ^ n' = 1).card :=
                ihN (Fintype.card (G ⧸ Z₀)) hQ_lt (G ⧸ Z₀) rfl n' hn'_dvd_Q
              have hbij_Q : (Finset.univ.filter fun g : G => g ^ n' = 1).card =
                  (Finset.univ.filter fun q : G ⧸ Z₀ => q ^ n' = 1).card := by
                obtain ⟨w, hw⟩ := exists_mul_modEq_one (hp.coprime_iff_not_dvd.mpr hp_not_dvd_n')
                refine Finset.card_bij (fun g _ => (QuotientGroup.mk g : G ⧸ Z₀)) ?_ ?_ ?_
                · intro g hg
                  rw [Finset.mem_filter] at hg ⊢
                  refine ⟨Finset.mem_univ _, ?_⟩
                  rw [← QuotientGroup.mk_pow, hg.right, QuotientGroup.mk_one]
                · intro g₁ hg₁ g₂ hg₂ heq
                  have h1 : g₁ ^ n' = 1 := (Finset.mem_filter.mp hg₁).right
                  have h2 : g₂ ^ n' = 1 := (Finset.mem_filter.mp hg₂).right
                  have hmem : g₁⁻¹ * g₂ ∈ Z₀ := QuotientGroup.eq.mp heq
                  set c := g₁⁻¹ * g₂
                  have hc_cen : c ∈ Subgroup.center G := hZ₀_le_cen hmem
                  have hc_p : c ^ p = 1 := by
                    have : Fintype Z₀ := Fintype.ofFinite Z₀
                    have hpc := pow_card_eq_one (x := (⟨c, hmem⟩ : Z₀))
                    rw [← Nat.card_eq_fintype_card, hZ₀_card] at hpc
                    exact congrArg Subtype.val hpc
                  have hcomm : Commute g₁ c := Subgroup.mem_center_iff.mp hc_cen g₁
                  have hg2_eq : g₂ = g₁ * c := by dsimp only [c]; group
                  have hc_n' : c ^ n' = 1 := by
                    have h := h2
                    rw [hg2_eq, hcomm.mul_pow, h1, one_mul] at h
                    exact h
                  have hc1 : c = 1 := by
                    have hdvd : orderOf c ∣ Nat.gcd p n' :=
                      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hc_p) (orderOf_dvd_of_pow_eq_one hc_n')
                    rw [hp.coprime_iff_not_dvd.mpr hp_not_dvd_n'] at hdvd
                    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd)
                  rw [hg2_eq, hc1, mul_one]
                · intro q hq
                  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
                  have hqn : (QuotientGroup.mk g : G ⧸ Z₀) ^ n' = 1 :=
                    (Finset.mem_filter.mp hq).right
                  have hgn_mem : g ^ n' ∈ Z₀ := by
                    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact hqn
                  have hgn_p : (g ^ n') ^ p = 1 := by
                    have : Fintype Z₀ := Fintype.ofFinite Z₀
                    have hpc := pow_card_eq_one (x := (⟨g ^ n', hgn_mem⟩ : Z₀))
                    rw [← Nat.card_eq_fintype_card, hZ₀_card] at hpc
                    exact congrArg Subtype.val hpc
                  refine ⟨g ^ (w * p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · rw [← pow_mul, show w * p * n' = n' * p * w by ring, pow_mul, pow_mul,
                      hgn_p, one_pow]
                  · rw [QuotientGroup.mk_pow]
                    exact (pow_eq_of_modEq hqn hw).trans (pow_one _)
              have hcen_eq : ∀ y ∈ Yc,
                  (cPow y).card = (Finset.univ.filter fun g : G => g ^ n' = 1).card := by
                intro y hy
                have hy_cen : y ∈ Subgroup.center G := (Finset.mem_filter.mp hy).right
                congr 1; ext z
                simp only [cPow, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => h.right, fun hz => ⟨(Subgroup.mem_center_iff.mp hy_cen z).symm, hz⟩⟩
              rw [Finset.sum_congr rfl hcen_eq, Finset.sum_const, smul_eq_mul, hbij_Q]
              exact dvd_mul_of_dvd_right hih_Q _
          · -- Non-central part `Ync`: partition into `G`-conjugacy orbits
            let orb (y : G) : Finset G := (Finset.univ : Finset G).image (fun x => x * y * x⁻¹)
            have horb_sub : ∀ y ∈ Ync, orb y ⊆ Ync := by
              intro y hy y' hy'
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy'
              rw [Finset.mem_filter] at hy ⊢
              have hy_ord : orderOf y = p ^ (r + 1) := (Finset.mem_filter.mp hy.left).right
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun hcen => hy.right ?_⟩
              · rw [show x * y * x⁻¹ = MulAut.conj x y from rfl, MulEquiv.orderOf_eq, hy_ord]
              · rw [Subgroup.mem_center_iff] at hcen ⊢
                intro g
                have h := hcen (x * g * x⁻¹)
                calc g * y = x⁻¹ * ((x * g * x⁻¹) * (x * y * x⁻¹)) * x := by group
                  _ = x⁻¹ * ((x * y * x⁻¹) * (x * g * x⁻¹)) * x := by rw [h]
                  _ = y * g := by group
            have horb_eq_iff : ∀ y₁ y₂ : G, y₂ ∈ orb y₁ → orb y₂ = orb y₁ := by
              intro y₁ y₂ hmem
              obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hmem
              ext z
              simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨x, rfl⟩; exact ⟨x * x₀, by group⟩
              · rintro ⟨x, rfl⟩; exact ⟨x * x₀⁻¹, by group⟩
            rw [← Finset.sum_fiberwise_of_maps_to (g := orb) (t := Ync.image orb)
              (fun y hy => Finset.mem_image_of_mem _ hy)]
            refine Finset.dvd_sum fun O hO => ?_
            obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hO
            have hfib : Ync.filter (fun y => orb y = orb y₀) = orb y₀ := by
              ext y
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨_, heq⟩
                rw [← heq]
                exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by group⟩
              · intro hy
                exact ⟨horb_sub y₀ hy₀ hy, horb_eq_iff y₀ y hy⟩
            have hconst : ∀ y ∈ orb y₀, (cPow y).card = (cPow y₀).card := by
              intro y hy
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
              exact card_pow_eq_one_centralizer_conj x y₀ n'
            rw [hfib, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
            set C := Subgroup.centralizer ({y₀} : Set G)
            have : Fintype C := Fintype.ofFinite C
            have hC_card_eq : (Finset.univ.filter fun z : G => y₀ * z = z * y₀).card =
                Fintype.card C := by
              symm
              refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
              · intro z _
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Subgroup.mem_centralizer_singleton_iff.mp z.property).symm⟩
              · intro z₁ _ z₂ _ heq; exact Subtype.ext heq
              · intro z hz
                exact ⟨⟨z, Subgroup.mem_centralizer_singleton_iff.mpr
                  (Finset.mem_filter.mp hz).right.symm⟩, Finset.mem_univ _, rfl⟩
            have hC_mul : (orb y₀).card * Fintype.card C = N := by
              rw [← hC_card_eq, ← hcardG]
              exact card_conj_orbit_mul_centralizer y₀
            have hC_lt : Fintype.card C < N := by
              have hnot_cen : y₀ ∉ Subgroup.center G := (Finset.mem_filter.mp hy₀).right
              rw [Subgroup.mem_center_iff, not_forall] at hnot_cen
              obtain ⟨g, hg⟩ := hnot_cen
              have hnot_mem : g ∉ C := fun h =>
                hg (Subgroup.mem_centralizer_singleton_iff.mp h)
              rw [← hcardG, ← hC_card_eq]
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.filter_subset _ _, fun heq => hnot_mem ?_⟩)
              have hmem : g ∈ Finset.univ.filter (fun z : G => y₀ * z = z * y₀) := by
                rw [heq]; exact Finset.mem_univ g
              exact Subgroup.mem_centralizer_singleton_iff.mpr
                (Finset.mem_filter.mp hmem).right.symm
            set d := Nat.gcd (Fintype.card C) n'
            have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n' Fintype.card_pos
            have hd_dvd_C : d ∣ Fintype.card C := Nat.gcd_dvd_left _ _
            have hd_dvd_n' : d ∣ n' := Nat.gcd_dvd_right _ _
            have hih_C : d ∣ (Finset.univ.filter fun z : C => z ^ d = 1).card :=
              ihN (Fintype.card C) hC_lt C rfl d hd_dvd_C
            have hcPow_eq : (cPow y₀).card = (Finset.univ.filter fun z : C => z ^ n' = 1).card := by
              symm
              refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
              · intro z hz
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Subgroup.mem_centralizer_singleton_iff.mp z.property).symm,
                  congrArg Subtype.val (Finset.mem_filter.mp hz).right⟩
              · intro z₁ _ z₂ _ heq; exact Subtype.ext heq
              · intro z hz
                obtain ⟨hcomm, hzn'⟩ := (Finset.mem_filter.mp hz).right
                exact ⟨⟨z, Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hzn'⟩, rfl⟩
            have hcard_eq : (cPow y₀).card =
                (Finset.univ.filter fun z : C => z ^ d = 1).card := by
              rw [hcPow_eq]; exact card_pow_eq_one_gcd n'
            have hn'_dvd_N : n' ∣ (orb y₀).card * Fintype.card C := by
              rw [hC_mul]; exact dvd_trans ⟨p ^ r, by rw [← hn_eq, mul_comm]⟩ hn
            have hquot_dvd : n' / d ∣ (orb y₀).card := by
              have h1 : (n' / d) * d ∣ (orb y₀).card * ((Fintype.card C / d) * d) := by
                rwa [Nat.div_mul_cancel hd_dvd_n', Nat.div_mul_cancel hd_dvd_C]
              rw [← mul_assoc] at h1
              have h2 : n' / d ∣ (orb y₀).card * (Fintype.card C / d) :=
                (Nat.mul_dvd_mul_iff_right hd_pos).mp h1
              have hcop_d : Nat.Coprime (n' / d) (Fintype.card C / d) :=
                (Nat.coprime_div_gcd_div_gcd hd_pos).symm
              exact hcop_d.dvd_of_dvd_mul_right h2
            rw [hcard_eq, ← Nat.div_mul_cancel hd_dvd_n']
            exact mul_dvd_mul hquot_dvd hih_C
        rw [← hn_eq]
        exact hcop_r.mul_dvd_of_dvd_of_dvd hpr_dvd_S hn'_dvd_S

/-- **Frobenius's divisibility theorem (1895):** in every finite group `G`, for every divisor
`n ∣ Fintype.card G`, `n` divides the number of solutions in `G` to `g ^ n = 1`. -/
theorem frobenius_dvd_card_pow_eq_one (G : Type u) [Group G] [Fintype G] [DecidableEq G]
    {n : ℕ} (hn : n ∣ Fintype.card G) :
    n ∣ (Finset.univ.filter fun g : G => g ^ n = 1).card :=
  frobenius_strong_aux (Fintype.card G) G rfl n hn

/-- In a finite cyclic group `G`, the number of solutions to `g ^ d = 1` equals `d` for every
divisor `d ∣ Fintype.card G`. -/
theorem IsCyclic.card_pow_eq_one_eq_of_dvd {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hcyc : IsCyclic G) {d : ℕ} (hd : d ∣ Fintype.card G) :
    (Finset.univ.filter fun g : G => g ^ d = 1).card = d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd Fintype.card_pos
  have hle : (Finset.univ.filter fun g : G => g ^ d = 1).card ≤ d :=
    IsCyclic.card_pow_eq_one_le hd_pos
  have hdvd : d ∣ (Finset.univ.filter fun g : G => g ^ d = 1).card :=
    frobenius_dvd_card_pow_eq_one G hd
  have hpos : 0 < (Finset.univ.filter fun g : G => g ^ d = 1).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, one_pow d⟩⟩
  exact le_antisymm hle (Nat.le_of_dvd hpos hdvd)

/-- Frobenius's cyclic-group characterization: a finite group `G` is cyclic iff
`#{g ∈ G : g ^ d = 1} ≤ d` for every divisor `d ∣ Fintype.card G`. -/
theorem isCyclic_iff_forall_dvd_card_pow_eq_one_le (G : Type u) [Group G] [Fintype G]
    [DecidableEq G] :
    IsCyclic G ↔ ∀ d : ℕ, d ∣ Fintype.card G →
      (Finset.univ.filter fun g : G => g ^ d = 1).card ≤ d := by
  refine ⟨fun hcyc d hd => (IsCyclic.card_pow_eq_one_eq_of_dvd hcyc hd).le, fun hle => ?_⟩
  refine isCyclic_of_card_pow_eq_one_le fun n hn => ?_
  rw [card_pow_eq_one_gcd n]
  exact (hle (Nat.gcd (Fintype.card G) n) (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_le_right _ hn)

/-! ### 2. I. Schur's (1904) commutator-exponent theorem and Dietzmann–Schur bound -/

/-- **Schur's commutator-exponent theorem (1904):** in any (finite or infinite) group `G` whose
center has finite index `m = (Subgroup.center G).index`, every element `d ∈ ⁅⊤, ⊤⁆` satisfies
`d ^ m = 1` (proved directly via Mathlib's `MonoidHom.transferCenterPow`). -/
theorem schur_commutator_pow_eq_one (G : Type u) [Group G]
    [Finite (G ⧸ Subgroup.center G)] :
    ∀ d : G, d ∈ (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G) → d ^ (Subgroup.center G).index = 1 := by
  have : (Subgroup.center G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hker : (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G) ≤ (MonoidHom.transferCenterPow G).ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subtype.ext (Subgroup.mem_center_iff.mp ((MonoidHom.transferCenterPow G) b).property
        ((MonoidHom.transferCenterPow G) a).val))
  intro d hd
  have hk := MonoidHom.mem_ker.mp (hker hd)
  rw [← MonoidHom.transferCenterPow_apply (G := G) d, hk]
  rfl

/-- **Schur's derived-subgroup finiteness and Dietzmann–Schur explicit bound (1904/1937):**
for every (finite or infinite) group `G` with finite-index center `m = (Subgroup.center G).index`,
the commutator subgroup `⁅⊤, ⊤⁆` is finite of cardinality at most `m ^ (m * (m - 1))`. -/
theorem schur_finite_and_card_commutator_le (G : Type u) [Group G]
    [Finite (G ⧸ Subgroup.center G)] :
    let m := (Subgroup.center G).index
    Finite (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) ∧
      Nat.card (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) ≤ m ^ (m * (m - 1)) := by
  have : (Subgroup.center G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
  let := Classical.decEq G
  let := Classical.decEq (G ⧸ Subgroup.center G)
  intro m
  have hm1 : 1 ≤ m := Subgroup.index_pos (H := Subgroup.center G)
  have hpow_one := schur_commutator_pow_eq_one G
  have hm_card : Fintype.card (G ⧸ Subgroup.center G) = m := by
    rw [← Nat.card_eq_fintype_card]; rfl
  let rep : G ⧸ Subgroup.center G → G := Function.surjInv QuotientGroup.mk_surjective
  have hrep : ∀ q, QuotientGroup.mk (rep q) = q := Function.surjInv_eq QuotientGroup.mk_surjective
  have hcomm_rep : ∀ a b : G,
      ⁅a, b⁆ = ⁅rep (QuotientGroup.mk a), rep (QuotientGroup.mk b)⁆ := by
    intro a b
    have ha : (rep (QuotientGroup.mk a))⁻¹ * a ∈ Subgroup.center G :=
      QuotientGroup.eq.mp (hrep (QuotientGroup.mk a))
    have hb : (rep (QuotientGroup.mk b))⁻¹ * b ∈ Subgroup.center G :=
      QuotientGroup.eq.mp (hrep (QuotientGroup.mk b))
    set z₁ := (rep (QuotientGroup.mk a))⁻¹ * a
    set z₂ := (rep (QuotientGroup.mk b))⁻¹ * b
    set r₁ := rep (QuotientGroup.mk a)
    set r₂ := rep (QuotientGroup.mk b)
    have ha_eq : a = r₁ * z₁ := by dsimp only [z₁, r₁]; group
    have hb_eq : b = r₂ * z₂ := by dsimp only [z₂, r₂]; group
    conv_lhs => rw [ha_eq, hb_eq]
    rw [commutatorElement_def, commutatorElement_def]
    have hz1 : ∀ x : G, x * z₁ = z₁ * x := Subgroup.mem_center_iff.mp ha
    have hz2 : ∀ x : G, x * z₂ = z₂ * x := Subgroup.mem_center_iff.mp hb
    have hz1i : ∀ x : G, x * z₁⁻¹ = z₁⁻¹ * x := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ ha)
    have hz2i : ∀ x : G, x * z₂⁻¹ = z₂⁻¹ * x := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hb)
    calc r₁ * z₁ * (r₂ * z₂) * (r₁ * z₁)⁻¹ * (r₂ * z₂)⁻¹
        = r₁ * (z₁ * r₂) * z₂ * (z₁⁻¹ * r₁⁻¹) * (z₂⁻¹ * r₂⁻¹) := by group
      _ = r₁ * (r₂ * z₁) * z₂ * (z₁⁻¹ * r₁⁻¹) * (z₂⁻¹ * r₂⁻¹) := by rw [← hz1 r₂]
      _ = r₁ * r₂ * (z₁ * (z₂ * z₁⁻¹)) * r₁⁻¹ * z₂⁻¹ * r₂⁻¹ := by group
      _ = r₁ * r₂ * (z₁ * (z₁⁻¹ * z₂)) * r₁⁻¹ * z₂⁻¹ * r₂⁻¹ := by rw [hz1i z₂]
      _ = r₁ * r₂ * (z₂ * r₁⁻¹) * z₂⁻¹ * r₂⁻¹ := by group
      _ = r₁ * r₂ * (r₁⁻¹ * z₂) * z₂⁻¹ * r₂⁻¹ := by rw [← hz2 r₁⁻¹]
      _ = r₁ * r₂ * r₁⁻¹ * r₂⁻¹ := by group
  -- Finite generating set `S₁` of non-identity simple commutators, `S₁.card ≤ m * (m - 1)`
  set offDiag : Finset ((G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G)) :=
    Finset.univ.filter fun pq => pq.fst ≠ pq.snd
  set S₁ : Finset G :=
    (offDiag.image fun pq => ⁅rep pq.fst, rep pq.snd⁆).filter (· ≠ 1)
  have hS₁_card : S₁.card ≤ m * (m - 1) := by
    have hoff_card : offDiag.card = m * (m - 1) := by
      have hdiag : (Finset.univ.filter
          fun pq : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) =>
            pq.fst = pq.snd).card = m := by
        rw [← hm_card]
        symm
        refine Finset.card_bij (fun q _ => (q, q))
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).left)
          (fun pq hpq => ⟨pq.fst, Finset.mem_univ _,
            Prod.ext rfl (Finset.mem_filter.mp hpq).right⟩)
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ((G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G))))
        (p := fun pq => pq.fst = pq.snd)
      rw [hdiag, Finset.card_univ, Fintype.card_prod, hm_card] at hsum
      have hoff_eq : offDiag = Finset.univ.filter
          (fun pq : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) => ¬ pq.fst = pq.snd) := rfl
      rw [← hoff_eq] at hsum
      have : m * (m - 1) + m = m * m := by
        calc m * (m - 1) + m = m * ((m - 1) + 1) := by ring
          _ = m * m := by rw [Nat.sub_add_cancel hm1]
      omega
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hoff_card.le)
  have hS₁_mem_iff : ∀ c : G, c ∈ S₁ ↔ c ≠ 1 ∧ ∃ a b : G, ⁅a, b⁆ = c := fun c => by
    simp only [S₁, offDiag, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨q₁, q₂⟩, _, rfl⟩, hne⟩
      exact ⟨hne, rep q₁, rep q₂, rfl⟩
    · rintro ⟨hne, a, b, rfl⟩
      refine ⟨⟨(QuotientGroup.mk a, QuotientGroup.mk b), ?_, (hcomm_rep a b).symm⟩, hne⟩
      intro heq
      dsimp only at heq
      apply hne
      rw [hcomm_rep a b, heq, commutatorElement_self]
  have hS₁_sub_comm : ∀ c ∈ S₁, c ∈ (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G) := fun c hc => by
    obtain ⟨_, a, b, rfl⟩ := (hS₁_mem_iff c).mp hc
    exact Subgroup.commutator_mem_commutator trivial trivial
  have hS₁_conj : ∀ c ∈ S₁, ∀ g : G, g⁻¹ * c * g ∈ S₁ := fun c hc g => by
    obtain ⟨hne, a, b, rfl⟩ := (hS₁_mem_iff c).mp hc
    rw [hS₁_mem_iff]
    refine ⟨fun h0 => hne (by
      calc ⁅a, b⁆ = g * (g⁻¹ * ⁅a, b⁆ * g) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [h0]
        _ = 1 := by group), g⁻¹ * a * g, g⁻¹ * b * g, ?_⟩
    simp only [commutatorElement_def]; group
  have hS₁_inv : ∀ c ∈ S₁, c⁻¹ ∈ S₁ := fun c hc => by
    obtain ⟨hne, a, b, rfl⟩ := (hS₁_mem_iff c).mp hc
    rw [hS₁_mem_iff]
    refine ⟨inv_ne_one.mpr hne, b, a, ?_⟩
    simp only [commutatorElement_def]; group
  have hcomm_eq_closure : (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G) = Subgroup.closure (S₁ : Set G) := by
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro a _ b _
      by_cases h1 : ⁅a, b⁆ = 1
      · rw [h1]; exact Subgroup.one_mem _
      · exact Subgroup.subset_closure ((hS₁_mem_iff _).mpr ⟨h1, a, b, rfl⟩)
    · rw [Subgroup.closure_le]
      intro c hc; exact hS₁_sub_comm c hc
  set t := S₁.card
  let e : Fin t ≃ S₁ := S₁.equivFin.symm
  have hexists_list : ∀ d ∈ (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G),
      ∃ w : List (Fin t), (w.map fun i => (e i).val).prod = d := by
    intro d hd
    rw [hcomm_eq_closure] at hd
    induction hd using Subgroup.closure_induction with
    | mem x hx => exact ⟨[e.symm ⟨x, hx⟩], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨wx, hwx⟩ := ihx
      obtain ⟨wy, hwy⟩ := ihy
      exact ⟨wx ++ wy, by rw [List.map_append, List.prod_append, hwx, hwy]⟩
    | inv x hx ihx =>
      obtain ⟨wx, hwx⟩ := ihx
      refine ⟨(wx.reverse.map fun i => e.symm ⟨(e i).val⁻¹, hS₁_inv _ (e i).property⟩), ?_⟩
      rw [← hwx]
      clear hwx hx
      induction wx with
      | nil => simp
      | cons a l ihl =>
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev,
          Equiv.apply_symm_apply] at ihl ⊢
        rw [ihl]
  -- Minimize length-`L` representations under `List.Lex (· < ·)` to obtain weakly sorted lists
  let evalExp : (Fin t → Fin m) → (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G) := fun f =>
    ⟨(List.ofFn fun r : Fin t => (e r).val ^ (f r).val).prod,
      Subgroup.list_prod_mem _ fun x hx => by
        rw [List.mem_ofFn] at hx
        obtain ⟨r, rfl⟩ := hx
        exact Subgroup.pow_mem _ (hS₁_sub_comm _ (e r).property) _⟩
  have hsurj : Function.Surjective evalExp := by
    intro ⟨d, hd⟩
    obtain ⟨w₀, hw₀⟩ := hexists_list d hd
    set L := w₀.length
    -- Finite nonempty set of tuples `Fin L → Fin t` representing `d`
    let good : Finset (Fin L → Fin t) :=
      Finset.univ.filter fun u => ((List.ofFn u).map fun i => (e i).val).prod = d
    have hgood_ne : good.Nonempty := by
      refine ⟨fun i => w₀.get i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [List.ofFn_get]; exact hw₀
    -- Linear order on `Fin L → Fin t` via `List.Lex (· < ·)` on `List.ofFn`
    have hlex_irrefl : ∀ l : List (Fin t), ¬ List.Lex (· < ·) l l := by
      intro l; induction l with
      | nil => intro h; cases h
      | cons a l ih => intro h; cases h with
        | rel hlt => exact lt_irrefl a hlt
        | cons h' => exact ih h'
    have hlex_trans : ∀ {l₁ l₂ l₃ : List (Fin t)},
        List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ → List.Lex (· < ·) l₁ l₃ := by
      intro l₁ l₂ l₃ h12
      induction h12 generalizing l₃ with
      | nil =>
        intro h23
        cases h23 with
        | rel _ => exact List.Lex.nil
        | cons _ => exact List.Lex.nil
      | rel hlt =>
        intro h23; cases h23 with
        | rel hlt2 => exact List.Lex.rel (hlt.trans hlt2)
        | cons _ => exact List.Lex.rel hlt
      | cons h12' ih =>
        intro h23; cases h23 with
        | rel hlt2 => exact List.Lex.rel hlt2
        | cons h23' => exact List.Lex.cons (ih h23')
    -- Any nonempty finite set has a `List.Lex`-minimal element
    have hexists_min : ∃ u ∈ good, ∀ v ∈ good, ¬ List.Lex (· < ·) (List.ofFn v) (List.ofFn u) := by
      suffices hmin : ∀ (A : Finset (Fin L → Fin t)), A.Nonempty →
          ∃ u ∈ A, ∀ v ∈ A, ¬ List.Lex (· < ·) (List.ofFn v) (List.ofFn u) from hmin good hgood_ne
      intro A
      induction A using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a B ha ih =>
        intro _
        by_cases hB : B.Nonempty
        · obtain ⟨u, huB, hu_min⟩ := ih hB
          by_cases hlt : List.Lex (· < ·) (List.ofFn a) (List.ofFn u)
          · refine ⟨a, Finset.mem_insert_self a B, fun v hv hva => ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hvB
            · exact hlex_irrefl _ hva
            · exact hu_min v hvB (hlex_trans hva hlt)
          · refine ⟨u, Finset.mem_insert_of_mem huB, fun v hv hvu => ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hvB
            · exact hlt hvu
            · exact hu_min v hvB hvu
        · rw [Finset.not_nonempty_iff_eq_empty] at hB
          subst hB
          refine ⟨a, Finset.mem_singleton_self a, fun v hv hva => ?_⟩
          rw [Finset.mem_singleton.mp hv] at hva
          exact hlex_irrefl _ hva
    obtain ⟨u, hu_good, hu_min⟩ := hexists_min
    have hu_prod : ((List.ofFn u).map fun i => (e i).val).prod = d :=
      (Finset.mem_filter.mp hu_good).right
    -- Minimal `u` is weakly increasing: `∀ i j : Fin L, i ≤ j → u i ≤ u j`
    have hu_adj : ∀ k : ℕ, (hk : k + 1 < L) → u ⟨k, by omega⟩ ≤ u ⟨k + 1, hk⟩ := by
      intro k hk
      by_contra hgt
      push Not at hgt
      set a := u ⟨k + 1, hk⟩
      set b := u ⟨k, by omega⟩
      have hab_lt : a < b := hgt
      set c_conj : Fin t := e.symm ⟨(e a).val⁻¹ * (e b).val * (e a).val,
        hS₁_conj _ (e b).property _⟩
      let v : Fin L → Fin t := fun i =>
        if i.val = k then a else if i.val = k + 1 then c_conj else u i
      have hv_good : v ∈ good := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hu_prod]
        have hsplit_fn : ∀ f : Fin L → Fin t,
            ((List.ofFn f).map fun i => (e i).val).prod =
              ((List.ofFn fun i : Fin k => (e (f ⟨i.val, by omega⟩)).val).prod) *
                ((e (f ⟨k, by omega⟩)).val * (e (f ⟨k + 1, hk⟩)).val) *
              ((List.ofFn fun i : Fin (L - (k + 2)) =>
                (e (f ⟨k + 2 + i.val, by omega⟩)).val).prod) := by
          intro f
          rw [List.map_ofFn]
          have hof : List.ofFn (fun i : Fin L => (e (f i)).val) =
              List.ofFn (fun i : Fin k => (e (f ⟨i.val, by omega⟩)).val) ++
                [(e (f ⟨k, by omega⟩)).val, (e (f ⟨k + 1, hk⟩)).val] ++
              List.ofFn (fun i : Fin (L - (k + 2)) =>
                (e (f ⟨k + 2 + i.val, by omega⟩)).val) := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              simp only [List.getElem_ofFn, List.getElem_append, List.length_append,
                List.length_ofFn, List.length_cons, List.length_nil]
              by_cases h1 : i < k
              · simp [h1, show i < k + 2 by omega]
              · by_cases h2 : i < k + 2
                · simp only [h2, ↓reduceDIte, h1]
                  have hi_cases : i - k = 0 ∨ i - k = 1 := by omega
                  rcases hi_cases with h0 | h0
                  · have hi_eq : i = k := by omega
                    simp [hi_eq]
                  · have hi_eq : i = k + 1 := by omega
                    simp [hi_eq]
                · simp only [h2, ↓reduceDIte]
                  apply congrArg (fun idx => (e (f idx)).val)
                  exact Fin.ext (by dsimp only; omega)
          change (List.ofFn fun i : Fin L => (e (f i)).val).prod = _
          rw [hof, List.prod_append, List.prod_append, List.prod_cons, List.prod_cons,
            List.prod_nil, mul_one]
        rw [hsplit_fn v, hsplit_fn u]
        have hpref : (fun i : Fin k => (e (v ⟨i.val, by omega⟩)).val) =
            fun i : Fin k => (e (u ⟨i.val, by omega⟩)).val := by
          funext i; dsimp only [v]
          have h1 : ¬ i.val = k := by omega
          have h2 : ¬ i.val = k + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        have hsuf : (fun i : Fin (L - (k + 2)) => (e (v ⟨k + 2 + i.val, by omega⟩)).val) =
            fun i : Fin (L - (k + 2)) => (e (u ⟨k + 2 + i.val, by omega⟩)).val := by
          funext i; dsimp only [v]
          have h1 : ¬ k + 2 + i.val = k := by omega
          have h2 : ¬ k + 2 + i.val = k + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        have hmid : (e (v ⟨k, by omega⟩)).val * (e (v ⟨k + 1, hk⟩)).val =
            (e (u ⟨k, by omega⟩)).val * (e (u ⟨k + 1, hk⟩)).val := by
          dsimp only [v]
          simp only [↓reduceIte, show ¬ k + 1 = k by omega, c_conj, Equiv.apply_symm_apply]
          dsimp only [a, b]; group
        rw [hpref, hsuf, hmid]
      have hv_lex : List.Lex (· < ·) (List.ofFn v) (List.ofFn u) := by
        have hlex_idx : ∀ (n : ℕ) (f g : Fin n → Fin t) (idx : ℕ) (hidx : idx < n),
            (∀ j : Fin n, j.val < idx → f j = g j) →
            f ⟨idx, hidx⟩ < g ⟨idx, hidx⟩ →
            List.Lex (· < ·) (List.ofFn f) (List.ofFn g) := by
          intro n
          induction n with
          | zero => intro _ _ _ hidx; omega
          | succ m ih =>
            intro f g idx hidx hpre hlt
            rw [List.ofFn_succ, List.ofFn_succ]
            cases idx with
            | zero => exact List.Lex.rel hlt
            | succ idx' =>
              have h0 : f 0 = g 0 := hpre 0 (Nat.succ_pos idx')
              rw [h0]
              exact List.Lex.cons (ih (fun j => f j.succ) (fun j => g j.succ) idx'
                (by omega) (fun j hj => hpre j.succ (by simpa using Nat.succ_lt_succ hj)) hlt)
        refine hlex_idx L v u k (by omega) ?_ ?_
        · intro j hj; dsimp only [v]
          have h1 : ¬ j.val = k := by omega
          have h2 : ¬ j.val = k + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        · dsimp only [v]; simp only [↓reduceIte]; exact hab_lt
      exact hu_min v hv_good hv_lex
    have hu_mono : Monotone u := by
      intro i j hij
      have hnat : ∀ a b : ℕ, (hb : b < L) → (hab : a ≤ b) → u ⟨a, by omega⟩ ≤ u ⟨b, hb⟩ := by
        intro a b hb hab
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ r har ih => exact (ih (by omega)).trans (hu_adj r hb)
      exact hnat i.val j.val j.isLt hij
    -- Since `u` is monotone, `(List.ofFn u).map (fun i => (e i).val)` equals ordered power product
    have hprod_sorted : ((List.ofFn u).map fun i => (e i).val).prod =
        (List.ofFn fun r : Fin t =>
          (e r).val ^ ((Finset.univ.filter fun i : Fin L => u i = r).card)).prod := by
      suffices hgen : ∀ (k : ℕ) (hk : k ≤ t) (m₀ : ℕ) (hm₀ : m₀ ≤ L)
          (hbound : ∀ i : Fin L, i.val < m₀ → (u i).val < k),
          ((List.ofFn fun i : Fin m₀ => (e (u ⟨i.val, by omega⟩)).val).prod) =
            (List.ofFn fun r : Fin k =>
              (e ⟨r.val, by omega⟩).val ^
                ((Finset.univ.filter fun i : Fin m₀ =>
                  u ⟨i.val, by omega⟩ = ⟨r.val, by omega⟩).card)).prod by
        have h := hgen t le_rfl L le_rfl (fun i _ => (u i).isLt)
        rw [List.map_ofFn]
        exact h
      intro k
      induction k with
      | zero =>
        intro _ m₀ hm₀ hbound
        have hm0 : m₀ = 0 := by
          by_contra hne
          have h0 : 0 < m₀ := by omega
          have := hbound ⟨0, by omega⟩ h0
          omega
        subst hm0
        simp
      | succ k ih =>
        intro hk m₀ hm₀ hbound
        set r₀ : Fin t := ⟨k, hk⟩
        set S_lt := Finset.univ.filter fun i : Fin m₀ => (u ⟨i.val, by omega⟩).val < k
        set m₁ := S_lt.card
        have hm₁_le : m₁ ≤ m₀ := (Finset.card_filter_le _ _).trans (by simp)
        have hcard_lt_fin : ∀ c : ℕ, c ≤ m₀ →
            (Finset.univ.filter fun i : Fin m₀ => i.val < c).card = c := fun c hc => by
          trans (Finset.range c).card
          · refine Finset.card_bij (fun i _ => i.val)
              (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).right)
              (fun _ _ _ _ h => Fin.ext h)
              (fun j hj => ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
          · exact Finset.card_range c
        have hinit : ∀ i : Fin m₀, (u ⟨i.val, by omega⟩).val < k ↔ i.val < m₁ := by
          have hdown : ∀ a b : Fin m₀, a ≤ b → b ∈ S_lt → a ∈ S_lt := fun a b hab hb => by
            simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            exact lt_of_le_of_lt
              (hu_mono (show (⟨a.val, by omega⟩ : Fin L) ≤ ⟨b.val, by omega⟩ from hab)) hb
          have hS_eq : S_lt = Finset.univ.filter fun i : Fin m₀ => i.val < m₁ := by
            by_cases hfull : m₁ = m₀
            · have h1 : S_lt = Finset.univ :=
                Finset.eq_univ_of_card S_lt (by simpa [m₁] using hfull)
              rw [h1]; ext i; simp [hfull]
            · have hnot_in : (⟨m₁, by omega⟩ : Fin m₀) ∉ S_lt := by
                intro hmem
                have hsub : (Finset.univ.filter fun i : Fin m₀ => i.val < m₁ + 1) ⊆ S_lt := by
                  intro j hj
                  have hj_le : j.val ≤ m₁ := by have := (Finset.mem_filter.mp hj).right; omega
                  exact hdown j ⟨m₁, by omega⟩ hj_le hmem
                have hcard_le := Finset.card_le_card hsub
                rw [hcard_lt_fin (m₁ + 1) (by omega)] at hcard_le
                omega
              have hsub : S_lt ⊆ Finset.univ.filter fun i : Fin m₀ => i.val < m₁ := by
                intro j hj
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                by_contra hge
                exact hnot_in (hdown ⟨m₁, by omega⟩ j (show m₁ ≤ j.val by omega) hj)
              exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lt_fin m₁ hm₁_le])
          intro i
          have := Finset.ext_iff.mp hS_eq i
          simpa [S_lt] using this
        have hlist_split :
            List.ofFn (fun i : Fin m₀ => (e (u ⟨i.val, by omega⟩)).val) =
              List.ofFn (fun i : Fin m₁ => (e (u ⟨i.val, by omega⟩)).val) ++
              List.replicate (m₀ - m₁) (e r₀).val := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn,
              List.getElem_replicate]
            by_cases hi : i < m₁
            · simp [hi]
            · simp only [hi, ↓reduceDIte]
              have hi_m0 : i < m₀ := by simpa using hi1
              have hge : ¬ (u ⟨i, by omega⟩).val < k := by
                intro hlt; exact hi ((hinit ⟨i, hi_m0⟩).mp hlt)
              have hlt : (u ⟨i, by omega⟩).val < k + 1 := hbound ⟨i, by omega⟩ hi_m0
              have heq_r0 : u ⟨i, by omega⟩ = r₀ := Fin.ext (by dsimp only [r₀]; omega)
              rw [heq_r0]
        rw [hlist_split, List.prod_append, List.prod_replicate,
          ih (by omega) m₁ (by omega) (fun i hi => (hinit ⟨i.val, by omega⟩).mpr hi),
          List.ofFn_succ', List.prod_concat]
        congr 1
        · congr 1; apply congrArg List.ofFn; funext r
          congr 1
          refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨Finset.mem_univ _, hi.right⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj
            have hj_eq : u ⟨j.val, by omega⟩ = ⟨r.val, by omega⟩ := (Finset.mem_filter.mp hj).right
            have hj_lt : j.val < m₁ := (hinit j).mp (by rw [hj_eq]; exact r.isLt)
            exact ⟨⟨j.val, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq⟩, Fin.ext rfl⟩
        · congr 1
          have hcnt : (Finset.univ.filter fun i : Fin m₀ => u ⟨i.val, by omega⟩ = r₀).card =
              m₀ - m₁ := by
            have hset : (Finset.univ.filter fun i : Fin m₀ => u ⟨i.val, by omega⟩ = r₀) =
                Finset.univ.filter fun i : Fin m₀ => ¬ i.val < m₁ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro heq hlt
                have := (hinit i).mpr hlt
                rw [heq] at this; simp [r₀] at this
              · intro hnot
                have h1 : ¬ (u ⟨i.val, by omega⟩).val < k := fun h => hnot ((hinit i).mp h)
                have h2 : (u ⟨i.val, by omega⟩).val < k + 1 := hbound ⟨i.val, by omega⟩ i.isLt
                exact Fin.ext (by dsimp only [r₀]; omega)
            rw [hset]
            have hsum := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin m₀))) (p := fun i : Fin m₀ => i.val < m₁)
            rw [hcard_lt_fin m₁ hm₁_le, Finset.card_univ, Fintype.card_fin] at hsum
            omega
          exact hcnt.symm
    refine ⟨fun r => ⟨(Finset.univ.filter fun i : Fin L => u i = r).card % m,
      Nat.mod_lt _ hm1⟩, Subtype.ext ?_⟩
    dsimp only [evalExp]
    rw [← hu_prod, hprod_sorted]
    congr 1; apply congrArg List.ofFn; funext r
    have hpm : (e r).val ^ m = 1 := hpow_one _ (hS₁_sub_comm _ (e r).property)
    exact (pow_eq_of_modEq hpm (Nat.mod_modEq _ m).symm).symm
  have : Finite (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) :=
    Finite.of_surjective evalExp hsurj
  have hcard_le :
      Nat.card (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) ≤ m ^ (m * (m - 1)) := by
    have h1 := Nat.card_le_card_of_surjective evalExp hsurj
    have h2 : Nat.card (Fin t → Fin m) = m ^ t := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (h1.trans_eq h2).trans (Nat.pow_le_pow_right hm1 hS₁_card)
  exact ⟨inferInstance, hcard_le⟩

/-! ### 3. Frattini non-generators and H. Wielandt's (1936) Frattini nilpotency criterion -/

/-- **Frattini's non-generator theorem (1885), set-union form:** in any group `G` with coatomic
subgroup lattice (in particular any finite group), elements of Mathlib's `frattini G` are
dispensable from every generating set `S : Set G`. -/
theorem frattini_closure_union_eq_top_iff {G : Type u} [Group G] [IsCoatomic (Subgroup G)]
    (S : Set G) :
    Subgroup.closure (S ∪ (frattini G : Set G)) = ⊤ ↔ Subgroup.closure S = ⊤ := by
  rw [Subgroup.closure_union, Subgroup.closure_eq (frattini G)]
  exact ⟨frattini_nongenerating, fun h => by rw [h, top_sup_eq]⟩

private theorem normal_of_commutator_le {G : Type u} [Group G] {M : Subgroup G}
    (h : (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) ≤ M) : M.Normal :=
  ⟨fun m hm g => by
    have hcomm : ⁅g, m⁆ ∈ M := h (Subgroup.commutator_mem_commutator trivial trivial)
    have heq : g * m * g⁻¹ = ⁅g, m⁆ * m := by
      rw [commutatorElement_def]; group
    rw [heq]
    exact M.mul_mem hcomm hm⟩

/-- **H. Wielandt's Frattini nilpotency criterion (1936):** a finite group `G` is nilpotent iff
its commutator subgroup `⁅⊤, ⊤⁆` is contained in `frattini G` (complementing Mathlib's
4-way finite nilpotency characterization `Group.isNilpotent_of_finite_tfae`). -/
theorem wielandt_isNilpotent_iff_commutator_le_frattini (G : Type u) [Group G] [Finite G] :
    Group.IsNilpotent G ↔
      (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) ≤ frattini G := by
  have h13 : Group.IsNilpotent G ↔ ∀ M : Subgroup G, IsCoatom M → M.Normal :=
    (Group.isNilpotent_of_finite_tfae (G := G)).out 1 3 rfl rfl
  constructor
  · intro hnil
    refine le_iInf₂ fun M hM => ?_
    have hM_norm : M.Normal := h13.mp hnil M hM
    have hM_prime : M.index.Prime := (Subgroup.isCoatom_iff_index_prime M).mp hM
    have : Fact (Nat.card (G ⧸ M)).Prime := ⟨by
      rw [← Subgroup.index_eq_card]; exact hM_prime⟩
    have hcyc : IsCyclic (G ⧸ M) := isCyclic_of_prime_card rfl
    have hcomm_q : ∀ x y : G ⧸ M, x * y = y * x := by
      obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ M)
      intro x y
      obtain ⟨jx, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hq x)
      obtain ⟨jy, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hq y)
      rw [← zpow_add, add_comm, zpow_add]
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff]
    have hmk : (QuotientGroup.mk ⁅a, b⁆ : G ⧸ M) =
        ⁅(QuotientGroup.mk a : G ⧸ M), (QuotientGroup.mk b : G ⧸ M)⁆ :=
      map_commutatorElement (QuotientGroup.mk' M) a b
    rw [hmk, commutatorElement_eq_one_iff_mul_comm]
    exact hcomm_q _ _
  · intro hcomm
    refine h13.mpr fun M hM => normal_of_commutator_le (hcomm.trans (frattini_le_coatom hM))

/-! ### 4. W. Burnside's (1911) `p`-group basis theorem and P. Hall's (1933) automorphism bound -/

/-- Burnside rank `d = log_p |P ⧸ frattini P|` of a finite `p`-group `P`. -/
@[expose] noncomputable def burnsideRank (p : ℕ) (P : Type u) [Group P] : ℕ :=
  Nat.log p (Nat.card (P ⧸ frattini P))

/-- Canonical homomorphism `MulAut P →* MulAut (P ⧸ frattini P)` induced by characteristicity
of `frattini P`. -/
noncomputable def frattiniQuotAutHom (P : Type u) [Group P] :
    MulAut P →* MulAut (P ⧸ frattini P) where
  toFun φ :=
    let f := QuotientGroup.map (frattini P) (frattini P) φ.toMonoidHom
      (frattini_characteristic.fixed φ).ge
    let g := QuotientGroup.map (frattini P) (frattini P) φ.symm.toMonoidHom
      (frattini_characteristic.fixed φ.symm).ge
    { toFun := f
      invFun := g
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change (QuotientGroup.mk (φ.symm (φ x)) : P ⧸ frattini P) = QuotientGroup.mk x
        rw [φ.symm_apply_apply]
      right_inv := fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change (QuotientGroup.mk (φ (φ.symm x)) : P ⧸ frattini P) = QuotientGroup.mk x
        rw [φ.apply_symm_apply]
      map_mul' := f.map_mul }
  map_one' := by
    apply MulEquiv.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rfl
  map_mul' φ ψ := by
    apply MulEquiv.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rfl

/-- Action of `frattiniQuotAutHom P φ` on cosets of `frattini P`. -/
@[simp] theorem frattiniQuotAutHom_apply {P : Type u} [Group P] (φ : MulAut P) (x : P) :
    frattiniQuotAutHom P φ (QuotientGroup.mk x) = (QuotientGroup.mk (φ x) : P ⧸ frattini P) := by
  rfl

/-- Kernel characterization of `frattiniQuotAutHom P`: `φ` lies in the kernel iff `φ` acts
trivially on every coset of `frattini P`. -/
theorem frattiniQuotAutHom_mem_ker_iff {P : Type u} [Group P] (φ : MulAut P) :
    φ ∈ (frattiniQuotAutHom P).ker ↔
      ∀ x : P, (QuotientGroup.mk (φ x) : P ⧸ frattini P) = QuotientGroup.mk x := by
  rw [MonoidHom.mem_ker, MulEquiv.ext_iff]
  constructor
  · intro h x
    exact h (QuotientGroup.mk x)
  · intro h q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact h x

private structure ElemVec (Q : Type u) where
  val : Q

private def elemVecEquiv (Q : Type u) : ElemVec Q ≃ Q where
  toFun := ElemVec.val
  invFun := ElemVec.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
private def elemVecAddCommGroup {Q : Type u} [Group Q]
    (hcomm : ∀ a b : Q, a * b = b * a) : AddCommGroup (ElemVec Q) where
  add a b := ⟨a.val * b.val⟩
  zero := ⟨1⟩
  neg a := ⟨a.val⁻¹⟩
  sub a b := ⟨a.val * b.val⁻¹⟩
  nsmul n a := ⟨a.val ^ n⟩
  zsmul z a := ⟨a.val ^ z⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg ElemVec.mk (mul_assoc _ _ _)
  zero_add a := by cases a; exact congrArg ElemVec.mk (one_mul _)
  add_zero a := by cases a; exact congrArg ElemVec.mk (mul_one _)
  add_comm a b := by cases a; cases b; exact congrArg ElemVec.mk (hcomm _ _)
  neg_add_cancel a := by cases a; exact congrArg ElemVec.mk (inv_mul_cancel _)
  sub_eq_add_neg _ _ := rfl
  nsmul_zero a := by cases a; exact congrArg ElemVec.mk (pow_zero _)
  nsmul_succ n a := by
    cases a; exact congrArg ElemVec.mk (pow_succ _ _)
  zsmul_zero' a := by cases a; exact congrArg ElemVec.mk (zpow_zero _)
  zsmul_succ' n a := by
    cases a
    exact congrArg ElemVec.mk (by
      change _ ^ ((n.succ : ℕ) : ℤ) = _ ^ (n : ℤ) * _
      rw [zpow_natCast, zpow_natCast, pow_succ])
  zsmul_neg' n a := by
    cases a
    exact congrArg ElemVec.mk
      (by change _ ^ Int.negSucc n = (_ ^ ((n.succ : ℕ) : ℤ))⁻¹; rw [zpow_negSucc, zpow_natCast])

@[instance_reducible]
private def elemVecModule {Q : Type u} [Group Q] (hcomm : ∀ a b : Q, a * b = b * a)
    {p : ℕ} (hp : p.Prime) (hpow : ∀ a : Q, a ^ p = 1) :
    @Module (ZMod p) (ElemVec Q) _ (elemVecAddCommGroup hcomm).toAddCommMonoid :=
  let _ : AddCommGroup (ElemVec Q) := elemVecAddCommGroup hcomm
  let _ : Fact p.Prime := ⟨hp⟩
  { smul := fun c a => ⟨a.val ^ c.val⟩
    one_smul := fun a => by
      cases a with
      | mk q =>
        change ElemVec.mk (q ^ (1 : ZMod p).val) = ElemVec.mk q
        rw [ZMod.val_one, pow_one]
    mul_smul := fun c d a => by
      cases a with
      | mk q =>
        change ElemVec.mk (q ^ (c * d).val) = ElemVec.mk ((q ^ d.val) ^ c.val)
        rw [ZMod.val_mul, pow_eq_of_modEq (hpow q) (Nat.mod_modEq _ p), mul_comm, pow_mul]
    smul_zero := fun c => by
      change ElemVec.mk ((1 : Q) ^ c.val) = ElemVec.mk 1
      rw [one_pow]
    smul_add := fun c a b => by
      cases a with
      | mk qa =>
        cases b with
        | mk qb =>
          change ElemVec.mk ((qa * qb) ^ c.val) = ElemVec.mk (qa ^ c.val * qb ^ c.val)
          exact congrArg ElemVec.mk ((show Commute qa qb from hcomm qa qb).mul_pow c.val)
    add_smul := fun c d a => by
      cases a with
      | mk q =>
        change ElemVec.mk (q ^ (c + d).val) = ElemVec.mk (q ^ c.val * q ^ d.val)
        rw [ZMod.val_add, pow_eq_of_modEq (hpow q) (Nat.mod_modEq _ p), pow_add]
    zero_smul := fun a => by
      cases a with
      | mk q =>
        change ElemVec.mk (q ^ (0 : ZMod p).val) = ElemVec.mk 1
        rw [ZMod.val_zero, pow_zero] }

private theorem card_eq_pow_of_basis_fin {p k : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (b : Module.Basis (Fin k) (ZMod p) V) :
    Nat.card V = p ^ k := by
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card p, Fintype.card_fin]

private theorem exists_finBasis_of_finite {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] :
    ∃ d : ℕ, Nonempty (Module.Basis (Fin d) (ZMod p) V) := by
  let b0 := Module.Basis.ofVectorSpace (ZMod p) V
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) V) :=
    Finite.of_injective b0 b0.injective
  have : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod p) V) := Fintype.ofFinite _
  let e := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex (ZMod p) V)
  exact ⟨Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod p) V), ⟨b0.reindex e⟩⟩

private theorem card_filter_eq_natCard_subtype {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Nat.card {x : α // p x} := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).right⟩
      invFun := fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem card_linearIndependent_fin {p d : ℕ} [hp : Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (b : Module.Basis (Fin d) (ZMod p) V) :
    ∀ k : ℕ, k ≤ d →
      ∀ [DecidablePred (fun f : Fin k → V => LinearIndependent (ZMod p) f)],
        (Finset.univ.filter fun f : Fin k → V => LinearIndependent (ZMod p) f).card =
          ∏ j ∈ Finset.range k, (p ^ d - p ^ j) := by
  have hcardV : Fintype.card V = p ^ d := by
    rw [← Nat.card_eq_fintype_card]; exact card_eq_pow_of_basis_fin b
  intro k
  induction k with
  | zero =>
    intro _ _
    rw [Finset.range_zero, Finset.prod_empty]
    have hall : (Finset.univ.filter fun f : Fin 0 → V => LinearIndependent (ZMod p) f) =
        Finset.univ := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact linearIndependent_empty_type
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  | succ k ih =>
    intro hk _
    rw [Finset.prod_range_succ]
    let := Classical.decEq V
    let := Classical.decPred (fun g : Fin k → V => LinearIndependent (ZMod p) g)
    let G := Finset.univ.filter fun g : Fin k → V => LinearIndependent (ZMod p) g
    let extFn (g : Fin k → V) (w : V) : Fin (k + 1) → V :=
      fun i => if h : i.val < k then g ⟨i.val, h⟩ else w
    have hext_cast : ∀ (g : Fin k → V) (w : V) (i : Fin k), extFn g w i.castSucc = g i := by
      intro g w i; simp [extFn, i.isLt]
    have hext_last : ∀ (g : Fin k → V) (w : V), extFn g w (Fin.last k) = w := by
      intro g w; simp [extFn]
    have hext_li : ∀ (g : Fin k → V) (w : V),
        LinearIndependent (ZMod p) (extFn g w) ↔
          LinearIndependent (ZMod p) g ∧ w ∉ Submodule.span (ZMod p) (Set.range g) := by
      intro g w
      constructor
      · intro hli
        have hg : LinearIndependent (ZMod p) g := by
          have hc := hli.comp Fin.castSucc (Fin.castSucc_injective k)
          have hfun : extFn g w ∘ Fin.castSucc = g := funext (hext_cast g w)
          rwa [hfun] at hc
        refine ⟨hg, fun hw => ?_⟩
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hw
        let coeff : Fin (k + 1) → ZMod p :=
          fun i => if h : i.val < k then c ⟨i.val, h⟩ else (-1 : ZMod p)
        have hsum : ∑ i : Fin (k + 1), coeff i • extFn g w i = 0 := by
          rw [Fin.sum_univ_castSucc]
          have h1 : ∑ i : Fin k, coeff i.castSucc • extFn g w i.castSucc = w := by
            rw [← hc]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [coeff, extFn, i.isLt]
          have h2 : coeff (Fin.last k) • extFn g w (Fin.last k) = -w := by
            simp [coeff, extFn]
          rw [h1, h2, add_neg_cancel]
        have hzero := (Fintype.linearIndependent_iff.mp hli) coeff hsum (Fin.last k)
        have hlast : coeff (Fin.last k) = (-1 : ZMod p) := by simp [coeff]
        rw [hlast] at hzero
        exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0) hzero
      · rintro ⟨hg, hw⟩
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        have hlast_zero : c (Fin.last k) = 0 := by
          by_contra hne
          have hw_mem : w ∈ Submodule.span (ZMod p) (Set.range g) := by
            rw [Submodule.mem_span_range_iff_exists_fun]
            refine ⟨fun i => -(c (Fin.last k))⁻¹ * c i.castSucc, ?_⟩
            have h1 : c (Fin.last k) • w = -∑ i : Fin k, c i.castSucc • g i := by
              have hcast : ∑ i : Fin k, c i.castSucc • extFn g w i.castSucc =
                  ∑ i : Fin k, c i.castSucc • g i :=
                Finset.sum_congr rfl fun i _ => by rw [hext_cast]
              rw [hcast, hext_last] at hc
              exact eq_neg_of_add_eq_zero_right hc
            calc ∑ i : Fin k, (-(c (Fin.last k))⁻¹ * c i.castSucc) • g i
                = -(c (Fin.last k))⁻¹ • ∑ i : Fin k, c i.castSucc • g i := by
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
              _ = (c (Fin.last k))⁻¹ • (-∑ i : Fin k, c i.castSucc • g i) := by
                  rw [neg_smul, smul_neg]
              _ = (c (Fin.last k))⁻¹ • (c (Fin.last k) • w) := by rw [← h1]
              _ = w := by rw [← mul_smul, inv_mul_cancel₀ hne, one_smul]
          exact hw hw_mem
        rw [hlast_zero, zero_smul, add_zero] at hc
        have hcast : ∑ i : Fin k, c i.castSucc • g i = 0 := by
          rw [← hc]; exact Finset.sum_congr rfl fun i _ => by rw [hext_cast]
        have hc_prev := Fintype.linearIndependent_iff.mp hg (fun i => c i.castSucc) hcast
        intro i
        by_cases hi : i.val < k
        · have hi_eq : i = (⟨i.val, hi⟩ : Fin k).castSucc := Fin.ext rfl
          rw [hi_eq]; exact hc_prev ⟨i.val, hi⟩
        · have hi_eq : i = Fin.last k := Fin.ext (by simp; omega)
          rw [hi_eq]; exact hlast_zero
    let F (g : Fin k → V) : Finset V :=
      let := Classical.decPred (fun w : V => w ∉ Submodule.span (ZMod p) (Set.range g))
      Finset.univ.filter fun w : V => w ∉ Submodule.span (ZMod p) (Set.range g)
    have hmem_F : ∀ (g : Fin k → V) (w : V),
        w ∈ F g ↔ w ∉ Submodule.span (ZMod p) (Set.range g) := fun g w => by
      dsimp only [F]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hF_card : ∀ g ∈ G, (F g).card = p ^ d - p ^ k := by
      intro g hg
      have hgli : LinearIndependent (ZMod p) g := (Finset.mem_filter.mp hg).right
      let S := Submodule.span (ZMod p) (Set.range g)
      have hS_card : Nat.card S = p ^ k :=
        card_eq_pow_of_basis_fin (Module.Basis.span hgli)
      let := Classical.decPred (fun w : V => w ∈ S)
      have hS_fin : (Finset.univ.filter fun w : V => w ∈ S).card = p ^ k := by
        rw [card_filter_eq_natCard_subtype, hS_card]
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V)) (p := fun w : V => w ∈ S)
      rw [hS_fin, Finset.card_univ, hcardV] at hsum
      have hF_eq : F g = Finset.univ.filter fun w : V => ¬ w ∈ S := by
        ext w; rw [hmem_F]; simp [S]
      rw [hF_eq]; omega
    have hbij : (Finset.univ.filter fun f : Fin (k + 1) → V => LinearIndependent (ZMod p) f).card =
        (G.sigma F).card := by
      refine Finset.card_bij
        (fun f _ => ⟨fun i : Fin k => f i.castSucc, f (Fin.last k)⟩) ?_ ?_ ?_
      · intro f hf
        have hfli : LinearIndependent (ZMod p) f := (Finset.mem_filter.mp hf).right
        have hfeq : extFn (fun i : Fin k => f i.castSucc) (f (Fin.last k)) = f := by
          funext i
          by_cases hi : i.val < k
          · simp only [extFn, hi, ↓reduceDIte]; rfl
          · have hi_eq : i = Fin.last k := Fin.ext (by simp; omega)
            simp only [extFn, hi, ↓reduceDIte]
            exact congrArg f hi_eq.symm
        have hsplit := (hext_li (fun i : Fin k => f i.castSucc) (f (Fin.last k))).mp
          (by rwa [hfeq])
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsplit.left⟩,
           (hmem_F _ _).mpr hsplit.right⟩
      · intro f₁ _ f₂ _ heq
        have h1 : (fun i : Fin k => f₁ i.castSucc) = fun i : Fin k => f₂ i.castSucc :=
          congrArg Sigma.fst heq
        have h2 : f₁ (Fin.last k) = f₂ (Fin.last k) := by
          simpa using congrArg Sigma.snd heq
        funext i
        by_cases hi : i.val < k
        · have hi_eq : i = (⟨i.val, hi⟩ : Fin k).castSucc := Fin.ext rfl
          rw [hi_eq]; exact congrFun h1 ⟨i.val, hi⟩
        · have hi_eq : i = Fin.last k := Fin.ext (by simp; omega)
          rw [hi_eq]; exact h2
      · intro gw hgw
        obtain ⟨hg, hw⟩ := Finset.mem_sigma.mp hgw
        have hli := (hext_li gw.fst gw.snd).mpr
          ⟨(Finset.mem_filter.mp hg).right, (hmem_F _ _).mp hw⟩
        refine ⟨extFn gw.fst gw.snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩, ?_⟩
        refine Sigma.ext ?_ (heq_of_eq (hext_last gw.fst gw.snd))
        funext i; exact hext_cast gw.fst gw.snd i
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hF_card, Finset.sum_const, smul_eq_mul,
      ih (by omega)]

private theorem card_mulAut_of_elemAbelian {Q : Type u} [Group Q] [Finite Q]
    {p d : ℕ} (hp : p.Prime) (hcomm : ∀ q₁ q₂ : Q, q₁ * q₂ = q₂ * q₁)
    (hpow : ∀ q : Q, q ^ p = 1) (hcard : Nat.card Q = p ^ d) :
    Nat.card (MulAut Q) = ∏ j ∈ Finset.range d, (p ^ d - p ^ j) := by
  have : Fact p.Prime := ⟨hp⟩
  let : AddCommGroup (ElemVec Q) := elemVecAddCommGroup hcomm
  let : Module (ZMod p) (ElemVec Q) := elemVecModule hcomm hp hpow
  have : Finite (ElemVec Q) := Finite.of_equiv Q (elemVecEquiv _).symm
  have : Fintype (ElemVec Q) := Fintype.ofFinite _
  let := Classical.decEq (ElemVec Q)
  obtain ⟨d', ⟨b⟩⟩ := exists_finBasis_of_finite (p := p) (V := ElemVec Q)
  have hd'_eq : d' = d := by
    have h1 : p ^ d' = p ^ d := by
      rw [← hcard, ← Nat.card_congr (elemVecEquiv Q)]
      exact (card_eq_pow_of_basis_fin b).symm
    exact Nat.pow_right_injective hp.two_le h1
  rcases hd'_eq.symm with rfl
  let := Classical.decPred (fun f : Fin d → ElemVec Q => LinearIndependent (ZMod p) f)
  let toLin (ψ : MulAut Q) : ElemVec Q ≃ₗ[ZMod p] ElemVec Q :=
    { toFun := fun v => ⟨ψ v.val⟩
      invFun := fun v => ⟨ψ.symm v.val⟩
      left_inv := fun v => by cases v; exact congrArg ElemVec.mk (ψ.symm_apply_apply _)
      right_inv := fun v => by cases v; exact congrArg ElemVec.mk (ψ.apply_symm_apply _)
      map_add' := fun u v => congrArg ElemVec.mk (ψ.map_mul u.val v.val)
      map_smul' := fun c v => congrArg ElemVec.mk (map_pow ψ v.val c.val) }
  let fromLin (e : ElemVec Q ≃ₗ[ZMod p] ElemVec Q) : MulAut Q :=
    { toFun := fun q => (e ⟨q⟩).val
      invFun := fun q => (e.symm ⟨q⟩).val
      left_inv := fun q => congrArg ElemVec.val (e.symm_apply_apply ⟨q⟩)
      right_inv := fun q => congrArg ElemVec.val (e.apply_symm_apply ⟨q⟩)
      map_mul' := fun q₁ q₂ => congrArg ElemVec.val (e.map_add ⟨q₁⟩ ⟨q₂⟩) }
  have hbij_li :
      Function.Bijective
        (fun ψ : MulAut Q =>
          (⟨fun i : Fin d => (toLin ψ) (b i),
            b.linearIndependent.map' (toLin ψ).toLinearMap (toLin ψ).ker⟩ :
            {f : Fin d → ElemVec Q // LinearIndependent (ZMod p) f})) := by
    constructor
    · intro ψ₁ ψ₂ heq
      have hlin : toLin ψ₁ = toLin ψ₂ := by
        apply LinearEquiv.toLinearMap_injective
        refine b.ext fun i => ?_
        exact congrFun (congrArg Subtype.val heq) i
      apply MulEquiv.ext
      intro q
      exact congrArg ElemVec.val (congrArg (fun e => e ⟨q⟩) hlin)
    · rintro ⟨f, hf⟩
      have hspan_top : Submodule.span (ZMod p) (Set.range f) = ⊤ := by
        set S := Submodule.span (ZMod p) (Set.range f)
        have hS_card : Nat.card S = p ^ d := card_eq_pow_of_basis_fin (Module.Basis.span hf)
        have hV_card : Nat.card (ElemVec Q) = p ^ d := card_eq_pow_of_basis_fin b
        let := Classical.decPred (fun v : ElemVec Q => v ∈ S)
        have hS_fin : (Finset.univ.filter fun v : ElemVec Q => v ∈ S).card =
            Fintype.card (ElemVec Q) := by
          rw [card_filter_eq_natCard_subtype, ← Nat.card_eq_fintype_card, hV_card, hS_card]
        have hall := Finset.eq_univ_of_card _ hS_fin
        rw [eq_top_iff]
        intro v _
        have hv : v ∈ Finset.univ.filter fun v : ElemVec Q => v ∈ S := by
          rw [hall]; exact Finset.mem_univ v
        exact (Finset.mem_filter.mp hv).right
      let bf : Module.Basis (Fin d) (ZMod p) (ElemVec Q) :=
        Module.Basis.mk hf (le_of_eq hspan_top.symm)
      let e := b.equiv bf (Equiv.refl (Fin d))
      refine ⟨fromLin e, Subtype.ext (funext fun i => ?_)⟩
      change ElemVec.mk (e (b i)).val = f i
      rw [b.equiv_apply]
      simp [bf]
  rw [Nat.card_congr (Equiv.ofBijective _ hbij_li), ← card_filter_eq_natCard_subtype]
  exact card_linearIndependent_fin b d le_rfl

private theorem exists_pow_eq_of_forall_prime_dvd {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q = p) → ∃ k : ℕ, m = p ^ k := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hprim
    by_cases hm1 : m = 1
    · exact ⟨0, by rw [hm1, pow_zero]⟩
    · have hmin_prime : m.minFac.Prime := Nat.minFac_prime hm1
      have hmin_dvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hp_eq : m.minFac = p := hprim m.minFac hmin_prime hmin_dvd
      have hp_dvd : p ∣ m := hp_eq ▸ hmin_dvd
      have hm_div_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hp_dvd) hp.pos
      have hm_div_lt : m / p < m := Nat.div_lt_self hm hp.one_lt
      obtain ⟨k, hk⟩ := ih (m / p) hm_div_lt hm_div_pos
        (fun q hq hq_dvd => hprim q hq (hq_dvd.trans (Nat.div_dvd_of_dvd hp_dvd)))
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, ← hk, Nat.div_mul_cancel hp_dvd]

private theorem burnside_pGroup_basis_core (P : Type u) [Group P] [Fintype P] [DecidableEq P]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card P = p ^ n) :
    let d := burnsideRank p P
    frattini P =
        Subgroup.closure
          ({y : P | ∃ x : P, x ^ p = y} ∪ ((⁅(⊤ : Subgroup P), ⊤⁆ : Subgroup P) : Set P)) ∧
      d ≤ n ∧
      Nat.card (P ⧸ frattini P) = p ^ d ∧
      (∀ q₁ q₂ : P ⧸ frattini P, q₁ * q₂ = q₂ * q₁) ∧
      (∀ q : P ⧸ frattini P, q ^ p = 1) ∧
      (∃ S : Finset P, Subgroup.closure (S : Set P) = ⊤ ∧ S.card = d) ∧
      (∀ S : Finset P, Subgroup.closure (S : Set P) = ⊤ →
        (∀ x ∈ S, Subgroup.closure ((S.erase x : Finset P) : Set P) ≠ ⊤) → S.card = d) ∧
      (IsCyclic P ↔ d ≤ 1) := by
  intro d
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p P := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hcard])
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have hmax_norm : ∀ M : Subgroup P, IsCoatom M → M.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := P)).out 1 3 rfl rfl).mp hnil
  have hcomm_le_phi : (⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ : Subgroup P) ≤ frattini P :=
    (wielandt_isNilpotent_iff_commutator_le_frattini P).mp hnil
  set B : Subgroup P :=
    Subgroup.closure
      ({y : P | ∃ x : P, x ^ p = y} ∪ ((⁅(⊤ : Subgroup P), ⊤⁆ : Subgroup P) : Set P))
  have hcomm_le_B : (⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ : Subgroup P) ≤ B := by
    intro g hg
    exact Subgroup.subset_closure (Or.inr hg)
  have hB_norm : B.Normal := normal_of_commutator_le hcomm_le_B
  have hB_le_phi : B ≤ frattini P := by
    refine le_iInf₂ fun M hM => ?_
    have hM_norm : M.Normal := hmax_norm M hM
    have hM_idx : M.index = p := (IsPGroup.isCoatom_iff_index_eq_prime hP).mp hM
    have hM_comm : (⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ : Subgroup P) ≤ M :=
      hcomm_le_phi.trans (frattini_le_coatom hM)
    rw [Subgroup.closure_le]
    rintro y (⟨x, rfl⟩ | hy)
    · change x ^ p ∈ M
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      have : Fintype (P ⧸ M) := Fintype.ofFinite _
      have hcard_q : Fintype.card (P ⧸ M) = p := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hM_idx]
      rw [← hcard_q]
      exact pow_card_eq_one
    · exact hM_comm hy
  have hcomm_B : ∀ q₁ q₂ : P ⧸ B, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    rw [← commutatorElement_eq_one_iff_mul_comm]
    have hmk : ⁅(QuotientGroup.mk x₁ : P ⧸ B), (QuotientGroup.mk x₂ : P ⧸ B)⁆ =
        QuotientGroup.mk ⁅x₁, x₂⁆ :=
      (map_commutatorElement (QuotientGroup.mk' B) x₁ x₂).symm
    rw [hmk, QuotientGroup.eq_one_iff]
    exact hcomm_le_B (Subgroup.commutator_mem_commutator trivial trivial)
  have hpow_B : ∀ q : P ⧸ B, q ^ p = 1 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  have hphi_le_B : frattini P ≤ B := by
    intro g hg
    by_contra hgB
    let : AddCommGroup (ElemVec (P ⧸ B)) := elemVecAddCommGroup hcomm_B
    let : Module (ZMod p) (ElemVec (P ⧸ B)) := elemVecModule hcomm_B hp hpow_B
    let πB : P → ElemVec (P ⧸ B) := fun x => ⟨QuotientGroup.mk x⟩
    have hπB_one : πB 1 = 0 := rfl
    have hπB_mul : ∀ x y : P, πB (x * y) = πB x + πB y := fun _ _ => rfl
    have hπB_inv : ∀ x : P, πB x⁻¹ = -πB x := fun _ => rfl
    have hπB_pow : ∀ (x : P) (c : ZMod p), πB (x ^ c.val) = c • πB x := fun _ _ => rfl
    have hv_ne : πB g ≠ 0 := by
      intro h0
      exact hgB ((QuotientGroup.eq_one_iff g).mp (congrArg ElemVec.val h0))
    obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl
      (Submodule.span (ZMod p) ({πB g} : Set (ElemVec (P ⧸ B))))
    let M : Subgroup P :=
      { carrier := {x : P | πB x ∈ W}
        one_mem' := by change πB 1 ∈ W; rw [hπB_one]; exact W.zero_mem
        mul_mem' := fun hx hy => by change πB (_ * _) ∈ W; rw [hπB_mul]; exact W.add_mem hx hy
        inv_mem' := fun hx => by change πB _⁻¹ ∈ W; rw [hπB_inv]; exact W.neg_mem hx }
    have hM_idx : M.index = p := by
      rw [Subgroup.index_eq_card]
      have hbij :
          Function.Bijective (fun c : ZMod p => (QuotientGroup.mk (g ^ c.val) : P ⧸ M)) := by
        constructor
        · intro c₁ c₂ heq
          have hmem : (g ^ c₁.val)⁻¹ * g ^ c₂.val ∈ M := QuotientGroup.eq.mp heq
          have hW : (c₂ - c₁) • πB g ∈ W := by
            have h1 : πB ((g ^ c₁.val)⁻¹ * g ^ c₂.val) ∈ W := hmem
            rw [hπB_mul, hπB_inv, hπB_pow, hπB_pow, add_comm, ← sub_eq_add_neg, ← sub_smul] at h1
            exact h1
          have hS : (c₂ - c₁) • πB g ∈ Submodule.span (ZMod p) ({πB g} : Set (ElemVec (P ⧸ B))) :=
            Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          have h0 : (c₂ - c₁) • πB g = 0 := by
            have hbot : (c₂ - c₁) • πB g ∈
                Submodule.span (ZMod p) ({πB g} : Set (ElemVec (P ⧸ B))) ⊓ W := ⟨hS, hW⟩
            rw [hcompl.inf_eq_bot] at hbot
            exact hbot
          rcases smul_eq_zero.mp h0 with hsub | hv0
          · exact (sub_eq_zero.mp hsub).symm
          · exact absurd hv0 hv_ne
        · intro q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          have htop : πB x ∈ Submodule.span (ZMod p) ({πB g} : Set (ElemVec (P ⧸ B))) ⊔ W := by
            rw [hcompl.sup_eq_top]; trivial
          obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp htop
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
          refine ⟨c, QuotientGroup.eq.mpr ?_⟩
          change πB ((g ^ c.val)⁻¹ * x) ∈ W
          rw [hπB_mul, hπB_inv, hπB_pow, ← huw]
          simpa using hw
      rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, ZMod.card p]
    have hM_max : IsCoatom M :=
      Subgroup.isCoatom_of_index_prime (by rw [hM_idx]; exact hp)
    have hgM : g ∈ M := frattini_le_coatom hM_max hg
    have hgS : πB g ∈ Submodule.span (ZMod p) ({πB g} : Set (ElemVec (P ⧸ B))) :=
      Submodule.subset_span rfl
    have hbot : πB g ∈ Submodule.span (ZMod p) ({πB g} : Set (ElemVec (P ⧸ B))) ⊓ W :=
      ⟨hgS, hgM⟩
    rw [hcompl.inf_eq_bot] at hbot
    exact hv_ne hbot
  have hphi_eq : frattini P = B := le_antisymm hphi_le_B hB_le_phi
  have hcomm_phi : ∀ q₁ q₂ : P ⧸ frattini P, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    rw [← commutatorElement_eq_one_iff_mul_comm]
    have hmk : ⁅(QuotientGroup.mk x₁ : P ⧸ frattini P),
          (QuotientGroup.mk x₂ : P ⧸ frattini P)⁆ =
        QuotientGroup.mk ⁅x₁, x₂⁆ :=
      (map_commutatorElement (QuotientGroup.mk' (frattini P)) x₁ x₂).symm
    rw [hmk, QuotientGroup.eq_one_iff, hphi_eq]
    exact hcomm_le_B (Subgroup.commutator_mem_commutator trivial trivial)
  have hpow_phi : ∀ q : P ⧸ frattini P, q ^ p = 1 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hphi_eq]
    exact Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  -- Equip `V := ElemVec (P ⧸ frattini P)` with its `ZMod p`-vector space structure
  let : AddCommGroup (ElemVec (P ⧸ frattini P)) := elemVecAddCommGroup hcomm_phi
  let : Module (ZMod p) (ElemVec (P ⧸ frattini P)) :=
    elemVecModule hcomm_phi hp hpow_phi
  have : Finite (ElemVec (P ⧸ frattini P)) :=
    Finite.of_equiv (P ⧸ frattini P) (elemVecEquiv _).symm
  obtain ⟨d₀, ⟨b⟩⟩ := exists_finBasis_of_finite (p := p) (V := ElemVec (P ⧸ frattini P))
  have hcard_quot0 : Nat.card (P ⧸ frattini P) = p ^ d₀ := by
    rw [← Nat.card_congr (elemVecEquiv (P ⧸ frattini P))]
    exact card_eq_pow_of_basis_fin b
  have hd_eq : d = d₀ := by
    dsimp only [d, burnsideRank]
    rw [hcard_quot0, Nat.log_pow hp.one_lt]
  subst hd_eq
  have hd_le : d ≤ n := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini P)
    rw [Nat.card_eq_fintype_card, hcard, hcard_quot0] at hmul
    have hdvd : p ^ d ∣ p ^ n := ⟨Nat.card (frattini P), hmul⟩
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  let π : P → ElemVec (P ⧸ frattini P) := fun x => ⟨QuotientGroup.mk x⟩
  have hclosure_iff_span : ∀ T : Set P,
      Subgroup.closure T = ⊤ ↔ Submodule.span (ZMod p) (π '' T) = ⊤ := by
    intro T
    rw [← frattini_closure_union_eq_top_iff]
    constructor
    · intro htop
      set W := Submodule.span (ZMod p) (π '' T)
      let H : Subgroup P :=
        { carrier := {x : P | π x ∈ W}
          one_mem' := W.zero_mem
          mul_mem' := fun hx hy => W.add_mem hx hy
          inv_mem' := fun hx => W.neg_mem hx }
      have hle : Subgroup.closure (T ∪ (frattini P : Set P)) ≤ H := by
        rw [Subgroup.closure_le]
        rintro x (hx | hx)
        · exact Submodule.subset_span ⟨x, hx, rfl⟩
        · change π x ∈ W
          have h0 : π x = 0 := congrArg ElemVec.mk ((QuotientGroup.eq_one_iff x).mpr hx)
          rw [h0]; exact W.zero_mem
      rw [htop] at hle
      rw [eq_top_iff]
      intro v _
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective v.val
      have hv_eq : v = π x := by cases v; exact congrArg ElemVec.mk hx.symm
      rw [hv_eq]
      exact hle trivial
    · intro hspan
      set H := Subgroup.closure (T ∪ (frattini P : Set P))
      let W' : Submodule (ZMod p) (ElemVec (P ⧸ frattini P)) :=
        { carrier := {v | ∃ h ∈ H, π h = v}
          add_mem' := by
            rintro _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
            exact ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, rfl⟩
          zero_mem' := ⟨1, H.one_mem, rfl⟩
          smul_mem' := by
            rintro c _ ⟨h, hh, rfl⟩
            exact ⟨h ^ c.val, H.pow_mem hh c.val, rfl⟩ }
      have hsub : Submodule.span (ZMod p) (π '' T) ≤ W' := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, Subgroup.subset_closure (Or.inl hx), rfl⟩
      rw [hspan] at hsub
      rw [eq_top_iff]
      intro g _
      obtain ⟨h, hh, hπ⟩ := hsub (show π g ∈ (⊤ : Submodule (ZMod p) _) from trivial)
      have hdiff : h⁻¹ * g ∈ frattini P :=
        QuotientGroup.eq.mp (congrArg ElemVec.val hπ)
      have hdiff_H : h⁻¹ * g ∈ H := Subgroup.subset_closure (Or.inr hdiff)
      have hg_eq : g = h * (h⁻¹ * g) := by group
      rw [hg_eq]
      exact H.mul_mem hh hdiff_H
  -- Lift basis `b : Fin d → V` to a generating `Finset P` of card `d`
  have hex_lift : ∀ i : Fin d, ∃ x : P, π x = b i := fun i => by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (b i).val
    exact ⟨x, by cases hbi : b i; exact congrArg ElemVec.mk (by simpa [hbi] using hx)⟩
  choose x hx using hex_lift
  have hx_inj : Function.Injective x := fun i j hij =>
    b.injective (by rw [← hx i, ← hx j, hij])
  have hex_gen : ∃ S : Finset P, Subgroup.closure (S : Set P) = ⊤ ∧ S.card = d := by
    refine ⟨Finset.univ.image x, ?_, ?_⟩
    · rw [hclosure_iff_span]
      have himg : π '' ((Finset.univ.image x : Finset P) : Set P) = Set.range b := by
        ext v
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image,
          Set.mem_range]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hx i).symm⟩
        · rintro ⟨i, rfl⟩; exact ⟨x i, ⟨i, rfl⟩, hx i⟩
      rw [himg, b.span_eq]
    · rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  -- Every minimal generating `Finset S` has card `d`
  have hmin_card : ∀ S : Finset P, Subgroup.closure (S : Set P) = ⊤ →
      (∀ a ∈ S, Subgroup.closure ((S.erase a : Finset P) : Set P) ≠ ⊤) → S.card = d := by
    intro S hS_gen hS_min
    have hS_span : Submodule.span (ZMod p) (Set.range fun s : S => π s.val) = ⊤ := by
      have hr : Set.range (fun s : S => π s.val) = π '' (S : Set P) := by
        ext v; simp
      rw [hr]
      exact (hclosure_iff_span (S : Set P)).mp hS_gen
    have hS_li : LinearIndependent (ZMod p) (fun s : S => π s.val) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      by_contra hca
      have hpi_mem : π a.val ∈
          Submodule.span (ZMod p) (π '' ((S.erase a.val : Finset P) : Set P)) := by
        have hsum_split : c a • π a.val + ∑ s ∈ Finset.univ.erase a, c s • π s.val = 0 := by
          rw [← hc]
          exact Finset.add_sum_erase Finset.univ (fun s : S => c s • π s.val) (Finset.mem_univ a)
        have hpi_eq : π a.val =
            ∑ s ∈ Finset.univ.erase a, (-(c a)⁻¹ * c s) • π s.val := by
          have h1 : c a • π a.val = -∑ s ∈ Finset.univ.erase a, c s • π s.val :=
            eq_neg_of_add_eq_zero_left hsum_split
          calc π a.val = (c a)⁻¹ • (c a • π a.val) := by
                rw [← mul_smul, inv_mul_cancel₀ hca, one_smul]
            _ = (c a)⁻¹ • (-∑ s ∈ Finset.univ.erase a, c s • π s.val) := by rw [h1]
            _ = -(c a)⁻¹ • ∑ s ∈ Finset.univ.erase a, c s • π s.val := by
                rw [smul_neg, neg_smul]
            _ = ∑ s ∈ Finset.univ.erase a, (-(c a)⁻¹ * c s) • π s.val := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun s _ => by rw [mul_smul]
        rw [hpi_eq]
        refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        have hne : s.val ≠ a.val := fun h => (Finset.mem_erase.mp hs).left (Subtype.ext h)
        exact ⟨s.val, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, s.property⟩), rfl⟩
      have herase_top :
          Submodule.span (ZMod p) (π '' ((S.erase a.val : Finset P) : Set P)) = ⊤ := by
        rw [eq_top_iff, ← (hclosure_iff_span (S : Set P)).mp hS_gen, Submodule.span_le]
        rintro _ ⟨y, hy, rfl⟩
        by_cases hya : y = a.val
        · rw [hya]; exact hpi_mem
        · exact Submodule.subset_span ⟨y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hya, hy⟩), rfl⟩
      exact hS_min a.val a.property ((hclosure_iff_span _).mpr herase_top)
    let bS : Module.Basis S (ZMod p) (ElemVec (P ⧸ frattini P)) :=
      Module.Basis.mk hS_li (le_of_eq hS_span.symm)
    have hcard_S : p ^ S.card = p ^ d := by
      have h1 : Nat.card (ElemVec (P ⧸ frattini P)) = p ^ S.card := by
        rw [Nat.card_congr bS.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
          ZMod.card p, Fintype.card_coe]
      have h2 : Nat.card (ElemVec (P ⧸ frattini P)) = p ^ d :=
        card_eq_pow_of_basis_fin b
      rw [← h1, h2]
    exact Nat.pow_right_injective hp.two_le hcard_S
  -- `IsCyclic P ↔ d ≤ 1`
  have hcyc_iff : IsCyclic P ↔ d ≤ 1 := by
    constructor
    · intro hcyc
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P)
      have hgen_g : Subgroup.closure (({g} : Finset P) : Set P) = ⊤ := by
        rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure, eq_top_iff]
        intro y _; exact hg y
      by_cases hempty : Subgroup.closure ((∅ : Finset P) : Set P) = ⊤
      · have hd0 : (∅ : Finset P).card = d := hmin_card ∅ hempty (fun _ h => by simp at h)
        simp only [Finset.card_empty] at hd0
        omega
      · have hd1 : ({g} : Finset P).card = d := by
          refine hmin_card {g} hgen_g fun a ha => ?_
          rw [Finset.mem_singleton.mp ha, Finset.erase_singleton]
          exact hempty
        simp only [Finset.card_singleton] at hd1
        omega
    · intro hd1
      obtain ⟨S, hS_gen, hS_card⟩ := hex_gen
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with hd0 | hd1'
      · have hSe : S = ∅ := Finset.card_eq_zero.mp (hS_card.trans hd0)
        rw [hSe, Finset.coe_empty, Subgroup.closure_empty] at hS_gen
        refine ⟨1, fun y => ⟨0, ?_⟩⟩
        have hy : y ∈ (⊥ : Subgroup P) := by rw [hS_gen]; trivial
        rw [Subgroup.mem_bot] at hy
        dsimp only; rw [zpow_zero, hy]
      · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp (hS_card.trans hd1')
        rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] at hS_gen
        exact ⟨g, fun y => Subgroup.mem_zpowers_iff.mp (by rw [hS_gen]; trivial)⟩
  exact ⟨hphi_eq, hd_le, hcard_quot0, hcomm_phi, hpow_phi, hex_gen, hmin_card, hcyc_iff⟩

/-- **Burnside's Frattini subgroup characterization (1911):** for every finite `p`-group `P`,
`frattini P` is generated by `p`-th powers and commutators. -/
theorem frattini_eq_closure_pow_sup_commutator (P : Type u) [Group P] [Fintype P]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card P = p ^ n) :
    frattini P =
      Subgroup.closure
        ({y : P | ∃ x : P, x ^ p = y} ∪ ((⁅(⊤ : Subgroup P), ⊤⁆ : Subgroup P) : Set P)) := by
  classical
  exact (burnside_pGroup_basis_core P hp hcard).left

/-- For a finite `p`-group `P` of order `p ^ n`, `burnsideRank p P ≤ n`. -/
theorem burnsideRank_le (P : Type u) [Group P] [Fintype P]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card P = p ^ n) :
    burnsideRank p P ≤ n := by
  classical
  exact (burnside_pGroup_basis_core P hp hcard).right.left

/-- The Frattini quotient `P ⧸ frattini P` of a finite `p`-group has order
`p ^ burnsideRank p P`. -/
theorem card_frattiniQuot_eq_pow_burnsideRank (P : Type u) [Group P] [Fintype P]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card P = p ^ n) :
    Nat.card (P ⧸ frattini P) = p ^ burnsideRank p P := by
  classical
  exact (burnside_pGroup_basis_core P hp hcard).right.right.left

/-- The Frattini quotient `P ⧸ frattini P` of a finite `p`-group is abelian. -/
theorem frattiniQuot_mul_comm (P : Type u) [Group P] [Fintype P]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card P = p ^ n)
    (q₁ q₂ : P ⧸ frattini P) : q₁ * q₂ = q₂ * q₁ := by
  classical
  exact (burnside_pGroup_basis_core P hp hcard).right.right.right.left q₁ q₂

/-- The Frattini quotient `P ⧸ frattini P` of a finite `p`-group has exponent dividing `p`. -/
theorem frattiniQuot_pow_eq_one (P : Type u) [Group P] [Fintype P]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card P = p ^ n)
    (q : P ⧸ frattini P) : q ^ p = 1 := by
  classical
  exact (burnside_pGroup_basis_core P hp hcard).right.right.right.right.left q

/-- Every finite `p`-group `P` admits a generating `Finset` of cardinality `burnsideRank p P`. -/
theorem exists_finset_closure_eq_top_card_eq_burnsideRank (P : Type u) [Group P] [Fintype P]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card P = p ^ n) :
    ∃ S : Finset P, Subgroup.closure (S : Set P) = ⊤ ∧ S.card = burnsideRank p P := by
  classical
  exact (burnside_pGroup_basis_core P hp hcard).right.right.right.right.right.left

/-- **Burnside's basis theorem (1911):** every inclusion-minimal generating `Finset S` of a finite
`p`-group `P` has exact cardinality `burnsideRank p P`. -/
theorem card_eq_burnsideRank_of_minimal_generating (P : Type u) [Group P] [Fintype P]
    [DecidableEq P] {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card P = p ^ n)
    {S : Finset P} (hgen : Subgroup.closure (S : Set P) = ⊤)
    (hmin : ∀ x ∈ S, Subgroup.closure ((S.erase x : Finset P) : Set P) ≠ ⊤) :
    S.card = burnsideRank p P :=
  (burnside_pGroup_basis_core P hp hcard).right.right.right.right.right.right.left S hgen hmin

/-- A finite `p`-group `P` is cyclic iff `burnsideRank p P ≤ 1`. -/
theorem isCyclic_iff_burnsideRank_le_one (P : Type u) [Group P] [Fintype P]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card P = p ^ n) :
    IsCyclic P ↔ burnsideRank p P ≤ 1 := by
  classical
  exact (burnside_pGroup_basis_core P hp hcard).right.right.right.right.right.right.right

/-- **Hall–Burnside `p`-group automorphism divisibility theorem (1911/1913/1933):** for EVERY finite
`p`-group `P` of order `p ^ n` with `d = burnsideRank p P`, the kernel `K` of `MulAut P` acting on
the Burnside quotient `P ⧸ frattini P` is a `p`-group of order dividing `p ^ (d * (n - d))`, and
`Nat.card (MulAut P)` divides `p ^ (d * (n - d)) * ∏ j ∈ Finset.range d, (p ^ d - p ^ j)`. -/
theorem hall_burnside_card_mulAut_dvd (P : Type u) [Group P] [Fintype P]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card P = p ^ n) :
    let d := burnsideRank p P
    let K := (frattiniQuotAutHom P).ker
    IsPGroup p K ∧
      Nat.card K ∣ p ^ (d * (n - d)) ∧
      Nat.card (MulAut P) ∣
        p ^ (d * (n - d)) * ∏ j ∈ Finset.range d, (p ^ d - p ^ j) := by
  intro d K
  have : Fact p.Prime := ⟨hp⟩
  let := Classical.decEq P
  have hd_le := burnsideRank_le P hp hcard
  have hcard_quot := card_frattiniQuot_eq_pow_burnsideRank P hp hcard
  have hcomm_phi := frattiniQuot_mul_comm P hp hcard
  have hpow_phi := frattiniQuot_pow_eq_one P hp hcard
  have hex_gen := exists_finset_closure_eq_top_card_eq_burnsideRank P hp hcard
  have hcard_phi : Nat.card (frattini P) = p ^ (n - d) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini P)
    rw [Nat.card_eq_fintype_card, hcard, hcard_quot] at hmul
    have hpow : p ^ n = p ^ d * p ^ (n - d) := by
      rw [← pow_add, Nat.add_sub_of_le hd_le]
    rw [hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos d) hmul.symm
  have : Finite (MulAut P) :=
    Finite.of_injective (fun φ : MulAut P => (φ : P → P)) DFunLike.coe_injective
  have : Finite K := Subtype.finite
  have : Finite (MulAut (P ⧸ frattini P)) :=
    Finite.of_injective (fun ψ : MulAut (P ⧸ frattini P) =>
      (ψ : P ⧸ frattini P → P ⧸ frattini P)) DFunLike.coe_injective
  -- Choose a `d`-element generating family `x : Fin d → P`
  obtain ⟨S, hS_gen, hS_card⟩ := hex_gen
  let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let x : Fin d → P := fun i => (eS i).val
  have hx_gen : Subgroup.closure (Set.range x) = ⊤ := by
    have hrange : Set.range x = (S : Set P) := by
      ext g
      simp only [Set.mem_range, x, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩; exact (eS i).property
      · intro hg; exact ⟨eS.symm ⟨g, hg⟩, by simp⟩
    rw [hrange, hS_gen]
  -- Helper: two automorphisms agreeing on `Set.range x` are equal
  have heq_of_eq_on_x : ∀ φ₁ φ₂ : MulAut P, (∀ i : Fin d, φ₁ (x i) = φ₂ (x i)) → φ₁ = φ₂ := by
    intro φ₁ φ₂ heq
    apply MulEquiv.ext
    intro g
    have hg : g ∈ Subgroup.closure (Set.range x) := by rw [hx_gen]; trivial
    refine Subgroup.closure_induction (p := fun y _ => φ₁ y = φ₂ y) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩; exact heq i
    · rw [map_one, map_one]
    · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]
    · intro a _ ha; rw [map_inv, map_inv, ha]
  -- Injection `K ↪ (Fin d → frattini P)` yields `Nat.card K ≤ p ^ (d * (n - d))`
  have hK_le : Nat.card K ≤ p ^ (d * (n - d)) := by
    let f : K → (Fin d → frattini P) := fun φ i =>
      ⟨(x i)⁻¹ * φ.val (x i), QuotientGroup.eq.mp
        (((frattiniQuotAutHom_mem_ker_iff φ.val).mp φ.property (x i)).symm)⟩
    have hf_inj : Function.Injective f := by
      intro φ₁ φ₂ h12
      apply Subtype.ext
      refine heq_of_eq_on_x φ₁.val φ₂.val fun i => ?_
      have hi : (x i)⁻¹ * φ₁.val (x i) = (x i)⁻¹ * φ₂.val (x i) :=
        congrArg Subtype.val (congrFun h12 i)
      exact mul_left_cancel hi
    have hcard_cod : Nat.card (Fin d → frattini P) = p ^ (d * (n - d)) := by
      have : Fintype (frattini P) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, hcard_phi, ← pow_mul, mul_comm]
    exact (Nat.card_le_card_of_injective f hf_inj).trans_eq hcard_cod
  -- Every prime divisor of `Nat.card K` equals `p`
  have hK_prime : ∀ q : ℕ, q.Prime → q ∣ Nat.card K → q = p := by
    intro q hq hq_dvd
    by_contra hqp
    have : Fintype K := Fintype.ofFinite K
    let := Classical.decEq K
    have hq_frob : q ∣ (Finset.univ.filter fun φ : K => φ ^ q = 1).card :=
      frobenius_dvd_card_pow_eq_one K (by rw [← Nat.card_eq_fintype_card]; exact hq_dvd)
    have h1_mem : (1 : K) ∈ Finset.univ.filter fun φ : K => φ ^ q = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow q⟩
    have hpos : 0 < (Finset.univ.filter fun φ : K => φ ^ q = 1).card :=
      Finset.card_pos.mpr ⟨1, h1_mem⟩
    have hge_q : q ≤ (Finset.univ.filter fun φ : K => φ ^ q = 1).card :=
      Nat.le_of_dvd hpos hq_frob
    have hge2 : 1 < (Finset.univ.filter fun φ : K => φ ^ q = 1).card :=
      lt_of_lt_of_le hq.one_lt hge_q
    obtain ⟨φ, hφ_mem, hφ_ne1⟩ := Finset.exists_mem_ne hge2 (1 : K)
    have hφq : φ ^ q = 1 := (Finset.mem_filter.mp hφ_mem).right
    have hφ_val_q : φ.val ^ q = 1 := by
      have := congrArg Subtype.val hφq; simpa using this
    have hφ_val_ne1 : φ.val ≠ 1 := fun h => hφ_ne1 (Subtype.ext h)
    -- On each coset `C_i = x i • Φ(P)`, `φ.val` fixes at least one element `y i`
    have hex_fix : ∀ i : Fin d,
        ∃ y : P, (QuotientGroup.mk y : P ⧸ frattini P) = QuotientGroup.mk (x i) ∧
          φ.val y = y := by
      intro i
      let := Classical.decEq (P ⧸ frattini P)
      let Ci : Finset P :=
        Finset.univ.filter fun y : P =>
          (QuotientGroup.mk y : P ⧸ frattini P) = QuotientGroup.mk (x i)
      have hCi_card : Ci.card = p ^ (n - d) := by
        have : Fintype (frattini P) := Fintype.ofFinite _
        rw [← hcard_phi, Nat.card_eq_fintype_card]
        symm
        refine Finset.card_bij (fun z _ => x i * z.val) ?_ ?_ ?_
        · intro z _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z.val).mpr z.property, mul_one]
        · intro z₁ _ z₂ _ heq
          exact Subtype.ext (mul_left_cancel heq)
        · intro y hy
          have hmem : (x i)⁻¹ * y ∈ frattini P :=
            QuotientGroup.eq.mp (Finset.mem_filter.mp hy).right.symm
          exact ⟨⟨(x i)⁻¹ * y, hmem⟩, Finset.mem_univ _, by group⟩
      have hφ_maps : ∀ y ∈ Ci, φ.val y ∈ Ci := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [(frattiniQuotAutHom_mem_ker_iff φ.val).mp φ.property y, hy.right]
      have hφ_pow_maps : ∀ (k : ℕ) (y : P), y ∈ Ci → (φ.val ^ k) y ∈ Ci := by
        intro k
        induction k with
        | zero => intro y hy; simpa using hy
        | succ k ih =>
          intro y hy
          rw [pow_succ']
          exact hφ_maps _ (ih y hy)
      by_contra hnofix
      push Not at hnofix
      -- Every orbit under `⟨φ.val⟩` in `Ci` has exact size `q`
      let orb (y : P) : Finset P := Finset.univ.image fun j : Fin q => (φ.val ^ j.val) y
      have horb_card : ∀ y ∈ Ci, (orb y).card = q := by
        intro y hy
        have hnotfix_y : φ.val y ≠ y :=
          hnofix y (Finset.mem_filter.mp hy).right
        have hinj : Function.Injective (fun j : Fin q => (φ.val ^ j.val) y) := by
          intro j₁ j₂ heq
          dsimp only at heq
          by_contra hne
          have hne_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
          have hstep_lt : ∀ a b : Fin q, a.val < b.val →
              (φ.val ^ a.val) y = (φ.val ^ b.val) y →
              ∃ m : ℕ, 0 < m ∧ m < q ∧ (φ.val ^ m) y = y := fun a b hlt hab => by
            refine ⟨b.val - a.val, by omega, by omega, ?_⟩
            have h2 : (φ.val ^ a.val) ((φ.val ^ (b.val - a.val)) y) = (φ.val ^ a.val) y := by
              change ((φ.val ^ a.val) * (φ.val ^ (b.val - a.val))) y = _
              rw [← pow_add, add_comm, Nat.sub_add_cancel hlt.le]
              exact hab.symm
            exact (φ.val ^ a.val).injective h2
          have hstep : ∃ m : ℕ, 0 < m ∧ m < q ∧ (φ.val ^ m) y = y := by
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · exact hstep_lt j₁ j₂ hlt heq
            · exact hstep_lt j₂ j₁ hgt heq.symm
          obtain ⟨m, hm_pos, hm_lt, hm_fix⟩ := hstep
          have hcop : Nat.Coprime m q :=
            Nat.coprime_comm.mp
              ((hq.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hm_pos hm_lt))
          obtain ⟨u, hu⟩ := exists_mul_modEq_one hcop
          have hpow_fix : ∀ r : ℕ, (φ.val ^ (r * m)) y = y := by
            intro r
            induction r with
            | zero => simp
            | succ r ih =>
              rw [Nat.succ_mul, pow_add]
              change (φ.val ^ (r * m)) ((φ.val ^ m) y) = y
              rw [hm_fix, ih]
          have hfix1 : φ.val y = y := by
            have hpow_eq : φ.val ^ (u * m) = φ.val :=
              (pow_eq_of_modEq hφ_val_q hu).trans (pow_one φ.val)
            rw [← hpow_eq]
            exact hpow_fix u
          exact hnotfix_y hfix1
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      -- Partition `Ci` by its `orb` image: every fiber of `orb` on `Ci` equals `orb y`
      have horb_eq_of_mem : ∀ y₁ y₂ : P, y₂ ∈ orb y₁ → orb y₂ = orb y₁ := by
        intro y₁ y₂ hmem
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
        ext z
        simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          refine ⟨⟨(a.val + j.val) % q, Nat.mod_lt _ hq.pos⟩, ?_⟩
          change (φ.val ^ ((a.val + j.val) % q)) y₁ = ((φ.val ^ a.val) * (φ.val ^ j.val)) y₁
          rw [← pow_add, pow_eq_of_modEq hφ_val_q (Nat.mod_modEq _ q)]
        · rintro ⟨a, rfl⟩
          let b := (a.val + (q - j.val)) % q
          refine ⟨⟨b, Nat.mod_lt _ hq.pos⟩, ?_⟩
          change ((φ.val ^ b) * (φ.val ^ j.val)) y₁ = (φ.val ^ a.val) y₁
          rw [← pow_add]
          have hmod : b + j.val ≡ a.val [MOD q] := by
            have h1 : b ≡ a.val + (q - j.val) [MOD q] := Nat.mod_modEq _ q
            have h2 := h1.add_right j.val
            have h3 : a.val + (q - j.val) + j.val = a.val + q := by omega
            rw [h3] at h2
            exact h2.trans (by rw [Nat.ModEq, Nat.add_mod_right])
          rw [pow_eq_of_modEq hφ_val_q hmod]
      have hq_dvd_Ci : q ∣ Ci.card := by
        have hfib_sum := Finset.sum_card_fiberwise_eq_card_filter Ci (Ci.image orb) orb
        rw [Finset.filter_true_of_mem fun y hy => Finset.mem_image_of_mem orb hy] at hfib_sum
        rw [← hfib_sum]
        refine Finset.dvd_sum fun O hO => ?_
        obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hO
        have hfib : Ci.filter (fun y => orb y = orb y₀) = orb y₀ := by
          ext y
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨_, heq⟩
            rw [← heq]
            exact Finset.mem_image.mpr ⟨⟨0, hq.pos⟩, Finset.mem_univ _, by simp⟩
          · intro hy_orb
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy_orb
            exact ⟨hφ_pow_maps j.val y₀ hy₀, horb_eq_of_mem y₀ _ hy_orb⟩
        rw [hfib, horb_card y₀ hy₀]
      rw [hCi_card] at hq_dvd_Ci
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd_Ci))
    choose y hy_coset hy_fix using hex_fix
    -- `Set.range y` still generates `P` by Frattini's non-generator theorem!
    have hy_gen : Subgroup.closure (Set.range y) = ⊤ := by
      rw [← frattini_closure_union_eq_top_iff]
      have heq_cl : Subgroup.closure (Set.range y ∪ (frattini P : Set P)) =
          Subgroup.closure (Set.range x ∪ (frattini P : Set P)) := by
        apply le_antisymm
        · rw [Subgroup.closure_le]
          rintro g (⟨i, rfl⟩ | hg)
          · have hdiff : (x i)⁻¹ * y i ∈ frattini P :=
              QuotientGroup.eq.mp (hy_coset i).symm
            have hy_eq : y i = x i * ((x i)⁻¹ * y i) := by group
            rw [hy_eq]
            exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
              (Subgroup.subset_closure (Or.inr hdiff))
          · exact Subgroup.subset_closure (Or.inr hg)
        · rw [Subgroup.closure_le]
          rintro g (⟨i, rfl⟩ | hg)
          · have hdiff : (y i)⁻¹ * x i ∈ frattini P :=
              QuotientGroup.eq.mp (hy_coset i)
            have hx_eq : x i = y i * ((y i)⁻¹ * x i) := by group
            rw [hx_eq]
            exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
              (Subgroup.subset_closure (Or.inr hdiff))
          · exact Subgroup.subset_closure (Or.inr hg)
      rw [heq_cl, frattini_closure_union_eq_top_iff, hx_gen]
    have hφ_eq1 : φ.val = 1 := by
      apply MulEquiv.ext
      intro g
      have hg : g ∈ Subgroup.closure (Set.range y) := by rw [hy_gen]; trivial
      refine Subgroup.closure_induction (p := fun z _ => φ.val z = z) ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨i, rfl⟩; exact hy_fix i
      · exact map_one _
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]
      · intro a _ ha; rw [map_inv, ha]
    exact hφ_val_ne1 hφ_eq1
  obtain ⟨k, hk⟩ := exists_pow_eq_of_forall_prime_dvd hp (Nat.card K) Nat.card_pos hK_prime
  have hK_pgrp : IsPGroup p K := IsPGroup.of_card hk
  have hK_dvd : Nat.card K ∣ p ^ (d * (n - d)) := by
    rw [hk]
    have hk_le : k ≤ d * (n - d) := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hk ▸ hK_le)
    exact Nat.pow_dvd_pow p hk_le
  -- Compute exact `Nat.card (MulAut (P ⧸ frattini P)) = ∏ j ∈ range d, (p ^ d - p ^ j)`
  have hcard_aut_quot :
      Nat.card (MulAut (P ⧸ frattini P)) = ∏ j ∈ Finset.range d, (p ^ d - p ^ j) := by
    exact card_mulAut_of_elemAbelian hp hcomm_phi hpow_phi hcard_quot
  have haut_dvd :
      Nat.card (MulAut P) ∣
        p ^ (d * (n - d)) * ∏ j ∈ Finset.range d, (p ^ d - p ^ j) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have hquot : Nat.card (MulAut P ⧸ K) = Nat.card (frattiniQuotAutHom P).range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (frattiniQuotAutHom P)).toEquiv
    have hrange_dvd :
        Nat.card (frattiniQuotAutHom P).range ∣ Nat.card (MulAut (P ⧸ frattini P)) :=
      Subgroup.card_subgroup_dvd_card (frattiniQuotAutHom P).range
    rw [hmul, hquot, mul_comm]
    rw [← hcard_aut_quot]
    exact mul_dvd_mul hK_dvd hrange_dvd
  exact ⟨hK_pgrp, hK_dvd, haut_dvd⟩

end Cslib.GroupTheory.FrobeniusSchurWielandt
