/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.GoldreichTwise.Hypergraph
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-range hypergraph union bound and asymptotic parameter selection for `P_{k, r}`

Formalizes the finite geometric telescoping inequalities (`36`, `1 / 3`, `20 / 27`), the three-range
bad-subset union bound `≤ (2 ^ k * K_{k, r} ^ 2 + 19) * k * r * n ^ (-2 * ε)`, and the asymptotic
existence of threshold `n₀(k, r, ε) ≥ 2 * max k r + 1`.

## Main results

* `Cslib.Complexity.RangeAvoidance.union_bound_bad_subsets_prob_le`: probability bound over random
  bipartite `P_{k, r}` circuits that some subset `S` of size `2 ≤ |S| ≤ t_max` is bad.
* `Cslib.Complexity.RangeAvoidance.exists_goldreich_n0`: existence of `n₀ ≥ 2 * max k r + 1` such
  that all parameter side-conditions hold for all `n ≥ n₀`.
-/

public section

namespace Cslib.Complexity.RangeAvoidance

open Finset Filter
open scoped BigOperators Topology

section GeometricTelescoping

private lemma sum_add_three_sq_mul_half_pow_le (N : ℕ) :
    ∑ j ∈ range N, ((j : ℝ) + 3) ^ 2 * (1 / 2 : ℝ) ^ j ≤ 36 := by
  let F : ℕ → ℝ := fun j => (2 * (j : ℝ) ^ 2 + 16 * (j : ℝ) + 36) * (1 / 2 : ℝ) ^ j
  have hterm (j : ℕ) : ((j : ℝ) + 3) ^ 2 * (1 / 2 : ℝ) ^ j = F j - F (j + 1) := by
    dsimp only [F]
    push_cast
    rw [pow_succ']
    ring
  simp_rw [hterm]
  rw [sum_range_sub' F N]
  have hF0 : F 0 = 36 := by norm_num [F]
  have hFN : 0 ≤ F N := by dsimp only [F]; positivity
  linarith

private lemma sum_quarter_pow_succ_le (N : ℕ) :
    ∑ j ∈ range N, (1 / 4 : ℝ) ^ (j + 1) ≤ 1 / 3 := by
  let G : ℕ → ℝ := fun j => (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ j
  have hterm (j : ℕ) : (1 / 4 : ℝ) ^ (j + 1) = G j - G (j + 1) := by
    dsimp only [G]
    rw [pow_succ']
    ring
  simp_rw [hterm]
  rw [sum_range_sub' G N]
  have hG0 : G 0 = 1 / 3 := by norm_num [G]
  have hGN : 0 ≤ G N := by dsimp only [G]; positivity
  linarith

private lemma sum_sq_mul_quarter_pow_le (N : ℕ) :
    ∑ j ∈ range N, (j : ℝ) ^ 2 * (1 / 4 : ℝ) ^ j ≤ 20 / 27 := by
  let H : ℕ → ℝ := fun j => ((4 / 3 : ℝ) * (j : ℝ) ^ 2 + (8 / 9 : ℝ) * (j : ℝ) + 20 / 27) *
    (1 / 4 : ℝ) ^ j
  have hterm (j : ℕ) : (j : ℝ) ^ 2 * (1 / 4 : ℝ) ^ j = H j - H (j + 1) := by
    dsimp only [H]
    push_cast
    rw [pow_succ']
    ring
  simp_rw [hterm]
  rw [sum_range_sub' H N]
  have hH0 : H 0 = 20 / 27 := by norm_num [H]
  have hHN : 0 ≤ H N := by dsimp only [H]; positivity
  linarith

end GeometricTelescoping

section UnionBound

/-- Counting pairs `(v₁, v₂)` for a given `s ≥ 2` (`k ≤ v₁ ≤ k * s / 2`,
`r ≤ v₂ ≤ (2 * r - 1) * s / 2`) gives at most `(k * r / 2) * s ^ 2` pairs. -/
private lemma card_pair_range_le {k r s : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 2 ≤ s) :
    ((Icc k (k * s / 2) ×ˢ Icc r ((2 * r - 1) * s / 2)).card : ℝ) ≤
      ((k : ℝ) * r / 2) * (s : ℝ) ^ 2 := by
  rw [card_product, Nat.card_Icc, Nat.card_Icc]
  have hks : k * 2 ≤ k * s := Nat.mul_le_mul_left k hs
  have h1 : k * s / 2 + 1 - k ≤ k * s / 2 := by omega
  have hrs : (2 * r - 1) * 2 ≤ (2 * r - 1) * s := Nat.mul_le_mul_left (2 * r - 1) hs
  have h2_bound : (2 * r - 1) * s ≤ 2 * (r * s) := by
    zify [hr, show 1 ≤ 2 * r by omega]
    nlinarith
  have h2 : (2 * r - 1) * s / 2 + 1 - r ≤ r * s := by omega
  have h1r : ((k * s / 2 + 1 - k : ℕ) : ℝ) ≤ (k : ℝ) * s / 2 := by
    calc ((k * s / 2 + 1 - k : ℕ) : ℝ) ≤ ((k * s / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ (k : ℝ) * s / 2 := by
          have : (2 * (k * s / 2) : ℕ) ≤ k * s := Nat.mul_div_le (k * s) 2
          have : (2 : ℝ) * ((k * s / 2 : ℕ) : ℝ) ≤ (k : ℝ) * s := by exact_mod_cast this
          linarith
  have h2r : (((2 * r - 1) * s / 2 + 1 - r : ℕ) : ℝ) ≤ (r : ℝ) * s := by exact_mod_cast h2
  push_cast
  calc ((k * s / 2 + 1 - k : ℕ) : ℝ) * (((2 * r - 1) * s / 2 + 1 - r : ℕ) : ℝ)
      ≤ ((k : ℝ) * s / 2) * ((r : ℝ) * s) := mul_le_mul h1r h2r (by positivity) (by positivity)
    _ = ((k : ℝ) * r / 2) * (s : ℝ) ^ 2 := by ring

private noncomputable def singleBadProb (n₁ n₂ k r m s : ℕ) : ℝ :=
  (Nat.card {C : Fin m → BipartiteHyperedge n₁ n₂ k r //
      ∃ S : Finset (Fin m), S.card = s ∧ IsBad C S} : ℝ) /
    ((Fintype.card (Fin m → BipartiteHyperedge n₁ n₂ k r) : ℕ) : ℝ)

private noncomputable def pairBadProb (n₁ n₂ k r m s v₁ v₂ : ℕ) : ℝ :=
  (Nat.card {C : Fin m → BipartiteHyperedge n₁ n₂ k r //
      ∃ S : Finset (Fin m), S.card = s ∧
        ∃ U₁ : Finset (Fin n₁), U₁.card = v₁ ∧
          ∃ U₂ : Finset (Fin n₂), U₂.card = v₂ ∧
            ∀ j ∈ S, (C j).a ⊆ U₁ ∧ (C j).b ⊆ U₂} : ℝ) /
    ((Fintype.card (Fin m → BipartiteHyperedge n₁ n₂ k r) : ℕ) : ℝ)

private lemma pairBadProb_le {k r m n n₁ n₂ s v₁ v₂ : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hs2 : 2 ≤ s)
    (hn1_ge : 2 * (n : ℝ) ≤ 5 * (n₁ : ℝ)) (hn2_ge : (n : ℝ) ≤ 2 * (n₂ : ℝ))
    (hnpos : 0 < n) (hm_le : (m : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 2 - ε))
    (hk_le_n1 : k ≤ n₁) (hr_le_n2 : r ≤ n₂)
    (hv1_lo : k ≤ v₁) (hv1_hi : 2 * v₁ ≤ k * s) (hv1_n : k * s ≤ 2 * n₁)
    (hv2_lo : r ≤ v₂) (hv2_hi : 2 * v₂ ≤ (2 * r - 1) * s) (hv2_n : r * s ≤ n₂) :
    pairBadProb n₁ n₂ k r m s v₁ v₂ ≤
      (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s := by
  classical
  let E := BipartiteHyperedge n₁ n₂ k r
  let N_tot : ℝ := ((Fintype.card (Fin m → E) : ℕ) : ℝ)
  have : Nonempty E := BipartiteHyperedge.nonempty_of_le hk_le_n1 hr_le_n2
  have hNpos : 0 < N_tot := by
    dsimp only [N_tot]
    exact_mod_cast Fintype.card_pos (α := Fin m → E)
  let ev : Finset (Fin m → E) :=
    univ.filter fun C =>
      ∃ S : Finset (Fin m), S.card = s ∧
        ∃ U₁ : Finset (Fin n₁), U₁.card = v₁ ∧
          ∃ U₂ : Finset (Fin n₂), U₂.card = v₂ ∧
            ∀ j ∈ S, (C j).a ⊆ U₁ ∧ (C j).b ⊆ U₂
  have hprob_eq : pairBadProb n₁ n₂ k r m s v₁ v₂ = (ev.card : ℝ) / N_tot := by
    dsimp only [pairBadProb, ev, N_tot]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let idx := (univ : Finset (Fin m)).powersetCard s ×ˢ
    ((univ : Finset (Fin n₁)).powersetCard v₁ ×ˢ
      (univ : Finset (Fin n₂)).powersetCard v₂)
  have hev_sub :
      ev ⊆ idx.biUnion fun q =>
        univ.filter fun C : Fin m → E => ∀ j ∈ q.1, (C j).a ⊆ q.2.1 ∧ (C j).b ⊆ q.2.2 := by
    intro C hC
    obtain ⟨S, hS, U₁, hU₁, U₂, hU₂, hall⟩ := (mem_filter.mp hC).2
    exact mem_biUnion.mpr ⟨(S, (U₁, U₂)),
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S, hS⟩,
        mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ U₁, hU₁⟩,
          mem_powersetCard.mpr ⟨subset_univ U₂, hU₂⟩⟩⟩,
      mem_filter.mpr ⟨mem_univ _, hall⟩⟩
  have hsum_le :
      (ev.card : ℝ) ≤
        ∑ q ∈ idx, ((univ.filter fun C : Fin m → E =>
          ∀ j ∈ q.1, (C j).a ⊆ q.2.1 ∧ (C j).b ⊆ q.2.2).card : ℝ) := by
    exact_mod_cast (card_le_card hev_sub).trans card_biUnion_le
  have hterm_eq : ∀ q ∈ idx,
      ((univ.filter fun C : Fin m → E =>
        ∀ j ∈ q.1, (C j).a ⊆ q.2.1 ∧ (C j).b ⊆ q.2.2).card : ℝ) / N_tot =
        ((v₁.choose k : ℝ) / (n₁.choose k : ℝ)) ^ s *
          ((v₂.choose r : ℝ) / (n₂.choose r : ℝ)) ^ s := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_product.mp hq
    obtain ⟨hq21, hq22⟩ := mem_product.mp hq2
    rw [dens_filter_subset_eq hk_le_n1 hr_le_n2, (mem_powersetCard.mp hq1).2,
      (mem_powersetCard.mp hq21).2, (mem_powersetCard.mp hq22).2]
  have hidx_card :
      (idx.card : ℝ) = (m.choose s : ℝ) * (n₁.choose v₁ : ℝ) * (n₂.choose v₂ : ℝ) := by
    dsimp only [idx]
    rw [card_product, card_product, card_powersetCard, card_powersetCard, card_powersetCard,
      card_univ, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [hprob_eq]
  calc (ev.card : ℝ) / N_tot
      ≤ (∑ q ∈ idx, ((univ.filter fun C : Fin m → E =>
          ∀ j ∈ q.1, (C j).a ⊆ q.2.1 ∧ (C j).b ⊆ q.2.2).card : ℝ)) / N_tot :=
        div_le_div_of_nonneg_right hsum_le hNpos.le
    _ = ∑ q ∈ idx, ((univ.filter fun C : Fin m → E =>
          ∀ j ∈ q.1, (C j).a ⊆ q.2.1 ∧ (C j).b ⊆ q.2.2).card : ℝ) / N_tot := by
        rw [div_eq_mul_inv, sum_mul]
        simp_rw [← div_eq_mul_inv]
    _ = ∑ _q ∈ idx, ((v₁.choose k : ℝ) / (n₁.choose k : ℝ)) ^ s *
          ((v₂.choose r : ℝ) / (n₂.choose r : ℝ)) ^ s := sum_congr rfl hterm_eq
    _ = (idx.card : ℝ) * (((v₁.choose k : ℝ) / (n₁.choose k : ℝ)) ^ s *
          ((v₂.choose r : ℝ) / (n₂.choose r : ℝ)) ^ s) := by
        rw [sum_const, nsmul_eq_mul]
    _ = (m.choose s : ℝ) * (n₁.choose v₁ : ℝ) * (((v₁.choose k : ℝ) / (n₁.choose k : ℝ)) ^ s) *
          (n₂.choose v₂ : ℝ) * (((v₂.choose r : ℝ) / (n₂.choose r : ℝ)) ^ s) := by
        rw [hidx_card]; ring
    _ ≤ (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s :=
        single_tuple_expectation_le hk hr hs2 hn1_ge hn2_ge hnpos hm_le
          hv1_lo hv1_hi hv1_n hv2_lo hv2_hi hv2_n

private lemma singleBadProb_le {k r m n n₁ n₂ s : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hs2 : 2 ≤ s)
    (hn1_ge : 2 * (n : ℝ) ≤ 5 * (n₁ : ℝ)) (hn2_ge : (n : ℝ) ≤ 2 * (n₂ : ℝ))
    (hnpos : 0 < n) (hm_le : (m : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 2 - ε))
    (ht_ge : 2 ≤ goldreichTMax k r n ε) (hst : s ≤ goldreichTMax k r n ε)
    (ht_n1 : k * goldreichTMax k r n ε ≤ 2 * n₁)
    (ht_n2 : r * goldreichTMax k r n ε ≤ n₂) :
    singleBadProb n₁ n₂ k r m s ≤
      ((k : ℝ) * r / 2) * (s : ℝ) ^ 2 *
        (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s := by
  classical
  let E := BipartiteHyperedge n₁ n₂ k r
  let N_tot : ℝ := ((Fintype.card (Fin m → E) : ℕ) : ℝ)
  have hKpos : 0 < goldreichK k r := goldreichK_pos hk hr
  have hk_le_n1 : k ≤ n₁ := by
    have := Nat.mul_le_mul_left k ht_ge
    omega
  have hr_le_n2 : r ≤ n₂ := by
    have := Nat.mul_le_mul_left r ht_ge
    omega
  have : Nonempty E := BipartiteHyperedge.nonempty_of_le hk_le_n1 hr_le_n2
  have hNpos : 0 < N_tot := by
    dsimp only [N_tot]
    exact_mod_cast Fintype.card_pos (α := Fin m → E)
  have hsingle_eq : singleBadProb n₁ n₂ k r m s =
      ((univ.filter fun C : Fin m → E =>
        ∃ S : Finset (Fin m), S.card = s ∧ IsBad C S).card : ℝ) / N_tot := by
    dsimp only [singleBadProb, N_tot]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsingle_eq]
  by_cases heven : Even (k * s)
  · let pairs : Finset (ℕ × ℕ) := Icc k (k * s / 2) ×ˢ Icc r ((2 * r - 1) * s / 2)
    let eventOfPair (p : ℕ × ℕ) : Finset (Fin m → E) :=
      univ.filter fun C =>
        ∃ S : Finset (Fin m), S.card = s ∧
          ∃ U₁ : Finset (Fin n₁), U₁.card = p.1 ∧
            ∃ U₂ : Finset (Fin n₂), U₂.card = p.2 ∧
              ∀ j ∈ S, (C j).a ⊆ U₁ ∧ (C j).b ⊆ U₂
    have hcov :
        (univ.filter fun C : Fin m → E => ∃ S : Finset (Fin m), S.card = s ∧ IsBad C S) ⊆
          pairs.biUnion eventOfPair := by
      intro C hC
      obtain ⟨S, hScard, hbad⟩ := (mem_filter.mp hC).2
      obtain ⟨_, hv1⟩ := even_mul_card_and_two_mul_unionA_le_of_isBad hbad
      have hv2 := two_mul_unionB_le_of_isBad (by omega : 1 ≤ r) hbad
      let U₁ := S.biUnion fun j => (C j).a
      let U₂ := S.biUnion fun j => (C j).b
      obtain ⟨j₀, hj₀⟩ := hbad.1
      have hkU1 : k ≤ U₁.card := by
        rw [← (C j₀).card_a]
        exact card_le_card (subset_biUnion_of_mem (fun j => (C j).a) hj₀)
      have hrU2 : r ≤ U₂.card := by
        rw [← (C j₀).card_b]
        exact card_le_card (subset_biUnion_of_mem (fun j => (C j).b) hj₀)
      have hU1_hi : U₁.card ≤ k * s / 2 := by have : 2 * U₁.card ≤ k * s := hScard ▸ hv1; omega
      have hU2_hi : U₂.card ≤ (2 * r - 1) * s / 2 := by
        have : 2 * U₂.card ≤ (2 * r - 1) * s := hScard ▸ hv2; omega
      refine mem_biUnion.mpr ⟨(U₁.card, U₂.card),
        mem_product.mpr ⟨mem_Icc.mpr ⟨hkU1, hU1_hi⟩, mem_Icc.mpr ⟨hrU2, hU2_hi⟩⟩,
        mem_filter.mpr ⟨mem_univ C, S, hScard, U₁, rfl, U₂, rfl,
          fun j hj => ⟨subset_biUnion_of_mem (fun j => (C j).a) hj,
            subset_biUnion_of_mem (fun j => (C j).b) hj⟩⟩⟩
    have hprob_pair (p : ℕ × ℕ) (hp : p ∈ pairs) :
        ((eventOfPair p).card : ℝ) / N_tot ≤
          (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s := by
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      obtain ⟨hv1_lo, hv1_hi⟩ := mem_Icc.mp hp1
      obtain ⟨hv2_lo, hv2_hi⟩ := mem_Icc.mp hp2
      have heq : ((eventOfPair p).card : ℝ) / N_tot = pairBadProb n₁ n₂ k r m s p.1 p.2 := by
        dsimp only [pairBadProb, eventOfPair, N_tot]
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [heq]
      exact pairBadProb_le hk hr hs2 hn1_ge hn2_ge hnpos hm_le hk_le_n1 hr_le_n2
        hv1_lo (by omega) ((Nat.mul_le_mul_left k hst).trans ht_n1)
        hv2_lo (by omega) ((Nat.mul_le_mul_left r hst).trans ht_n2)
    have hsum_pairs :
        ((univ.filter fun C : Fin m → E =>
            ∃ S : Finset (Fin m), S.card = s ∧ IsBad C S).card : ℝ) ≤
          ∑ p ∈ pairs, ((eventOfPair p).card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    calc ((univ.filter fun C : Fin m → E =>
            ∃ S : Finset (Fin m), S.card = s ∧ IsBad C S).card : ℝ) / N_tot
        ≤ (∑ p ∈ pairs, ((eventOfPair p).card : ℝ)) / N_tot :=
          div_le_div_of_nonneg_right hsum_pairs hNpos.le
      _ = ∑ p ∈ pairs, ((eventOfPair p).card : ℝ) / N_tot := by
          rw [div_eq_mul_inv, sum_mul]
          simp_rw [← div_eq_mul_inv]
      _ ≤ ∑ _p ∈ pairs, (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s :=
          sum_le_sum hprob_pair
      _ = (pairs.card : ℝ) *
            (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) * r / 2) * (s : ℝ) ^ 2 *
            (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s :=
          mul_le_mul_of_nonneg_right
            (card_pair_range_le (by omega) (by omega) hs2) (by positivity)
  · have hempty :
        (univ.filter fun C : Fin m → E => ∃ S : Finset (Fin m), S.card = s ∧ IsBad C S) = ∅ := by
      ext C
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨S, hScard, hbad⟩
      have := (even_mul_card_and_two_mul_unionA_le_of_isBad hbad).1
      rw [hScard] at this
      exact heven this
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    positivity

private lemma union_bound_range1_le {k r m n n₁ n₂ : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hn1_ge : 2 * (n : ℝ) ≤ 5 * (n₁ : ℝ)) (hn2_ge : (n : ℝ) ≤ 2 * (n₂ : ℝ))
    (hnpos : 0 < n) (hm_le : (m : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 2 - ε))
    (ht_ge : 2 ≤ goldreichTMax k r n ε)
    (ht_n1 : k * goldreichTMax k r n ε ≤ 2 * n₁)
    (ht_n2 : r * goldreichTMax k r n ε ≤ n₂) :
    singleBadProb n₁ n₂ k r m 2 ≤
      (2 : ℝ) ^ k * k * r * goldreichK k r ^ 2 * (n : ℝ) ^ (-2 * ε) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hs2 := singleBadProb_le hk hr le_rfl hn1_ge hn2_ge hnpos hm_le ht_ge ht_ge ht_n1 ht_n2
  norm_num at hs2
  have hpow2 : (goldreichK k r * (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ 2 =
      goldreichK k r ^ 2 * (2 : ℝ) ^ ((k : ℝ) - 1) * (n : ℝ) ^ (-2 * ε) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (((k : ℝ) - 1) / 2)),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((n : ℝ) ^ (-ε)),
      ← Real.rpow_mul hn0.le]
    ring_nf
  have h2r : (2 : ℝ) ^ ((k : ℝ) - 1) * 2 = (2 : ℝ) ^ k := by
    rw [← Real.rpow_natCast (2 : ℝ) k, show ((k : ℝ) - 1) = (k : ℝ) + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg_one (2 : ℝ)]
    ring
  rw [hpow2] at hs2
  refine hs2.trans_eq ?_
  calc (k : ℝ) * r / 2 * 4 * (goldreichK k r ^ 2 * (2 : ℝ) ^ ((k : ℝ) - 1) * (n : ℝ) ^ (-2 * ε))
      = ((2 : ℝ) ^ ((k : ℝ) - 1) * 2) * k * r * goldreichK k r ^ 2 * (n : ℝ) ^ (-2 * ε) := by ring
    _ = (2 : ℝ) ^ k * k * r * goldreichK k r ^ 2 * (n : ℝ) ^ (-2 * ε) := by rw [h2r]

private lemma union_bound_range2_le {k r m n n₁ n₂ s₀ : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hn1_ge : 2 * (n : ℝ) ≤ 5 * (n₁ : ℝ)) (hn2_ge : (n : ℝ) ≤ 2 * (n₂ : ℝ))
    (hnpos : 0 < n) (hm_le : (m : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 2 - ε))
    (ht_ge : 2 ≤ goldreichTMax k r n ε)
    (ht_n1 : k * goldreichTMax k r n ε ≤ 2 * n₁)
    (ht_n2 : r * goldreichTMax k r n ε ≤ n₂)
    (hs0_half : goldreichK k r * (s₀ : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε) ≤ 1 / 2)
    (hs0_cubed : goldreichK k r ^ 3 * (s₀ : ℝ) ^ (3 * (((k : ℝ) - 1) / 2)) * (n : ℝ) ^ (-ε) ≤ 1) :
    ∑ s ∈ Icc 3 (min s₀ (goldreichTMax k r n ε)), singleBadProb n₁ n₂ k r m s ≤
      18 * k * r * (n : ℝ) ^ (-2 * ε) := by
  let t := goldreichTMax k r n ε
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hKpos : 0 < goldreichK k r := goldreichK_pos hk hr
  have hk1_nn : 0 ≤ ((k : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  let α := goldreichK k r * (s₀ : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)
  have hα_nn : 0 ≤ α := by positivity
  have hα3 : α ^ 3 ≤ (n : ℝ) ^ (-2 * ε) := by
    have hexp : α ^ 3 =
        (goldreichK k r ^ 3 * (s₀ : ℝ) ^ (3 * (((k : ℝ) - 1) / 2)) * (n : ℝ) ^ (-ε)) *
          (n : ℝ) ^ (-2 * ε) := by
      dsimp only [α]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((s₀ : ℝ) ^ (((k : ℝ) - 1) / 2)),
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((n : ℝ) ^ (-ε)),
        ← Real.rpow_mul hn0.le]
      push_cast
      have hs03 : (s₀ : ℝ) ^ ((((k : ℝ) - 1) / 2) * 3) =
          (s₀ : ℝ) ^ (3 * (((k : ℝ) - 1) / 2)) := by
        congr 1; ring
      have hn3 : (n : ℝ) ^ (-ε * 3) = (n : ℝ) ^ (-ε) * (n : ℝ) ^ (-2 * ε) := by
        rw [← Real.rpow_add hn0]
        congr 1
        ring
      rw [hs03, hn3]
      ring
    rw [hexp]
    exact mul_le_of_le_one_left (by positivity) hs0_cubed
  have hterm_le : ∀ s ∈ Icc 3 (min s₀ t),
      singleBadProb n₁ n₂ k r m s ≤
        ((k : ℝ) * r / 2) * (n : ℝ) ^ (-2 * ε) * ((s : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (s - 3)) := by
    intro s hs
    have hs_lo : 3 ≤ s := (mem_Icc.mp hs).1
    have hs_hi : s ≤ min s₀ t := (mem_Icc.mp hs).2
    have hss0 : s ≤ s₀ := hs_hi.trans (min_le_left _ _)
    have hst : s ≤ t := hs_hi.trans (min_le_right _ _)
    have hrpow_le : (s : ℝ) ^ (((k : ℝ) - 1) / 2) ≤ (s₀ : ℝ) ^ (((k : ℝ) - 1) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hss0) hk1_nn
    have hbase_le : goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε) ≤ α := by
      dsimp only [α]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow_le hKpos.le) (by positivity)
    have hpow_le : (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s ≤
        α ^ 3 * (1 / 2 : ℝ) ^ (s - 3) := by
      have h1 := pow_le_pow_left₀ (by positivity) hbase_le s
      have hsplit : α ^ s = α ^ 3 * α ^ (s - 3) := by
        nth_rw 1 [← Nat.add_sub_cancel' hs_lo]
        rw [pow_add]
      have h2 : α ^ (s - 3) ≤ (1 / 2 : ℝ) ^ (s - 3) := pow_le_pow_left₀ hα_nn hs0_half (s - 3)
      exact h1.trans (hsplit ▸ mul_le_mul_of_nonneg_left h2 (by positivity))
    refine (singleBadProb_le hk hr (by omega) hn1_ge hn2_ge hnpos hm_le
      ht_ge hst ht_n1 ht_n2).trans ?_
    calc ((k : ℝ) * r / 2) * (s : ℝ) ^ 2 *
          (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s
        ≤ ((k : ℝ) * r / 2) * (s : ℝ) ^ 2 * (α ^ 3 * (1 / 2 : ℝ) ^ (s - 3)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ ((k : ℝ) * r / 2) * (s : ℝ) ^ 2 * ((n : ℝ) ^ (-2 * ε) * (1 / 2 : ℝ) ^ (s - 3)) := by
          gcongr
      _ = ((k : ℝ) * r / 2) * (n : ℝ) ^ (-2 * ε) * ((s : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (s - 3)) := by
          ring
  calc ∑ s ∈ Icc 3 (min s₀ t), singleBadProb n₁ n₂ k r m s
      ≤ ∑ s ∈ Icc 3 (min s₀ t),
          ((k : ℝ) * r / 2) * (n : ℝ) ^ (-2 * ε) * ((s : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (s - 3)) :=
        sum_le_sum hterm_le
    _ = ((k : ℝ) * r / 2) * (n : ℝ) ^ (-2 * ε) *
          ∑ s ∈ Icc 3 (min s₀ t), ((s : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (s - 3)) := by
        rw [← mul_sum]
    _ = ((k : ℝ) * r / 2) * (n : ℝ) ^ (-2 * ε) *
          ∑ j ∈ range (min s₀ t + 1 - 3), (((j : ℝ) + 3) ^ 2 * (1 / 2 : ℝ) ^ j) := by
        congr 1
        refine sum_bij (fun s _ => s - 3) ?_ ?_ ?_ ?_
        · intro s hs; have := mem_Icc.mp hs; exact mem_range.mpr (by omega)
        · intro s₁ hs₁ s₂ hs₂ heq
          have h1 := (mem_Icc.mp hs₁).1
          have h2 := (mem_Icc.mp hs₂).1
          omega
        · intro j hj
          refine ⟨j + 3, mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
          have := mem_range.mp hj
          omega
        · intro s hs
          have h1 := (mem_Icc.mp hs).1
          have hs_eq : (s : ℝ) = ((s - 3 : ℕ) : ℝ) + 3 := by
            exact_mod_cast (Nat.sub_add_cancel h1).symm
          rw [hs_eq]
    _ ≤ ((k : ℝ) * r / 2) * (n : ℝ) ^ (-2 * ε) * 36 :=
        mul_le_mul_of_nonneg_left (sum_add_three_sq_mul_half_pow_le _) (by positivity)
    _ = 18 * k * r * (n : ℝ) ^ (-2 * ε) := by ring

private lemma range3_base_t_le {k r n : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hnpos : 0 < n) :
    goldreichK k r * (goldreichTMax k r n ε : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε) ≤
      1 / 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk1_nn : 0 ≤ ((k : ℝ) - 1) / 2 := by linarith
  have hKpos : 0 < goldreichK k r := goldreichK_pos hk hr
  have hK0 : goldreichK k r ≠ 0 := hKpos.ne'
  have hC_nn : 0 ≤ goldreichC k r := (goldreichC_pos hk hr).le
  have ht_le : (goldreichTMax k r n ε : ℝ) ≤
      goldreichC k r * (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1)) :=
    Nat.floor_le (mul_nonneg hC_nn (Real.rpow_nonneg hn0.le _))
  have hpow_le : (goldreichTMax k r n ε : ℝ) ^ (((k : ℝ) - 1) / 2) ≤
      (goldreichC k r * (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) ht_le hk1_nn
  have hC_eq : goldreichC k r ^ (((k : ℝ) - 1) / 2) = 1 / (4 * goldreichK k r) := by
    dsimp only [goldreichC]
    rw [← Real.rpow_mul (by positivity)]
    have hexp : (2 / ((k : ℝ) - 1)) * (((k : ℝ) - 1) / 2) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  have hn_eq : ((n : ℝ) ^ (2 * ε / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_mul hn0.le]
    have hexp : (2 * ε / ((k : ℝ) - 1)) * (((k : ℝ) - 1) / 2) = ε := by field_simp
    rw [hexp]
  have hn_inv : (n : ℝ) ^ ε * (n : ℝ) ^ (-ε) = 1 := by
    rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
  calc goldreichK k r * (goldreichTMax k r n ε : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)
      ≤ goldreichK k r *
          (goldreichC k r * (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / 2) *
          (n : ℝ) ^ (-ε) := by gcongr
    _ = goldreichK k r * (1 / (4 * goldreichK k r) * (n : ℝ) ^ ε) * (n : ℝ) ^ (-ε) := by
        rw [Real.mul_rpow hC_nn (Real.rpow_nonneg hn0.le _), hC_eq, hn_eq]
    _ = (1 / 4) * ((n : ℝ) ^ ε * (n : ℝ) ^ (-ε)) := by field_simp
    _ = 1 / 4 := by rw [hn_inv, mul_one]

private lemma union_bound_range3_le {k r m n n₁ n₂ s₀ : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hn1_ge : 2 * (n : ℝ) ≤ 5 * (n₁ : ℝ)) (hn2_ge : (n : ℝ) ≤ 2 * (n₂ : ℝ))
    (hnpos : 0 < n) (hm_le : (m : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 2 - ε))
    (ht_ge : 2 ≤ goldreichTMax k r n ε)
    (ht_n1 : k * goldreichTMax k r n ε ≤ 2 * n₁)
    (ht_n2 : r * goldreichTMax k r n ε ≤ n₂)
    (hs0_ge : 4 ≤ s₀)
    (hs0_tail : (s₀ : ℝ) ^ 2 * (4 : ℝ) ^ (-(s₀ : ℝ)) ≤ (n : ℝ) ^ (-2 * ε)) :
    ∑ s ∈ Icc (s₀ + 1) (goldreichTMax k r n ε), singleBadProb n₁ n₂ k r m s ≤
      (k : ℝ) * r * (n : ℝ) ^ (-2 * ε) := by
  let t := goldreichTMax k r n ε
  have hKpos : 0 < goldreichK k r := goldreichK_pos hk hr
  have hk1_nn : 0 ≤ ((k : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hbase_t : goldreichK k r * (t : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε) ≤ 1 / 4 :=
    range3_base_t_le hk hr hnpos
  have hterm_le : ∀ s ∈ Icc (s₀ + 1) t,
      singleBadProb n₁ n₂ k r m s ≤ ((k : ℝ) * r / 2) * (4 : ℝ) ^ (-(s₀ : ℝ)) *
        ((2 * (s₀ : ℝ) ^ 2) * (1 / 4 : ℝ) ^ (s - s₀) +
          2 * ((s - s₀ : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (s - s₀)) := by
    intro s hs
    have hs_lo : s₀ + 1 ≤ s := (mem_Icc.mp hs).1
    have hst : s ≤ t := (mem_Icc.mp hs).2
    have hrpow_le : (s : ℝ) ^ (((k : ℝ) - 1) / 2) ≤ (t : ℝ) ^ (((k : ℝ) - 1) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hst) hk1_nn
    have hbase_s : goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hKpos.le)
        (by positivity)).trans hbase_t
    have hpow_s : (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s ≤
        (4 : ℝ) ^ (-(s₀ : ℝ)) * (1 / 4 : ℝ) ^ (s - s₀) := by
      have h1 := pow_le_pow_left₀ (by positivity) hbase_s s
      have h4eq : (1 / 4 : ℝ) ^ s = (4 : ℝ) ^ (-(s₀ : ℝ)) * (1 / 4 : ℝ) ^ (s - s₀) := by
        nth_rw 1 [← Nat.add_sub_cancel' (by omega : s₀ ≤ s)]
        rw [pow_add (1 / 4 : ℝ) s₀ (s - s₀), ← Real.rpow_natCast (1 / 4 : ℝ) s₀, one_div,
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      exact h1.trans_eq h4eq
    have hsq : (s : ℝ) ^ 2 ≤ 2 * (s₀ : ℝ) ^ 2 + 2 * ((s - s₀ : ℕ) : ℝ) ^ 2 := by
      have hsum_eq : (s : ℝ) = (s₀ : ℝ) + ((s - s₀ : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_cancel' (by omega : s₀ ≤ s)).symm
      rw [hsum_eq]
      nlinarith [sq_nonneg ((s₀ : ℝ) - ((s - s₀ : ℕ) : ℝ))]
    refine (singleBadProb_le hk hr (by omega) hn1_ge hn2_ge hnpos hm_le
      ht_ge hst ht_n1 ht_n2).trans ?_
    calc ((k : ℝ) * r / 2) * (s : ℝ) ^ 2 *
          (goldreichK k r * (s : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε)) ^ s
        ≤ ((k : ℝ) * r / 2) * (2 * (s₀ : ℝ) ^ 2 + 2 * ((s - s₀ : ℕ) : ℝ) ^ 2) *
            ((4 : ℝ) ^ (-(s₀ : ℝ)) * (1 / 4 : ℝ) ^ (s - s₀)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hpow_s
            (by positivity) (by positivity)
      _ = ((k : ℝ) * r / 2) * (4 : ℝ) ^ (-(s₀ : ℝ)) *
            ((2 * (s₀ : ℝ) ^ 2) * (1 / 4 : ℝ) ^ (s - s₀) +
              2 * ((s - s₀ : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (s - s₀)) := by ring
  let M := t - s₀
  have hs1 : ∑ s ∈ Icc (s₀ + 1) t, (1 / 4 : ℝ) ^ (s - s₀) =
      ∑ j ∈ range M, (1 / 4 : ℝ) ^ (j + 1) := by
    refine sum_bij (fun s _ => s - (s₀ + 1)) ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_Icc] at hs; exact mem_range.mpr (by omega)
    · intro s₁ hs₁ s₂ hs₂ h; simp only [mem_Icc] at hs₁ hs₂; omega
    · intro j hj; refine ⟨j + (s₀ + 1), mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
      have := mem_range.mp hj; omega
    · intro s hs; simp only [mem_Icc] at hs; rw [show s - s₀ = s - (s₀ + 1) + 1 by omega]
  have hs2 : ∑ s ∈ Icc (s₀ + 1) t, ((s - s₀ : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (s - s₀) ≤
      ∑ j ∈ range (M + 1), ((j : ℝ) ^ 2 * (1 / 4 : ℝ) ^ j) := by
    have hinj :
        ∑ s ∈ Icc (s₀ + 1) t, ((s - s₀ : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (s - s₀) =
          ∑ j ∈ (Icc (s₀ + 1) t).image (fun s => s - s₀), ((j : ℝ) ^ 2 * (1 / 4 : ℝ) ^ j) := by
      rw [sum_image]
      intro s₁ hs₁ s₂ hs₂ h
      dsimp only at h
      simp only [mem_coe, mem_Icc] at hs₁ hs₂
      omega
    rw [hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hj
    simp only [mem_Icc] at hs
    exact mem_range.mpr (by omega)
  calc ∑ s ∈ Icc (s₀ + 1) t, singleBadProb n₁ n₂ k r m s
      ≤ ∑ s ∈ Icc (s₀ + 1) t, ((k : ℝ) * r / 2) * (4 : ℝ) ^ (-(s₀ : ℝ)) *
          ((2 * (s₀ : ℝ) ^ 2) * (1 / 4 : ℝ) ^ (s - s₀) +
            2 * ((s - s₀ : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (s - s₀)) := sum_le_sum hterm_le
    _ = ((k : ℝ) * r / 2) * (4 : ℝ) ^ (-(s₀ : ℝ)) *
          ((2 * (s₀ : ℝ) ^ 2) * (∑ s ∈ Icc (s₀ + 1) t, (1 / 4 : ℝ) ^ (s - s₀)) +
            2 * ∑ s ∈ Icc (s₀ + 1) t, ((s - s₀ : ℕ) : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (s - s₀)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        simp_rw [mul_assoc, ← mul_sum]
    _ ≤ ((k : ℝ) * r / 2) * (4 : ℝ) ^ (-(s₀ : ℝ)) *
          ((2 * (s₀ : ℝ) ^ 2) * (∑ j ∈ range M, (1 / 4 : ℝ) ^ (j + 1)) +
            2 * ∑ j ∈ range (M + 1), ((j : ℝ) ^ 2 * (1 / 4 : ℝ) ^ j)) := by
        rw [hs1]
        gcongr
    _ ≤ ((k : ℝ) * r / 2) * (4 : ℝ) ^ (-(s₀ : ℝ)) *
          ((2 * (s₀ : ℝ) ^ 2) * (1 / 3) + 2 * (20 / 27)) := by
        gcongr
        · exact sum_quarter_pow_succ_le M
        · exact sum_sq_mul_quarter_pow_le (M + 1)
    _ ≤ (k : ℝ) * r * ((s₀ : ℝ) ^ 2 * (4 : ℝ) ^ (-(s₀ : ℝ))) := by
        have hs0_r : (4 : ℝ) ≤ s₀ := by exact_mod_cast hs0_ge
        have h1 : (2 * (s₀ : ℝ) ^ 2) * (1 / 3) + 2 * (20 / 27) ≤ 2 * (s₀ : ℝ) ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ ((k : ℝ) * r / 2) * (4 : ℝ) ^ (-(s₀ : ℝ)) by positivity]
    _ ≤ (k : ℝ) * r * (n : ℝ) ^ (-2 * ε) := mul_le_mul_of_nonneg_left hs0_tail (by positivity)

/-- **Three-range bad-subset union bound** for random bipartite `P_{k, r}` circuits. -/
theorem union_bound_bad_subsets_prob_le {k r m n n₁ n₂ s₀ : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hn1 : n₁ = n / 2) (hn2 : n₂ = (n + 1) / 2) (hn5 : 5 ≤ n)
    (hm_le : (m : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 2 - ε))
    (ht_ge : 2 ≤ goldreichTMax k r n ε)
    (ht_n1 : k * goldreichTMax k r n ε ≤ 2 * n₁)
    (ht_n2 : r * goldreichTMax k r n ε ≤ n₂)
    (hs0_ge : 4 ≤ s₀)
    (hs0_half : goldreichK k r * (s₀ : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε) ≤ 1 / 2)
    (hs0_cubed : goldreichK k r ^ 3 * (s₀ : ℝ) ^ (3 * (((k : ℝ) - 1) / 2)) * (n : ℝ) ^ (-ε) ≤ 1)
    (hs0_tail : (s₀ : ℝ) ^ 2 * (4 : ℝ) ^ (-(s₀ : ℝ)) ≤ (n : ℝ) ^ (-2 * ε)) :
    (Nat.card {C : Fin m → BipartiteHyperedge n₁ n₂ k r //
        ∃ S : Finset (Fin m), S.card ≤ goldreichTMax k r n ε ∧ IsBad C S} : ℝ) /
        ((Fintype.card (Fin m → BipartiteHyperedge n₁ n₂ k r) : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ k * goldreichK k r ^ 2 + 19) * k * r * (n : ℝ) ^ (-2 * ε) := by
  classical
  let E := BipartiteHyperedge n₁ n₂ k r
  let N_tot : ℝ := ((Fintype.card (Fin m → E) : ℕ) : ℝ)
  let t : ℕ := goldreichTMax k r n ε
  have hn1_ge : 2 * (n : ℝ) ≤ 5 * (n₁ : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ 5 * n₁)
  have hn2_ge : (n : ℝ) ≤ 2 * (n₂ : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n₂)
  have hk_le_n1 : k ≤ n₁ := by have := Nat.mul_le_mul_left k ht_ge; omega
  have hr_le_n2 : r ≤ n₂ := by have := Nat.mul_le_mul_left r ht_ge; omega
  have : Nonempty E := BipartiteHyperedge.nonempty_of_le hk_le_n1 hr_le_n2
  have hNpos : 0 < N_tot := by
    dsimp only [N_tot]
    exact_mod_cast Fintype.card_pos (α := Fin m → E)
  have hnat_card :
      Nat.card {C : Fin m → E // ∃ S : Finset (Fin m), S.card ≤ t ∧ IsBad C S} =
        (univ.filter fun C : Fin m → E => ∃ S : Finset (Fin m), S.card ≤ t ∧ IsBad C S).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Nat.card {C : Fin m → E // ∃ S : Finset (Fin m), S.card ≤ t ∧ IsBad C S} : ℝ) / N_tot ≤ _
  rw [hnat_card]
  have hcov_all :
      (univ.filter fun C : Fin m → E => ∃ S : Finset (Fin m), S.card ≤ t ∧ IsBad C S) ⊆
        (Icc 2 t).biUnion fun s =>
          univ.filter fun C : Fin m → E => ∃ S : Finset (Fin m), S.card = s ∧ IsBad C S := by
    intro C hC
    obtain ⟨S, hSt, hbad⟩ := (mem_filter.mp hC).2
    have h2 : 2 ≤ S.card := two_le_card_of_isBad (by omega : 1 ≤ k) hbad
    exact mem_biUnion.mpr ⟨S.card, mem_Icc.mpr ⟨h2, hSt⟩, mem_filter.mpr ⟨mem_univ C, S, rfl, hbad⟩⟩
  have htotal_le :
      ((univ.filter fun C : Fin m → E => ∃ S : Finset (Fin m), S.card ≤ t ∧ IsBad C S).card : ℝ) /
          N_tot ≤
        ∑ s ∈ Icc 2 t, singleBadProb n₁ n₂ k r m s := by
    have hc :
        ((univ.filter fun C : Fin m → E =>
            ∃ S : Finset (Fin m), S.card ≤ t ∧ IsBad C S).card : ℝ) ≤
          ∑ s ∈ Icc 2 t, ((univ.filter fun C : Fin m → E =>
            ∃ S : Finset (Fin m), S.card = s ∧ IsBad C S).card : ℝ) := by
      exact_mod_cast (card_le_card hcov_all).trans card_biUnion_le
    calc _ ≤ (∑ s ∈ Icc 2 t, ((univ.filter fun C : Fin m → E =>
              ∃ S : Finset (Fin m), S.card = s ∧ IsBad C S).card : ℝ)) / N_tot :=
            div_le_div_of_nonneg_right hc hNpos.le
      _ = ∑ s ∈ Icc 2 t, singleBadProb n₁ n₂ k r m s := by
          rw [div_eq_mul_inv, sum_mul]
          refine sum_congr rfl fun s _ => ?_
          dsimp only [singleBadProb, N_tot]
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← div_eq_mul_inv]
  have hsplit_s :
      ∑ s ∈ Icc 2 t, singleBadProb n₁ n₂ k r m s ≤
        singleBadProb n₁ n₂ k r m 2 + (∑ s ∈ Icc 3 (min s₀ t), singleBadProb n₁ n₂ k r m s) +
          ∑ s ∈ Icc (s₀ + 1) t, singleBadProb n₁ n₂ k r m s := by
    have h1 : Icc 2 t = insert 2 (Icc 3 t) := by ext s; simp only [mem_Icc, mem_insert]; omega
    have h2not : 2 ∉ Icc 3 t := by simp
    rw [h1, sum_insert h2not]
    have hsub : Icc 3 t ⊆ Icc 3 (min s₀ t) ∪ Icc (s₀ + 1) t := fun s hs => by
      simp only [mem_Icc, mem_union] at hs ⊢; omega
    have hnn : ∀ s, 0 ≤ singleBadProb n₁ n₂ k r m s := fun _ =>
      div_nonneg (Nat.cast_nonneg _) hNpos.le
    have h3 : ∑ s ∈ Icc 3 t, singleBadProb n₁ n₂ k r m s ≤
        (∑ s ∈ Icc 3 (min s₀ t), singleBadProb n₁ n₂ k r m s) +
          ∑ s ∈ Icc (s₀ + 1) t, singleBadProb n₁ n₂ k r m s := by
      calc ∑ s ∈ Icc 3 t, singleBadProb n₁ n₂ k r m s
          ≤ ∑ s ∈ Icc 3 (min s₀ t) ∪ Icc (s₀ + 1) t, singleBadProb n₁ n₂ k r m s :=
            sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => hnn s
        _ = (∑ s ∈ Icc 3 (min s₀ t), singleBadProb n₁ n₂ k r m s) +
              ∑ s ∈ Icc (s₀ + 1) t \ Icc 3 (min s₀ t), singleBadProb n₁ n₂ k r m s := by
            rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
        _ ≤ (∑ s ∈ Icc 3 (min s₀ t), singleBadProb n₁ n₂ k r m s) +
              ∑ s ∈ Icc (s₀ + 1) t, singleBadProb n₁ n₂ k r m s :=
            add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sdiff_subset fun s _ _ => hnn s)
    linarith
  have hrange1 := union_bound_range1_le hk hr hn1_ge hn2_ge (by omega) hm_le ht_ge ht_n1 ht_n2
  have hrange2 := union_bound_range2_le hk hr hn1_ge hn2_ge (by omega) hm_le ht_ge ht_n1 ht_n2
    hs0_half hs0_cubed
  have hrange3 := union_bound_range3_le hk hr hn1_ge hn2_ge (by omega) hm_le ht_ge ht_n1 ht_n2
    hs0_ge hs0_tail
  calc _ ≤ ∑ s ∈ Icc 2 t, singleBadProb n₁ n₂ k r m s := htotal_le
    _ ≤ singleBadProb n₁ n₂ k r m 2 + (∑ s ∈ Icc 3 (min s₀ t), singleBadProb n₁ n₂ k r m s) +
          ∑ s ∈ Icc (s₀ + 1) t, singleBadProb n₁ n₂ k r m s := hsplit_s
    _ ≤ (2 : ℝ) ^ k * k * r * goldreichK k r ^ 2 * (n : ℝ) ^ (-2 * ε) +
          18 * k * r * (n : ℝ) ^ (-2 * ε) + (k : ℝ) * r * (n : ℝ) ^ (-2 * ε) := by gcongr
    _ = ((2 : ℝ) ^ k * goldreichK k r ^ 2 + 19) * k * r * (n : ℝ) ^ (-2 * ε) := by ring

end UnionBound

section AsymptoticN0

private lemma eventually_mul_goldreichTMax_le {k r d : ℕ} {ε c : ℝ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hε_lt : ε < ((k : ℝ) - 1) / 2) (hc : 0 < c)
    (f : ℕ → ℕ) (hf : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (f n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, d * goldreichTMax k r n ε ≤ f n := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hC : 0 < goldreichC k r := goldreichC_pos hk hr
  have hβ_lt : 2 * ε / ((k : ℝ) - 1) < 1 := (div_lt_one hk1).mpr (by linarith)
  have htend :
      Tendsto (fun n : ℕ => (d : ℝ) * goldreichC k r * (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1) - 1))
        atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (show 0 < 1 - 2 * ε / ((k : ℝ) - 1) by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_sub, mul_zero] using
      hpow.const_mul ((d : ℝ) * goldreichC k r)
  filter_upwards [eventually_ge_atTop 1, hf, htend.eventually_le_const hc] with n hn1 hfn hle
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnsplit : (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1)) =
      (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1) - 1) * (n : ℝ) := by
    conv_lhs => rw [show 2 * ε / ((k : ℝ) - 1) = (2 * ε / ((k : ℝ) - 1) - 1) + 1 by ring,
      Real.rpow_add hn0, Real.rpow_one]
  have hmul : (d : ℝ) * (goldreichC k r * (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1))) ≤ c * n := by
    rw [hnsplit]
    calc (d : ℝ) * (goldreichC k r * ((n : ℝ) ^ (2 * ε / ((k : ℝ) - 1) - 1) * n))
        = ((d : ℝ) * goldreichC k r * (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1) - 1)) * n := by ring
      _ ≤ c * n := mul_le_mul_of_nonneg_right hle hn0.le
  have hfloor : ((goldreichTMax k r n ε : ℕ) : ℝ) ≤
      goldreichC k r * (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1)) := Nat.floor_le (by positivity)
  have hmul_t := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg d)
  have hnat : ((d * goldreichTMax k r n ε : ℕ) : ℝ) ≤ (f n : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hnat

/-- For any `k ≥ 2`, `r ≥ 2`, and `ε ∈ (0, (k - 1) / 2)`, there exists `n₀ ≥ 2 * max k r + 1`
such that all finite side-conditions of `union_bound_bad_subsets_prob_le` hold for every `n ≥ n₀`
(with `s₀ = ⌈k * log n⌉₊`). -/
theorem exists_goldreich_n0 {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < ((k : ℝ) - 1) / 2) :
    ∃ n₀ : ℕ, 2 * max k r + 1 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        let s₀ := Nat.ceil ((k : ℝ) * Real.log n)
        2 ≤ goldreichTMax k r n ε ∧
          k * goldreichTMax k r n ε ≤ 2 * (n / 2) ∧
          r * goldreichTMax k r n ε ≤ (n + 1) / 2 ∧
          4 ≤ s₀ ∧
          goldreichK k r * (s₀ : ℝ) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (-ε) ≤ 1 / 2 ∧
          goldreichK k r ^ 3 * (s₀ : ℝ) ^ (3 * (((k : ℝ) - 1) / 2)) * (n : ℝ) ^ (-ε) ≤ 1 ∧
          (s₀ : ℝ) ^ 2 * (4 : ℝ) ^ (-(s₀ : ℝ)) ≤ (n : ℝ) ^ (-2 * ε) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk1_nn : 0 ≤ ((k : ℝ) - 1) / 2 := by linarith
  have hC : 0 < goldreichC k r := goldreichC_pos hk hr
  have hβ_pos : 0 < 2 * ε / ((k : ℝ) - 1) := by positivity
  have hev_t : ∀ᶠ n : ℕ in atTop, 2 ≤ goldreichTMax k r n ε := by
    have htend : Tendsto (fun n : ℕ => goldreichC k r * (n : ℝ) ^ (2 * ε / ((k : ℝ) - 1)))
        atTop atTop :=
      (tendsto_rpow_atTop hβ_pos |>.comp tendsto_natCast_atTop_atTop).const_mul_atTop hC
    filter_upwards [htend.eventually_ge_atTop 2] with n hn
    exact Nat.le_floor hn
  have hev_n1 : ∀ᶠ n : ℕ in atTop, k * goldreichTMax k r n ε ≤ 2 * (n / 2) := by
    refine eventually_mul_goldreichTMax_le hk hr hε_lt (by norm_num : (0 : ℝ) < 4 / 5) _ ?_
    filter_upwards [eventually_ge_atTop 5] with n hn5
    have h45 : 4 * n ≤ 5 * (2 * (n / 2)) := by omega
    have h' : (4 : ℝ) * n ≤ 5 * ((2 * (n / 2) : ℕ) : ℝ) := by exact_mod_cast h45
    linarith
  have hev_n2 : ∀ᶠ n : ℕ in atTop, r * goldreichTMax k r n ε ≤ (n + 1) / 2 := by
    refine eventually_mul_goldreichTMax_le hk hr hε_lt (by norm_num : (0 : ℝ) < 1 / 2) _ ?_
    filter_upwards [eventually_ge_atTop 5] with n hn5
    have h12 : n ≤ 2 * ((n + 1) / 2) := by omega
    have h' : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h12
    linarith
  have hev_s0 : ∀ᶠ n : ℕ in atTop, 4 ≤ Nat.ceil ((k : ℝ) * Real.log n) := by
    have htend : Tendsto (fun n : ℕ => (k : ℝ) * Real.log n) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hk0
    filter_upwards [htend.eventually_ge_atTop 4] with n hn
    have hreal : (4 : ℝ) ≤ (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) := hn.trans (Nat.le_ceil _)
    exact_mod_cast hreal
  have hlog_pow_tend (p : ℝ) (hp : 0 ≤ p) :
      Tendsto (fun n : ℕ => (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) ^ p * (n : ℝ) ^ (-ε))
        atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ =>
        (2 * (k : ℝ)) ^ p * (Real.log (n : ℝ) ^ p / (n : ℝ) ^ ε)) atTop (𝓝 0) := by
      have hl := (isLittleO_log_rpow_rpow_atTop p hε_pos).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, mul_zero] using hl.const_mul ((2 * (k : ℝ)) ^ p)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hbase
    have htend_log := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hk0
    filter_upwards [eventually_ge_atTop 2, htend_log.eventually_ge_atTop 1] with n hn2 hklog
    dsimp only [Function.comp_def] at hklog
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs0_le : (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) ≤ 2 * (k : ℝ) * Real.log n := by
      have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ (k : ℝ) * Real.log n)
      linarith
    calc (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) ^ p * (n : ℝ) ^ (-ε)
        ≤ (2 * (k : ℝ) * Real.log n) ^ p * (n : ℝ) ^ (-ε) := by gcongr
      _ = (2 * (k : ℝ)) ^ p * (Real.log (n : ℝ) ^ p / (n : ℝ) ^ ε) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg hn0.le, div_eq_mul_inv]
          ring
  have hev_half : ∀ᶠ n : ℕ in atTop,
      goldreichK k r * (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) ^ (((k : ℝ) - 1) / 2) *
        (n : ℝ) ^ (-ε) ≤ 1 / 2 := by
    have htend := (hlog_pow_tend (((k : ℝ) - 1) / 2) hk1_nn).const_mul (goldreichK k r)
    rw [mul_zero] at htend
    filter_upwards [htend.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
    simpa only [mul_assoc] using hn
  have hev_cubed : ∀ᶠ n : ℕ in atTop,
      goldreichK k r ^ 3 * (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) ^ (3 * (((k : ℝ) - 1) / 2)) *
        (n : ℝ) ^ (-ε) ≤ 1 := by
    have htend :=
      (hlog_pow_tend (3 * (((k : ℝ) - 1) / 2)) (by positivity)).const_mul (goldreichK k r ^ 3)
    rw [mul_zero] at htend
    filter_upwards [htend.eventually_le_const zero_lt_one] with n hn
    simpa only [mul_assoc] using hn
  have hev_tail : ∀ᶠ n : ℕ in atTop,
      (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) ^ 2 *
        (4 : ℝ) ^ (-(Nat.ceil ((k : ℝ) * Real.log n) : ℝ)) ≤ (n : ℝ) ^ (-2 * ε) := by
    have hlog4 : 1 < Real.log 4 := by
      have hexp : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) hexp
    let δ : ℝ := (k : ℝ) * Real.log 4 - 2 * ε
    have hδ : 0 < δ := by dsimp only [δ]; nlinarith
    have htend : Tendsto (fun n : ℕ =>
        (2 * (k : ℝ)) ^ 2 * (Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ δ)) atTop (𝓝 0) := by
      have hl := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hδ).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, Real.rpow_two, mul_zero] using hl.const_mul ((2 * (k : ℝ)) ^ 2)
    have htend_log := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hk0
    filter_upwards [eventually_ge_atTop 2, htend_log.eventually_ge_atTop 1,
      htend.eventually_le_const zero_lt_one] with n hn2 hklog hle
    dsimp only [Function.comp_def] at hklog
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs0_ge_log : (k : ℝ) * Real.log n ≤ (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) := Nat.le_ceil _
    have hs0_le : (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) ≤ 2 * (k : ℝ) * Real.log n := by
      have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ (k : ℝ) * Real.log n)
      linarith
    have h4pow : (4 : ℝ) ^ (-(Nat.ceil ((k : ℝ) * Real.log n) : ℝ)) ≤
        (n : ℝ) ^ (-((k : ℝ) * Real.log 4)) := by
      have h1 : (4 : ℝ) ^ (-(Nat.ceil ((k : ℝ) * Real.log n) : ℝ)) ≤
          (4 : ℝ) ^ (-((k : ℝ) * Real.log n)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hs0_ge_log)
      have h2 : (4 : ℝ) ^ (-((k : ℝ) * Real.log n)) = (n : ℝ) ^ (-((k : ℝ) * Real.log 4)) := by
        rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hn0]
        congr 1
        ring
      exact h1.trans_eq h2
    have hprod_le :
        (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) ^ 2 *
            (4 : ℝ) ^ (-(Nat.ceil ((k : ℝ) * Real.log n) : ℝ)) ≤
          ((2 * (k : ℝ)) ^ 2 * (Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ δ)) * (n : ℝ) ^ (-2 * ε) := by
      have hsplit : (n : ℝ) ^ (-((k : ℝ) * Real.log 4)) = (n : ℝ) ^ (-δ) * (n : ℝ) ^ (-2 * ε) := by
        rw [← Real.rpow_add hn0]
        congr 1
        dsimp only [δ]; ring
      calc (Nat.ceil ((k : ℝ) * Real.log n) : ℝ) ^ 2 *
              (4 : ℝ) ^ (-(Nat.ceil ((k : ℝ) * Real.log n) : ℝ))
          ≤ (2 * (k : ℝ) * Real.log n) ^ 2 * (n : ℝ) ^ (-((k : ℝ) * Real.log 4)) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hs0_le 2) h4pow
              (by positivity) (by positivity)
        _ = (2 * (k : ℝ)) ^ 2 * (Real.log (n : ℝ) ^ 2 * (n : ℝ) ^ (-δ)) * (n : ℝ) ^ (-2 * ε) := by
            rw [hsplit]; ring
        _ = ((2 * (k : ℝ)) ^ 2 * (Real.log (n : ℝ) ^ 2 / (n : ℝ) ^ δ)) * (n : ℝ) ^ (-2 * ε) := by
            rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    exact hprod_le.trans (mul_le_of_le_one_left (by positivity) hle)
  have hall := ((((((eventually_ge_atTop (2 * max k r + 1)).and hev_t).and hev_n1).and hev_n2).and
    hev_s0).and hev_half).and (hev_cubed.and hev_tail)
  rw [eventually_atTop] at hall
  obtain ⟨n₀, hn₀⟩ := hall
  have h1 := (hn₀ n₀ le_rfl).1.1.1.1.1.1
  refine ⟨n₀, h1, fun n hn => ?_⟩
  have hnprop := hn₀ n hn
  exact ⟨hnprop.1.1.1.1.1.2, hnprop.1.1.1.1.2, hnprop.1.1.1.2, hnprop.1.1.2, hnprop.1.2,
    hnprop.2.1, hnprop.2.2⟩

end AsymptoticN0

end Cslib.Complexity.RangeAvoidance
