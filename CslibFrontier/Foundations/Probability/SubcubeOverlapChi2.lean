/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube subcube-overlap `χ²` bound for shifted binomial distributions

This module proves an elementary finite-hypercube `χ²` overlap bound for two shifted fair
binomial distributions `P_{k₊, k₋} = Bin(M - s, 1/2) + k₊` and
`P_{k'₊, k'₋} = Bin(M - s', 1/2) + k'₊` relative to `Q = Bin(M, 1/2)` (where `s = k₊ + k₋ ≤ M`
and `s' = k'₊ + k'₋ ≤ M`):

`∑_{z=0}^M (P_{k₊, k₋}(z) * P_{k'₊, k'₋}(z)) / Q(z) ≤ (1 + s' / M) ^ s ≤ exp (s * s' / M)`

(`subcubeOverlapChi2_le_pow`, `subcubeOverlapChi2_le_exp`). When `s = 0` or `s' = 0`, the sum
equals `1` identically even for `M = 0` (`subcubeOverlapChi2_eq_one_of_left_zero`,
`subcubeOverlapChi2_eq_one_of_right_zero`).

The proof views `P_{k₊, k₋}(|ξ|) / Q(|ξ|)` on the hypercube `ξ ∈ {0, 1}^M` as the uniform
average over disjoint subsets `(S₊, S₋)` of sizes `(k₊, k₋)` of the subcube density
`2 ^ s · 1[ξ|_{S₊} = 1 ∧ ξ|_{S₋} = 0]`. Swapping the finite sums yields an expectation bounded
by `E_{S, S'}[2 ^ |S ∩ S'|] = ∑_{j=0}^s C(s, j) · Pr[A_j ⊆ S'] ≤ (1 + s' / M) ^ s`.

## Main definitions

* `Cslib.Probability.binomProb`: fair binomial mass `C(M, z) / 2 ^ M`.
* `Cslib.Probability.shiftedBinomProb`: shifted fair binomial mass `Bin(M - (k₊ + k₋), 1/2) + k₊`.

## Main results

* `Cslib.Probability.sum_binomProb`, `Cslib.Probability.sum_shiftedBinomProb`: normalization to
  `1`.
* `Cslib.Probability.subcubeOverlapChi2_eq_one_of_left_zero`,
  `Cslib.Probability.subcubeOverlapChi2_eq_one_of_right_zero`: exact `1` when one shift has zero
  support.
* `Cslib.Probability.subcubeOverlapChi2_le_pow`,
  `Cslib.Probability.subcubeOverlapChi2_le_exp`,
  `Cslib.Probability.subcubeOverlapChi2_le_exp_of_bound`: hypercube subcube-overlap `χ²` bounds.
-/

public section

namespace Cslib.Probability

open Finset

/-! ### Fair and shifted binomial distributions -/

/-- Fair binomial probability mass `Pr[Bin(M, 1/2) = z] = C(M, z) / 2 ^ M`. -/
@[expose] noncomputable def binomProb (M z : ℕ) : ℝ :=
  (Nat.choose M z : ℝ) / (2 : ℝ) ^ M

/-- Shifted fair binomial probability mass `Pr[Bin(M - (kPos + kNeg), 1/2) + kPos = z]`. -/
@[expose] noncomputable def shiftedBinomProb (M kPos kNeg z : ℕ) : ℝ :=
  if kPos ≤ z ∧ z + kNeg ≤ M then
    (Nat.choose (M - (kPos + kNeg)) (z - kPos) : ℝ) / (2 : ℝ) ^ (M - (kPos + kNeg))
  else 0

theorem binomProb_nonneg (M z : ℕ) : 0 ≤ binomProb M z := by
  unfold binomProb
  positivity

theorem binomProb_pos {M z : ℕ} (hz : z ≤ M) : 0 < binomProb M z := by
  unfold binomProb
  have hchoose : 0 < Nat.choose M z := Nat.choose_pos hz
  positivity

theorem shiftedBinomProb_nonneg (M kPos kNeg z : ℕ) : 0 ≤ shiftedBinomProb M kPos kNeg z := by
  unfold shiftedBinomProb
  split_ifs
  · positivity
  · exact le_rfl

theorem shiftedBinomProb_zero_zero {M z : ℕ} (hz : z ≤ M) :
    shiftedBinomProb M 0 0 z = binomProb M z := by
  simp only [shiftedBinomProb, binomProb, Nat.zero_le, Nat.add_zero, hz, and_self, ↓reduceIte,
    Nat.sub_zero]

/-- Fair binomial probabilities sum to `1` over `{0, …, M}`. -/
theorem sum_binomProb (M : ℕ) : ∑ z ∈ range (M + 1), binomProb M z = 1 := by
  simp only [binomProb, ← Finset.sum_div]
  have hsum : (∑ z ∈ range (M + 1), (Nat.choose M z : ℝ)) = (2 : ℝ) ^ M := by
    exact_mod_cast Nat.sum_range_choose M
  rw [hsum, div_self (by positivity)]

/-- Shifted fair binomial probabilities sum to `1` over `{0, …, M}` whenever `kPos + kNeg ≤ M`. -/
theorem sum_shiftedBinomProb {M kPos kNeg : ℕ} (hs : kPos + kNeg ≤ M) :
    ∑ z ∈ range (M + 1), shiftedBinomProb M kPos kNeg z = 1 := by
  have hsub :
      ∑ z ∈ range (M + 1), shiftedBinomProb M kPos kNeg z =
        ∑ j ∈ range (M - (kPos + kNeg) + 1), binomProb (M - (kPos + kNeg)) j := by
    rw [← sum_filter_of_ne (p := fun z => kPos ≤ z ∧ z + kNeg ≤ M)]
    · symm
      refine sum_nbij' (fun j => j + kPos) (fun z => z - kPos) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [mem_range] at hj
        rw [mem_filter, mem_range]
        omega
      · intro z hz
        rw [mem_filter, mem_range] at hz
        rw [mem_range]
        omega
      · intro j _; omega
      · intro z hz
        rw [mem_filter] at hz
        omega
      · intro j hj
        rw [mem_range] at hj
        simp only [shiftedBinomProb, binomProb]
        rw [ite_eq_left (by omega : kPos ≤ j + kPos ∧ j + kPos + kNeg ≤ M), Nat.add_sub_cancel]
    · intro z _ hne
      by_contra h
      exact hne (ite_eq_right h)
  rw [hsub, sum_binomProb]

/-- When `kPos + kNeg = 0`, the `χ²` overlap equals `1` identically (even when `M = 0`). -/
theorem subcubeOverlapChi2_eq_one_of_left_zero {M kPos kNeg kPos' kNeg' : ℕ}
    (h0 : kPos + kNeg = 0) (hs' : kPos' + kNeg' ≤ M) :
    ∑ z ∈ range (M + 1),
      (shiftedBinomProb M kPos kNeg z * shiftedBinomProb M kPos' kNeg' z) / binomProb M z = 1 := by
  have hk1 : kPos = 0 := by omega
  have hk2 : kNeg = 0 := by omega
  subst hk1 hk2
  have hcongr :
      ∑ z ∈ range (M + 1),
          (shiftedBinomProb M 0 0 z * shiftedBinomProb M kPos' kNeg' z) / binomProb M z =
        ∑ z ∈ range (M + 1), shiftedBinomProb M kPos' kNeg' z := by
    refine sum_congr rfl fun z hz => ?_
    have hzM : z ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hz)
    rw [shiftedBinomProb_zero_zero hzM, mul_div_cancel_left₀ _ (ne_of_gt (binomProb_pos hzM))]
  rw [hcongr, sum_shiftedBinomProb hs']

/-- When `kPos' + kNeg' = 0`, the `χ²` overlap equals `1` identically (even when `M = 0`). -/
theorem subcubeOverlapChi2_eq_one_of_right_zero {M kPos kNeg kPos' kNeg' : ℕ}
    (hs : kPos + kNeg ≤ M) (h0 : kPos' + kNeg' = 0) :
    ∑ z ∈ range (M + 1),
      (shiftedBinomProb M kPos kNeg z * shiftedBinomProb M kPos' kNeg' z) / binomProb M z = 1 := by
  have hcomm :
      ∑ z ∈ range (M + 1),
          (shiftedBinomProb M kPos kNeg z * shiftedBinomProb M kPos' kNeg' z) / binomProb M z =
        ∑ z ∈ range (M + 1),
          (shiftedBinomProb M kPos' kNeg' z * shiftedBinomProb M kPos kNeg z) / binomProb M z :=
    sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [hcomm]
  exact subcubeOverlapChi2_eq_one_of_left_zero h0 hs

/-! ### Combinatorial subcube-averaging identities -/

/-- Family of ordered pairs `(S₊, S₋)` of disjoint subsets of `Fin M` of sizes `(kPos, kNeg)`. -/
private def subcubeFamily (M kPos kNeg : ℕ) : Finset (Finset (Fin M) × Finset (Fin M)) :=
  (univ.powersetCard kPos ×ˢ univ.powersetCard kNeg).filter fun p => Disjoint p.1 p.2

private theorem mem_subcubeFamily {M kPos kNeg : ℕ} {p : Finset (Fin M) × Finset (Fin M)} :
    p ∈ subcubeFamily M kPos kNeg ↔
      p.1.card = kPos ∧ p.2.card = kNeg ∧ Disjoint p.1 p.2 := by
  simp only [subcubeFamily, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and]
  tauto

private theorem card_subcubeFamily (M kPos kNeg : ℕ) :
    (subcubeFamily M kPos kNeg).card = M.choose kPos * (M - kPos).choose kNeg := by
  have hbij :
      (subcubeFamily M kPos kNeg).card =
        ((univ.powersetCard kPos : Finset (Finset (Fin M))).sigma fun S =>
          Sᶜ.powersetCard kNeg).card := by
    refine card_nbij' (fun p => (⟨p.1, p.2⟩ : Sigma fun _ : Finset (Fin M) => Finset (Fin M)))
      (fun x => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_coe, mem_subcubeFamily] at hp
      rw [mem_coe, mem_sigma, mem_powersetCard, mem_powersetCard]
      exact ⟨⟨subset_univ _, hp.1⟩, ⟨subset_compl_iff_disjoint_left.mpr hp.2.2, hp.2.1⟩⟩
    · intro x hx
      rw [mem_coe, mem_sigma, mem_powersetCard, mem_powersetCard] at hx
      rw [mem_coe, mem_subcubeFamily]
      exact ⟨hx.1.2, hx.2.2, subset_compl_iff_disjoint_left.mp hx.2.1⟩
    · intro ⟨_, _⟩ _; rfl
    · intro ⟨_, _⟩ _; rfl
  rw [hbij, card_sigma]
  have hinner :
      ∀ S ∈ (univ : Finset (Fin M)).powersetCard kPos,
        (Sᶜ.powersetCard kNeg).card = (M - kPos).choose kNeg := by
    intro S hS
    rw [card_powersetCard, card_compl, Fintype.card_fin, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl hinner, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem card_subcubeFamily_pos {M kPos kNeg : ℕ} (hs : kPos + kNeg ≤ M) :
    0 < (subcubeFamily M kPos kNeg).card := by
  rw [card_subcubeFamily]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- Core binomial identity equating the shifted-binomial density ratio with subcube counts. -/
private theorem choose_subcube_identity {M kPos kNeg z : ℕ}
    (hk1 : kPos ≤ z) (hk2 : z + kNeg ≤ M) :
    (M - (kPos + kNeg)).choose (z - kPos) * (M.choose kPos * (M - kPos).choose kNeg) =
      M.choose z * (z.choose kPos * (M - z).choose kNeg) := by
  set s := kPos + kNeg
  have h1 := Nat.choose_mul_factorial_mul_factorial (show z - kPos ≤ M - s by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show kPos ≤ M by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show kNeg ≤ M - kPos by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show z ≤ M by omega)
  have h5 := Nat.choose_mul_factorial_mul_factorial hk1
  have h6 := Nat.choose_mul_factorial_mul_factorial (show kNeg ≤ M - z by omega)
  have heq1 : M - s - (z - kPos) = M - z - kNeg := by omega
  have heq2 : M - kPos - kNeg = M - s := by omega
  rw [heq1] at h1
  rw [heq2] at h3
  set D := kPos.factorial * kNeg.factorial * (z - kPos).factorial * (M - z - kNeg).factorial *
    (M - s).factorial * (M - kPos).factorial * z.factorial * (M - z).factorial
  have hDpos : 0 < D := by positivity
  apply Nat.eq_of_mul_eq_mul_right hDpos
  have hLHS :
      (M - s).choose (z - kPos) * (M.choose kPos * (M - kPos).choose kNeg) * D =
        ((M - s).choose (z - kPos) * (z - kPos).factorial * (M - z - kNeg).factorial) *
        (M.choose kPos * kPos.factorial * (M - kPos).factorial) *
        ((M - kPos).choose kNeg * kNeg.factorial * (M - s).factorial) *
        (z.factorial * (M - z).factorial) := by ring
  have hRHS :
      M.choose z * (z.choose kPos * (M - z).choose kNeg) * D =
        (M.choose z * z.factorial * (M - z).factorial) *
        (z.choose kPos * kPos.factorial * (z - kPos).factorial) *
        ((M - z).choose kNeg * kNeg.factorial * (M - z - kNeg).factorial) *
        ((M - s).factorial * (M - kPos).factorial) := by ring
  rw [hLHS, hRHS, h1, h2, h3, h4, h5, h6]
  ring

/-- The set of `true` coordinates of a bit string `ξ : Fin M → Bool`. -/
private def onesSet {M : ℕ} (ξ : Fin M → Bool) : Finset (Fin M) :=
  univ.filter fun i => ξ i = true

private theorem card_filter_subcube_eq {M kPos kNeg : ℕ} (ξ : Fin M → Bool) :
    ((subcubeFamily M kPos kNeg).filter fun p =>
        p.1 ⊆ onesSet ξ ∧ p.2 ⊆ (onesSet ξ)ᶜ).card =
      (onesSet ξ).card.choose kPos * (M - (onesSet ξ).card).choose kNeg := by
  have heq :
      (subcubeFamily M kPos kNeg).filter (fun p => p.1 ⊆ onesSet ξ ∧ p.2 ⊆ (onesSet ξ)ᶜ) =
        (onesSet ξ).powersetCard kPos ×ˢ (onesSet ξ)ᶜ.powersetCard kNeg := by
    ext ⟨S1, S2⟩
    simp only [mem_filter, mem_subcubeFamily, mem_product, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, hs1, hs2⟩
      exact ⟨⟨hs1, h1⟩, ⟨hs2, h2⟩⟩
    · rintro ⟨⟨hs1, h1⟩, ⟨hs2, h2⟩⟩
      exact ⟨⟨h1, h2, Disjoint.mono hs1 hs2 disjoint_compl_right⟩, hs1, hs2⟩
  rw [heq, card_product, card_powersetCard, card_powersetCard, card_compl, Fintype.card_fin]

/-- Exact subcube-averaging formula for `shiftedBinomProb / binomProb` at any `ξ : Fin M → Bool`. -/
private theorem shiftedBinomProb_div_binomProb_eq {M kPos kNeg : ℕ} (hs : kPos + kNeg ≤ M)
    (ξ : Fin M → Bool) :
    shiftedBinomProb M kPos kNeg (onesSet ξ).card / binomProb M (onesSet ξ).card =
      ((2 : ℝ) ^ (kPos + kNeg) / (subcubeFamily M kPos kNeg).card) *
        ∑ p ∈ subcubeFamily M kPos kNeg,
          if p.1 ⊆ onesSet ξ ∧ p.2 ⊆ (onesSet ξ)ᶜ then (1 : ℝ) else 0 := by
  set z := (onesSet ξ).card
  have hzM : z ≤ M := (card_le_univ _).trans_eq (Fintype.card_fin M)
  have hsum :
      (∑ p ∈ subcubeFamily M kPos kNeg,
          if p.1 ⊆ onesSet ξ ∧ p.2 ⊆ (onesSet ξ)ᶜ then (1 : ℝ) else 0) =
        (z.choose kPos * (M - z).choose kNeg : ℝ) := by
    rw [sum_boole, card_filter_subcube_eq]
    push_cast
    rfl
  rw [hsum]
  have hFpos : (0 : ℝ) < (subcubeFamily M kPos kNeg).card :=
    Nat.cast_pos.mpr (card_subcubeFamily_pos hs)
  have hCpos : (0 : ℝ) < M.choose z := Nat.cast_pos.mpr (Nat.choose_pos hzM)
  by_cases hcond : kPos ≤ z ∧ z + kNeg ≤ M
  · simp only [shiftedBinomProb, binomProb, hcond, and_self, ↓reduceIte]
    have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - (kPos + kNeg)) * (2 : ℝ) ^ (kPos + kNeg) := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    have hid :
        ((M - (kPos + kNeg)).choose (z - kPos) : ℝ) * (subcubeFamily M kPos kNeg).card =
          (M.choose z : ℝ) * (z.choose kPos * (M - z).choose kNeg : ℝ) := by
      rw [card_subcubeFamily]
      exact_mod_cast choose_subcube_identity hcond.1 hcond.2
    field_simp
    rw [hpow]
    calc
      ((M - (kPos + kNeg)).choose (z - kPos) : ℝ) *
          ((2 : ℝ) ^ (M - (kPos + kNeg)) * (2 : ℝ) ^ (kPos + kNeg)) *
          (subcubeFamily M kPos kNeg).card
        = (((M - (kPos + kNeg)).choose (z - kPos) : ℝ) * (subcubeFamily M kPos kNeg).card) *
            ((2 : ℝ) ^ (M - (kPos + kNeg)) * (2 : ℝ) ^ (kPos + kNeg)) := by ring
      _ = ((M.choose z : ℝ) * (z.choose kPos * (M - z).choose kNeg : ℝ)) *
            ((2 : ℝ) ^ (M - (kPos + kNeg)) * (2 : ℝ) ^ (kPos + kNeg)) := by rw [hid]
      _ = (2 : ℝ) ^ (M - (kPos + kNeg)) * (M.choose z : ℝ) * (2 : ℝ) ^ (kPos + kNeg) *
            (z.choose kPos : ℝ) * ((M - z).choose kNeg : ℝ) := by ring
  · simp only [shiftedBinomProb, hcond, ↓reduceIte, zero_div]
    have hzero : z.choose kPos * (M - z).choose kNeg = 0 := by
      rcases not_and_or.mp hcond with h1 | h2
      · rw [Nat.choose_eq_zero_of_lt (show z < kPos by omega), zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (show M - z < kNeg by omega), mul_zero]
    have hzeroR : (z.choose kPos * (M - z).choose kNeg : ℝ) = 0 := by exact_mod_cast hzero
    rw [hzeroR, mul_zero]

/-- Counting bit strings `ξ : Fin M → Bool` consistent with two subcube restrictions. -/
private theorem card_filter_consistent_bitStrings {M : ℕ} (A B : Finset (Fin M)) :
    (univ.filter fun ξ : Fin M → Bool => A ⊆ onesSet ξ ∧ B ⊆ (onesSet ξ)ᶜ).card =
      if Disjoint A B then 2 ^ (M - (A ∪ B).card) else 0 := by
  by_cases hd : Disjoint A B
  · rw [ite_eq_left hd]
    have hbij :
        (univ.filter fun ξ : Fin M → Bool => A ⊆ onesSet ξ ∧ B ⊆ (onesSet ξ)ᶜ).card =
          ((A ∪ B)ᶜ.powerset).card := by
      refine card_nbij' (fun ξ => onesSet ξ \ A)
        (fun T i => decide (i ∈ A ∪ T)) ?_ ?_ ?_ ?_
      · intro ξ hξ
        rw [mem_coe, mem_filter] at hξ
        rw [mem_coe, mem_powerset, subset_compl_iff_disjoint_left, disjoint_union_left]
        exact ⟨disjoint_sdiff_self_right,
          Disjoint.mono_right sdiff_subset (subset_compl_iff_disjoint_left.mp hξ.2.2).symm⟩
      · intro T hT
        rw [mem_coe, mem_powerset, subset_compl_iff_disjoint_left, disjoint_union_left] at hT
        rw [mem_coe, mem_filter]
        have hones : onesSet (fun i => decide (i ∈ A ∪ T)) = A ∪ T := by
          ext i; simp [onesSet]
        rw [hones]
        refine ⟨mem_univ _, subset_union_left, subset_compl_iff_disjoint_left.mpr ?_⟩
        rw [disjoint_union_left]
        exact ⟨hd, hT.2.symm⟩
      · intro ξ hξ
        rw [mem_coe, mem_filter] at hξ
        funext i
        dsimp only
        rw [union_sdiff_of_subset hξ.2.1]
        simp [onesSet]
      · intro T hT
        rw [mem_coe, mem_powerset, subset_compl_iff_disjoint_left, disjoint_union_left] at hT
        dsimp only
        have hones : onesSet (fun i => decide (i ∈ A ∪ T)) = A ∪ T := by
          ext i; simp [onesSet]
        rw [hones, union_sdiff_left, sdiff_eq_self_of_disjoint hT.1.symm]
    rw [hbij, card_powerset, card_compl, Fintype.card_fin]
  · rw [ite_eq_right hd, card_eq_zero, filter_eq_empty_iff]
    intro ξ _ hξ
    exact hd (Disjoint.mono hξ.1 hξ.2 disjoint_compl_right)

/-- Counting pairs `(S₊, S₋) ∈ subcubeFamily M kPos' kNeg'` whose union contains a fixed set `A`. -/
private theorem card_filter_subcube_superset {M kPos' kNeg' : ℕ} (A : Finset (Fin M)) :
    ((subcubeFamily M kPos' kNeg').filter fun q => A ⊆ q.1 ∪ q.2).card =
      (kPos' + kNeg').choose kPos' *
        if A.card ≤ kPos' + kNeg' then (M - A.card).choose (kPos' + kNeg' - A.card) else 0 := by
  set s' := kPos' + kNeg'
  have hgroup :
      ((subcubeFamily M kPos' kNeg').filter fun q => A ⊆ q.1 ∪ q.2).card =
        ∑ S ∈ (univ.powersetCard s').filter (fun S => A ⊆ S),
          ((subcubeFamily M kPos' kNeg').filter fun q => q.1 ∪ q.2 = S).card := by
    rw [← card_biUnion]
    · congr 1
      ext q
      simp only [mem_filter, mem_biUnion, mem_powersetCard, subset_univ, true_and,
        mem_subcubeFamily]
      constructor
      · rintro ⟨⟨h1, h2, hd⟩, hA⟩
        exact ⟨q.1 ∪ q.2, ⟨by rw [card_union_of_disjoint hd, h1, h2], hA⟩, ⟨h1, h2, hd⟩, rfl⟩
      · rintro ⟨S, ⟨-, hA⟩, hq, rfl⟩
        exact ⟨hq, hA⟩
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro q h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hfiber :
      ∀ S ∈ (univ.powersetCard s').filter (fun S => A ⊆ S),
        ((subcubeFamily M kPos' kNeg').filter fun q => q.1 ∪ q.2 = S).card =
          s'.choose kPos' := by
    intro S hS
    have hScard : S.card = s' := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hbij :
        ((subcubeFamily M kPos' kNeg').filter fun q => q.1 ∪ q.2 = S).card =
          (S.powersetCard kPos').card := by
      refine card_nbij' (fun q => q.1) (fun T => (T, S \ T)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [mem_coe, mem_filter, mem_subcubeFamily] at hq
        rw [mem_coe, mem_powersetCard]
        exact ⟨hq.2 ▸ subset_union_left, hq.1.1⟩
      · intro T hT
        rw [mem_coe, mem_powersetCard] at hT
        rw [mem_coe, mem_filter, mem_subcubeFamily]
        refine ⟨⟨hT.2, ?_, disjoint_sdiff⟩, union_sdiff_of_subset hT.1⟩
        rw [card_sdiff_of_subset hT.1, hScard, hT.2]
        omega
      · intro q hq
        rw [mem_coe, mem_filter, mem_subcubeFamily] at hq
        ext1
        · rfl
        · dsimp only
          rw [← hq.2, union_sdiff_left, sdiff_eq_self_of_disjoint hq.1.2.2.symm]
      · intro T _; rfl
    rw [hbij, card_powersetCard, hScard]
  rw [hgroup, sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]
  congr 1
  by_cases hAs' : A.card ≤ s'
  · rw [ite_eq_left hAs']
    have hbij :
        ((univ.powersetCard s').filter fun S => A ⊆ S).card =
          (Aᶜ.powersetCard (s' - A.card)).card := by
      refine card_nbij' (fun S => S \ A) (fun R => A ∪ R) ?_ ?_ ?_ ?_
      · intro S hS
        rw [mem_coe, mem_filter, mem_powersetCard] at hS
        rw [mem_coe, mem_powersetCard]
        refine ⟨subset_compl_iff_disjoint_left.mpr disjoint_sdiff_self_right, ?_⟩
        rw [card_sdiff_of_subset hS.2, hS.1.2]
      · intro R hR
        rw [mem_coe, mem_powersetCard] at hR
        have hdisj : Disjoint A R := subset_compl_iff_disjoint_left.mp hR.1
        rw [mem_coe, mem_filter, mem_powersetCard]
        refine ⟨⟨subset_univ _, ?_⟩, subset_union_left⟩
        rw [card_union_of_disjoint hdisj, hR.2]
        omega
      · intro S hS
        rw [mem_coe, mem_filter] at hS
        exact union_sdiff_of_subset hS.2
      · intro R hR
        rw [mem_coe, mem_powersetCard] at hR
        have hdisj : Disjoint A R := subset_compl_iff_disjoint_left.mp hR.1
        dsimp only
        rw [union_sdiff_left, sdiff_eq_self_of_disjoint hdisj.symm]
    rw [hbij, card_powersetCard, card_compl, Fintype.card_fin]
  · rw [ite_eq_right hAs', card_eq_zero, filter_eq_empty_iff]
    intro S hS hAS
    have hScard : S.card = s' := (mem_powersetCard.mp hS).2
    have := card_le_card hAS
    omega

/-- Falling-factorial ratio inequality: `C(M - j, s' - j) / C(M, s') ≤ (s' / M) ^ j`. -/
private theorem choose_sub_div_choose_le_pow {M s' : ℕ} (hM : 1 ≤ M) (hs' : s' ≤ M) :
    ∀ j : ℕ, j ≤ s' →
      (((M - j).choose (s' - j) : ℝ) / (M.choose s' : ℝ)) ≤ ((s' : ℝ) / M) ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.sub_zero, pow_zero]
    rw [div_self (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hs')))]
  | succ j ih =>
    intro hjs
    have hj : j ≤ s' := by omega
    have hstep :
        (M - j) * (M - (j + 1)).choose (s' - (j + 1)) =
          (s' - j) * (M - j).choose (s' - j) := by
      have h1 : M - j = (M - (j + 1)) + 1 := by omega
      have h2 : s' - j = (s' - (j + 1)) + 1 := by omega
      rw [h1, h2]
      have h := Nat.add_one_mul_choose_eq (M - (j + 1)) (s' - (j + 1))
      linarith
    have hMj_pos : (0 : ℝ) < (M - j : ℕ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hstepR :
        (((M - (j + 1)).choose (s' - (j + 1)) : ℝ) / (M.choose s' : ℝ)) =
          (((s' - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ)) *
            (((M - j).choose (s' - j) : ℝ) / (M.choose s' : ℝ)) := by
      have h1 : ((M - j : ℕ) : ℝ) * ((M - (j + 1)).choose (s' - (j + 1)) : ℝ) =
          ((s' - j : ℕ) : ℝ) * ((M - j).choose (s' - j) : ℝ) := by exact_mod_cast hstep
      have hCne : (M.choose s' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hs'))
      field_simp
      linarith
    have hfrac : (((s' - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ)) ≤ (s' : ℝ) / M := by
      rw [div_le_div_iff₀ hMj_pos hM_pos]
      have h1 : ((s' - j : ℕ) : ℝ) = (s' : ℝ) - j := Nat.cast_sub hj
      have h2 : ((M - j : ℕ) : ℝ) = (M : ℝ) - j := Nat.cast_sub (by omega)
      rw [h1, h2]
      have hs'R : (s' : ℝ) ≤ M := Nat.cast_le.mpr hs'
      nlinarith
    rw [hstepR, pow_succ']
    exact mul_le_mul hfrac (ih hj) (by positivity) (by positivity)

private theorem subcubeOverlapChi2_eq_hypercube_avg {M kPos kNeg kPos' kNeg' : ℕ} :
    ∑ z ∈ range (M + 1),
        (shiftedBinomProb M kPos kNeg z * shiftedBinomProb M kPos' kNeg' z) / binomProb M z =
      (1 / (2 : ℝ) ^ M) * ∑ ξ : Fin M → Bool,
        (shiftedBinomProb M kPos kNeg (onesSet ξ).card / binomProb M (onesSet ξ).card) *
        (shiftedBinomProb M kPos' kNeg' (onesSet ξ).card / binomProb M (onesSet ξ).card) := by
  have hfib :
      ∑ ξ : Fin M → Bool,
          (shiftedBinomProb M kPos kNeg (onesSet ξ).card / binomProb M (onesSet ξ).card) *
          (shiftedBinomProb M kPos' kNeg' (onesSet ξ).card / binomProb M (onesSet ξ).card) =
        ∑ z ∈ range (M + 1),
          (M.choose z : ℝ) *
            ((shiftedBinomProb M kPos kNeg z / binomProb M z) *
             (shiftedBinomProb M kPos' kNeg' z / binomProb M z)) := by
    rw [← sum_fiberwise_of_maps_to (g := fun ξ : Fin M → Bool => (onesSet ξ).card)
      (t := range (M + 1)) (fun ξ _ =>
        mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin M))))]
    refine sum_congr rfl fun z hz => ?_
    have hcard_fib : (univ.filter fun ξ : Fin M → Bool => (onesSet ξ).card = z).card =
        M.choose z := by
      have hbij :
          (univ.filter fun ξ : Fin M → Bool => (onesSet ξ).card = z).card =
            ((univ : Finset (Fin M)).powersetCard z).card := by
        refine card_nbij' onesSet (fun S i => decide (i ∈ S)) ?_ ?_ ?_ ?_
        · intro ξ hξ
          rw [mem_coe, mem_filter] at hξ
          rw [mem_coe, mem_powersetCard]
          exact ⟨subset_univ _, hξ.2⟩
        · intro S hS
          rw [mem_coe, mem_powersetCard] at hS
          rw [mem_coe, mem_filter]
          have : onesSet (fun i => decide (i ∈ S)) = S := by ext i; simp [onesSet]
          exact ⟨mem_univ _, by rw [this]; exact hS.2⟩
        · intro ξ _; funext i; simp [onesSet]
        · intro S _; ext i; simp [onesSet]
      rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]
    rw [sum_congr rfl (fun ξ hξ => by rw [(mem_filter.mp hξ).2]), sum_const, hcard_fib,
      nsmul_eq_mul]
  rw [hfib, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have hzM : z ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hz)
  have hQpos : binomProb M z ≠ 0 := ne_of_gt (binomProb_pos hzM)
  have hQdef : (1 / (2 : ℝ) ^ M) * (M.choose z : ℝ) = binomProb M z := by
    simp only [binomProb]; ring
  rw [← mul_assoc, hQdef]
  field_simp

private theorem sum_shiftedBinom_ratio_prod_eq {M kPos kNeg kPos' kNeg' : ℕ}
    (hs : kPos + kNeg ≤ M) (hs' : kPos' + kNeg' ≤ M) :
    ∑ ξ : Fin M → Bool,
        (shiftedBinomProb M kPos kNeg (onesSet ξ).card / binomProb M (onesSet ξ).card) *
        (shiftedBinomProb M kPos' kNeg' (onesSet ξ).card / binomProb M (onesSet ξ).card) =
      ((2 : ℝ) ^ ((kPos + kNeg) + (kPos' + kNeg')) /
          (((subcubeFamily M kPos kNeg).card : ℝ) * ((subcubeFamily M kPos' kNeg').card : ℝ))) *
        ∑ p ∈ subcubeFamily M kPos kNeg, ∑ q ∈ subcubeFamily M kPos' kNeg',
          ((univ.filter fun ξ : Fin M → Bool =>
            (p.1 ∪ q.1) ⊆ onesSet ξ ∧ (p.2 ∪ q.2) ⊆ (onesSet ξ)ᶜ).card : ℝ) := by
  set s := kPos + kNeg
  set s' := kPos' + kNeg'
  set F1 := subcubeFamily M kPos kNeg
  set F2 := subcubeFamily M kPos' kNeg'
  calc
    ∑ ξ : Fin M → Bool,
        (shiftedBinomProb M kPos kNeg (onesSet ξ).card / binomProb M (onesSet ξ).card) *
        (shiftedBinomProb M kPos' kNeg' (onesSet ξ).card / binomProb M (onesSet ξ).card)
      = ∑ ξ : Fin M → Bool,
          (((2 : ℝ) ^ s / F1.card) *
            ∑ p ∈ F1, if p.1 ⊆ onesSet ξ ∧ p.2 ⊆ (onesSet ξ)ᶜ then (1 : ℝ) else 0) *
          (((2 : ℝ) ^ s' / F2.card) *
            ∑ q ∈ F2, if q.1 ⊆ onesSet ξ ∧ q.2 ⊆ (onesSet ξ)ᶜ then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun ξ _ => ?_
          rw [shiftedBinomProb_div_binomProb_eq hs ξ, shiftedBinomProb_div_binomProb_eq hs' ξ]
    _ = ((2 : ℝ) ^ (s + s') / ((F1.card : ℝ) * (F2.card : ℝ))) *
          ∑ ξ : Fin M → Bool, ∑ p ∈ F1, ∑ q ∈ F2,
            if (p.1 ∪ q.1) ⊆ onesSet ξ ∧ (p.2 ∪ q.2) ⊆ (onesSet ξ)ᶜ then (1 : ℝ) else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun ξ _ => ?_
          have hcoeff : ((2 : ℝ) ^ s / F1.card) * ((2 : ℝ) ^ s' / F2.card) =
              (2 : ℝ) ^ (s + s') / ((F1.card : ℝ) * (F2.card : ℝ)) := by
            rw [pow_add]; ring
          calc
            (((2 : ℝ) ^ s / F1.card) *
                ∑ p ∈ F1, if p.1 ⊆ onesSet ξ ∧ p.2 ⊆ (onesSet ξ)ᶜ then (1 : ℝ) else 0) *
              (((2 : ℝ) ^ s' / F2.card) *
                ∑ q ∈ F2, if q.1 ⊆ onesSet ξ ∧ q.2 ⊆ (onesSet ξ)ᶜ then (1 : ℝ) else 0)
              = (((2 : ℝ) ^ s / F1.card) * ((2 : ℝ) ^ s' / F2.card)) *
                  ((∑ p ∈ F1, if p.1 ⊆ onesSet ξ ∧ p.2 ⊆ (onesSet ξ)ᶜ then (1 : ℝ) else 0) *
                   (∑ q ∈ F2,
                      if q.1 ⊆ onesSet ξ ∧ q.2 ⊆ (onesSet ξ)ᶜ then (1 : ℝ) else 0)) := by ring
            _ = ((2 : ℝ) ^ (s + s') / ((F1.card : ℝ) * (F2.card : ℝ))) *
                  ∑ p ∈ F1, ∑ q ∈ F2,
                    if (p.1 ∪ q.1) ⊆ onesSet ξ ∧ (p.2 ∪ q.2) ⊆ (onesSet ξ)ᶜ then (1 : ℝ)
                    else 0 := by
                  rw [hcoeff, sum_mul_sum]
                  congr 1
                  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
                  by_cases h1 : p.1 ⊆ onesSet ξ ∧ p.2 ⊆ (onesSet ξ)ᶜ <;>
                    by_cases h2 : q.1 ⊆ onesSet ξ ∧ q.2 ⊆ (onesSet ξ)ᶜ
                  · simp only [union_subset_iff, h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceIte,
                      mul_one]
                  · simp only [union_subset_iff, h1, h2, ↓reduceIte, mul_zero]
                    rw [ite_eq_right (fun hc => h2 ⟨hc.1.2, hc.2.2⟩)]
                  · simp only [union_subset_iff, h1, h2, ↓reduceIte, zero_mul]
                    rw [ite_eq_right (fun hc => h1 ⟨hc.1.1, hc.2.1⟩)]
                  · simp only [union_subset_iff, h1, h2, ↓reduceIte, mul_zero]
                    rw [ite_eq_right (fun hc => h1 ⟨hc.1.1, hc.2.1⟩)]
    _ = ((2 : ℝ) ^ (s + s') / ((F1.card : ℝ) * (F2.card : ℝ))) *
          ∑ p ∈ F1, ∑ q ∈ F2,
            ((univ.filter fun ξ : Fin M → Bool =>
              (p.1 ∪ q.1) ⊆ onesSet ξ ∧ (p.2 ∪ q.2) ⊆ (onesSet ξ)ᶜ).card : ℝ) := by
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun q _ => ?_
          rw [sum_boole]

private theorem subcubeOverlapChi2_fubini {M kPos kNeg kPos' kNeg' : ℕ}
    (hs : kPos + kNeg ≤ M) (hs' : kPos' + kNeg' ≤ M) :
    (1 / (2 : ℝ) ^ M) * ∑ ξ : Fin M → Bool,
        (shiftedBinomProb M kPos kNeg (onesSet ξ).card / binomProb M (onesSet ξ).card) *
        (shiftedBinomProb M kPos' kNeg' (onesSet ξ).card / binomProb M (onesSet ξ).card) =
      (1 / (((subcubeFamily M kPos kNeg).card : ℝ) * ((subcubeFamily M kPos' kNeg').card : ℝ))) *
        ∑ p ∈ subcubeFamily M kPos kNeg, ∑ q ∈ subcubeFamily M kPos' kNeg',
          if Disjoint (p.1 ∪ q.1) (p.2 ∪ q.2) then
            (2 : ℝ) ^ ((p.1 ∪ p.2) ∩ (q.1 ∪ q.2)).card
          else 0 := by
  set s := kPos + kNeg
  set s' := kPos' + kNeg'
  set F1 := subcubeFamily M kPos kNeg
  set F2 := subcubeFamily M kPos' kNeg'
  rw [sum_shiftedBinom_ratio_prod_eq hs hs']
  have hfactor :
      (1 / (2 : ℝ) ^ M) * ((2 : ℝ) ^ (s + s') / ((F1.card : ℝ) * (F2.card : ℝ))) =
        (1 / ((F1.card : ℝ) * (F2.card : ℝ))) * ((2 : ℝ) ^ (s + s') / (2 : ℝ) ^ M) := by ring
  rw [← mul_assoc, hfactor, mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [card_filter_consistent_bitStrings]
  split_ifs with hd
  · obtain ⟨hp1, hp2, hpd⟩ := mem_subcubeFamily.mp hp
    obtain ⟨hq1, hq2, hqd⟩ := mem_subcubeFamily.mp hq
    have hu : (p.1 ∪ q.1) ∪ (p.2 ∪ q.2) = (p.1 ∪ p.2) ∪ (q.1 ∪ q.2) := by
      ext i; simp only [mem_union]; tauto
    have hcard_p : (p.1 ∪ p.2).card = s := by rw [card_union_of_disjoint hpd, hp1, hp2]
    have hcard_q : (q.1 ∪ q.2).card = s' := by rw [card_union_of_disjoint hqd, hq1, hq2]
    have hcard_u : ((p.1 ∪ q.1) ∪ (p.2 ∪ q.2)).card + ((p.1 ∪ p.2) ∩ (q.1 ∪ q.2)).card =
        s + s' := by
      rw [hu, card_union_add_card_inter, hcard_p, hcard_q]
    have hleM : ((p.1 ∪ q.1) ∪ (p.2 ∪ q.2)).card ≤ M :=
      (card_le_univ _).trans_eq (Fintype.card_fin M)
    push_cast
    have hpow : (2 : ℝ) ^ (s + s') * (2 : ℝ) ^ (M - ((p.1 ∪ q.1) ∪ (p.2 ∪ q.2)).card) =
        (2 : ℝ) ^ M * (2 : ℝ) ^ ((p.1 ∪ p.2) ∩ (q.1 ∪ q.2)).card := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [div_mul_eq_mul_div, hpow, mul_div_cancel_left₀ _ (by positivity)]
  · simp

private theorem subcubeOverlapChi2_inner_le {M kPos kNeg kPos' kNeg' : ℕ}
    (hM : 1 ≤ M) (hs' : kPos' + kNeg' ≤ M)
    {p : Finset (Fin M) × Finset (Fin M)} (hp : p ∈ subcubeFamily M kPos kNeg) :
    (1 / ((subcubeFamily M kPos' kNeg').card : ℝ)) *
      ∑ q ∈ subcubeFamily M kPos' kNeg',
        (if Disjoint (p.1 ∪ q.1) (p.2 ∪ q.2) then
          (2 : ℝ) ^ ((p.1 ∪ p.2) ∩ (q.1 ∪ q.2)).card
        else 0) ≤
      (1 + ((kPos' + kNeg' : ℕ) : ℝ) / M) ^ (kPos + kNeg) := by
  set s := kPos + kNeg
  set s' := kPos' + kNeg'
  set F2 := subcubeFamily M kPos' kNeg'
  obtain ⟨hp1, hp2, hpd⟩ := mem_subcubeFamily.mp hp
  set S := p.1 ∪ p.2
  have hScard : S.card = s := by rw [card_union_of_disjoint hpd, hp1, hp2]
  have hdrop :
      ∑ q ∈ F2,
        (if Disjoint (p.1 ∪ q.1) (p.2 ∪ q.2) then
          (2 : ℝ) ^ (S ∩ (q.1 ∪ q.2)).card
        else 0) ≤
      ∑ q ∈ F2, (2 : ℝ) ^ (S ∩ (q.1 ∪ q.2)).card := by
    refine sum_le_sum fun q _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  have hpow_expand :
      ∑ q ∈ F2, (2 : ℝ) ^ (S ∩ (q.1 ∪ q.2)).card =
        ∑ A ∈ S.powerset, ((F2.filter fun q => A ⊆ q.1 ∪ q.2).card : ℝ) := by
    have h1 : ∀ q ∈ F2,
        (2 : ℝ) ^ (S ∩ (q.1 ∪ q.2)).card =
          ∑ A ∈ S.powerset, if A ⊆ q.1 ∪ q.2 then (1 : ℝ) else 0 := by
      intro q _
      have hflt : (S.powerset.filter fun A => A ⊆ q.1 ∪ q.2) = (S ∩ (q.1 ∪ q.2)).powerset := by
        ext A; simp only [mem_filter, mem_powerset, subset_inter_iff]
      rw [sum_boole, hflt, card_powerset]
      norm_cast
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_boole]
  have hF2_fact : (F2.card : ℝ) = ((s'.choose kPos' : ℕ) : ℝ) * (M.choose s' : ℝ) := by
    have hnat : F2.card = s'.choose kPos' * M.choose s' := by
      have hsub : s' - kPos' = kNeg' := by omega
      have h := Nat.choose_mul (n := M) (k := s') (s := kPos') (by omega)
      rw [hsub] at h
      rw [card_subcubeFamily]
      linarith
    exact_mod_cast hnat
  have hterm_le : ∀ A ∈ S.powerset,
      ((F2.filter fun q => A ⊆ q.1 ∪ q.2).card : ℝ) / (F2.card : ℝ) ≤
        ((s' : ℝ) / M) ^ A.card := by
    intro A _
    rw [card_filter_subcube_superset A, hF2_fact]
    have hsk_pos : (0 : ℝ) < (s'.choose kPos' : ℕ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    by_cases hAs' : A.card ≤ s'
    · rw [ite_eq_left hAs', Nat.cast_mul, mul_div_mul_left _ _ (ne_of_gt hsk_pos)]
      exact choose_sub_div_choose_le_pow hM hs' A.card hAs'
    · rw [ite_eq_right hAs', mul_zero, Nat.cast_zero, zero_div]
      positivity
  have hbinom :
      ∑ A ∈ S.powerset, ((s' : ℝ) / M) ^ A.card = (1 + (s' : ℝ) / M) ^ s := by
    rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (s + 1)) (fun A hA =>
      mem_range.mpr (Nat.lt_succ_of_le (hScard ▸ card_le_card (mem_powerset.mp hA))))]
    have hfib : ∀ j ∈ range (s + 1),
        (∑ A ∈ S.powerset.filter (fun A => A.card = j), ((s' : ℝ) / M) ^ A.card) =
          ((s'.cast : ℝ) / M) ^ j * (1 : ℝ) ^ (s - j) * (s.choose j : ℝ) := by
      intro j _
      have hflt : S.powerset.filter (fun A => A.card = j) = S.powersetCard j := by
        ext A; simp only [mem_filter, mem_powerset, mem_powersetCard]
      rw [sum_congr rfl (fun A hA => by rw [(mem_filter.mp hA).2]), sum_const, hflt,
        card_powersetCard, hScard, nsmul_eq_mul, one_pow, mul_one, mul_comm]
    rw [sum_congr rfl hfib, add_comm (1 : ℝ), add_pow]
  calc
    (1 / (F2.card : ℝ)) *
        ∑ q ∈ F2,
          (if Disjoint (p.1 ∪ q.1) (p.2 ∪ q.2) then
            (2 : ℝ) ^ (S ∩ (q.1 ∪ q.2)).card
          else 0)
      ≤ (1 / (F2.card : ℝ)) * ∑ q ∈ F2, (2 : ℝ) ^ (S ∩ (q.1 ∪ q.2)).card :=
          mul_le_mul_of_nonneg_left hdrop (by positivity)
    _ = ∑ A ∈ S.powerset, ((F2.filter fun q => A ⊆ q.1 ∪ q.2).card : ℝ) / (F2.card : ℝ) := by
          rw [hpow_expand, mul_sum]
          refine sum_congr rfl fun A _ => by ring
    _ ≤ ∑ A ∈ S.powerset, ((s' : ℝ) / M) ^ A.card := sum_le_sum hterm_le
    _ = (1 + (s' : ℝ) / M) ^ s := hbinom

/-- **Hypercube subcube-overlap `χ²` bound (polynomial form):**
For `1 ≤ M`, `s = kPos + kNeg ≤ M`, and `s' = kPos' + kNeg' ≤ M`,
`∑_{z=0}^M (P_{kPos, kNeg}(z) * P_{kPos', kNeg'}(z)) / Q(z) ≤ (1 + s' / M) ^ s`. -/
theorem subcubeOverlapChi2_le_pow {M kPos kNeg kPos' kNeg' : ℕ}
    (hM : 1 ≤ M) (hs : kPos + kNeg ≤ M) (hs' : kPos' + kNeg' ≤ M) :
    ∑ z ∈ range (M + 1),
        (shiftedBinomProb M kPos kNeg z * shiftedBinomProb M kPos' kNeg' z) / binomProb M z ≤
      (1 + ((kPos' + kNeg' : ℕ) : ℝ) / M) ^ (kPos + kNeg) := by
  set F1 := subcubeFamily M kPos kNeg
  set F2 := subcubeFamily M kPos' kNeg'
  have hF1pos : (0 : ℝ) < F1.card := Nat.cast_pos.mpr (card_subcubeFamily_pos hs)
  rw [subcubeOverlapChi2_eq_hypercube_avg, subcubeOverlapChi2_fubini hs hs']
  calc
    (1 / ((F1.card : ℝ) * (F2.card : ℝ))) *
        ∑ p ∈ F1, ∑ q ∈ F2,
          (if Disjoint (p.1 ∪ q.1) (p.2 ∪ q.2) then
            (2 : ℝ) ^ ((p.1 ∪ p.2) ∩ (q.1 ∪ q.2)).card
          else 0)
      = (1 / (F1.card : ℝ)) *
          ∑ p ∈ F1, (1 / (F2.card : ℝ)) *
            ∑ q ∈ F2,
              (if Disjoint (p.1 ∪ q.1) (p.2 ∪ q.2) then
                (2 : ℝ) ^ ((p.1 ∪ p.2) ∩ (q.1 ∪ q.2)).card
              else 0) := by
          rw [← mul_sum, ← mul_assoc]; congr 1; ring
    _ ≤ (1 / (F1.card : ℝ)) * ∑ _p ∈ F1, (1 + ((kPos' + kNeg' : ℕ) : ℝ) / M) ^ (kPos + kNeg) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun p hp => subcubeOverlapChi2_inner_le hM hs' hp) (by positivity)
    _ = (1 + ((kPos' + kNeg' : ℕ) : ℝ) / M) ^ (kPos + kNeg) := by
          rw [sum_const, nsmul_eq_mul]; field_simp

/-- **Hypercube subcube-overlap `χ²` bound (exponential form):**
`∑_{z=0}^M (P_{kPos, kNeg}(z) * P_{kPos', kNeg'}(z)) / Q(z) ≤ exp (s * s' / M)`. -/
theorem subcubeOverlapChi2_le_exp {M kPos kNeg kPos' kNeg' : ℕ}
    (hM : 1 ≤ M) (hs : kPos + kNeg ≤ M) (hs' : kPos' + kNeg' ≤ M) :
    ∑ z ∈ range (M + 1),
        (shiftedBinomProb M kPos kNeg z * shiftedBinomProb M kPos' kNeg' z) / binomProb M z ≤
      Real.exp (((kPos + kNeg : ℕ) : ℝ) * ((kPos' + kNeg' : ℕ) : ℝ) / M) := by
  refine (subcubeOverlapChi2_le_pow hM hs hs').trans ?_
  set s := kPos + kNeg
  set s' := kPos' + kNeg'
  calc
    (1 + (s' : ℝ) / M) ^ s
      ≤ (Real.exp ((s' : ℝ) / M)) ^ s := by
          refine pow_le_pow_left₀ (by positivity) ?_ s
          linarith [Real.add_one_le_exp ((s' : ℝ) / M)]
    _ = Real.exp ((s : ℝ) * (s' : ℝ) / M) := by
          rw [← Real.exp_natCast_mul]
          congr 1; ring

/-- Uniform exponential bound supporting both `s = 0 ∨ s' = 0` (even when `M = 0`) and a lower
bound `0 < M_lb ≤ M`. -/
theorem subcubeOverlapChi2_le_exp_of_bound {M kPos kNeg kPos' kNeg' : ℕ} {M_lb : ℝ}
    (hMlb : 0 < M_lb) (hs : kPos + kNeg ≤ M) (hs' : kPos' + kNeg' ≤ M)
    (hcase : kPos + kNeg = 0 ∨ kPos' + kNeg' = 0 ∨ M_lb ≤ (M : ℝ)) :
    ∑ z ∈ range (M + 1),
        (shiftedBinomProb M kPos kNeg z * shiftedBinomProb M kPos' kNeg' z) / binomProb M z ≤
      Real.exp (((kPos + kNeg : ℕ) : ℝ) * ((kPos' + kNeg' : ℕ) : ℝ) / M_lb) := by
  rcases hcase with h0 | h0 | hle
  · rw [subcubeOverlapChi2_eq_one_of_left_zero h0 hs', h0]
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.exp_zero, le_refl]
  · rw [subcubeOverlapChi2_eq_one_of_right_zero hs h0, h0]
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, le_refl]
  · have hMpos : 1 ≤ M := by
      have : (0 : ℝ) < M := lt_of_lt_of_le hMlb hle
      exact_mod_cast (Nat.cast_pos (α := ℝ)).mp this
    refine (subcubeOverlapChi2_le_exp hMpos hs hs').trans ?_
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left (by positivity) hMlb hle

end Cslib.Probability
