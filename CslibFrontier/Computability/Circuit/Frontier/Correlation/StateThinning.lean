/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialTail
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialBasis
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Miss
import CslibFrontier.Foundations.Data.Finset.SumAveraging

/-!
# Thinning a large family of frontier states

A Boolean target may be represented by a large family of rectangles even when many rectangles
cover each accepting input.  Choose only `d` state labels uniformly.  Inclusion--exclusion is then
exact at degree `d`, while an accepting input is lost precisely when the chosen labels miss all of
its feasible states.  Hypergeometric averaging selects one restriction whose total loss is no
larger than the exact average miss probability.

The resulting rank budget is `2 ^ d`, independently of the original number of state labels.  The
price is an explicit miss term.  Thus the theorem is useful when accepting inputs have many
feasible states; it does not by itself provide such a state-spreading property for general
circuits.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open scoped Finset

variable {ι κ : Type*}

private theorem exists_stateSample_miss_le [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (T : Set (ι → Bool)) [DecidablePred (· ∈ T)]
    (A : (ι → Bool) → Finset κ) {d : ℕ} (hdK : d ≤ Fintype.card κ) :
    ∃ R ∈ (Finset.univ : Finset κ).powersetCard d,
      (∑ x, if x ∈ T ∧ Disjoint (A x) R then (1 : ℝ) else 0) ≤
        (∑ x, if x ∈ T then
          (((Fintype.card κ - (A x).card).choose d : ℕ) : ℝ) else 0) /
            ((Fintype.card κ).choose d : ℕ) := by
  classical
  let P := (Finset.univ : Finset κ).powersetCard d
  let miss : Finset κ → ℝ := fun R =>
    ∑ x, if x ∈ T ∧ Disjoint (A x) R then 1 else 0
  let total : ℝ := ∑ x, if x ∈ T then
    (((Fintype.card κ - (A x).card).choose d : ℕ) : ℝ) else 0
  have hPcard : P.card = (Fintype.card κ).choose d := by simp [P]
  have hPpos : 0 < P.card := by
    rw [hPcard]
    exact Nat.choose_pos hdK
  have hsum : ∑ R ∈ P, miss R = total := by
    simp only [miss, total]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ T
    · simp only [hx, true_and, ite_true]
      rw [Finset.sum_boole]
      exact_mod_cast Cslib.card_filter_disjoint_powersetCard
        (s := (Finset.univ : Finset κ)) (U := A x) (by simp) d
    · simp [hx]
  have hP : P.Nonempty := Finset.card_pos.mp hPpos
  have hden : (0 : ℝ) < ((Fintype.card κ).choose d : ℕ) := by
    exact_mod_cast Nat.choose_pos hdK
  have havg : ∑ R ∈ P, miss R ≤ (P.card : ℝ) *
      (total / ((Fintype.card κ).choose d : ℕ)) := by
    rw [hsum, hPcard]
    field_simp
    exact le_rfl
  obtain ⟨R, hRP, hR⟩ := Finset.exists_le_of_sum_le_card_mul hP havg
  exact ⟨R, hRP, by simpa only [miss, total] using hR⟩

/-- **State-thinning correlation bound.** From an arbitrary rectangle family, retain one
`d`-element set of state labels.  The retained family has exact degree-`d`
inclusion--exclusion and rank budget `2 ^ d`.  The first term is exactly twice the average
fraction of accepting inputs missed by a uniform `d`-subset of all state labels.

The indicator `x ∈ T` in the miss term is essential: empty fibers are rejecting inputs and do not
count as errors. -/
theorem abs_correlation_quadForm_le_of_stateThinning [Fintype ι] [DecidableEq ι]
    [Fintype κ]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) [DecidablePred (· ∈ T)] (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V)
    {d : ℕ} (hd : 0 < d) (hdK : d ≤ Fintype.card κ) :
    let N : ℝ := Fintype.card (ι → Bool)
    let H : ℝ := ∑ x, if x ∈ T then
      (((Fintype.card κ - (A x).card).choose d : ℕ) : ℝ) else 0
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * H / ((Fintype.card κ).choose d : ℕ) +
        √((2 : ℝ) ^ d * (4 * 2 ^ d * N) * N /
          2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro N H
  obtain ⟨R, hRP, hmiss⟩ := exists_stateSample_miss_le T A hdK
  have hRcard : R.card = d := (Finset.mem_powersetCard.mp hRP).2
  let AR : (ι → Bool) → Finset ↥R := fun x =>
    R.attach.filter fun s => s.val ∈ A x
  have hARcard (x : ι → Bool) : (AR x).card = (A x ∩ R).card := by
    refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hs).2, s.property⟩
    · intro s₁ _ s₂ _ hs
      exact Subtype.ext hs
    · intro y hy
      exact ⟨⟨y, (Finset.mem_inter.mp hy).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_inter.mp hy).1⟩, rfl⟩
  have hARle (x : ι → Bool) : (AR x).card ≤ d := by
    rw [hARcard]
    exact (Finset.card_le_card Finset.inter_subset_right).trans_eq hRcard
  have hrect (s : ↥R) : ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ AR x} = rectangle X U V := by
    obtain ⟨U, V, hs⟩ := hr s.val
    refine ⟨U, V, ?_⟩
    rw [← hs]
    ext x
    simp [AR]
  let miss : ℝ := ∑ x, if x ∈ T ∧ Disjoint (A x) R then 1 else 0
  have herror : (∑ x, |(if x ∈ T then (1 : ℝ) else -1) -
      ∑ j ∈ Finset.range (d + 1), binomialSignWeight j *
        (((AR x).card.choose j : ℕ) : ℝ)|) = 2 * miss := by
    simp only [miss, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hexact := sum_binomialSignWeight_choose_eq_of_le hd (hARle x)
    rw [hexact]
    by_cases hx : x ∈ T
    · have hdisj : Disjoint (A x) R ↔ (AR x).card = 0 := by
        rw [hARcard, Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]
      by_cases hm : (AR x).card = 0
      · norm_num [hx, hdisj, hm]
      · simp [hx, hdisj, hm]
    · have hA : A x = ∅ := by
        apply Finset.card_eq_zero.mp
        exact Decidable.not_not.mp (mt (hT x).mpr hx)
      have hm : (AR x).card = 0 := by simp [hARcard, hA]
      simp [hx, hm]
  have hmass : (∑ x, ∑ j ∈ Finset.range (d + 1),
      (binomialSignWeight j) ^ 2 * (((AR x).card.choose j : ℕ) : ℝ)) ≤
        4 * 2 ^ d * N := by
    calc
      _ ≤ ∑ _x : ι → Bool, (4 * 2 ^ d : ℝ) :=
        Finset.sum_le_sum fun x _ => sum_sq_binomialSignWeight_choose_le hd (hARle x)
      _ = 4 * 2 ^ d * N := by simp [N]; ring
  have hB : (∑ j ∈ Finset.range (d + 1), (Fintype.card ↥R).choose j : ℕ) = 2 ^ d := by
    rw [Fintype.card_coe, hRcard, Nat.sum_range_choose]
  have Hbasis := abs_correlation_quadForm_le_of_binomialBasis
    Q X T AR hrect binomialSignWeight d
  dsimp only at Hbasis
  rw [herror] at Hbasis
  have hden : (0 : ℝ) < ((Fintype.card κ).choose d : ℕ) := by
    exact_mod_cast Nat.choose_pos hdK
  calc
    |correlation {x | BitString.quadForm Q x} T| * N
        ≤ 2 * miss + √((∑ j ∈ Finset.range (d + 1),
            ((Fintype.card ↥R).choose j : ℕ) : ℝ) *
            (∑ x, ∑ j ∈ Finset.range (d + 1),
              (binomialSignWeight j) ^ 2 * (((AR x).card.choose j : ℕ) : ℝ)) * N /
              2 ^ (Q + Qᵀ).cutRank X) := by simpa only [N] using Hbasis
    _ ≤ 2 * (H / ((Fintype.card κ).choose d : ℕ)) +
          √((2 : ℝ) ^ d * (4 * 2 ^ d * N) * N /
            2 ^ (Q + Qᵀ).cutRank X) := by
      gcongr
      exact_mod_cast hB.le
    _ = 2 * H / ((Fintype.card κ).choose d : ℕ) +
          √((2 : ℝ) ^ d * (4 * 2 ^ d * N) * N /
            2 ^ (Q + Qᵀ).cutRank X) := by ring

/-- **Dense-state thinning bound.** If every accepting input has at least `u` feasible state
labels, the exact hypergeometric miss term in `abs_correlation_quadForm_le_of_stateThinning` is
at most `exp (-u * d / |κ|)`.  This gives a directly usable exponential tradeoff between state
density and the retained rank budget `2 ^ d`.

The density is measured in distinct state labels.  It is not implied by having many witnesses if
those witnesses induce the same state. -/
theorem abs_correlation_quadForm_le_of_stateDensity [Fintype ι] [DecidableEq ι]
    [Fintype κ]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V)
    {u d : ℕ} (hspread : ∀ x, x ∈ T → u ≤ (A x).card)
    (hd : 0 < d) (hdK : d ≤ Fintype.card κ) :
    let N : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * Real.exp (-((u : ℝ) * d / Fintype.card κ)) * N +
        √((2 : ℝ) ^ d * (4 * 2 ^ d * N) * N /
          2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro N
  let H : ℝ := ∑ x, if x ∈ T then
    (((Fintype.card κ - (A x).card).choose d : ℕ) : ℝ) else 0
  have hK : 0 < Fintype.card κ := hd.trans_le hdK
  have hden : (0 : ℝ) < ((Fintype.card κ).choose d : ℕ) := by
    exact_mod_cast Nat.choose_pos hdK
  have hpoint (x : ι → Bool) :
      (if x ∈ T then
        (((Fintype.card κ - (A x).card).choose d : ℕ) : ℝ) else 0) ≤
      ((Fintype.card κ).choose d : ℕ) *
        Real.exp (-((u : ℝ) * d / Fintype.card κ)) := by
    by_cases hx : x ∈ T
    · simp only [hx, ite_true]
      have hcard : (A x).card ≤ Fintype.card κ := Finset.card_le_univ (s := A x)
      have hmiss := Cslib.choose_sub_le_choose_mul_exp hK hcard d
      refine hmiss.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Real.exp_le_exp]
      have hu : (u : ℝ) ≤ (A x).card := by exact_mod_cast hspread x hx
      have hfrac : (u : ℝ) * d / Fintype.card κ ≤
          (A x).card * d / Fintype.card κ := by
        gcongr
      linarith
    · simp only [hx, ite_false]
      positivity
  have hH : H ≤ ((Fintype.card κ).choose d : ℕ) *
      Real.exp (-((u : ℝ) * d / Fintype.card κ)) * N := by
    calc
      H ≤ ∑ _x : ι → Bool, (((Fintype.card κ).choose d : ℕ) : ℝ) *
          Real.exp (-((u : ℝ) * d / Fintype.card κ)) :=
        Finset.sum_le_sum fun x _ => hpoint x
      _ = ((Fintype.card κ).choose d : ℕ) *
          Real.exp (-((u : ℝ) * d / Fintype.card κ)) * N := by simp [N]; ring
  have hthin := abs_correlation_quadForm_le_of_stateThinning
    Q X T A hT hr hd hdK
  dsimp only at hthin
  calc
    |correlation {x | BitString.quadForm Q x} T| * N ≤
        2 * H / ((Fintype.card κ).choose d : ℕ) +
          √((2 : ℝ) ^ d * (4 * 2 ^ d * N) * N /
            2 ^ (Q + Qᵀ).cutRank X) := hthin
    _ ≤ 2 * Real.exp (-((u : ℝ) * d / Fintype.card κ)) * N +
          √((2 : ℝ) ^ d * (4 * 2 ^ d * N) * N /
            2 ^ (Q + Qᵀ).cutRank X) := by
      have hmain : 2 * H / ((Fintype.card κ).choose d : ℕ) ≤
          2 * Real.exp (-((u : ℝ) * d / Fintype.card κ)) * N := by
        rw [div_le_iff₀ hden]
        calc
          2 * H ≤ 2 * (((Fintype.card κ).choose d : ℕ) *
              Real.exp (-((u : ℝ) * d / Fintype.card κ)) * N) :=
            mul_le_mul_of_nonneg_left hH (by norm_num)
          _ = (2 * Real.exp (-((u : ℝ) * d / Fintype.card κ)) * N) *
              ((Fintype.card κ).choose d : ℕ) := by ring
      simpa only [add_comm] using add_le_add_right hmain
        (√((2 : ℝ) ^ d * (4 * 2 ^ d * N) * N /
          2 ^ (Q + Qᵀ).cutRank X))

namespace Network

variable {V E : Type*} [Finite E]

open Classical in
/-- **Constraint-network endpoint for state thinning.** At a cut, uniformly retain `d` of the
`2 ^ w` crossing states, where `w` is the edge-cut width.  The correlation bound pays the exact
average probability that this sample misses all feasible states of an accepted input, while its
rank term depends only on `2 ^ d`.

This hypothesis concerns the number of *distinct feasible cut states*, not the number of hidden
witnesses: different witnesses may induce the same state. -/
theorem abs_correlation_quadForm_le_of_stateThinning [Fintype ι] [DecidableEq ι]
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    {d : ℕ} (hd : 0 < d) (hdK : d ≤ 2 ^ (N.edgeCut L).ncard) :
    let C : ℝ := Fintype.card (ι → Bool)
    let H : ℝ := ∑ x, if x ∈ N.accepted then
      (((2 ^ (N.edgeCut L).ncard - (N.feasibleCutStates L x).ncard).choose d : ℕ) : ℝ)
        else 0
    |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
      2 * H / (((2 ^ (N.edgeCut L).ncard).choose d : ℕ) : ℝ) +
        √((2 : ℝ) ^ d * (4 * 2 ^ d * C) * C /
          2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  intro C H
  let := Fintype.ofFinite ↥(N.edgeCut L)
  obtain ⟨A, ha, hT, hrect⟩ := N.exists_feasibleCutStateData L
  have hcard : Fintype.card (N.edgeCut L → Bool) = 2 ^ (N.edgeCut L).ncard := by
    simp [Fintype.card_bool, Set.fintypeCard_eq_ncard]
  have h := Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_stateThinning
    Q (N.readIn L) N.accepted A hT hrect hd (hcard ▸ hdK)
  dsimp only at h
  simp_rw [ha] at h
  simpa only [C, H, hcard] using h

open Classical in
/-- **Dense feasible-state network endpoint.** If every accepted input realizes at least `u`
distinct states on the cut, retaining `d` states loses at most an
`exp (-u * d / 2 ^ w)` fraction of accepting inputs, while the rank term depends on `2 ^ d`.

This is a state-spreading hypothesis, not a witness-count hypothesis. -/
theorem abs_correlation_quadForm_le_of_stateDensity [Fintype ι] [DecidableEq ι]
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    {u d : ℕ}
    (hspread : ∀ x, x ∈ N.accepted → u ≤ (N.feasibleCutStates L x).ncard)
    (hd : 0 < d) (hdK : d ≤ 2 ^ (N.edgeCut L).ncard) :
    let C : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
      2 * Real.exp (-((u : ℝ) * d / 2 ^ (N.edgeCut L).ncard)) * C +
        √((2 : ℝ) ^ d * (4 * 2 ^ d * C) * C /
          2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  intro C
  let := Fintype.ofFinite ↥(N.edgeCut L)
  obtain ⟨A, ha, hT, hrect⟩ := N.exists_feasibleCutStateData L
  have hcard : Fintype.card (N.edgeCut L → Bool) = 2 ^ (N.edgeCut L).ncard := by
    simp [Fintype.card_bool, Set.fintypeCard_eq_ncard]
  have hspreadA : ∀ x, x ∈ N.accepted → u ≤ (A x).card := by
    intro x hx
    rw [ha]
    exact hspread x hx
  have h := Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_stateDensity
    Q (N.readIn L) N.accepted A hT hrect hspreadA hd (hcard ▸ hdK)
  dsimp only at h
  simpa only [C, hcard, Nat.cast_pow, Nat.cast_ofNat] using h

end Network

end Cslib.Circuits.Frontier
