/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Simplification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds

/-!
# Extended Khrapchenko / Karchmer–Wigderson Bound for Random Restrictions

This file formalizes random-restriction weights `R_p`, conditional probabilities, expectations,
filters, the coordinate-lifting trick for conditioning on `φ|_ρ = x_i^{d}`, and Håstad's
extended Karchmer–Wigderson rectangle bound [Hastad1998, Lemma 4.1].

## Main definitions

- `Cslib.Circuits.Formula.Hastad.coordWeight`, `Cslib.Circuits.Formula.Hastad.rpWeight`: single
  coordinate and product weights under `R_p`.
- `Cslib.Circuits.Formula.Hastad.rpProb`, `Cslib.Circuits.Formula.Hastad.rpCondProb`,
  `Cslib.Circuits.Formula.Hastad.rpExpect`: `R_p` probability, conditional probability, and
  expectation on `PartialAssignment (Fin n)`.
- `Cslib.Circuits.Formula.Hastad.IsFilter`, `Cslib.Circuits.Formula.Hastad.liftFilter`:
  extension-closed restriction sets and single-coordinate lifting [Hastad1998, Definition 2.1].
- `Cslib.Circuits.Formula.Hastad.Aset`, `Cslib.Circuits.Formula.Hastad.Bset`,
  `Cslib.Circuits.Formula.Hastad.Cset`: events where `φ|_ρ` collapses to `false`, `true`, or
  a single leaf.

## Main results

- `Cslib.Circuits.Formula.Hastad.rpCondProb_eq_liftFilter`: invariance of conditional probability
  when unrestricting a forced free variable `i`.
- `Cslib.Circuits.Formula.Hastad.rpCondProb_leafSize_eq_one_le`: Håstad's extended KW bound
  `Pr[L(φ|_ρ) = 1 | Δ] ≤ q √(L(φ) Pr[A | Δ] Pr[B | Δ])` [Hastad1998, Lemma 4.1].

## Implementation notes

- Conditional probability `rpCondProb p E Δ` is totalized to `0` when `rpProb p Δ = 0`.
- Shared random-restriction helpers (`rpProb_biUnion_le`, `rpCondProb_univ`, `rpCondProb_empty`,
  `rpProb_block_empty_eq`, `rpProb_exists_block_empty_le`, `rpProb_exists_block_empty_le_of_log`,
  and `rpExpect`) live here so downstream shrinkage and Andreev modules reuse them without
  duplication.

## References

- [Hastad1998] Johan Håstad, *The shrinkage exponent of De Morgan formulas is 2*,
  SIAM J. Comput. 27(1):48–64, 1998.
-/

public section

namespace Cslib.Circuits.Formula.Hastad

open Cslib.BitString Finset Function

section RandomRestrictionWeights

/-- Probability weight of a single coordinate value under `R_p`. -/
@[expose] noncomputable def coordWeight (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

@[simp] private theorem coordWeight_none (p : ℝ) : coordWeight p none = p := rfl

@[simp] private theorem coordWeight_some (p : ℝ) (b : Bool) :
    coordWeight p (some b) = (1 - p) / 2 := rfl

private theorem coordWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Option Bool) :
    0 ≤ coordWeight p x := by
  cases x <;> simp [coordWeight] <;> linarith

/-- The single-coordinate `R_p` weights sum to `1`. -/
theorem sum_coordWeight_eq_one (p : ℝ) : ∑ x : Option Bool, coordWeight p x = 1 := by
  rw [Fintype.sum_option]
  simp [coordWeight]
  ring

/-- Probability weight of a restriction `ρ : PartialAssignment (Fin n)` under `R_p`. -/
@[expose] noncomputable def rpWeight {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n)) : ℝ :=
  ∏ i : Fin n, coordWeight p (ρ i)

theorem rpWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : PartialAssignment (Fin n)) : 0 ≤ rpWeight p ρ :=
  Finset.prod_nonneg fun i _ => coordWeight_nonneg hp0 hp1 (ρ i)

/-- Product of coordinate weights away from coordinate `i`. -/
private noncomputable def restWeight {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n))
    (i : Fin n) : ℝ :=
  ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, coordWeight p (ρ k)

private theorem rpWeight_eq_coordWeight_mul_restWeight {n : ℕ} (p : ℝ)
    (ρ : PartialAssignment (Fin n)) (i : Fin n) :
    rpWeight p ρ = coordWeight p (ρ i) * restWeight p ρ i := by
  unfold rpWeight restWeight
  exact (Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) (fun k => coordWeight p (ρ k))
    (Finset.mem_univ i)).symm

private theorem restWeight_update {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n))
    (i : Fin n) (x : Option Bool) :
    restWeight p (update ρ i x) i = restWeight p ρ i := by
  unfold restWeight
  refine Finset.prod_congr rfl fun k hk => ?_
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  simp [hki]

private theorem rpWeight_update {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n))
    (i : Fin n) (x : Option Bool) :
    rpWeight p (update ρ i x) = coordWeight p x * restWeight p ρ i := by
  rw [rpWeight_eq_coordWeight_mul_restWeight p (update ρ i x) i, update_self, restWeight_update]

theorem sum_rpWeight_eq_one {n : ℕ} (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Fin n) (x : Option Bool) => coordWeight p x)).symm
  simp only [sum_coordWeight_eq_one, Finset.prod_const_one] at h
  exact h

/-- `R_p` probability mass of a finite set of restrictions. -/
@[expose] noncomputable def rpProb {n : ℕ} (p : ℝ)
    (S : Finset (PartialAssignment (Fin n))) : ℝ :=
  ∑ ρ ∈ S, rpWeight p ρ

theorem rpProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (PartialAssignment (Fin n))) : 0 ≤ rpProb p S :=
  Finset.sum_nonneg fun ρ _ => rpWeight_nonneg hp0 hp1 ρ

theorem rpProb_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S T : Finset (PartialAssignment (Fin n))} (h : S ⊆ T) : rpProb p S ≤ rpProb p T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun ρ _ _ => rpWeight_nonneg hp0 hp1 ρ

theorem rpProb_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (PartialAssignment (Fin n))) : rpProb p S ≤ 1 := by
  calc
    rpProb p S ≤ rpProb p Finset.univ := rpProb_mono hp0 hp1 (Finset.subset_univ S)
    _ = 1 := sum_rpWeight_eq_one p

theorem rpProb_union_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S T : Finset (PartialAssignment (Fin n))) :
    rpProb p (S ∪ T) ≤ rpProb p S + rpProb p T := by
  classical
  unfold rpProb
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
  exact add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun ρ _ _ =>
      rpWeight_nonneg hp0 hp1 ρ)

theorem rpProb_biUnion_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ι : Type*} (s : Finset ι) (f : ι → Finset (PartialAssignment (Fin n))) :
    rpProb p (s.biUnion f) ≤ ∑ x ∈ s, rpProb p (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rpProb]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (rpProb_union_le hp0 hp1 _ _).trans (add_le_add le_rfl ih)

private theorem rpProb_disjoint_add_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S T Δ : Finset (PartialAssignment (Fin n))} (hdisj : Disjoint S T) :
    rpProb p (S ∩ Δ) + rpProb p (T ∩ Δ) ≤ rpProb p Δ := by
  have hdisj' : Disjoint (S ∩ Δ) (T ∩ Δ) :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  unfold rpProb
  rw [← Finset.sum_union hdisj']
  exact rpProb_mono hp0 hp1 (Finset.union_subset Finset.inter_subset_right
    Finset.inter_subset_right)

/-- Under `R_p`, the probability that every variable in `S` is fixed equals `(1 - p) ^ S.card`. -/
theorem rpProb_block_empty_eq {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin n) => ∀ i ∈ S, ρ i ≠ none) =
      (1 - p) ^ S.card := by
  let g : Fin n → Option Bool → ℝ := fun i o =>
    if i ∈ S then (if o = none then 0 else coordWeight p o) else coordWeight p o
  have hsum_eq :
      rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin n) => ∀ i ∈ S, ρ i ≠ none) =
        ∑ ρ : PartialAssignment (Fin n), ∏ i : Fin n, g i (ρ i) := by
    unfold rpProb
    calc
      ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ∀ i ∈ S, ρ i ≠ none),
          rpWeight p ρ
          = ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ∀ i ∈ S, ρ i ≠ none),
              ∏ i : Fin n, g i (ρ i) := by
            refine Finset.sum_congr rfl fun ρ hρ => ?_
            rw [Finset.mem_filter] at hρ
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [g]
            split_ifs with hi hnone
            · exact absurd hnone (hρ.2 i hi)
            · rfl
            · rfl
      _ = ∑ ρ : PartialAssignment (Fin n), ∏ i : Fin n, g i (ρ i) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ _ hnot => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
              not_not] at hnot
            rcases hnot with ⟨i, hiS, hnone⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hiS, hnone])
  rw [hsum_eq, ← Fintype.prod_sum (fun i o => g i o)]
  have hfactor : ∀ i : Fin n, ∑ o : Option Bool, g i o = if i ∈ S then 1 - p else 1 := fun i => by
    rw [Fintype.sum_option]
    by_cases hi : i ∈ S <;> simp [g, hi, coordWeight] <;> ring
  simp [hfactor]

/-- Union bound under `R_p`: if every block `block j` has at least `k` coordinates, the
probability that some block loses all its free variables is at most
`(Fintype.card ι : ℝ) * (1 - p) ^ k`. -/
theorem rpProb_exists_block_empty_le {n k : ℕ} {ι : Type*} [Fintype ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (block : ι → Finset (Fin n))
    [DecidablePred fun ρ : PartialAssignment (Fin n) => ∃ j : ι, ρ.free ∩ block j = ∅]
    (hcard : ∀ j, k ≤ (block j).card) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
        ∃ j : ι, ρ.free ∩ block j = ∅) ≤
      (Fintype.card ι : ℝ) * (1 - p) ^ k := by
  let blockEv : ι → Finset (PartialAssignment (Fin n)) := fun j =>
    Finset.univ.filter fun ρ => ∀ i ∈ block j, ρ i ≠ none
  have hsub :
      (Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
          ∃ j : ι, ρ.free ∩ block j = ∅) ⊆
        Finset.univ.biUnion blockEv := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    rcases hρ with ⟨j, hj⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [blockEv, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi hnone
    have hmem : i ∈ ρ.free ∩ block j :=
      Finset.mem_inter.mpr ⟨PartialAssignment.mem_free.mpr hnone, hi⟩
    rw [hj] at hmem
    exact Finset.notMem_empty i hmem
  calc
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
        ∃ j : ι, ρ.free ∩ block j = ∅)
        ≤ rpProb p (Finset.univ.biUnion blockEv) := rpProb_mono hp0 hp1 hsub
    _ ≤ ∑ j : ι, rpProb p (blockEv j) := rpProb_biUnion_le hp0 hp1 Finset.univ blockEv
    _ ≤ ∑ _j : ι, (1 - p) ^ k := Finset.sum_le_sum fun j _ => by
          rw [rpProb_block_empty_eq p (block j)]
          exact pow_le_pow_of_le_one (by linarith) (by linarith) (hcard j)
    _ = (Fintype.card ι : ℝ) * (1 - p) ^ k := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Logarithmic threshold form of `rpProb_exists_block_empty_le`: for `0 < δ`, once
`Real.log (Fintype.card ι / δ) ≤ k * p`, the `R_p`-probability that some block of size at least
`k` loses all its free variables is at most `δ`. -/
theorem rpProb_exists_block_empty_le_of_log {n k : ℕ} {ι : Type*} [Fintype ι] {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (block : ι → Finset (Fin n))
    [DecidablePred fun ρ : PartialAssignment (Fin n) => ∃ j : ι, ρ.free ∩ block j = ∅]
    (hcard : ∀ j, k ≤ (block j).card)
    (hkp : Real.log ((Fintype.card ι : ℝ) / δ) ≤ (k : ℝ) * p) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
        ∃ j : ι, ρ.free ∩ block j = ∅) ≤ δ := by
  rcases eq_or_ne (Fintype.card ι) 0 with h0 | hne
  · exact (rpProb_exists_block_empty_le hp0 hp1 block hcard).trans (by simp [h0, hδ.le])
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  refine (rpProb_exists_block_empty_le hp0 hp1 block hcard).trans
    ((mul_le_mul_of_nonneg_left (Real.one_sub_pow_le_exp hp1 hkp) hcard_pos.le).trans_eq ?_)
  rw [Real.exp_neg, Real.exp_log (div_pos hcard_pos hδ), inv_div]
  field_simp [hcard_pos.ne']

/-- Conditional probability `Pr[E | Δ]` under `R_p`, defined as `0` when `Pr[Δ] = 0`. -/
@[expose] noncomputable def rpCondProb {n : ℕ} (p : ℝ)
    (E Δ : Finset (PartialAssignment (Fin n))) : ℝ :=
  if rpProb p Δ = 0 then 0 else rpProb p (E ∩ Δ) / rpProb p Δ

theorem rpCondProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E Δ : Finset (PartialAssignment (Fin n))) : 0 ≤ rpCondProb p E Δ := by
  unfold rpCondProb
  split_ifs
  · exact le_rfl
  · exact div_nonneg (rpProb_nonneg hp0 hp1 _) (rpProb_nonneg hp0 hp1 _)

theorem rpCondProb_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E Δ : Finset (PartialAssignment (Fin n))) : rpCondProb p E Δ ≤ 1 := by
  unfold rpCondProb
  split_ifs with h0
  · norm_num
  · rw [div_le_one (lt_of_le_of_ne (rpProb_nonneg hp0 hp1 Δ) (Ne.symm h0))]
    exact rpProb_mono hp0 hp1 Finset.inter_subset_right

theorem rpCondProb_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : Finset (PartialAssignment (Fin n))} (h : E₁ ⊆ E₂)
    (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p E₁ Δ ≤ rpCondProb p E₂ Δ := by
  unfold rpCondProb
  split_ifs with h0
  · exact le_rfl
  · exact div_le_div_of_nonneg_right
      (rpProb_mono hp0 hp1 (Finset.inter_subset_inter h Finset.Subset.rfl))
      (rpProb_nonneg hp0 hp1 Δ)

theorem rpCondProb_union_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (E₁ ∪ E₂) Δ ≤ rpCondProb p E₁ Δ + rpCondProb p E₂ Δ := by
  unfold rpCondProb
  split_ifs with h0
  · simp
  · have hu : (E₁ ∪ E₂) ∩ Δ = (E₁ ∩ Δ) ∪ (E₂ ∩ Δ) := Finset.union_inter_distrib_right E₁ E₂ Δ
    rw [hu, ← add_div]
    exact div_le_div_of_nonneg_right (rpProb_union_le hp0 hp1 _ _) (rpProb_nonneg hp0 hp1 Δ)

theorem rpCondProb_disjoint_add_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S T : Finset (PartialAssignment (Fin n))} (hdisj : Disjoint S T)
    (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p S Δ + rpCondProb p T Δ ≤ 1 := by
  unfold rpCondProb
  split_ifs with h0
  · norm_num
  · rw [← add_div, div_le_one (lt_of_le_of_ne (rpProb_nonneg hp0 hp1 Δ) (Ne.symm h0))]
    exact rpProb_disjoint_add_le hp0 hp1 hdisj

theorem rpCondProb_mul_rpProb {n : ℕ} (p : ℝ)
    (E Δ : Finset (PartialAssignment (Fin n)))
    (h0 : rpProb p Δ = 0 → rpProb p (E ∩ Δ) = 0) :
    rpCondProb p E Δ * rpProb p Δ = rpProb p (E ∩ Δ) := by
  unfold rpCondProb
  split_ifs with h
  · simp [h, h0 h]
  · exact div_mul_cancel₀ _ h

theorem rpProb_inter_eq_zero_of_rpProb_eq_zero {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E Δ : Finset (PartialAssignment (Fin n))) (h0 : rpProb p Δ = 0) :
    rpProb p (E ∩ Δ) = 0 :=
  le_antisymm (h0 ▸ rpProb_mono hp0 hp1 Finset.inter_subset_right) (rpProb_nonneg hp0 hp1 _)

/-- Conditioning chain rule: `Pr[E ∩ F | Δ] = Pr[F | Δ] * Pr[E | F ∩ Δ]`. -/
theorem rpCondProb_inter_eq_mul {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E F Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (E ∩ F) Δ = rpCondProb p F Δ * rpCondProb p E (F ∩ Δ) := by
  unfold rpCondProb
  by_cases hΔ : rpProb p Δ = 0
  · simp [hΔ]
  · by_cases hF : rpProb p (F ∩ Δ) = 0
    · have hEF : rpProb p (E ∩ (F ∩ Δ)) = 0 := by
        refine le_antisymm ?_ (rpProb_nonneg hp0 hp1 _)
        calc
          rpProb p (E ∩ (F ∩ Δ)) = rpProb p ((E ∩ F) ∩ Δ) := by rw [Finset.inter_assoc]
          _ ≤ rpProb p (F ∩ Δ) :=
            rpProb_mono hp0 hp1
              (Finset.inter_subset_inter Finset.inter_subset_right Finset.Subset.rfl)
          _ = 0 := hF
      simp [hΔ, hF, hEF]
    · rw [Finset.inter_assoc]
      split_ifs
      field_simp [hΔ, hF]

theorem rpCondProb_univ {n : ℕ} (p : ℝ) (E : Finset (PartialAssignment (Fin n))) :
    rpCondProb p E Finset.univ = rpProb p E := by
  unfold rpCondProb
  simp [show rpProb (n := n) p Finset.univ = 1 from sum_rpWeight_eq_one p]

theorem rpCondProb_empty {n : ℕ} (p : ℝ) (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p ∅ Δ = 0 := by
  unfold rpCondProb
  split_ifs <;> simp [rpProb]

/-- Expectation of a real-valued function on restrictions under `R_p`. -/
@[expose] noncomputable def rpExpect {n : ℕ} (p : ℝ)
    (f : PartialAssignment (Fin n) → ℝ) : ℝ :=
  ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * f ρ

theorem rpExpect_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : PartialAssignment (Fin n) → ℝ} (h : ∀ ρ, f ρ ≤ g ρ) :
    rpExpect p f ≤ rpExpect p g :=
  Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (h ρ) (rpWeight_nonneg hp0 hp1 ρ)

theorem rpExpect_add {n : ℕ} (p : ℝ) (f g : PartialAssignment (Fin n) → ℝ) :
    rpExpect p (fun ρ => f ρ + g ρ) = rpExpect p f + rpExpect p g := by
  unfold rpExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem rpExpect_sub {n : ℕ} (p : ℝ) (f g : PartialAssignment (Fin n) → ℝ) :
    rpExpect p (fun ρ => f ρ - g ρ) = rpExpect p f - rpExpect p g := by
  unfold rpExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem rpExpect_const_mul {n : ℕ} (p c : ℝ) (f : PartialAssignment (Fin n) → ℝ) :
    rpExpect p (fun ρ => c * f ρ) = c * rpExpect p f := by
  unfold rpExpect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by ring

theorem rpExpect_const {n : ℕ} (p c : ℝ) : rpExpect (n := n) p (fun _ => c) = c := by
  unfold rpExpect
  rw [← Finset.sum_mul, sum_rpWeight_eq_one, one_mul]

theorem rpExpect_indicator {n : ℕ} (p : ℝ) (S : Finset (PartialAssignment (Fin n))) :
    rpExpect p (fun ρ => if ρ ∈ S then (1 : ℝ) else 0) = rpProb p S := by
  unfold rpExpect rpProb
  classical
  calc
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (if ρ ∈ S then 1 else 0)
        = ∑ ρ : PartialAssignment (Fin n), if ρ ∈ S then rpWeight p ρ else 0 :=
          Finset.sum_congr rfl fun ρ _ => by split_ifs <;> simp
    _ = ∑ ρ ∈ S, rpWeight p ρ := by rw [← Finset.sum_filter]; simp

/-- Håstad's shrinkage parameter `q(p) = 2p / (1 - p)`. -/
@[expose] noncomputable def qParam (p : ℝ) : ℝ :=
  2 * p / (1 - p)

theorem qParam_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : 0 ≤ qParam p :=
  div_nonneg (by linarith) (by linarith)

theorem rpWeight_eq_qParam_mul_update {n : ℕ} {p : ℝ} (hp1 : p ≠ 1)
    {ρ : PartialAssignment (Fin n)} {i : Fin n} (hi : ρ i = none) (b : Bool) :
    rpWeight p ρ = qParam p * rpWeight p (update ρ i (some b)) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  rw [rpWeight_eq_coordWeight_mul_restWeight p ρ i, hi, coordWeight_none,
    rpWeight_update, coordWeight_some]
  unfold qParam
  field_simp [h1p]

end RandomRestrictionWeights

section FiltersAndLifting

variable {n : ℕ}

/-- A set of partial assignments is a *filter* [Hastad1998, Definition 2.1] if whenever `ρ ∈ Δ` and
`σ` fixes every coordinate fixed by `ρ` (`σ.Extends ρ`), then `σ ∈ Δ`. -/
@[expose] def IsFilter (Δ : Finset (PartialAssignment (Fin n))) : Prop :=
  ∀ ⦃ρ σ : PartialAssignment (Fin n)⦄, ρ ∈ Δ → σ.Extends ρ → σ ∈ Δ

theorem isFilter_univ : IsFilter (Finset.univ : Finset (PartialAssignment (Fin n))) :=
  fun _ _ _ _ => Finset.mem_univ _

theorem isFilter_inter {Δ₁ Δ₂ : Finset (PartialAssignment (Fin n))}
    (h₁ : IsFilter Δ₁) (h₂ : IsFilter Δ₂) : IsFilter (Δ₁ ∩ Δ₂) := by
  intro ρ σ hρ hext
  rcases Finset.mem_inter.mp hρ with ⟨hρ₁, hρ₂⟩
  exact Finset.mem_inter.mpr ⟨h₁ hρ₁ hext, h₂ hρ₂ hext⟩

private theorem union_of_extends {ρ σ : PartialAssignment (Fin n)} (h : σ.Extends ρ) :
    union ρ σ = σ := by
  funext i
  cases hρ : ρ i with
  | none => simp [union, hρ]
  | some b => simp [union, hρ, h i b hρ]

private theorem update_none_extends {ρ σ : PartialAssignment (Fin n)} (h : σ.Extends ρ)
    (i : Fin n) :
    PartialAssignment.Extends (update σ i none) (update ρ i none) := by
  intro k b hk
  by_cases hki : k = i
  · subst hki; simp at hk
  · simp only [update_of_ne hki] at hk ⊢
    exact h k b hk

theorem simplifyRestrict_of_extends {ρ σ : PartialAssignment (Fin n)}
    (h : σ.Extends ρ) (φ : DMFormula n) :
    simplifyRestrict σ φ = simplifyRestrict σ (simplifyRestrict ρ φ) := by
  rw [simplifyRestrict_simplifyRestrict φ, union_of_extends h]

theorem isFilter_filter_simplifyRestrict_eq_const (φ : DMFormula n) (b : Bool) :
    IsFilter (Finset.univ.filter fun ρ => simplifyRestrict ρ φ = .const b) := by
  intro ρ σ hρ hext
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
  rw [simplifyRestrict_of_extends hext φ, hρ, simplifyRestrict_const]

/-- Lifting a set of restrictions (fixing `i` to `none`) back to a filter over all restrictions by
unrestricting coordinate `i`. -/
@[expose] def liftFilter (S : Finset (PartialAssignment (Fin n))) (i : Fin n) :
    Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun σ => update σ i none ∈ S

private theorem mem_liftFilter {S : Finset (PartialAssignment (Fin n))} {i : Fin n}
    {σ : PartialAssignment (Fin n)} :
    σ ∈ liftFilter S i ↔ update σ i none ∈ S := by
  simp [liftFilter]

theorem isFilter_liftFilter_eq_lit {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ)
    (φ : DMFormula n) (i : Fin n) (neg : Bool) :
    IsFilter (liftFilter (Δ.filter fun ρ => simplifyRestrict ρ φ = .lit i neg) i) := by
  intro σ τ hσ hext
  simp only [mem_liftFilter, Finset.mem_filter] at hσ ⊢
  rcases hσ with ⟨hρΔ, hρlit⟩
  have hext' := update_none_extends hext i
  refine ⟨hΔ hρΔ hext', ?_⟩
  rw [simplifyRestrict_of_extends hext' φ, hρlit]
  simp

theorem eq_none_of_simplifyRestrict_eq_lit {ρ : PartialAssignment (Fin n)} {φ : DMFormula n}
    {i : Fin n} {neg : Bool} (h : simplifyRestrict ρ φ = .lit i neg) : ρ i = none := by
  by_contra hne
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  have hnotin := not_mem_vars_simplifyRestrict_of_eq_some hb φ
  rw [h] at hnotin
  exact hnotin (by simp)

private theorem rpProb_eq_mul_liftFilter (p : ℝ) {i : Fin n}
    (T : Finset (PartialAssignment (Fin n))) (hT : ∀ ρ ∈ T, ρ i = none) :
    rpProb p T = p * rpProb p (liftFilter T i) := by
  have hbij : rpProb p (liftFilter T i) =
      ∑ ρ ∈ T, ∑ x : Option Bool, rpWeight p (update ρ i x) := by
    unfold rpProb
    symm
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun px _ => update px.1 i px.2)
      (fun px hpx => by
        rcases Finset.mem_product.mp hpx with ⟨h1, _⟩
        simp only [mem_liftFilter]
        have heq : update (update px.1 i px.2) i none = px.1 := by
          funext k; by_cases hki : k = i
          · subst hki; simp [hT _ h1]
          · simp [hki]
        rwa [heq])
      (fun px₁ hpx₁ px₂ hpx₂ heq => by
        rcases Finset.mem_product.mp hpx₁ with ⟨h1, _⟩
        rcases Finset.mem_product.mp hpx₂ with ⟨h2, _⟩
        have hx : px₁.2 = px₂.2 := by simpa using congrFun heq i
        have hp12 : px₁.1 = px₂.1 := by
          funext k; by_cases hki : k = i
          · subst hki; rw [hT _ h1, hT _ h2]
          · simpa [hki] using congrFun heq k
        exact Prod.ext hp12 hx)
      (fun σ hσ => by
        rw [mem_liftFilter] at hσ
        exact ⟨⟨update σ i none, σ i⟩, Finset.mem_product.mpr ⟨hσ, Finset.mem_univ _⟩,
          by funext k; by_cases hki : k = i <;> simp [hki]⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hpt : ∀ ρ ∈ T, ∑ x : Option Bool, rpWeight p (update ρ i x) = restWeight p ρ i :=
    fun ρ _ => by simp_rw [rpWeight_update, ← Finset.sum_mul, sum_coordWeight_eq_one, one_mul]
  rw [Finset.sum_congr rfl hpt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [rpWeight_eq_coordWeight_mul_restWeight p ρ i, hT ρ hρ, coordWeight_none]

/-- Conditioning on `S` (all having `ρ i = none`) gives the exact same conditional probability for a
coordinate-`i`-independent event `E` as conditioning on `liftFilter S i` whenever `0 < p`. -/
theorem rpCondProb_eq_liftFilter {p : ℝ} (hp0 : 0 < p)
    {E S : Finset (PartialAssignment (Fin n))} {i : Fin n}
    (hS : ∀ ρ ∈ S, ρ i = none)
    (hE : ∀ ρ x, update ρ i x ∈ E ↔ ρ ∈ E) :
    rpCondProb p E S = rpCondProb p E (liftFilter S i) := by
  have hS_mass := rpProb_eq_mul_liftFilter p S hS
  have hES_mass := rpProb_eq_mul_liftFilter p (E ∩ S) fun ρ hρ => hS ρ (Finset.mem_inter.mp hρ).2
  have hlift_inter : liftFilter (E ∩ S) i = E ∩ liftFilter S i := by
    ext σ
    simp only [mem_liftFilter, Finset.mem_inter]
    rw [hE σ none]
  rw [hlift_inter] at hES_mass
  unfold rpCondProb
  have hp0' : p ≠ 0 := ne_of_gt hp0
  by_cases hL : rpProb p (liftFilter S i) = 0
  · have hS0 : rpProb p S = 0 := by rw [hS_mass, hL, mul_zero]
    simp [hL, hS0]
  · have hS0 : rpProb p S ≠ 0 := by rw [hS_mass]; exact mul_ne_zero hp0' hL
    split_ifs <;> first | contradiction | (rw [hES_mass, hS_mass]; field_simp [hp0'])

end FiltersAndLifting

section ExtendedKW

variable {n : ℕ}

private theorem eval_fill_true_eq_of_simplifyRestrict_eq_const
    {ρ : PartialAssignment (Fin n)} {φ : DMFormula n} {b : Bool}
    (h : simplifyRestrict ρ φ = .const b) :
    φ.eval (ρ.fill (fun _ => true)) = b := by
  have hev := eval_simplifyRestrict ρ φ (fun _ => true)
  rw [h, DMFormula.eval_const] at hev
  exact hev.symm

/-- Indexing type of leaves of a De Morgan formula `φ`. -/
@[expose, simp] def DMFormula.Leaf : DMFormula n → Type
  | .const _ => Empty
  | .lit _ _ => Unit
  | .and φ₁ φ₂ => φ₁.Leaf ⊕ φ₂.Leaf
  | .or φ₁ φ₂ => φ₁.Leaf ⊕ φ₂.Leaf

instance DMFormula.instFintypeLeaf : (φ : DMFormula n) → Fintype φ.Leaf
  | .const _ => inferInstanceAs (Fintype Empty)
  | .lit _ _ => inferInstanceAs (Fintype Unit)
  | .and φ₁ φ₂ => @instFintypeSum _ _ (instFintypeLeaf φ₁) (instFintypeLeaf φ₂)
  | .or φ₁ φ₂ => @instFintypeSum _ _ (instFintypeLeaf φ₁) (instFintypeLeaf φ₂)

instance DMFormula.instDecidableEqLeaf : (φ : DMFormula n) → DecidableEq φ.Leaf
  | .const _ => inferInstanceAs (DecidableEq Empty)
  | .lit _ _ => inferInstanceAs (DecidableEq Unit)
  | .and φ₁ φ₂ => @instDecidableEqSum _ _ (instDecidableEqLeaf φ₁) (instDecidableEqLeaf φ₂)
  | .or φ₁ φ₂ => @instDecidableEqSum _ _ (instDecidableEqLeaf φ₁) (instDecidableEqLeaf φ₂)

@[simp] theorem DMFormula.card_leaf (φ : DMFormula n) :
    Fintype.card φ.Leaf = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | lit _ _ => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    change Fintype.card (φ₁.Leaf ⊕ φ₂.Leaf) = φ₁.leafSize + φ₂.leafSize
    rw [Fintype.card_sum, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    change Fintype.card (φ₁.Leaf ⊕ φ₂.Leaf) = φ₁.leafSize + φ₂.leafSize
    rw [Fintype.card_sum, ih₁, ih₂]

/-- Variable index at leaf `j`. -/
@[expose] def DMFormula.Leaf.var : {φ : DMFormula n} → φ.Leaf → Fin n
  | .const _, j => Empty.elim j
  | .lit i _, _ => i
  | .and _ _, .inl j₁ => j₁.var
  | .and _ _, .inr j₂ => j₂.var
  | .or _ _, .inl j₁ => j₁.var
  | .or _ _, .inr j₂ => j₂.var

/-- Negation bit at leaf `j` (`false` means `x_i`, `true` means `¬ x_i`). -/
@[expose] def DMFormula.Leaf.neg : {φ : DMFormula n} → φ.Leaf → Bool
  | .const _, j => Empty.elim j
  | .lit _ neg, _ => neg
  | .and _ _, .inl j₁ => j₁.neg
  | .and _ _, .inr j₂ => j₂.neg
  | .or _ _, .inl j₁ => j₁.neg
  | .or _ _, .inr j₂ => j₂.neg

/-- Left-hand Karchmer–Wigderson rectangle predicate for a 0-input `x` reaching leaf `j`. -/
@[expose] def inLeft : (φ : DMFormula n) → φ.Leaf → BitString n → Prop
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, x => (x i != neg) = false
  | .and φ₁ _, .inl j₁, x => inLeft φ₁ j₁ x
  | .and φ₁ φ₂, .inr j₂, x => φ₁.eval x = true ∧ inLeft φ₂ j₂ x
  | .or φ₁ φ₂, .inl j₁, x => inLeft φ₁ j₁ x ∧ φ₂.eval x = false
  | .or φ₁ φ₂, .inr j₂, x => φ₁.eval x = false ∧ inLeft φ₂ j₂ x

/-- Right-hand Karchmer–Wigderson rectangle predicate for a 1-input `y` reaching leaf `j`. -/
@[expose] def inRight : (φ : DMFormula n) → φ.Leaf → BitString n → Prop
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, y => (y i != neg) = true
  | .and φ₁ φ₂, .inl j₁, y => inRight φ₁ j₁ y ∧ φ₂.eval y = true
  | .and φ₁ φ₂, .inr j₂, y => φ₁.eval y = true ∧ inRight φ₂ j₂ y
  | .or φ₁ _, .inl j₁, y => inRight φ₁ j₁ y
  | .or φ₁ φ₂, .inr j₂, y => φ₁.eval y = false ∧ inRight φ₂ j₂ y

instance instDecidableInLeft :
    (φ : DMFormula n) → (j : φ.Leaf) → (x : BitString n) → Decidable (inLeft φ j x)
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, x => inferInstanceAs (Decidable ((x i != neg) = false))
  | .and φ₁ _, .inl j₁, x => instDecidableInLeft φ₁ j₁ x
  | .and _ φ₂, .inr j₂, x =>
    @instDecidableAnd _ _ inferInstance (instDecidableInLeft φ₂ j₂ x)
  | .or φ₁ _, .inl j₁, x =>
    @instDecidableAnd _ _ (instDecidableInLeft φ₁ j₁ x) inferInstance
  | .or _ φ₂, .inr j₂, x =>
    @instDecidableAnd _ _ inferInstance (instDecidableInLeft φ₂ j₂ x)

instance instDecidableInRight :
    (φ : DMFormula n) → (j : φ.Leaf) → (y : BitString n) → Decidable (inRight φ j y)
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, y => inferInstanceAs (Decidable ((y i != neg) = true))
  | .and φ₁ _, .inl j₁, y =>
    @instDecidableAnd _ _ (instDecidableInRight φ₁ j₁ y) inferInstance
  | .and _ φ₂, .inr j₂, y =>
    @instDecidableAnd _ _ inferInstance (instDecidableInRight φ₂ j₂ y)
  | .or φ₁ _, .inl j₁, y => instDecidableInRight φ₁ j₁ y
  | .or _ φ₂, .inr j₂, y =>
    @instDecidableAnd _ _ inferInstance (instDecidableInRight φ₂ j₂ y)

private theorem inLeft_sound {φ : DMFormula n} : ∀ {j : φ.Leaf} {x : BitString n},
    inLeft φ j x → φ.eval x = false ∧ (x j.var != j.neg) = false := by
  induction φ with
  | const _ => intro j; exact Empty.elim j
  | lit _ _ => intro _ _ h; exact ⟨h, h⟩
  | and _ _ ih₁ ih₂ =>
    intro j _ h
    cases j with
    | inl _ => have ⟨h1, h2⟩ := ih₁ h; exact ⟨by simp [h1], h2⟩
    | inr _ => have ⟨h1, h2⟩ := ih₂ h.2; exact ⟨by simp [h.1, h1], h2⟩
  | or _ _ ih₁ ih₂ =>
    intro j _ h
    cases j with
    | inl _ => have ⟨h1, h2⟩ := ih₁ h.1; exact ⟨by simp [h1, h.2], h2⟩
    | inr _ => have ⟨h1, h2⟩ := ih₂ h.2; exact ⟨by simp [h.1, h1], h2⟩

private theorem inRight_sound {φ : DMFormula n} : ∀ {j : φ.Leaf} {y : BitString n},
    inRight φ j y → φ.eval y = true ∧ (y j.var != j.neg) = true := by
  induction φ with
  | const _ => intro j; exact Empty.elim j
  | lit _ _ => intro _ _ h; exact ⟨h, h⟩
  | and _ _ ih₁ ih₂ =>
    intro j _ h
    cases j with
    | inl _ => have ⟨h1, h2⟩ := ih₁ h.1; exact ⟨by simp [h1, h.2], h2⟩
    | inr _ => have ⟨h1, h2⟩ := ih₂ h.2; exact ⟨by simp [h.1, h1], h2⟩
  | or _ _ ih₁ ih₂ =>
    intro j _ h
    cases j with
    | inl _ => have ⟨h1, h2⟩ := ih₁ h; exact ⟨by simp [h1], h2⟩
    | inr _ => have ⟨h1, h2⟩ := ih₂ h.2; exact ⟨by simp [h.1, h1], h2⟩

private theorem kw_covering : ∀ {φ : DMFormula n}, ∀ {x y : BitString n},
    φ.eval x = false → φ.eval y = true → ∃ j : φ.Leaf, inLeft φ j x ∧ inRight φ j y
  | .const _, _, _, hx, hy => by rw [DMFormula.eval_const] at hx hy; rw [hx] at hy; cases hy
  | .lit _ _, x, y, hx, hy => ⟨(), hx, hy⟩
  | .and φ₁ φ₂, x, y, hx, hy => by
    simp only [DMFormula.eval_and, Bool.and_eq_false_iff, Bool.and_eq_true] at hx hy
    rcases hx with hx₁ | hx₂
    · obtain ⟨j₁, hl, hr⟩ := kw_covering hx₁ hy.1
      exact ⟨.inl j₁, hl, hr, hy.2⟩
    · cases hx₁' : φ₁.eval x with
      | false =>
        obtain ⟨j₁, hl, hr⟩ := kw_covering hx₁' hy.1
        exact ⟨.inl j₁, hl, hr, hy.2⟩
      | true =>
        obtain ⟨j₂, hl, hr⟩ := kw_covering hx₂ hy.2
        exact ⟨.inr j₂, ⟨hx₁', hl⟩, ⟨hy.1, hr⟩⟩
  | .or φ₁ φ₂, x, y, hx, hy => by
    simp only [DMFormula.eval_or, Bool.or_eq_false_iff, Bool.or_eq_true] at hx hy
    rcases hy with hy₁ | hy₂
    · obtain ⟨j₁, hl, hr⟩ := kw_covering hx.1 hy₁
      exact ⟨.inl j₁, ⟨hl, hx.2⟩, hr⟩
    · cases hy₁' : φ₁.eval y with
      | true =>
        obtain ⟨j₁, hl, hr⟩ := kw_covering hx.1 hy₁'
        exact ⟨.inl j₁, ⟨hl, hx.2⟩, hr⟩
      | false =>
        obtain ⟨j₂, hl, hr⟩ := kw_covering hx.2 hy₂
        exact ⟨.inr j₂, ⟨hx.1, hl⟩, ⟨hy₁', hr⟩⟩

private theorem kw_disjoint {φ : DMFormula n} :
    ∀ {j₁ j₂ : φ.Leaf} {x y : BitString n},
      inLeft φ j₁ x → inRight φ j₁ y → inLeft φ j₂ x → inRight φ j₂ y → j₁ = j₂ := by
  induction φ with
  | const _ => intro j₁; exact Empty.elim j₁
  | lit _ _ => intro j₁ j₂; cases j₁; cases j₂; intros; rfl
  | and φ₁ _ ih₁ ih₂ =>
    intro j₁ j₂ _ _ hl1 hr1 hl2 hr2
    cases j₁ <;> cases j₂
    · exact congrArg Sum.inl (ih₁ hl1 hr1.1 hl2 hr2.1)
    · exact absurd hl2.1 (by simp [(inLeft_sound (φ := φ₁) hl1).1])
    · exact absurd hl1.1 (by simp [(inLeft_sound (φ := φ₁) hl2).1])
    · exact congrArg Sum.inr (ih₂ hl1.2 hr1.2 hl2.2 hr2.2)
  | or φ₁ _ ih₁ ih₂ =>
    intro j₁ j₂ _ _ hl1 hr1 hl2 hr2
    rcases j₁ with j₁ | j₁ <;> rcases j₂ with j₂ | j₂
    · exact congrArg Sum.inl (ih₁ hl1.1 hr1 hl2.1 hr2)
    · have htr := (inRight_sound (φ := φ₁) hr1).1; rw [hr2.1] at htr; cases htr
    · have htr := (inRight_sound (φ := φ₁) hr2).1; rw [hr1.1] at htr; cases htr
    · exact congrArg Sum.inr (ih₂ hl1.2 hr1.2 hl2.2 hr2.2)

/-- Restrictions in `Δ` simplifying `φ` to `false`. -/
@[expose] def Aset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Finset (PartialAssignment (Fin n)) :=
  Δ.filter fun σ => simplifyRestrict σ φ = .const false

/-- Restrictions in `Δ` simplifying `φ` to `true`. -/
@[expose] def Bset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Finset (PartialAssignment (Fin n)) :=
  Δ.filter fun τ => simplifyRestrict τ φ = .const true

/-- Restrictions in `Δ` simplifying `φ` to leaf size `1`. -/
@[expose] def Cset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Finset (PartialAssignment (Fin n)) :=
  Δ.filter fun ρ => (simplifyRestrict ρ φ).leafSize = 1

/-- Sub-rectangle of `Aset φ Δ` routed to leaf `j`. -/
@[expose] def Aj (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) (j : φ.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Aset φ Δ).filter fun σ => inLeft φ j (σ.fill (fun _ => true))

/-- Sub-rectangle of `Bset φ Δ` routed to leaf `j`. -/
@[expose] def Bj (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) (j : φ.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Bset φ Δ).filter fun τ => inRight φ j (τ.fill (fun _ => true))

/-- Restrictions in `Cset φ Δ` whose KW witness pair `(ρ|_{x_j=neg}, ρ|_{x_j=!neg})` reaches
leaf `j`. -/
@[expose] def Cj (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) (j : φ.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Cset φ Δ).filter fun ρ =>
    simplifyRestrict ρ φ = .lit j.var j.neg ∧
    inLeft φ j (PartialAssignment.fill (update ρ j.var (some j.neg)) (fun _ => true)) ∧
    inRight φ j (PartialAssignment.fill (update ρ j.var (some (!j.neg))) (fun _ => true))

private theorem Aset_subset {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} :
    Aset φ Δ ⊆ Δ := Finset.filter_subset _ _

private theorem Bset_subset {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} :
    Bset φ Δ ⊆ Δ := Finset.filter_subset _ _

private theorem Cset_subset {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} :
    Cset φ Δ ⊆ Δ := Finset.filter_subset _ _

private theorem Aset_univ_inter (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Aset φ Finset.univ ∩ Δ = Aset φ Δ := by
  ext ρ; simp [Aset, and_comm]

private theorem Bset_univ_inter (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Bset φ Finset.univ ∩ Δ = Bset φ Δ := by
  ext ρ; simp [Bset, and_comm]

private theorem Cset_univ_inter (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Cset φ Finset.univ ∩ Δ = Cset φ Δ := by
  ext ρ; simp [Cset, and_comm]

private theorem rpCondProb_inter_eq_left {p : ℝ} {E₁ E₂ Δ : Finset (PartialAssignment (Fin n))}
    (hinter : E₁ ∩ Δ = E₂) (hsub : E₂ ⊆ Δ) :
    rpCondProb p E₁ Δ = rpCondProb p E₂ Δ := by
  unfold rpCondProb
  rw [hinter, Finset.inter_eq_left.mpr hsub]

theorem rpCondProb_Aset_univ (p : ℝ) (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (Aset φ Finset.univ) Δ = rpCondProb p (Aset φ Δ) Δ :=
  rpCondProb_inter_eq_left (Aset_univ_inter φ Δ) Aset_subset

theorem rpCondProb_Bset_univ (p : ℝ) (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (Bset φ Finset.univ) Δ = rpCondProb p (Bset φ Δ) Δ :=
  rpCondProb_inter_eq_left (Bset_univ_inter φ Δ) Bset_subset

theorem rpCondProb_Cset_univ (p : ℝ) (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (Cset φ Finset.univ) Δ = rpCondProb p (Cset φ Δ) Δ :=
  rpCondProb_inter_eq_left (Cset_univ_inter φ Δ) Cset_subset

theorem Aset_disjoint_Bset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Disjoint (Aset φ Δ) (Bset φ Δ) := by
  rw [Finset.disjoint_left]
  intro ρ hA hB
  simp only [Aset, Bset, Finset.mem_filter] at hA hB
  have h := hA.2.symm.trans hB.2
  cases h

private theorem Bj_subset_Bset {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))}
    {j : φ.Leaf} :
    Bj φ Δ j ⊆ Bset φ Δ := Finset.filter_subset _ _

private theorem pairwiseDisjoint_Bj_of_mem {φ : DMFormula n}
    {Δ : Finset (PartialAssignment (Fin n))} {σ : PartialAssignment (Fin n)} :
    ((Finset.univ : Finset φ.Leaf).filter (fun j => σ ∈ Aj φ Δ j) : Set φ.Leaf).PairwiseDisjoint
      (fun j => Bj φ Δ j) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro τ hτ₁ hτ₂
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    Aj, Bj] at hj₁ hj₂ hτ₁ hτ₂
  exact hne (kw_disjoint hj₁.2 hτ₁.2 hj₂.2 hτ₂.2)

/-- Sum of `rpProb p (Bj φ Δ j)` over all leaves `j` reaching `σ ∈ Aset` is at most
`rpProb p (Bset φ Δ) ≤ 1`. -/
theorem sum_rpProb_Bj_le_Bset_of_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n)))
    (σ : PartialAssignment (Fin n)) :
    ∑ j ∈ (Finset.univ : Finset φ.Leaf).filter (fun j => σ ∈ Aj φ Δ j), rpProb p (Bj φ Δ j) ≤
      rpProb p (Bset φ Δ) := by
  unfold rpProb
  rw [← Finset.sum_biUnion pairwiseDisjoint_Bj_of_mem]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun τ _ _ => rpWeight_nonneg hp0 hp1 τ)
  intro τ hτ
  rw [Finset.mem_biUnion] at hτ
  rcases hτ with ⟨j, _, hj⟩
  exact Bj_subset_Bset hj

theorem sum_rpProb_filter_Aj_mul_Bj_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : DMFormula n) (Δ T : Finset (PartialAssignment (Fin n)))
    (α : PartialAssignment (Fin n) → PartialAssignment (Fin n)) :
    ∑ j : φ.Leaf, rpProb p (T.filter (fun σ => α σ ∈ Aj φ Δ j)) * rpProb p (Bj φ Δ j) ≤
      rpProb p T * rpProb p (Bset φ Δ) := by
  have hswap : ∑ j : φ.Leaf, rpProb p (T.filter (fun σ => α σ ∈ Aj φ Δ j)) * rpProb p (Bj φ Δ j) =
      ∑ σ ∈ T, rpWeight p σ *
        ∑ j ∈ (Finset.univ : Finset φ.Leaf).filter (fun j => α σ ∈ Aj φ Δ j),
          rpProb p (Bj φ Δ j) := by
    simp_rw [rpProb, Finset.sum_mul]
    calc
      ∑ j : φ.Leaf, ∑ σ ∈ T.filter (fun σ => α σ ∈ Aj φ Δ j), rpWeight p σ * rpProb p (Bj φ Δ j)
          = ∑ j : φ.Leaf, ∑ σ ∈ T,
              if α σ ∈ Aj φ Δ j then rpWeight p σ * rpProb p (Bj φ Δ j) else 0 :=
            Finset.sum_congr rfl fun j _ => by rw [Finset.sum_filter]
      _ = ∑ σ ∈ T, ∑ j : φ.Leaf,
            if α σ ∈ Aj φ Δ j then rpWeight p σ * rpProb p (Bj φ Δ j) else 0 := Finset.sum_comm
      _ = ∑ σ ∈ T, rpWeight p σ *
            ∑ j ∈ (Finset.univ : Finset φ.Leaf).filter (fun j => α σ ∈ Aj φ Δ j),
              rpProb p (Bj φ Δ j) :=
            Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum, ← Finset.sum_filter]
  rw [hswap]
  calc
    ∑ σ ∈ T, rpWeight p σ *
        ∑ j ∈ (Finset.univ : Finset φ.Leaf).filter (fun j => α σ ∈ Aj φ Δ j),
          rpProb p (Bj φ Δ j)
        ≤ ∑ σ ∈ T, rpWeight p σ * rpProb p (Bset φ Δ) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
            (sum_rpProb_Bj_le_Bset_of_mem hp0 hp1 φ Δ (α σ)) (rpWeight_nonneg hp0 hp1 σ)
    _ = rpProb p T * rpProb p (Bset φ Δ) := by unfold rpProb; rw [← Finset.sum_mul]

theorem sum_rpProb_Aj_inter_mul_Bj_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : DMFormula n) (Δ T : Finset (PartialAssignment (Fin n))) :
    ∑ j : φ.Leaf, rpProb p (Aj φ Δ j ∩ T) * rpProb p (Bj φ Δ j) ≤
      rpProb p T * rpProb p (Bset φ Δ) := by
  simpa only [id_eq, Finset.filter_mem_eq_inter, Finset.inter_comm] using
    sum_rpProb_filter_Aj_mul_Bj_le hp0 hp1 φ Δ T id

private theorem sum_rpProb_Aj_mul_Bj_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    ∑ j : φ.Leaf, rpProb p (Aj φ Δ j) * rpProb p (Bj φ Δ j) ≤
      rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ) := by
  have h := sum_rpProb_Aj_inter_mul_Bj_le hp0 hp1 φ Δ (Aset φ Δ)
  have heq : ∀ j : φ.Leaf, Aj φ Δ j ∩ Aset φ Δ = Aj φ Δ j := fun _ =>
    Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
  simpa [heq] using h

theorem mem_Cset_exists_leaf {φ : DMFormula n}
    {Δ : Finset (PartialAssignment (Fin n))} {ρ : PartialAssignment (Fin n)}
    (hρ : ρ ∈ Cset φ Δ) :
    ∃ j : φ.Leaf, ρ ∈ Cj φ Δ j := by
  have hl1 : (simplifyRestrict ρ φ).leafSize = 1 := (Finset.mem_filter.mp hρ).2
  obtain ⟨i, neg, hlit⟩ := (isConstOrNoConst_simplifyRestrict ρ φ).eq_lit_of_leafSize_eq_one hl1
  have hfree : ρ i = none := eq_none_of_simplifyRestrict_eq_lit hlit
  set ρ₀ : PartialAssignment (Fin n) := update ρ i (some neg)
  set ρ₁ : PartialAssignment (Fin n) := update ρ i (some (!neg))
  have hsr₀ : simplifyRestrict ρ₀ φ = .const false := by
    rw [simplifyRestrict_of_extends ((PartialAssignment.Extends.refl _).update_some
      (PartialAssignment.mem_free.mpr hfree) neg) φ, hlit,
      simplifyRestrict_lit]
    simp
  have hsr₁ : simplifyRestrict ρ₁ φ = .const true := by
    rw [simplifyRestrict_of_extends ((PartialAssignment.Extends.refl _).update_some
      (PartialAssignment.mem_free.mpr hfree) (!neg)) φ, hlit,
      simplifyRestrict_lit]
    simp
  obtain ⟨j, hL, hR⟩ := kw_covering
    (eval_fill_true_eq_of_simplifyRestrict_eq_const hsr₀)
    (eval_fill_true_eq_of_simplifyRestrict_eq_const hsr₁)
  have ⟨_, hjL⟩ := inLeft_sound hL
  have ⟨_, hjR⟩ := inRight_sound hR
  have hji : j.var = i := by
    by_contra hne
    have hagree : ρ₀.fill (fun _ => true) j.var = ρ₁.fill (fun _ => true) j.var := by
      simp [ρ₀, ρ₁, PartialAssignment.fill, hne]
    rw [← hagree, hjL] at hjR; cases hjR
  have hjneg : j.neg = neg := by
    have h0 : ρ₀.fill (fun _ => true) j.var = neg := by simp [ρ₀, hji, PartialAssignment.fill]
    rw [h0] at hjL
    cases neg <;> cases hjn : j.neg <;> simp_all
  refine ⟨j, Finset.mem_filter.mpr ⟨hρ, ?_⟩⟩
  refine ⟨by rw [hji, hjneg]; exact hlit, ?_, ?_⟩ <;> [rw [hji, hjneg]; rw [hji, hjneg]] <;>
    assumption

private theorem rpProb_Cset_le_sum_Cj {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ : DMFormula n}
    (Δ : Finset (PartialAssignment (Fin n))) :
    rpProb p (Cset φ Δ) ≤ ∑ j : φ.Leaf, rpProb p (Cj φ Δ j) := by
  have hsub : Cset φ Δ ⊆ (Finset.univ : Finset φ.Leaf).biUnion (fun j => Cj φ Δ j) :=
    fun ρ hρ => by
      obtain ⟨j, hj⟩ := mem_Cset_exists_leaf hρ
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
  exact (rpProb_mono hp0 hp1 hsub).trans (rpProb_biUnion_le hp0 hp1 Finset.univ _)

theorem rpProb_le_qParam_mul_of_update {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (i : Fin n) {S T : Finset (PartialAssignment (Fin n))} (val : Bool)
    (hfree : ∀ ρ ∈ S, ρ i = none)
    (hsub : ∀ ρ ∈ S, update ρ i (some val) ∈ T) :
    rpProb p S ≤ qParam p * rpProb p T := by
  let f : PartialAssignment (Fin n) → PartialAssignment (Fin n) := fun ρ => update ρ i (some val)
  have himg : S.image f ⊆ T := fun σ hσ => by
    rcases Finset.mem_image.mp hσ with ⟨ρ, hρ, rfl⟩; exact hsub ρ hρ
  have hinj : Set.InjOn f ↑S := fun ρ₁ hρ₁ ρ₂ hρ₂ heq => by
    funext k
    by_cases hk : k = i
    · subst hk; rw [hfree ρ₁ hρ₁, hfree ρ₂ hρ₂]
    · simpa [f, hk] using congrFun heq k
  unfold rpProb
  calc
    ∑ ρ ∈ S, rpWeight p ρ
        = ∑ ρ ∈ S, qParam p * rpWeight p (f ρ) :=
          Finset.sum_congr rfl fun ρ hρ =>
            rpWeight_eq_qParam_mul_update (ne_of_lt hp1) (hfree ρ hρ) val
    _ = qParam p * ∑ ρ ∈ S, rpWeight p (f ρ) := (Finset.mul_sum _ _ _).symm
    _ = qParam p * ∑ σ ∈ S.image f, rpWeight p σ := by rw [Finset.sum_image hinj]
    _ ≤ qParam p * ∑ σ ∈ T, rpWeight p σ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg
              fun σ _ _ => rpWeight_nonneg hp0 hp1.le σ)
            (qParam_nonneg hp0 hp1)

private theorem rpProb_Cj_le_qParam_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) (j : φ.Leaf)
    (isRight : Bool) :
    rpProb p (Cj φ Δ j) ≤
      qParam p * rpProb p (if isRight then Bj φ Δ j else Aj φ Δ j) := by
  refine rpProb_le_qParam_mul_of_update hp0 hp1 j.var (if isRight then !j.neg else j.neg)
    (fun ρ hρ => eq_none_of_simplifyRestrict_eq_lit (Finset.mem_filter.mp hρ).2.1)
    (fun ρ hρ => ?_)
  rcases Finset.mem_filter.mp hρ with ⟨hC, hlit, hL, hR⟩
  have hfree := eq_none_of_simplifyRestrict_eq_lit hlit
  have hext := (PartialAssignment.Extends.refl _).update_some (PartialAssignment.mem_free.mpr hfree)
    (if isRight then !j.neg else j.neg)
  have hsr : simplifyRestrict (update ρ j.var (some (if isRight then !j.neg else j.neg))) φ =
      .const isRight := by
    rw [simplifyRestrict_of_extends hext φ, hlit, simplifyRestrict_lit, update_self]
    cases isRight <;> cases j.neg <;> rfl
  cases isRight
  · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hΔ (Cset_subset hC) hext, hsr⟩, hL⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hΔ (Cset_subset hC) hext, hsr⟩, hR⟩

private theorem rpProb_Cj_le_qParam_mul_Aj {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) (j : φ.Leaf) :
    rpProb p (Cj φ Δ j) ≤ qParam p * rpProb p (Aj φ Δ j) :=
  rpProb_Cj_le_qParam_mul hp0 hp1 hΔ j false

theorem rpProb_Cj_le_qParam_mul_Bj {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) (j : φ.Leaf) :
    rpProb p (Cj φ Δ j) ≤ qParam p * rpProb p (Bj φ Δ j) :=
  rpProb_Cj_le_qParam_mul hp0 hp1 hΔ j true

private theorem rpProb_Cset_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n}
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) :
    rpProb p (Cset φ Δ) ≤
      qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
  have hq : 0 ≤ qParam p := qParam_nonneg hp0 hp1
  have hcs : (∑ j : φ.Leaf, rpProb p (Cj φ Δ j)) ^ 2 ≤
      (φ.leafSize : ℝ) * ∑ j : φ.Leaf, (rpProb p (Cj φ Δ j)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset φ.Leaf)
      (fun _ => (1 : ℝ)) (fun j => rpProb p (Cj φ Δ j))
    simpa using h
  have hsq_le : ∑ j : φ.Leaf, (rpProb p (Cj φ Δ j)) ^ 2 ≤
      (qParam p) ^ 2 * (rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
    calc
      ∑ j : φ.Leaf, (rpProb p (Cj φ Δ j)) ^ 2
          ≤ ∑ j : φ.Leaf, (qParam p * rpProb p (Aj φ Δ j)) *
              (qParam p * rpProb p (Bj φ Δ j)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [sq]
            exact mul_le_mul (rpProb_Cj_le_qParam_mul_Aj hp0 hp1 hΔ j)
              (rpProb_Cj_le_qParam_mul_Bj hp0 hp1 hΔ j)
              (rpProb_nonneg hp0 hp1.le _) (mul_nonneg hq (rpProb_nonneg hp0 hp1.le _))
      _ = (qParam p) ^ 2 * ∑ j : φ.Leaf, rpProb p (Aj φ Δ j) * rpProb p (Bj φ Δ j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (qParam p) ^ 2 * (rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) :=
            mul_le_mul_of_nonneg_left (sum_rpProb_Aj_mul_Bj_le hp0 hp1.le φ Δ) (sq_nonneg _)
  have hprob_sq : (rpProb p (Cset φ Δ)) ^ 2 ≤
      (qParam p) ^ 2 * ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
    calc
      (rpProb p (Cset φ Δ)) ^ 2
          ≤ (∑ j : φ.Leaf, rpProb p (Cj φ Δ j)) ^ 2 :=
            pow_le_pow_left₀ (rpProb_nonneg hp0 hp1.le _) (rpProb_Cset_le_sum_Cj hp0 hp1.le Δ) 2
      _ ≤ (φ.leafSize : ℝ) * ∑ j : φ.Leaf, (rpProb p (Cj φ Δ j)) ^ 2 := hcs
      _ ≤ (φ.leafSize : ℝ) * ((qParam p) ^ 2 * (rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ))) :=
            mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)
      _ = (qParam p) ^ 2 * ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
            ring
  calc
    rpProb p (Cset φ Δ) = Real.sqrt ((rpProb p (Cset φ Δ)) ^ 2) :=
      (Real.sqrt_sq (rpProb_nonneg hp0 hp1.le _)).symm
    _ ≤ Real.sqrt ((qParam p) ^ 2 *
          ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ))) :=
        Real.sqrt_le_sqrt hprob_sq
    _ = qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq]

/-- **Håstad (1998) Lemma 4.1:** Extended Khrapchenko / Karchmer–Wigderson bound for `Pr[L(φ|_ρ) =
1 | Δ]`. -/
theorem rpCondProb_leafSize_eq_one_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n}
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) :
    rpCondProb p (Cset φ Δ) Δ ≤
      qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpCondProb p (Aset φ Δ) Δ *
        rpCondProb p (Bset φ Δ) Δ) := by
  by_cases hΔ0 : rpProb p Δ = 0
  · simp [rpCondProb, hΔ0]
  · have hD : 0 < rpProb p Δ := lt_of_le_of_ne (rpProb_nonneg hp0 hp1.le Δ) (Ne.symm hΔ0)
    have hprob := rpProb_Cset_le hp0 hp1 (φ := φ) hΔ
    unfold rpCondProb
    split_ifs
    rw [Finset.inter_eq_left.mpr Cset_subset, Finset.inter_eq_left.mpr Aset_subset,
      Finset.inter_eq_left.mpr Bset_subset, div_le_iff₀ hD]
    have hD_sqrt : Real.sqrt ((φ.leafSize : ℝ) * (rpProb p (Aset φ Δ) / rpProb p Δ) *
        (rpProb p (Bset φ Δ) / rpProb p Δ)) * rpProb p Δ =
        Real.sqrt ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
      have hrw : (φ.leafSize : ℝ) * (rpProb p (Aset φ Δ) / rpProb p Δ) *
          (rpProb p (Bset φ Δ) / rpProb p Δ) =
          ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) / (rpProb p Δ) ^ 2 := by
        ring
      rw [hrw, Real.sqrt_div (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (rpProb_nonneg hp0 hp1.le _)) (rpProb_nonneg hp0 hp1.le _)),
        Real.sqrt_sq hD.le, div_mul_cancel₀ _ hΔ0]
    calc
      rpProb p (Cset φ Δ)
          ≤ qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) :=
            by simpa only [mul_assoc] using hprob
      _ = qParam p * Real.sqrt ((φ.leafSize : ℝ) * (rpProb p (Aset φ Δ) / rpProb p Δ) *
            (rpProb p (Bset φ Δ) / rpProb p Δ)) * rpProb p Δ := by
            rw [← hD_sqrt]; ring

theorem rpCondProb_leafSize_eq_one_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n}
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) :
    rpCondProb p (Cset φ Δ) Δ ≤ qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 := by
  have h1 := rpCondProb_leafSize_eq_one_le hp0 hp1 (φ := φ) hΔ
  have hsum : rpCondProb p (Aset φ Δ) Δ + rpCondProb p (Bset φ Δ) Δ ≤ 1 :=
    rpCondProb_disjoint_add_le_one hp0 hp1.le (Aset_disjoint_Bset φ Δ) Δ
  have ha0 : 0 ≤ rpCondProb p (Aset φ Δ) Δ := rpCondProb_nonneg hp0 hp1.le _ _
  have hb0 : 0 ≤ rpCondProb p (Bset φ Δ) Δ := rpCondProb_nonneg hp0 hp1.le _ _
  have hab : rpCondProb p (Aset φ Δ) Δ * rpCondProb p (Bset φ Δ) Δ ≤ 1 / 4 := by
    nlinarith [ha0, hb0, sq_nonneg (rpCondProb p (Aset φ Δ) Δ - rpCondProb p (Bset φ Δ) Δ),
      sq_nonneg (1 - (rpCondProb p (Aset φ Δ) Δ + rpCondProb p (Bset φ Δ) Δ))]
  have hsq : (φ.leafSize : ℝ) * rpCondProb p (Aset φ Δ) Δ * rpCondProb p (Bset φ Δ) Δ ≤
      (φ.leafSize : ℝ) / 4 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) φ.leafSize]
  calc
    rpCondProb p (Cset φ Δ) Δ
        ≤ qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpCondProb p (Aset φ Δ) Δ *
            rpCondProb p (Bset φ Δ) Δ) := h1
    _ ≤ qParam p * Real.sqrt ((φ.leafSize : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (qParam_nonneg hp0 hp1)
    _ = qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 := by
        rw [Real.sqrt_div (Nat.cast_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        ring

end ExtendedKW

end Cslib.Circuits.Formula.Hastad
