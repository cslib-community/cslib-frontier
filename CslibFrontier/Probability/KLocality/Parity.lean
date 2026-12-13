/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Probability.KLocality
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.KLocality.Energy
import CslibFrontier.Probability.KLocality.Exposure

/-!
# Sharp localization budgets for parity and Hamming thresholds

A proper support containing an entire parity class forces a nonzero Fourier
coefficient in any nonnegative polynomial exposing it. For every even order
`k = 2q`, the resulting bound is attained for two different uniform laws.

* Translate the desired parity class to odd Hamming weights. A hidden string
  names a block of `q` odd layers. A product of `q` squares selects the block.
* For a threshold, count true literals above the cutoff. Moving the second root of
  each square one step right selects two consecutive layers instead.
  The product stays nonnegative because the weights are integers.

In both constructions each accepted string has exactly one hidden extension,
so the uniform law on the zeros projects to the required uniform law.

## Main results

* `Cslib.BitString.localizationComplexity_parity_lower` also applies to nonuniform laws with
  extra atoms.
* `Cslib.BitString.localizationComplexity_uniform_parity_le_iff` gives the exact budget for
  either parity.
* `Cslib.BitString.localizationComplexity_uniform_threshold_le_iff` covers clauses and majority.

## References

* [Schlesinger and Grochow][SchlesingerGrochow2026], Proposition `prop:parity`
  (lines 3299–3386 of `main.tex` at revision `692eb639f66fabe12b3fac5b697db8b930d4a225`),
  parity localization complexity bounds (exact at order `2`, two-sided at general even order).
  Translating to odd layers here sharpens the general even-`2q` parity bound to an exact
  characterization; the subcube lower bound and Hamming threshold theorem are original
  extensions beyond `prop:parity`.
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

variable {ι : Type*} {s : Finset ι} {b : Bool} {k m q : ℕ}

/-- Suppose that in a subcube with free coordinates `s`, the support contains
a whole parity class but misses a point `a`. Even for arbitrary masses elsewhere,
the dimension of that subcube bounds the hidden budget from below. -/
theorem localizationComplexity_parity_lower [Finite ι] {p : PMF (ι → Bool)}
    {a : ι → Bool} (ha : a ∉ p.support)
    (hall : ∀ x, (∀ i ∉ s, x i = a i) → parityOn s x = b → x ∈ p.support)
    (h : localizationComplexity k p ≤ m) : s.card ≤ k * 2 ^ m := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨P, hp, hn, hz⟩ := localizationComplexity_le_imp_exists_energy h
  let fix (x : ι → Bool) (i) := if i ∈ s then x i else a i
  let E (x) := P (fix x)
  have hd : E ∈ lowDegree ℝ ι (k * 2 ^ m) := by
    apply comp_mem_lowDegree (φ := fix) _ hp
    intro i
    by_cases hi : i ∈ s
    · simpa only [fix, ite_eq_left hi] using bitVal_mem_lowDegree (R := ℝ) i
    simpa only [fix, ite_eq_right hi] using const_mem_lowDegree (ι := ι) 1 (bitVal ℝ (a i))
  have hpos : 0 < E a := by
    have he : fix a = a := by
      funext i
      simp [fix]
    unfold E
    rw [he]
    exact (hn a).lt_of_ne (Ne.symm (mt (hz a).mp ha))
  have hsum : 0 < ∑ x, E x :=
    Finset.sum_pos' (fun x _ => hn (fix x)) ⟨a, Finset.mem_univ _, hpos⟩
  have he : ∑ x, E x * chi ℝ s x = (∑ x, E x) * signVal (!b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [chi_eq_signVal_parityOn]
    by_cases hpar : parityOn s x = b
    · have hfix : parityOn s (fix x) = parityOn s x :=
        parityOn_congr fun i hi => ite_eq_left hi
      have he : E x = 0 :=
        (hz _).mpr (hall (fix x) (fun i hi => ite_eq_right hi) (hfix.trans hpar))
      rw [he, zero_mul, zero_mul]
    rw [Bool.eq_not_of_ne hpar]
  by_contra! hlt
  have hf := fourierCoeff_eq_zero_of_mem_lowDegree hd hlt
  rw [fourierCoeff_eq_sum, he] at hf
  exact div_ne_zero (mul_ne_zero hsum.ne' (by cases b <;> simp)) (by positivity) hf

private def mismatchCount (s : Finset ι) (y x : ι → Bool) : ℕ :=
  (s.filter fun i => (x + y) i = true).card

private theorem mismatchCount_mem_lowDegree (s : Finset ι) (y : ι → Bool) (m : ℕ) :
    (fun z : (ι ⊕ Fin m) → Bool => (mismatchCount s y (z ∘ Sum.inl) : ℝ)) ∈
      lowDegree ℝ (ι ⊕ Fin m) 1 := by
  let f (i : ι) (z : (ι ⊕ Fin m) → Bool) := bitVal ℝ (z (Sum.inl i) + y i)
  have hf (i : ι) : f i ∈ lowDegree ℝ (ι ⊕ Fin m) 1 := by
    cases hy : y i
    · simpa [f, hy, Bool.add_eq_xor] using
        bitVal_mem_lowDegree (R := ℝ) (Sum.inl (β := Fin m) i)
    · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) (Sum.inl (β := Fin m) i))
        using 1
      funext z
      cases hx : z (Sum.inl i) <;> simp [f, hy, hx, Bool.add_eq_xor]
  convert sum_mem_lowDegree s (fun i _ => hf i) using 1
  funext z
  simp only [Finset.sum_apply, f, bitVal, Finset.sum_boole, mismatchCount, Pi.add_apply,
    Function.comp_apply]

private theorem index_mem_lowDegree (ι : Type*) (m : ℕ) :
    (fun z : (ι ⊕ Fin m) → Bool => ((equivFin m (z ∘ Sum.inr)).val : ℝ)) ∈
      lowDegree ℝ (ι ⊕ Fin m) 1 := by
  have hf (i : Fin m) := Submodule.smul_mem _ ((2 : ℝ) ^ i.val)
    (bitVal_mem_lowDegree (R := ℝ) (Sum.inr (α := ι) i))
  convert sum_mem_lowDegree Finset.univ (fun i _ => hf i) using 1
  funext z
  rw [val_equivFin_eq_sum, Nat.cast_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  cases z (Sum.inr i) <;> simp

private noncomputable def gap (s : Finset ι) (y : ι → Bool) (m : ℕ) (r : Fin q)
    (t : ℕ) (z : (ι ⊕ Fin m) → Bool) : ℝ :=
  (mismatchCount s y (z ∘ Sum.inl) : ℝ) -
    ((2 * (q * (equivFin m (z ∘ Sum.inr)).val + r.val) + 1 + t : ℕ) : ℝ)

private theorem gap_mem_lowDegree (s : Finset ι) (y : ι → Bool) (m : ℕ) (r : Fin q) (t : ℕ) :
    gap s y m r t ∈ lowDegree ℝ (ι ⊕ Fin m) 1 := by
  have h := Submodule.smul_mem _ (q : ℝ) (index_mem_lowDegree ι m)
  have h' := Submodule.smul_mem _ (2 : ℝ)
    (Submodule.add_mem _ h (const_mem_lowDegree 1 (r.val : ℝ)))
  convert Submodule.sub_mem _ (mismatchCount_mem_lowDegree s y m)
    (Submodule.add_mem _ (Submodule.add_mem _ h' (const_mem_lowDegree 1 1))
      (const_mem_lowDegree 1 (t : ℝ))) using 1
  funext z
  simp [gap, mul_add]

private theorem adjacent_nonneg (w a d : ℕ) (hd : d ≤ 1) :
    0 ≤ ((w : ℝ) - (a : ℝ)) * ((w : ℝ) - ((a + d : ℕ) : ℝ)) := by
  rcases le_or_gt w a with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))
      (sub_nonpos.mpr (Nat.cast_le.mpr (by omega)))
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))
    (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))

private theorem block_iff (w j d t : ℕ) (hq : 0 < q) (hd : d ≤ 1) :
    (∃ r : Fin q, w = 2 * (q * j + r.val) + 1 + t ∨
      w = 2 * (q * j + r.val) + 1 + (t + d)) ↔
      (t < w ∧ (d = 1 ∨ (w - t) % 2 = 1)) ∧ (w - (t + 1)) / 2 / q = j := by
  constructor
  · rintro ⟨r, hr⟩
    have hw : (w - (t + 1)) / 2 = q * j + r.val := by omega
    refine ⟨by omega, ?_⟩
    rw [hw, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  rintro ⟨hw, rfl⟩
  refine ⟨⟨(w - (t + 1)) / 2 % q, Nat.mod_lt _ hq⟩, ?_⟩
  have he := Nat.div_add_mod ((w - (t + 1)) / 2) q
  dsimp only
  omega

private theorem exists_block_energy (s : Finset ι) (y : ι → Bool) (m : ℕ)
    (hq : 0 < q) (t d : ℕ) (hd : d ≤ 1) :
    ∃ E ∈ lowDegree ℝ (ι ⊕ Fin m) (2 * q), (∀ z, 0 ≤ E z) ∧
      ∀ z, E z = 0 ↔
        (t < mismatchCount s y (z ∘ Sum.inl) ∧
          (d = 1 ∨ (mismatchCount s y (z ∘ Sum.inl) - t) % 2 = 1)) ∧
        (mismatchCount s y (z ∘ Sum.inl) - (t + 1)) / 2 / q =
          (equivFin m (z ∘ Sum.inr)).val := by
  let g := gap s y m (q := q)
  refine ⟨∏ r : Fin q, g r t * g r (t + d), ?_, ?_, ?_⟩
  · have hp := prod_mem_lowDegree Finset.univ (fun r _ => mul_mem_lowDegree
      (gap_mem_lowDegree s y m (q := q) r t) (gap_mem_lowDegree s y m r (t + d)))
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.mul_comm q, g] using hp
  · intro z
    rw [Finset.prod_apply]
    refine Finset.prod_nonneg fun r _ => ?_
    simp only [Pi.mul_apply, g, gap, ← Nat.add_assoc]
    exact adjacent_nonneg _ _ d hd
  intro z
  rw [← block_iff _ _ d t hq hd, Finset.prod_apply, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Pi.mul_apply, g, gap, mul_eq_zero, sub_eq_zero,
    Nat.cast_inj]

variable [Finite ι] {A : Finset (ι → Bool)}

private theorem block_upper (hA : A.Nonempty) (s : Finset ι) (y : ι → Bool)
    (hq : 0 < q) (t d : ℕ) (hd : d ≤ 1) (hcap : s.card - t ≤ 2 * q * 2 ^ m)
    (ha : ∀ x, x ∈ A ↔ t < mismatchCount s y x ∧ (d = 1 ∨ (mismatchCount s y x - t) % 2 = 1)) :
    localizationComplexity (2 * q) (uniformOfFinset A hA) ≤ m := by
  obtain ⟨E, hE, hn, hz⟩ := exists_block_energy s y m hq t d hd
  let index (x) := (mismatchCount s y x - (t + 1)) / 2 / q
  let w (x) := (equivFin m).symm ⟨index x % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
  apply localizationComplexity_uniform_le_of_graph A hA w hE hn
  intro x v
  have hc : index x < 2 ^ m := by
    have hle : mismatchCount s y x ≤ s.card := Finset.card_filter_le _ _
    have hpos : 0 < 2 ^ m * q := Nat.mul_pos (by positivity) hq
    rw [Nat.mul_assoc, Nat.mul_comm q] at hcap
    exact (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have hw : w x = v ↔ index x = (equivFin m v).val := by
    rw [← (equivFin m).injective.eq_iff, Fin.ext_iff]
    simp only [w, Equiv.apply_symm_apply, Nat.mod_eq_of_lt hc]
  rw [hw, hz, ha]
  rfl

/-- **Sharp parity budget.** A uniform parity constraint on a set `s` of
visible coordinates admits an order-`2q` lift with at most `m` hidden bits exactly
when the `2 ^ m` hidden strings can cover its `s.card` coordinates at rate `2q`. -/
theorem localizationComplexity_uniform_parity_le_iff (hA : A.Nonempty)
    (ha : ∀ x, x ∈ A ↔ parityOn s x = b) :
    localizationComplexity (2 * q) (uniformOfFinset A hA) ≤ m ↔ s.card ≤ 2 * q * 2 ^ m := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hb : b = false :=
      ((parityOn_empty _).symm.trans ((ha hA.choose).mp hA.choose_spec)).symm
    subst hb
    have hloc : IsKLocal (2 * q) (uniformOfFinset A hA) :=
      isKLocal_uniformOfFinset_of_energy A hA (Submodule.zero_mem _) (fun _ => le_rfl) fun x => by
        simp [ha]
    simp [localizationComplexity_eq_zero_iff.mpr hloc]
  let a := hA.choose
  have ha' : a ∈ A := hA.choose_spec
  obtain ⟨i, hi⟩ := hs
  let y := Function.update a i (!(a i))
  have hy : parityOn s y = !b := by
    unfold y
    rw [parityOn_update_not hi, (ha a).mp ha']
  constructor
  · refine localizationComplexity_parity_lower (b := b) (a := y) ?_
      (fun x _ hx => (mem_support_uniformOfFinset_iff hA x).mpr ((ha x).mpr hx))
    intro h
    have he := (ha y).mp ((mem_support_uniformOfFinset_iff hA y).mp h)
    rw [hy] at he
    simp at he
  intro hcap
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Nat.mul_zero, Nat.zero_mul] at hcap
    omega
  apply block_upper hA s y hq 0 0 (by decide) hcap
  intro x
  have he : mismatchCount s y x % 2 = 1 ↔ parityOn s x = b := by
    rw [← decide_eq_true_eq (p := mismatchCount s y x % 2 = 1)]
    change parityOn s (x + y) = true ↔ _
    rw [parityOn_add, hy]
    cases b <;> cases parityOn s x <;> decide
  rw [ha, ← he]
  omega

/-- **Sharp Hamming threshold budget.** An input is accepted when more than `t`
bits in `s` differ from a fixed pattern `y`. This includes disjunctions of literals
at `t = 0` and strict majority at `t = s.card / 2`. The cost depends only on the
number `s.card - t` of accepted layers, even with additional free visible bits. -/
theorem localizationComplexity_uniform_threshold_le_iff (hA : A.Nonempty)
    (s : Finset ι) (y : ι → Bool) (t : ℕ)
    (ha : ∀ x, x ∈ A ↔ t < (s.filter fun i => x i ≠ y i).card) :
    localizationComplexity (2 * q) (uniformOfFinset A hA) ≤ m ↔ s.card - t ≤ 2 * q * 2 ^ m := by
  classical
  have hts : t < s.card :=
    ((ha hA.choose).mp hA.choose_spec).trans_le (Finset.card_filter_le _ _)
  constructor
  · obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq hts.le
    let a (i) := if i ∈ T then !(y i) else y i
    rw [← ht, ← Finset.card_sdiff_of_subset hT]
    apply localizationComplexity_parity_lower (b := !(parityOn (s \ T) y)) (a := a)
    · intro h
      have hgt := (ha a).mp ((mem_support_uniformOfFinset_iff hA a).mp h)
      have he : (s.filter fun i => a i ≠ y i) = T := by
        ext i
        by_cases hi : i ∈ T
        · simp [a, hi, hT hi]
        simp [a, hi]
      rw [he, ht] at hgt
      exact lt_irrefl _ hgt
    intro x hx hp
    rw [mem_support_uniformOfFinset_iff, ha, ← ht]
    have hsub : T ⊆ s.filter fun i => x i ≠ y i := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨hT hi, ?_⟩
      rw [hx i (by simp [hi])]
      simp [a, hi]
    by_contra! hle
    have he := Finset.eq_of_subset_of_card_le hsub hle
    have heq : parityOn (s \ T) x = parityOn (s \ T) y := by
      refine parityOn_congr fun i hi => ?_
      obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
      by_contra hne
      apply hn
      rw [he]
      exact Finset.mem_filter.mpr ⟨hi, hne⟩
    rw [heq] at hp
    simp at hp
  intro hcap
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [Nat.mul_zero, Nat.zero_mul] at hcap
    omega
  apply block_upper hA s y hq t 1 le_rfl hcap
  intro x
  have hbit (u v : Bool) : u + v = true ↔ u ≠ v := by cases u <;> cases v <;> decide
  simp only [ha, mismatchCount, Pi.add_apply, hbit, true_or, and_true]

end Cslib.BitString
