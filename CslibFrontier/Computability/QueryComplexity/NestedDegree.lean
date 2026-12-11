/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Computability.QueryComplexity.Midrijanis
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction

/-!
# A local degree bound for nested Boolean functions

A family `F` is nested when `a ≤ b` implies `F a x ≤ F b x` at every input `x`. The local degree
of a coordinate `i` is the largest size of a Fourier support containing it in any member of `F`.
Give a relevant coordinate of local degree `k` weight `2 ^ (-k)` and an irrelevant one weight zero.
The sum of the weights is at most `20`, independently of the number of inputs and family members.

This original extension uses the restriction method of [Wellens2022], §3.3. Fixing one bit
preserves or increases the weight of each other coordinate on average. Choose a largest Fourier
support of size `d` and fix its bits so the total weight outside the support does not decrease.
The weight charged for these bits is at most `d / 2 ^ d`.

The indicator of the fibre at an input tests whether all family members retain their values.
Nesting makes this indicator the difference of two members, allowing the constants zero and one.
Thus it has degree at most `d`, and its block sensitivity at that input is at most `2 * d ^ 2`.
By the maximal support argument of [Midrijanis2004], fixing the chosen support lowers this
block sensitivity bound by one. Since the charges `d / 2 ^ d` grow as `d` falls to one, the
worst case spends `2 * d ^ 2 - 2 * (d - 1) ^ 2` blocks at each degree. The budget below sums
these charges in closed form.

## Main definitions

* `Cslib.QueryComplexity.supportsAt` collects a family's Fourier supports containing a coordinate.

## Main results

* `Cslib.QueryComplexity.supportsAt_nonempty_iff` characterizes relevance by Fourier support.
* `Cslib.QueryComplexity.sum_inv_two_pow_le_of_nested` bounds the sum of the weights by `20`,
  even when the exponents are arbitrary upper bounds on the local degrees.

## References

* [Midrijanis2004], Lemma 3.
* [NisanSzegedy1994], the quadratic bound on block sensitivity.
* [Wellens2022], §3.3.
-/

public section

namespace Cslib

open Finset BitString

namespace QueryComplexity

variable {n : ℕ} {α : Type*}

open scoped Classical in
/-- Fourier supports containing `i` that occur in any member of the Boolean family `F`. -/
noncomputable def supportsAt (F : α → BooleanFunction n) (i : Fin n) :
    Finset (Finset (Fin n)) :=
  {S | i ∈ S ∧ ∃ a, fourierCoeff (fun x => bitVal ℝ (F a x)) S ≠ 0}

/-- Membership in the family of Fourier supports at a coordinate. -/
@[simp] theorem mem_supportsAt {F : α → BooleanFunction n} {i : Fin n} {S : Finset (Fin n)} :
    S ∈ supportsAt F i ↔ i ∈ S ∧ ∃ a, fourierCoeff (fun x => bitVal ℝ (F a x)) S ≠ 0 := by
  simp [supportsAt]

/-- A coordinate lies in a support exactly when flipping it can change a family member. -/
theorem supportsAt_nonempty_iff (F : α → BooleanFunction n) (i : Fin n) :
    (supportsAt F i).Nonempty ↔ ∃ a x, F a (Function.update x i (!x i)) ≠ F a x := by
  simp only [Finset.Nonempty, mem_supportsAt, ← exists_and_left]
  rw [exists_comm]
  refine exists_congr fun a => (exists_mem_fourierCoeff_ne_zero_iff
    (fun x => bitVal ℝ (F a x)) i).trans (exists_congr fun x => ?_)
  cases F a (Function.update x i (!x i)) <;> cases F a x <;> simp

private noncomputable def weightAt (F : α → BooleanFunction n) (i : Fin n) : ℝ :=
  if (supportsAt F i).Nonempty then (2 : ℝ)⁻¹ ^ (supportsAt F i).sup card else 0

private theorem weightAt_nonneg (F : α → BooleanFunction n) (i : Fin n) : 0 ≤ weightAt F i := by
  unfold weightAt
  split <;> positivity

/-- A restricted support comes from a larger support unless it survives every setting of
the fixed bits. -/
private theorem support_of_restriction {F : α → BooleanFunction n} {i : Fin n}
    {T S : Finset (Fin n)} {z : BitString n}
    (hS : S ∈ supportsAt (fun a x => F a (T.piecewise z x)) i) :
    ∃ U ∈ supportsAt F i, S ⊆ U ∧
      (S = U → ∀ y, S ∈ supportsAt (fun a x => F a (T.piecewise y x)) i) := by
  obtain ⟨hi, a, h⟩ := mem_supportsAt.mp hS
  simp only [← piecewise_compl T, fourierCoeff_piecewise (fun x => bitVal ℝ (F a x))] at h
  obtain ⟨U, hU, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  have hUS := (mem_filter.1 hU).2
  have hs : S ⊆ U := hUS ▸ inter_subset_left
  by_cases hlt : ∃ V ∈ supportsAt F i, S ⊂ V
  · obtain ⟨V, hv, hV⟩ := hlt
    exact ⟨V, hv, hV.1, fun e => (hV.ne e).elim⟩
  refine ⟨U, mem_supportsAt.mpr ⟨hs hi, a, left_ne_zero_of_mul hu⟩, hs, ?_⟩
  rintro rfl y
  refine mem_supportsAt.mpr ⟨hi, a, ?_⟩
  simp only [← piecewise_compl T, fourierCoeff_piecewise (fun x => bitVal ℝ (F a x))]
  rw [sum_eq_single_of_mem S hU]
  · simpa [sdiff_eq_empty_iff_subset.mpr (inter_eq_left.mp hUS)] using hu
  intro V hV hne
  have hsv : S ⊆ V := (mem_filter.1 hV).2 ▸ inter_subset_left
  have he : fourierCoeff (fun x => bitVal ℝ (F a x)) V = 0 :=
    by_contra fun hc => hlt ⟨V, mem_supportsAt.mpr ⟨hsv hi, a, hc⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨hsv, hne.symm⟩⟩
  rw [he, zero_mul]

/-- A surviving coordinate doubles its weight if some other setting makes it irrelevant. -/
private theorem weightAt_le_of_restriction (F : α → BooleanFunction n) (i : Fin n)
    (T : Finset (Fin n)) (z : BitString n)
    (hz : (supportsAt (fun a x => F a (T.piecewise z x)) i).Nonempty) :
    weightAt F i ≤ weightAt (fun a x => F a (T.piecewise z x)) i ∧
      ∀ y, ¬(supportsAt (fun a x => F a (T.piecewise y x)) i).Nonempty →
        2 * weightAt F i ≤ weightAt (fun a x => F a (T.piecewise z x)) i := by
  obtain ⟨S, hs, he⟩ := exists_mem_eq_sup _ hz card
  obtain ⟨U, hu, hSU, hy⟩ := support_of_restriction hs
  have hm := le_sup (f := card) hu
  simp only [weightAt, ite_eq_left hz,
    ite_eq_left (show (supportsAt F i).Nonempty from ⟨U, hu⟩), he]
  refine ⟨pow_le_pow_of_le_one (by norm_num) (by norm_num) ((card_le_card hSU).trans hm), ?_⟩
  intro y hn
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hSU, fun e => hn ⟨S, hy e y⟩⟩)
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    (Nat.succ_le_of_lt (hlt.trans_le hm))
  rw [pow_succ] at h
  linarith

private theorem weightAt_le_branches (F : α → BooleanFunction n) {i j : Fin n} (hij : i ≠ j) :
    2 * weightAt F i ≤ weightAt (fun a x => F a (Function.update x j false)) i +
      weightAt (fun a x => F a (Function.update x j true)) i := by
  let G (b : Bool) : α → BooleanFunction n := fun a x => F a (Function.update x j b)
  by_cases hi : (supportsAt F i).Nonempty
  · obtain ⟨a, x, hx⟩ := (supportsAt_nonempty_iff F i).mp hi
    have h (b : Bool) (hb : (supportsAt (G b) i).Nonempty) :
        weightAt F i ≤ weightAt (G b) i ∧
          (¬(supportsAt (G (!b)) i).Nonempty → 2 * weightAt F i ≤ weightAt (G b) i) := by
      have hz := weightAt_le_of_restriction F i {j} (fun _ => b)
        (by simpa only [piecewise_singleton] using hb)
      simpa only [piecewise_singleton] using And.intro hz.1 (hz.2 fun _ => !b)
    have hb : (supportsAt (G (x j)) i).Nonempty := by
      refine (supportsAt_nonempty_iff _ _).mpr ⟨a, x, ?_⟩
      simpa only [G, Function.update_comm hij, Function.update_eq_self] using hx
    suffices 2 * weightAt F i ≤ weightAt (G (x j)) i + weightAt (G (!x j)) i by
      cases hj : x j <;> simpa only [hj, G, Bool.not_true, Bool.not_false, add_comm] using this
    by_cases hc : (supportsAt (G (!x j)) i).Nonempty
    · rw [two_mul]
      exact add_le_add (h _ hb).1 (h _ hc).1
    exact (h _ hb).2 hc |>.trans (le_add_of_nonneg_right (weightAt_nonneg _ _))
  simp only [weightAt, ite_eq_right hi, mul_zero]
  exact add_nonneg (weightAt_nonneg _ _) (weightAt_nonneg _ _)

/-- Choose the fixed bits one by one, preserving the total weight on `s`. -/
private theorem exists_restriction_le_sum_weightAt (F : α → BooleanFunction n)
    (s T : Finset (Fin n)) (h : Disjoint s T) :
    ∃ z : BitString n, ∑ i ∈ s, weightAt F i ≤
      ∑ i ∈ s, weightAt (fun a x => F a (T.piecewise z x)) i := by
  induction T using Finset.induction_on generalizing F with
  | empty => exact ⟨fun _ => false, by simp⟩
  | @insert j T hj ih =>
    rw [disjoint_insert_right] at h
    obtain ⟨b, hb⟩ : ∃ b : Bool, ∑ i ∈ s, weightAt F i ≤
        ∑ i ∈ s, weightAt (fun a x => F a (Function.update x j b)) i := by
      have hw := sum_le_sum (s := s) fun i hi => weightAt_le_branches F
        (show i ≠ j from fun e => h.1 (e ▸ hi))
      rw [← mul_sum, sum_add_distrib] at hw
      by_contra! hn
      linarith [hn false, hn true]
    obtain ⟨z, hz⟩ := ih (fun a x => F a (Function.update x j b)) h.2
    refine ⟨Function.update z j b, (hb.trans hz).trans_eq ?_⟩
    have he (x : BitString n) : T.piecewise (Function.update z j b) x = T.piecewise z x :=
      T.piecewise_congr (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _)
        fun _ _ => rfl
    simp only [piecewise_insert, he, Function.update_self]

open scoped Classical in
private noncomputable def fibre (F : α → BooleanFunction n) (x : BitString n) : BooleanFunction n :=
  fun y => decide (∀ a, F a y = F a x)

private theorem fibre_true_iff {F : α → BooleanFunction n} {x y : BitString n} :
    fibre F x y = true ↔ ∀ a, F a y = F a x := by
  simp [fibre]

private theorem blockSensitivityAt_fibre_restrict (F : α → BooleanFunction n) {a : α}
    {S : Finset (Fin n)}
    (hS : S.Nonempty) (hf : fourierCoeff (fun x => bitVal ℝ (F a x)) S ≠ 0)
    (hmax : ∀ T, S ⊂ T → fourierCoeff (fun x => bitVal ℝ (F a x)) T = 0)
    (z x : BitString n) :
    blockSensitivityAt (fibre (fun a y => F a (S.piecewise z y)) x) x + 1 ≤
      blockSensitivityAt (fibre F (S.piecewise z x)) (S.piecewise z x) := by
  obtain ⟨B, hB, hb⟩ := exists_isSensitiveBlock_subset_of_fourierCoeff_maximal
    (f := F a) hS hf hmax (S.piecewise z x)
  have h : IsSensitiveBlock (fibre F (S.piecewise z x)) (S.piecewise z x) B := by
    intro he
    have hf' : fibre F (S.piecewise z x) (S.piecewise z x) = true :=
      fibre_true_iff.mpr fun _ => rfl
    exact hb (fibre_true_iff.mp (he.trans hf') a)
  have heq : fibre (fun a y => F a (S.piecewise z y)) x =
      (fun y => fibre F (S.piecewise z x) (S.piecewise z y)) := rfl
  rw [heq]
  exact blockSensitivityAt_comp_piecewise_add_one_le z x hB h

variable [LinearOrder α]

/-- The smallest family member true at `x` suffices to check all members true there.
The finite cube guarantees a minimum even when the index type is infinite. -/
private theorem exists_upper_cut {F : α → BooleanFunction n} (hF : Monotone F) {d : ℕ}
    (hd : ∀ a, degree (F a) ≤ d) (x : BitString n) :
    ∃ f : BooleanFunction n, degree f ≤ d ∧
      ∀ y, f y = true ↔ ∀ a, F a x = true → F a y = true := by
  by_cases h : ∃ a, F a x = true
  · obtain ⟨a, ha, hmin⟩ := exists_minimalFor_of_wellFoundedLT _ F h
    refine ⟨F a, hd a, fun y => ⟨fun hya b hb => ?_, fun H => H a ha⟩⟩
    have hle : F a ≤ F b := (le_total a b).elim (fun e => hF e) (fun e => hmin hb (hF e))
    exact Bool.le_iff_imp.mp (hle y) hya
  exact ⟨fun _ => true, degree_le_iff_mem_lowDegree.mpr (const_mem_lowDegree d _),
    fun _ => ⟨fun _ a ha => (h ⟨a, ha⟩).elim, fun _ => rfl⟩⟩

private theorem degree_fibre_le {F : α → BooleanFunction n} (hF : Monotone F) {d : ℕ}
    (hd : ∀ a, degree (F a) ≤ d) (x : BitString n) :
    degree (fibre F x) ≤ d := by
  obtain ⟨f, hf, hT⟩ := exists_upper_cut hF hd x
  let G : αᵒᵈ → BooleanFunction n := fun a y => !F (OrderDual.ofDual a) y
  have hG : Monotone G := by
    intro a b hab y
    have hle : F (OrderDual.ofDual b) y ≤ F (OrderDual.ofDual a) y := hF hab y
    unfold G
    rw [Bool.le_iff_imp, Bool.not_eq_true', Bool.not_eq_true',
      ← Bool.not_eq_true, ← Bool.not_eq_true]
    exact mt (Bool.le_iff_imp.mp hle)
  obtain ⟨g, hg, hZ⟩ := exists_upper_cut hG (fun a => (degree_not _).trans_le (hd _)) x
  have hZ' (y : BitString n) : g y = true ↔ ∀ a, F a x = false → F a y = false := by
    simpa only [G, Bool.not_eq_true', OrderDual.forall, OrderDual.ofDual_toDual] using hZ y
  have he : (fun y => bitVal ℝ (fibre F x y)) =
      (fun y => bitVal ℝ (f y)) - (1 - fun y => bitVal ℝ (g y)) := by
    funext y
    have heq : fibre F x y = true ↔ f y = true ∧ g y = true := by
      rw [fibre_true_iff, hT, hZ']
      refine ⟨fun h => ⟨fun a ha => (h a).trans ha, fun a ha => (h a).trans ha⟩, fun h a => ?_⟩
      cases ha : F a x
      · exact h.2 a ha
      · exact h.1 a ha
    have hn : f y = true ∨ g y = true := by
      rw [hT, hZ']
      by_contra! h
      obtain ⟨⟨a, ha, hya⟩, ⟨b, hb, hyb⟩⟩ := h
      rcases le_total a b with h | h
      · have hle := hF h x
        simp [ha, hb, Bool.le_iff_imp] at hle
      · have hle := hF h y
        simp [hya, hyb, Bool.le_iff_imp] at hle
    simp only [Pi.sub_apply, Pi.one_apply]
    cases hf' : f y <;> cases hg' : g y <;> cases hh : fibre F x y <;>
      simp [hf', hg', hh] at heq hn ⊢
  rw [degree_le_iff_mem_lowDegree, he]
  exact Submodule.sub_mem _ (degree_le_iff_mem_lowDegree.mp hf)
    (one_sub_mem_lowDegree (degree_le_iff_mem_lowDegree.mp hg))

/-- The cumulative charge up to degree `d`, less the charge of the `2 * d ^ 2 - b` blocks
already spent at degree `d`. The omitted tail is `(4 * d ^ 2 + 14 * d + 20) / 2 ^ d`. -/
private noncomputable def budget (d b : ℕ) : ℝ :=
  20 - (4 * (d : ℝ) ^ 2 + 14 * d + 20 + (2 * (d : ℝ) ^ 2 - b) * d) * 2⁻¹ ^ d

private theorem budget_degree_succ (d b c : ℕ) (hbc : c ≤ b) (hc : c ≤ 2 * d ^ 2) :
    budget d c ≤ budget (d + 1) b := by
  have he : budget (d + 1) b - budget d c =
      ((2 * (d : ℝ) ^ 2 - c) * (d - 1) + (b - (c : ℝ)) * (d + 1)) *
        (2 : ℝ)⁻¹ ^ (d + 1) := by
    unfold budget
    rw [pow_succ]
    push_cast
    ring
  rw [← sub_nonneg, he]
  have hbc' : 0 ≤ (b : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hbc)
  cases d with
  | zero =>
    have : c = 0 := by simpa using hc
    simp [this]
  | succ d =>
    have hc' : 0 ≤ 2 * ((d + 1 : ℕ) : ℝ) ^ 2 - c := sub_nonneg.mpr (by exact_mod_cast hc)
    have hd' : 0 ≤ ((d + 1 : ℕ) : ℝ) - 1 := by simp
    positivity

private theorem budget_blocks_succ (d b : ℕ) :
    budget d b + (d : ℝ) * 2⁻¹ ^ d = budget d (b + 1) := by
  unfold budget
  push_cast
  ring

private theorem budget_le_twenty (d : ℕ) : budget d (2 * d ^ 2) ≤ 20 := by
  unfold budget
  push_cast
  rw [sub_self, zero_mul, add_zero]
  exact sub_le_self _ (by positivity)

private theorem blockSensitivityAt_fibre_le {F : α → BooleanFunction n} (hF : Monotone F) {d : ℕ}
    (hd : ∀ a, degree (F a) ≤ d) (x : BitString n) :
    blockSensitivityAt (fibre F x) x ≤ 2 * d ^ 2 :=
  (blockSensitivityAt_le_blockSensitivity _ _).trans <|
    (blockSensitivity_le_two_mul_degree_sq _).trans <|
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (degree_fibre_le hF hd x) _)

private theorem sum_weightAt_le_budget (d b : ℕ) (F : α → BooleanFunction n)
    (hF : Monotone F) (hd : ∀ a, degree (F a) ≤ d)
    (hb : ∀ x, blockSensitivityAt (fibre F x) x ≤ b) :
    ∑ i, weightAt F i ≤ budget d b := by
  induction d generalizing b F with
  | zero =>
    have hw (i : Fin n) : ¬(supportsAt F i).Nonempty := by
      rintro ⟨S, hS⟩
      obtain ⟨hi, a, ha⟩ := mem_supportsAt.mp hS
      exact (card_pos.mpr ⟨i, hi⟩).not_ge
        ((card_le_totalDegree_of_fourierCoeff_ne_zero ha).trans (hd a))
    simp [weightAt, hw, budget]
  | succ d ih =>
    induction b using Nat.strong_induction_on generalizing F with
    | ind b ihb =>
      -- A drop in degree also caps the remaining number of blocks.
      by_cases hl : ∀ a, degree (F a) ≤ d
      · exact (ih (min b (2 * d ^ 2)) F hF hl fun x =>
          le_min (hb x) (blockSensitivityAt_fibre_le hF hl x)).trans
            (budget_degree_succ _ _ _ (min_le_left ..) (min_le_right ..))
      push Not at hl
      obtain ⟨a, ha⟩ := hl
      obtain ⟨S, hcard, hs⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero
        (f := fun x => bitVal ℝ (F a x)) (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) ha))
      have he : #S = d + 1 := hcard.trans (le_antisymm (hd a) ha)
      have hm (T) (ht : S ⊂ T) : fourierCoeff (fun x => bitVal ℝ (F a x)) T = 0 :=
        fourierCoeff_eq_zero_of_mem_lowDegree (degree_le_iff_mem_lowDegree.mp (hd a))
          (he.symm.trans_lt (card_lt_card ht))
      -- Charge the variables of a maximum support and preserve all remaining weight.
      obtain ⟨z, hz⟩ := exists_restriction_le_sum_weightAt F (univ \ S) S sdiff_disjoint
      let G : α → BooleanFunction n := fun a x => F a (S.piecewise z x)
      have hdec (x) : blockSensitivityAt (fibre G x) x + 1 ≤ b :=
        (blockSensitivityAt_fibre_restrict F (a := a) (card_pos.mp (by omega)) hs hm z x).trans
          (hb _)
      have hpos : 0 < b := Nat.zero_lt_of_lt (hdec z)
      have hg (a) : degree (G a) ≤ d + 1 :=
        degree_le_iff_mem_lowDegree.mpr
          (piecewise_mem_lowDegree (degree_le_iff_mem_lowDegree.mp (hd a)) S z)
      have hw : ∑ i ∈ S, weightAt F i ≤ ((d + 1 : ℕ) : ℝ) * 2⁻¹ ^ (d + 1) := by
        rw [← he, ← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun i hi => ?_
        have hi' : S ∈ supportsAt F i := mem_supportsAt.mpr ⟨hi, a, hs⟩
        rw [weightAt, ite_eq_left (show (supportsAt F i).Nonempty from ⟨S, hi'⟩)]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_sup hi')
      rw [← sum_sdiff (subset_univ S)]
      refine (add_le_add (hz.trans ?_) hw).trans_eq
        ((budget_blocks_succ (d + 1) (b - 1)).trans (by rw [Nat.sub_add_cancel hpos]))
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        weightAt_nonneg G i).trans (ihb (b - 1) (by omega) G
          (fun _ _ h x => hF h _) hg fun x => Nat.le_sub_one_of_lt (hdec x))

/-- For a nested family of Boolean functions, the sum of `2 ^ (-q i)` over relevant coordinates
is at most `20` whenever `q i` bounds the size of each Fourier support containing `i` in any
member. This is an original extension of the Boolean restriction argument. -/
theorem sum_inv_two_pow_le_of_nested (F : α → BooleanFunction n) (hF : Monotone F)
    (s : Finset (Fin n)) (q : Fin n → ℕ)
    (hr : ∀ i ∈ s, ∃ a x, F a (Function.update x i (!x i)) ≠ F a x)
    (hq : ∀ i ∈ s, ∀ a, ∀ S : Finset (Fin n), i ∈ S →
      fourierCoeff (fun x => bitVal ℝ (F a x)) S ≠ 0 → #S ≤ q i) :
    ∑ i ∈ s, (2 : ℝ)⁻¹ ^ q i ≤ 20 := by
  have hd : ∀ a, degree (F a) ≤ n := fun a => degree_le_card _
  refine (sum_le_sum (g := weightAt F) ?_).trans <|
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => weightAt_nonneg F i).trans <|
      (sum_weightAt_le_budget n _ F hF hd (blockSensitivityAt_fibre_le hF hd)).trans
        (budget_le_twenty n)
  intro i hi
  rw [weightAt, ite_eq_left ((supportsAt_nonempty_iff F i).mpr (hr i hi))]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.sup_le fun S hS => ?_)
  obtain ⟨hiS, a, ha⟩ := mem_supportsAt.mp hS
  exact hq i hi a S hiS ha

end QueryComplexity

end Cslib
