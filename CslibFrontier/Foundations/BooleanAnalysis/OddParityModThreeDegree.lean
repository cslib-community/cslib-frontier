/-
Copyright (c) 2026 Daniel M. Borkhus and Liyang1145. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus, Liyang1145
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Sharp MOD₃ degree on the odd-parity hyperplane

The degree of a MOD₃ indicator restricted to a codimension-one affine subspace can be
as low as the ambient input length minus four. For `2m+2` input coordinates and residue
`(m+1) mod 3`, the odd-parity hyperplane attains degree `2m−2` in its first-coordinate
parametrization. This gives an infinite family of equality witnesses for the proposed
bound in CSLib Frontier issue #13414, not a lower bound on arbitrary affine subspaces.

The last bit makes a free weight `j` become `2 * (j / 2) + 1`. Möbius coefficients
are finite differences of the restricted weight sequence. Odd-order coefficients vanish;
the positive even orders are governed by the three-periodic differences of the residue
indicator. The top remaining coefficient is zero at the chosen residue, and the next
one is one.
-/

namespace Cslib.BitString

open Finset

private abbrev F₂ := ZMod 2

private def appendSum (n : ℕ) : (Fin n → F₂) →ₗ[F₂] (Fin (n + 1) → F₂) where
  toFun x := Fin.snoc x (∑ i, x i)
  map_add' x y := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [Pi.add_apply, Finset.sum_add_distrib]
    · simp
  map_smul' a x := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [Pi.smul_apply, Finset.mul_sum]
    · simp

/-- Parametrize the odd-weight affine hyperplane by its first `n` coordinates. -/
private def oddParityAffine (n : ℕ) : (Fin n → F₂) →ᵃ[F₂] (Fin (n + 1) → F₂) where
  toFun x := Fin.snoc x (1 + ∑ i, x i)
  linear := appendSum n
  map_vadd' p v := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [appendSum, vadd_eq_add, Finset.sum_add_distrib]
      ac_rfl
    · simp [appendSum, vadd_eq_add]

private theorem oddParityAffine_injective (n : ℕ) : Function.Injective (oddParityAffine n) := by
  intro x y h
  funext i
  have hi := congrFun h i.castSucc
  simpa [oddParityAffine] using hi

private theorem oddParityAffine_range (n : ℕ) :
    Set.range (oddParityAffine n) = {x | ∑ i, x i = 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [Set.mem_ofPred_eq, Fin.sum_univ_castSucc]
    simp only [oddParityAffine, AffineMap.coe_mk, Fin.snoc_castSucc, Fin.snoc_last]
    rw [add_comm (1 : F₂), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · intro hx
    refine ⟨fun i => x i.castSucc, ?_⟩
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [oddParityAffine, AffineMap.coe_mk, Fin.snoc_last]
      have h : (∑ i : Fin n, x i.castSucc) + x (Fin.last n) = 1 := by
        rw [← Fin.sum_univ_castSucc]
        exact hx
      rw [← h, add_comm (∑ i : Fin n, x i.castSucc) (x (Fin.last n)), add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · simp [oddParityAffine]

private def toBit {n : ℕ} (x : Fin n → F₂) (i : Fin n) : Bool := decide (x i = 1)

private theorem sum_bitVal {n : ℕ} (x : Fin n → Bool) :
    (∑ i, bitVal F₂ (x i)) = ((supportEquiv x).card : F₂) := by
  rw [supportEquiv_apply, ← sum_boole]
  rfl

private theorem bit_chart {n : ℕ} (x : Fin n → Bool) :
    toBit (oddParityAffine n (fun i => bitVal F₂ (x i))) =
      Fin.snoc x (decide ((supportEquiv x).card % 2 = 0)) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [toBit, oddParityAffine, AffineMap.coe_mk, Fin.snoc_last, sum_bitVal]
    have hc : (1 + ((supportEquiv x).card : F₂) = 1) ↔ (supportEquiv x).card % 2 = 0 := by
      have heq (z : F₂) : 1 + z = 1 ↔ z = 0 := by
        refine ⟨fun h => add_left_cancel (h.trans (add_zero (1 : F₂)).symm), ?_⟩
        rintro rfl
        exact add_zero _
      rw [heq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    by_cases h : (supportEquiv x).card % 2 = 0
    · rw [decide_eq_true (hc.mpr h), decide_eq_true h]
    · rw [decide_eq_false (hc.not.mpr h), decide_eq_false h]
  · simp only [toBit, oddParityAffine, AffineMap.coe_mk, Fin.snoc_castSucc]
    cases x i <;> decide

private def step (f : ℕ → F₂) (j : ℕ) : F₂ := f (j + 1) + f j

private def diffs : ℕ → (ℕ → F₂) → (ℕ → F₂)
  | 0, f => f
  | m + 1, f => diffs m (step f)

private theorem step_step (f : ℕ → F₂) (j : ℕ) :
    step (step f) j = f (j + 2) + f j := by
  unfold step
  change (f (j + 2) + f (j + 1)) + (f (j + 1) + f j) = _
  rw [add_assoc, ← add_assoc (f (j + 1))]
  simp [CharTwo.add_self_eq_zero]

private theorem step_four (f : ℕ → F₂) (j : ℕ) :
    diffs 4 f j = f (j + 4) + f j := by
  change step (step (step (step f))) j = _
  rw [step_step, step_step, step_step]
  rw [add_assoc, ← add_assoc (f (j + 2))]
  simp [CharTwo.add_self_eq_zero]

private def residue (a t : ℕ) : F₂ := if (2 * t + 1) % 3 = a % 3 then 1 else 0

private theorem diffs_add (n k : ℕ) (f : ℕ → F₂) :
    diffs (n + k) f = diffs n (diffs k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (step f)

private theorem diffs_add_three (m a : ℕ) (hm : 1 ≤ m) :
    diffs (m + 3) (residue a) = diffs m (residue a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h : diffs 4 (residue a) = diffs 1 (residue a) := by
    funext j
    rw [step_four]
    change residue a (j + 4) + residue a j = residue a (j + 1) + residue a j
    rw [show residue a (j + 4) = residue a (j + 1) by
      unfold residue
      rw [show (2 * (j + 4) + 1) % 3 = (2 * (j + 1) + 1) % 3 by omega]]
  change diffs (m + 4) (residue a) = diffs (m + 1) (residue a)
  rw [diffs_add m 4, diffs_add m 1, h]

private theorem lift_double (f : ℕ → F₂) :
    step (step (fun j => f (j / 2))) = fun j => step f (j / 2) := by
  funext j
  rw [step_step]
  simp only [step]
  rw [show (j + 2) / 2 = j / 2 + 1 by omega]

private theorem lift_diffs_even (m : ℕ) (f : ℕ → F₂) :
    diffs (2 * m) (fun j => f (j / 2)) = fun j => diffs m f (j / 2) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, diffs_add, show
      diffs 2 (fun j => f (j / 2)) = (fun j => step f (j / 2)) from lift_double f]
    exact ih (step f)

private theorem lift_diffs_odd_zero (m : ℕ) (f : ℕ → F₂) :
    diffs (2 * m + 1) (fun j => f (j / 2)) 0 = 0 := by
  rw [show 2 * m + 1 = 1 + 2 * m by omega, diffs_add, lift_diffs_even]
  change diffs m f 0 + diffs m f 0 = 0
  simp [CharTwo.add_self_eq_zero]

private theorem diffs_eq_mod (m a : ℕ) (hm : 0 < m) :
    diffs m (residue a) = diffs ((m - 1) % 3 + 1) (residue a) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m ≤ 3
    · rw [Nat.mod_eq_of_lt (by omega : m - 1 < 3), Nat.sub_add_cancel (by omega : 1 ≤ m)]
    · have hh : m - 3 + 3 = m := by omega
      have hr : (m - 1) % 3 = (m - 3 - 1) % 3 := by omega
      rw [← hh, diffs_add_three (m - 3) a (by omega), ih (m - 3) (by omega) (by omega)]
      congr 1
      omega

private theorem diff_high (m : ℕ) (hm : 2 ≤ m) :
    diffs m (residue (m + 1)) 0 = 0 ∧ diffs (m - 1) (residue (m + 1)) 0 = 1 := by
  rw [diffs_eq_mod m _ (by omega), diffs_eq_mod (m - 1) _ (by omega)]
  have hu : residue (m + 1) = residue ((m + 1) % 3) := by
    funext j
    simp [residue]
  rw [hu]
  have h : (m - 1) % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h₁ : (m - 1) % 3
  · rw [show (m + 1) % 3 = 2 by omega, show (m - 1 - 1) % 3 = 2 by omega]
    decide
  · rw [show (m + 1) % 3 = 0 by omega, show (m - 1 - 1) % 3 = 0 by omega]
    decide
  · rw [show (m + 1) % 3 = 1 by omega, show (m - 1 - 1) % 3 = 1 by omega]
    decide

private theorem subsetMobius_card {ι : Type*}
    (f : ℕ → F₂) (S : Finset ι) :
    subsetMobius (fun T => f T.card) S = diffs S.card f 0 := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp [subsetMobius, diffs]
  | @insert i S hi ih =>
    rw [subsetMobius_insert _ hi, card_insert_of_notMem hi]
    change subsetMobius (fun T => f (insert i T).card - f T.card) S =
      diffs S.card (step f) 0
    rw [← ih]
    unfold subsetMobius
    apply sum_congr rfl
    intro T hT
    simp only
    rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp hT h))]
    simp only [step, CharTwo.sub_eq_add]

private def oddParityExtend {n : ℕ} (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.snoc x (decide ((supportEquiv x).card % 2 = 0))

private theorem support_card_eq_sum {n : ℕ} (x : Fin n → Bool) :
    (supportEquiv x).card = ∑ i, (x i).toNat := by
  classical
  rw [supportEquiv_apply, card_eq_sum_ones, sum_filter]
  congr
  funext i
  cases x i <;> rfl

private theorem oddParityExtend_weight {n : ℕ} (x : Fin n → Bool) :
    (supportEquiv (oddParityExtend x)).card = 2 * ((supportEquiv x).card / 2) + 1 := by
  rw [support_card_eq_sum, Fin.sum_univ_castSucc]
  simp only [oddParityExtend, Fin.snoc_castSucc, Fin.snoc_last, ← support_card_eq_sum]
  by_cases h : (supportEquiv x).card % 2 = 0
  · rw [decide_eq_true h]
    change _ + 1 = _
    omega
  · rw [decide_eq_false h]
    change _ + 0 = _
    omega

private def modThreeIndicator {n : ℕ} (a : ℕ) (x : Fin n → Bool) : F₂ :=
  if (supportEquiv x).card % 3 = a % 3 then 1 else 0

private theorem oddParityCoeff {n : ℕ} (a : ℕ) (S : Finset (Fin n)) :
    subsetMobius (fun T => modThreeIndicator a (oddParityExtend fun i => decide (i ∈ T))) S =
      diffs S.card (fun j => residue a (j / 2)) 0 := by
  have hh (T : Finset (Fin n)) :
      supportEquiv (fun i => decide (i ∈ T)) = T := (supportEquiv (ι := Fin n)).apply_symm_apply T
  simp only [modThreeIndicator, oddParityExtend_weight, hh]
  exact subsetMobius_card (fun j => residue a (j / 2)) S

/-- The degree on the odd-parity hyperplane of `2*m+2` Boolean coordinates is exactly `2*m-2`
for the residue `(m+1) % 3`, in the coordinates obtained by dropping the last bit. -/
private theorem totalDegree_modThree_oddParity (m : ℕ) (hm : 2 ≤ m) :
    totalDegree (fun x : Fin (2 * m + 1) → Bool =>
      modThreeIndicator (m + 1) (oddParityExtend x)) = 2 * (m - 1) := by
  obtain ⟨htop, hlower⟩ := diff_high m hm
  apply le_antisymm
  · rw [totalDegree_le_iff_mem_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
    intro S hS
    rw [oddParityCoeff]
    have hcap : S.card ≤ 2 * m + 1 := by simpa using card_le_univ S
    obtain h | h | h : S.card = 2 * (m - 1) + 1 ∨ S.card = 2 * m ∨
        S.card = 2 * m + 1 := by omega
    · rw [h, lift_diffs_odd_zero]
    · rw [h, lift_diffs_even]
      exact htop
    · rw [h, lift_diffs_odd_zero]
  · by_contra! h
    let T := (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard (2 * (m - 1))
    obtain ⟨S, hS⟩ : T.Nonempty := powersetCard_nonempty.mpr (by simp; omega)
    have hcard : S.card = 2 * (m - 1) := (mem_powersetCard.mp hS).2
    have hz := subsetMobius_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree
      (fun x : Fin (2 * m + 1) → Bool => modThreeIndicator (m + 1) (oddParityExtend x)))
      (S := S) (hcard.symm ▸ h)
    rw [oddParityCoeff, hcard, lift_diffs_even] at hz
    exact one_ne_zero (hlower.symm.trans hz)


/-- For every even input size `2m+2 ≥ 6`, the indicated MOD₃ residue on the odd-parity
hyperplane attains degree `2m−2` using the first `2m+1` coordinates as parameters. -/
public theorem exists_oddParity_affine_modThree_degree_eq (m : ℕ) (hm : 2 ≤ m) :
    ∃ φ : (Fin (2 * m + 1) → ZMod 2) →ᵃ[ZMod 2] (Fin (2 * m + 1 + 1) → ZMod 2),
      Function.Injective φ ∧ Set.range φ = {y | ∑ i, y i = 1} ∧
      totalDegree (fun x : Fin (2 * m + 1) → Bool =>
        if (#{i | φ (fun j => bitVal (ZMod 2) (x j)) i = 1}) % 3 = (m + 1) % 3
          then (1 : ZMod 2) else 0) = 2 * (m - 1) := by
  refine ⟨oddParityAffine _, oddParityAffine_injective _, oddParityAffine_range _, ?_⟩
  have hc (x : Fin (2 * m + 1) → Bool) :
      oddParityExtend x = toBit (oddParityAffine _ (fun i => bitVal (ZMod 2) (x i))) :=
    (bit_chart x).symm
  have h := totalDegree_modThree_oddParity m hm
  simp_rw [hc, modThreeIndicator, supportEquiv_apply, toBit, decide_eq_true_eq] at h
  exact h

end Cslib.BitString
