/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.QueryComplexity.Quantum.WeightedAdversary
import CslibFrontier.Computability.QueryComplexity.Quantum.SpectralAdversary
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontierTests.QuantumPolynomial
import Mathlib.Data.ZMod.Basic

/-! Kernel-checked clients for `WeightedAdversary` and `SpectralAdversary`:
- recovery of the unweighted adversary bound via `WeightScheme.ofUnweighted`;
- Ambainis's 4-bit base function (`ambainis4`), proving `λ(f) ≤ s(f) ≤ 2 < 5/2 ≤ ADV(f)` via
  `WeightScheme.le_spectralAdversary` and `BitString.spectralSensitivity_le_sensitivity`;
- Høyer–Lee–Špalek's 6-bit Hamming-weight-3 partial function separating nonnegative and
  negative-weight adversaries (`ADV ≤ 3 < 16/5 ≤ ADV±`);
- a non-Boolean `Fin 3` output instance of `one_sub_mul_generalAdversary_le`;
- boundary witnesses for relational `IsRelAdversaryMatrix` on ternary (`ZMod 3`) inputs. -/

set_option linter.privateModule false

namespace CslibFrontierTests.QuantumGeneralAdversary

open Cslib Cslib.Quantum Cslib.BitString Finset Function
open CslibFrontierTests.QuantumPolynomial
open scoped Matrix

private def allFin : ∀ {n : ℕ}, (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => allFin (fun i => p i.castSucc) && p (Fin.last _)

private theorem forall_of_allFin {n : ℕ} {p : Fin n → Bool} (h : allFin p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true] at h
    intro i; exact Fin.lastCases h.2 (ih h.1) i

private def sumFin : ∀ {n : ℕ}, (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

private theorem sum_eq_sumFin {n : ℕ} (f : Fin n → ℤ) : ∑ i : Fin n, f i = sumFin f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc, sumFin, ih]

/-! ### Unweighted adversary recovery on `readBit` -/

private def bitPair1 : Finset (BitString 1 × BitString 1) :=
  {(fun _ => true, fun _ => false)}

example : (1 - 2 * √((0 : ℝ) * (1 - 0))) * √((1 : ℕ) * (1 : ℕ)) ≤ 2 * (1 : ℕ) * √(1 : ℕ) := by
  have hL : ∀ p ∈ bitPair1, ∀ i, p.1 i ≠ p.2 i →
      #{q ∈ bitPair1 | q.1 i ≠ q.2 i ∧ q.1 = p.1} *
        #{q ∈ bitPair1 | q.1 i ≠ q.2 i ∧ q.2 = p.2} ≤ 1 := by
    intro p hp i hne
    rcases mem_singleton.1 hp with rfl
    revert i hne
    decide
  let S := WeightScheme.ofUnweighted bitPair1 1 hL
  have hW : 0 < S.weightSum := by
    simp [S, WeightScheme.weightSum, WeightScheme.ofUnweighted, bitPair1]
  have hbd := S.one_sub_mul_sqrt_le_of_load_le readBit norm_ψ₀ 1 hW
    (δ := 2 * √((0 : ℝ) * (1 - 0))) (mA := 1) (mB := 1)
    (fun p hp => norm_inner_le_two_mul_sqrt_of_measureProb (by rw [norm_run, norm_ψ₀])
      (by rw [norm_run, norm_ψ₀])
      (by
        rcases mem_singleton.1 hp with rfl
        rw [measureProb_readBit]
        simp [bitVal])
      (by
        rcases mem_singleton.1 hp with rfl
        rw [measureProb_readBit]
        simp [bitVal])
      (by norm_num))
    zero_le_one zero_le_one
    (fun x hx i => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      have hl := WeightScheme.ofUnweighted_loadFst_le hL p.1 i
      have hw : S.wtFst p.1 = 1 := by
        rw [WeightScheme.ofUnweighted_wtFst]
        rcases mem_singleton.1 hp with rfl
        rw [bitPair1, filter_singleton, ite_eq_left rfl, card_singleton, Nat.cast_one]
      simpa [S, hw] using hl)
    (fun y hy i => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      have hl := WeightScheme.ofUnweighted_loadSnd_le hL p.2 i
      have hw : S.wtSnd p.2 = 1 := by
        rw [WeightScheme.ofUnweighted_wtSnd]
        rcases mem_singleton.1 hp with rfl
        rw [bitPair1, filter_singleton, ite_eq_left rfl, card_singleton, Nat.cast_one]
      simpa [S, hw] using hl)
  simpa only [Nat.cast_one, Real.sqrt_one, mul_one] using hbd

/-! ### Ambainis's 4-bit function: `λ(f) ≤ s(f) ≤ 2 < 5/2 ≤ ADV(f)` ([Ambainis2006], §4.3) -/

/-- Ambainis's 4-bit base function: queries `x 0` and `x 2`, then outputs `x 0 ⊕ x 1` if `x 0 = x 2`
and `x 0 ⊕ x 3` otherwise ([Ambainis2006], Section 4.3, Figure 1). -/
def ambainis4 (x : BitString 4) : Bool :=
  if x 0 == x 2 then xor (x 0) (x 1) else xor (x 0) (x 3)

/-- Boolean sensitivity indicator at coordinate `i` of `ambainis4`. -/
def sens4 (x : BitString 4) (i : Fin 4) : Bool :=
  ambainis4 (fun k => if k == i then !x k else x k) != ambainis4 x

private def dist4 (x y : BitString 4) : ℕ :=
  (x 0 != y 0).toNat + (x 1 != y 1).toNat + (x 2 != y 2).toNat + (x 3 != y 3).toNat

private def vec4 (j : Fin 16) : BitString 4 := fun i =>
  match i with
  | 0 => j.val.testBit 0 | 1 => j.val.testBit 1 | 2 => j.val.testBit 2 | 3 => j.val.testBit 3

private theorem vec4_inj : Function.Injective vec4 := by
  have hd : allFin (fun j₁ : Fin 16 => allFin (fun j₂ : Fin 16 =>
      !(allFin (fun i : Fin 4 => vec4 j₁ i == vec4 j₂ i)) || (j₁ == j₂))) = true := by decide
  intro j₁ j₂ h
  have hj := forall_of_allFin (forall_of_allFin hd j₁) j₂
  have hall : allFin (fun i : Fin 4 => vec4 j₁ i == vec4 j₂ i) = true := by
    simp [allFin, h]
  simp only [hall, Bool.not_true, Bool.false_or, beq_iff_eq] at hj
  exact hj

private theorem vec4_surj (x : BitString 4) : ∃ j : Fin 16, vec4 j = x := by
  have h : ∀ b0 b1 b2 b3 : Bool, ∃ j : Fin 16,
      vec4 j 0 = b0 ∧ vec4 j 1 = b1 ∧ vec4 j 2 = b2 ∧ vec4 j 3 = b3 := by decide
  obtain ⟨j, h0, h1, h2, h3⟩ := h (x 0) (x 1) (x 2) (x 3)
  exact ⟨j, funext fun i => by fin_cases i <;> assumption⟩

private theorem vec4_image_univ : image vec4 univ = univ :=
  eq_univ_of_forall fun x => let ⟨j, hj⟩ := vec4_surj x; mem_image.2 ⟨j, mem_univ _, hj⟩

theorem sensitivity_ambainis4_le_two : sensitivity ambainis4 ≤ 2 := by
  have hdec : allFin (fun j : Fin 16 =>
      (sens4 (vec4 j) 0).toNat + (sens4 (vec4 j) 1).toNat +
        (sens4 (vec4 j) 2).toNat + (sens4 (vec4 j) 3).toNat ≤ 2) = true := by decide
  refine Finset.sup_le fun x _ => ?_
  obtain ⟨j, rfl⟩ := vec4_surj x
  have hcongr : sensitiveCoords ambainis4 (vec4 j) =
      univ.filter (fun i => sens4 (vec4 j) i = true) := by
    ext i
    have heq : Function.update (vec4 j) i (!vec4 j i) =
        (fun k => if k == i then !vec4 j k else vec4 j k) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    simp [IsSensitiveCoord, sens4, heq]
  rw [sensitivityAt, hcongr, Finset.card_filter, Fin.sum_univ_four]
  have h := of_decide_eq_true (forall_of_allFin hdec j)
  have hb (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  simpa only [hb] using h

theorem spectralSensitivity_ambainis4_le_two : spectralSensitivity ambainis4 ≤ 2 :=
  (spectralSensitivity_le_sensitivity ambainis4).trans
    (by exact_mod_cast sensitivity_ambainis4_le_two)

/-- Boolean predicate cutting out Ambainis's 32 related `(0, 1)`-pairs for `ambainis4`. -/
def amb4PairPred (p : BitString 4 × BitString 4) : Bool :=
  (!ambainis4 p.1) && ambainis4 p.2 &&
    (allFin (fun i : Fin 4 => !(p.1 i != p.2 i) || sens4 p.1 i) ||
      allFin (fun i : Fin 4 => !(p.1 i != p.2 i) || !sens4 p.1 i))

def amb4R : Finset (BitString 4 × BitString 4) :=
  univ.filter fun p => amb4PairPred p = true

def amb4WInt (p : BitString 4 × BitString 4) : ℤ :=
  if dist4 p.1 p.2 == 1 then 3 else 2

def amb4UInt (p : BitString 4 × BitString 4) (i : Fin 4) : ℤ :=
  if dist4 p.1 p.2 == 1 then 3 else if sens4 p.1 i then 1 else 4

def amb4VInt (p : BitString 4 × BitString 4) (i : Fin 4) : ℤ :=
  if dist4 p.1 p.2 == 1 then 3 else if sens4 p.2 i then 1 else 4

noncomputable def ambainis4WeightScheme : WeightScheme (Fin 4) Bool where
  R := amb4R
  w p := (amb4WInt p : ℝ) / 3
  u p i := (amb4UInt p i : ℝ) / 3
  v p i := (amb4VInt p i : ℝ) / 3
  w_nonneg p _ := by simp only [amb4WInt]; split_ifs <;> norm_num
  u_nonneg p _ i _ := by simp only [amb4UInt]; split_ifs <;> norm_num
  v_nonneg p _ i _ := by simp only [amb4VInt]; split_ifs <;> norm_num
  sq_le p hp i hi := by
    have hd : allFin (fun j : Fin 16 =>
        ambainis4 (vec4 j) || allFin (fun k : Fin 16 =>
          !amb4PairPred (vec4 j, vec4 k) || allFin (fun i : Fin 4 =>
            !(vec4 j i != vec4 k i) ||
              decide (amb4WInt (vec4 j, vec4 k) ^ 2 ≤
                amb4UInt (vec4 j, vec4 k) i * amb4VInt (vec4 j, vec4 k) i)))) = true := by
      decide
    have hmem : amb4PairPred p = true := (mem_filter.1 hp).2
    obtain ⟨j, hj⟩ := vec4_surj p.1
    obtain ⟨k, hk⟩ := vec4_surj p.2
    have hjk : p = (vec4 j, vec4 k) := Prod.ext hj.symm hk.symm
    rw [hjk] at hmem hi ⊢
    have hj0 : ambainis4 (vec4 j) = false := by
      simp only [amb4PairPred, Bool.and_eq_true, Bool.not_eq_true'] at hmem; exact hmem.1.1
    have h1 := forall_of_allFin hd j
    simp only [hj0, Bool.false_or] at h1
    have h2 := forall_of_allFin h1 k
    simp only [hmem, Bool.not_true, Bool.false_or] at h2
    have h3 := forall_of_allFin h2 i
    simp only [bne_iff_ne.mpr hi, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
    have hmul : (amb4WInt (vec4 j, vec4 k) : ℝ) ^ 2 ≤
        (amb4UInt (vec4 j, vec4 k) i : ℝ) * (amb4VInt (vec4 j, vec4 k) i : ℝ) := by
      exact_mod_cast h3
    calc ((amb4WInt (vec4 j, vec4 k) : ℝ) / 3) ^ 2
        = (amb4WInt (vec4 j, vec4 k) : ℝ) ^ 2 / 9 := by ring
      _ ≤ ((amb4UInt (vec4 j, vec4 k) i : ℝ) * (amb4VInt (vec4 j, vec4 k) i : ℝ)) / 9 :=
          div_le_div_of_nonneg_right hmul (by norm_num)
      _ = ((amb4UInt (vec4 j, vec4 k) i : ℝ) / 3) * ((amb4VInt (vec4 j, vec4 k) i : ℝ) / 3) := by
          ring

private theorem amb4_sum_fst (j : Fin 16) (q : BitString 4 × BitString 4 → Prop)
    [DecidablePred q] (f : BitString 4 × BitString 4 → ℤ) :
    (∑ p ∈ amb4R with q p ∧ p.1 = vec4 j, f p) =
      sumFin fun k : Fin 16 =>
        if amb4PairPred (vec4 j, vec4 k) = true ∧ q (vec4 j, vec4 k) then
          f (vec4 j, vec4 k) else 0 := by
  rw [← sum_eq_sumFin, amb4R, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (vec4 j)]
  · rw [← vec4_image_univ, sum_image (fun _ _ _ _ hk => vec4_inj hk)]
    refine sum_congr rfl fun k _ => ?_
    by_cases hp : amb4PairPred (vec4 j, vec4 k) = true <;> by_cases hq : q (vec4 j, vec4 k) <;>
      simp [hp, hq]
  · intro a _ hax; refine sum_eq_zero fun _ _ => by simp [hax]
  · intro hx; exact absurd (mem_univ _) hx

private theorem amb4_sum_snd (k : Fin 16) (q : BitString 4 × BitString 4 → Prop)
    [DecidablePred q] (f : BitString 4 × BitString 4 → ℤ) :
    (∑ p ∈ amb4R with q p ∧ p.2 = vec4 k, f p) =
      sumFin fun j : Fin 16 =>
        if amb4PairPred (vec4 j, vec4 k) = true ∧ q (vec4 j, vec4 k) then
          f (vec4 j, vec4 k) else 0 := by
  rw [← sum_eq_sumFin, amb4R, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  rw [← vec4_image_univ, sum_image (fun _ _ _ _ hj => vec4_inj hj)]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (vec4 k)]
  · by_cases hp : amb4PairPred (vec4 j, vec4 k) = true <;> by_cases hq : q (vec4 j, vec4 k) <;>
      simp [hp, hq]
  · intro b _ hby; simp [hby]
  · intro hy; exact absurd (mem_image_of_mem vec4 (mem_univ k)) hy

/-- **Ambainis's 4-bit separation** ([Ambainis2006], Lemma 3):
`λ(ambainis4) ≤ 2 < 5/2 ≤ ADV(ambainis4)`. -/
theorem five_halves_le_spectralAdversary_ambainis4 :
    (5 / 2 : ℝ) ≤ spectralAdversary (fun _ => True) ambainis4 := by
  have hWpos : 0 < ambainis4WeightScheme.weightSum := by
    let p₀ : BitString 4 × BitString 4 := (fun _ => false, fun i => decide (i = 0))
    have hp₀ : p₀ ∈ amb4R := mem_filter.2 ⟨mem_univ _, by decide⟩
    have hw0 : (0 : ℝ) < ambainis4WeightScheme.w p₀ := by
      simp only [ambainis4WeightScheme, amb4WInt]; split_ifs <;> norm_num
    exact lt_of_lt_of_le hw0 (single_le_sum (fun q hq => ambainis4WeightScheme.w_nonneg q hq) hp₀)
  have hfst_dec : allFin (fun j : Fin 16 =>
      ambainis4 (vec4 j) || allFin (fun i : Fin 4 =>
      decide (5 * sumFin (fun k : Fin 16 =>
        if amb4PairPred (vec4 j, vec4 k) && (vec4 j i != vec4 k i) then
          amb4UInt (vec4 j, vec4 k) i else 0) ≤
        2 * sumFin (fun k : Fin 16 =>
          if amb4PairPred (vec4 j, vec4 k) then amb4WInt (vec4 j, vec4 k) else 0)))) = true := by
    decide
  have hsnd_dec : allFin (fun k : Fin 16 =>
      !ambainis4 (vec4 k) || allFin (fun i : Fin 4 =>
      decide (5 * sumFin (fun j : Fin 16 =>
        if amb4PairPred (vec4 j, vec4 k) && (vec4 j i != vec4 k i) then
          amb4VInt (vec4 j, vec4 k) i else 0) ≤
        2 * sumFin (fun j : Fin 16 =>
          if amb4PairPred (vec4 j, vec4 k) then amb4WInt (vec4 j, vec4 k) else 0)))) = true := by
    decide
  have hbd := ambainis4WeightScheme.le_spectralAdversary (P := fun _ => True) (f := ambainis4)
    hWpos
    (fun p hp => by
      have hmem := (mem_filter.1 hp).2
      simp only [amb4PairPred, Bool.and_eq_true, Bool.not_eq_true'] at hmem
      exact ⟨trivial, trivial, by rw [hmem.1.1, hmem.1.2]; decide⟩)
    (mA := 5 / 2) (mB := 5 / 2) (by norm_num) (by norm_num)
    (fun x _ i => by
      obtain ⟨j, rfl⟩ := vec4_surj x
      have hl : ambainis4WeightScheme.loadFst (vec4 j) i =
          ((∑ p ∈ amb4R with p.1 i ≠ p.2 i ∧ p.1 = vec4 j, amb4UInt p i : ℤ) : ℝ) / 3 := by
        simp only [WeightScheme.loadFst, ambainis4WeightScheme, Int.cast_sum, sum_div]
      have hw : ambainis4WeightScheme.wtFst (vec4 j) =
          ((∑ p ∈ amb4R with True ∧ p.1 = vec4 j, amb4WInt p : ℤ) : ℝ) / 3 := by
        simp only [WeightScheme.wtFst, ambainis4WeightScheme, true_and, Int.cast_sum, sum_div]
      rw [hl, hw, amb4_sum_fst, amb4_sum_fst]
      have hint : 5 * sumFin (fun k : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ vec4 j i ≠ vec4 k i then
              amb4UInt (vec4 j, vec4 k) i else 0) ≤
          2 * sumFin (fun k : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ True then
              amb4WInt (vec4 j, vec4 k) else 0) := by
        rcases hj : ambainis4 (vec4 j) with _ | _
        · have h' := forall_of_allFin hfst_dec j
          simp only [hj, Bool.false_or] at h'
          simpa only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_true] using
            forall_of_allFin h' i
        · have h0 (k : Fin 16) : amb4PairPred (vec4 j, vec4 k) = false := by
            simp [amb4PairPred, hj]
          simp [h0, ← sum_eq_sumFin]
      have hr : (5 : ℝ) * (sumFin (fun k : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ vec4 j i ≠ vec4 k i then
              amb4UInt (vec4 j, vec4 k) i else 0) : ℤ) ≤
          2 * (sumFin (fun k : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ True then
              amb4WInt (vec4 j, vec4 k) else 0) : ℤ) := by exact_mod_cast hint
      linarith)
    (fun y _ i => by
      obtain ⟨k, rfl⟩ := vec4_surj y
      have hl : ambainis4WeightScheme.loadSnd (vec4 k) i =
          ((∑ p ∈ amb4R with p.1 i ≠ p.2 i ∧ p.2 = vec4 k, amb4VInt p i : ℤ) : ℝ) / 3 := by
        simp only [WeightScheme.loadSnd, ambainis4WeightScheme, Int.cast_sum, sum_div]
      have hw : ambainis4WeightScheme.wtSnd (vec4 k) =
          ((∑ p ∈ amb4R with True ∧ p.2 = vec4 k, amb4WInt p : ℤ) : ℝ) / 3 := by
        simp only [WeightScheme.wtSnd, ambainis4WeightScheme, true_and, Int.cast_sum, sum_div]
      rw [hl, hw, amb4_sum_snd, amb4_sum_snd]
      have hint : 5 * sumFin (fun j : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ vec4 j i ≠ vec4 k i then
              amb4VInt (vec4 j, vec4 k) i else 0) ≤
          2 * sumFin (fun j : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ True then
              amb4WInt (vec4 j, vec4 k) else 0) := by
        rcases hk : ambainis4 (vec4 k) with _ | _
        · have h0 (j : Fin 16) : amb4PairPred (vec4 j, vec4 k) = false := by
            simp [amb4PairPred, hk]
          simp [h0, ← sum_eq_sumFin]
        · have h' := forall_of_allFin hsnd_dec k
          simp only [hk, Bool.not_true, Bool.false_or] at h'
          simpa only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_true] using
            forall_of_allFin h' i
      have hr : (5 : ℝ) * (sumFin (fun j : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ vec4 j i ≠ vec4 k i then
              amb4VInt (vec4 j, vec4 k) i else 0) : ℤ) ≤
          2 * (sumFin (fun j : Fin 16 =>
            if amb4PairPred (vec4 j, vec4 k) = true ∧ True then
              amb4WInt (vec4 j, vec4 k) else 0) : ℤ) := by exact_mod_cast hint
      linarith)
  have hsqrt : √((5 / 2 : ℝ) * (5 / 2)) = 5 / 2 := by rw [← sq, Real.sqrt_sq (by norm_num)]
  rwa [hsqrt] at hbd

/-! ### Negative-weight separation `ADV ≤ 3 < 16/5 ≤ ADV±` ([HoyerLeeSpalek2007], §7.2) -/

private def bits6 (b0 b1 b2 b3 b4 b5 : Bool) : BitString 6 := fun i =>
  match i with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5

/-- The ten zero inputs of weight `3` in [HoyerLeeSpalek2007], Section 7.2. -/
def hlsZeroVec (j : Fin 10) : BitString 6 :=
  match j with
  | 0 => bits6 true true true false false false
  | 1 => bits6 false true true true false false
  | 2 => bits6 false false true true true false
  | 3 => bits6 true false false true true false
  | 4 => bits6 true true false false true false
  | 5 => bits6 true false true false false true
  | 6 => bits6 false true false true false true
  | 7 => bits6 false false true false true true
  | 8 => bits6 true false false true false true
  | 9 => bits6 false true false false true true

/-- The ten one inputs of weight `3` in [HoyerLeeSpalek2007], Section 7.2 (bitwise complements). -/
def hlsOneVec (k : Fin 10) : BitString 6 := fun i => !hlsZeroVec k i

private def wt6 (x : BitString 6) : ℕ :=
  (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat + (x 4).toNat + (x 5).toNat

private def dist6 (x y : BitString 6) : ℕ :=
  (x 0 != y 0).toNat + (x 1 != y 1).toNat + (x 2 != y 2).toNat +
    (x 3 != y 3).toNat + (x 4 != y 4).toNat + (x 5 != y 5).toNat

private theorem card_ne_fin6 (x y : BitString 6) : #{i : Fin 6 | x i ≠ y i} = dist6 x y := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  have hb (a b : Bool) : (if a ≠ b then 1 else 0) = (a != b).toNat := by
    cases a <;> cases b <;> rfl
  simp only [dist6, hb]

/-- Promise on `BitString 6`: Hamming weight equals `3`. -/
def hlsPromiseBool (x : BitString 6) : Bool := wt6 x == 3

def hlsPromise (x : BitString 6) : Prop := hlsPromiseBool x = true

/-- Boolean function equal to `1` on `hlsOneVec` and `0` elsewhere ([HoyerLeeSpalek2007], §7.2). -/
def hlsFun (x : BitString 6) : Bool :=
  !allFin fun k : Fin 10 => !allFin fun i : Fin 6 => hlsOneVec k i == x i

private theorem bne_comm' (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

private theorem hlsFun_iff (x : BitString 6) :
    hlsFun x = true ↔ ∃ k : Fin 10, hlsOneVec k = x := by
  simp only [hlsFun, Bool.not_eq_true']
  constructor
  · intro h
    by_contra hnone; push Not at hnone
    have hall : ∀ n (p : Fin n → Bool), (∀ i, p i = true) → allFin p = true := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ih => intro p hp; simp [allFin, ih _ (fun i => hp i.castSucc), hp (Fin.last n)]
    have ht : allFin (fun k : Fin 10 => !allFin fun i : Fin 6 => hlsOneVec k i == x i) = true :=
      hall 10 _ fun k => by
        cases heq : allFin (fun i : Fin 6 => hlsOneVec k i == x i) with
        | false => rfl
        | true =>
          exact absurd (funext fun i => beq_iff_eq.mp (forall_of_allFin heq i)) (hnone k)
    rw [ht] at h; cases h
  · rintro ⟨k, rfl⟩
    cases heq : allFin (fun k' : Fin 10 => !allFin fun i : Fin 6 => hlsOneVec k' i == hlsOneVec k i)
    · rfl
    · have hk := forall_of_allFin heq k
      simp [allFin] at hk

private theorem hls_zero_wt_dec : ∀ j : Fin 10, wt6 (hlsZeroVec j) = 3 := by
  have hd : allFin (fun j : Fin 10 => wt6 (hlsZeroVec j) == 3) = true := by decide
  exact fun j => of_decide_eq_true (forall_of_allFin hd j)

private theorem hls_one_wt_dec : ∀ k : Fin 10, wt6 (hlsOneVec k) = 3 := by
  have hd : allFin (fun k : Fin 10 => wt6 (hlsOneVec k) == 3) = true := by decide
  exact fun k => of_decide_eq_true (forall_of_allFin hd k)

private theorem hls_zero_inj : Function.Injective hlsZeroVec := by
  have hd : allFin (fun j₁ : Fin 10 => allFin (fun j₂ : Fin 10 =>
      !(allFin fun i : Fin 6 => hlsZeroVec j₁ i == hlsZeroVec j₂ i) || (j₁ == j₂))) = true := by
    decide
  intro j₁ j₂ h
  have hj := forall_of_allFin (forall_of_allFin hd j₁) j₂
  have hall : allFin (fun i : Fin 6 => hlsZeroVec j₁ i == hlsZeroVec j₂ i) = true := by
    simp [allFin, h]
  simp only [hall, Bool.not_true, Bool.false_or, beq_iff_eq] at hj
  exact hj

private theorem hls_one_inj : Function.Injective hlsOneVec := fun k₁ k₂ h =>
  hls_zero_inj (funext fun i => by
    simpa only [hlsOneVec, Bool.not_not] using congrArg Bool.not (congrFun h i))

private theorem hls_disjoint_dec (j k : Fin 10) : hlsZeroVec j ≠ hlsOneVec k := by
  have hd : allFin (fun j : Fin 10 => allFin (fun k : Fin 10 =>
      !allFin fun i : Fin 6 => hlsZeroVec j i == hlsOneVec k i)) = true := by decide
  intro h
  have hjk := forall_of_allFin (forall_of_allFin hd j) k
  simp [allFin, h] at hjk

private theorem hlsFun_zero (j : Fin 10) : hlsFun (hlsZeroVec j) = false :=
  Bool.eq_false_iff.mpr fun h =>
    let ⟨k, hk⟩ := (hlsFun_iff _).1 h; hls_disjoint_dec j k hk.symm

private theorem hlsFun_one (k : Fin 10) : hlsFun (hlsOneVec k) = true :=
  (hlsFun_iff _).2 ⟨k, rfl⟩

private theorem hls_partition_dec (x : BitString 6) (hx : hlsPromiseBool x = true) :
    (∃ j : Fin 10, hlsZeroVec j = x) ∨ (∃ k : Fin 10, hlsOneVec k = x) := by
  have h : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      wt6 (bits6 b0 b1 b2 b3 b4 b5) = 3 →
        (∃ j : Fin 10, ∀ i : Fin 6, hlsZeroVec j i = bits6 b0 b1 b2 b3 b4 b5 i) ∨
        (∃ k : Fin 10, ∀ i : Fin 6, hlsOneVec k i = bits6 b0 b1 b2 b3 b4 b5 i) := by decide
  have hx' : x = bits6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := funext fun i => by fin_cases i <;> rfl
  rw [hx'] at hx ⊢
  rcases h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (of_decide_eq_true hx) with ⟨j, hj⟩ | ⟨k, hk⟩
  · exact Or.inl ⟨j, funext hj⟩
  · exact Or.inr ⟨k, funext hk⟩

private theorem hls_dist_dec (j k : Fin 10) : 2 ≤ dist6 (hlsZeroVec j) (hlsOneVec k) := by
  have hd : allFin (fun j : Fin 10 => allFin (fun k : Fin 10 =>
      decide (2 ≤ dist6 (hlsZeroVec j) (hlsOneVec k)))) = true := by decide
  exact of_decide_eq_true (forall_of_allFin (forall_of_allFin hd j) k)

/-- Positive-weight spectral adversary upper bound `ADV(f_hw3) ≤ 3` by the Hamming-distance
barrier (`k = 2`, `N = 6`). -/
theorem spectralAdversary_hls_le_three : spectralAdversary hlsPromise hlsFun ≤ 3 := by
  have hhd : ∀ x y : BitString 6, hlsPromise x → hlsPromise y → hlsFun x ≠ hlsFun y →
      2 ≤ #{i : Fin 6 | x i ≠ y i} := by
    intro x y hx hy hne
    rw [card_ne_fin6]
    rcases hls_partition_dec x hx with ⟨j, rfl⟩ | ⟨k, rfl⟩ <;>
      rcases hls_partition_dec y hy with ⟨j', rfl⟩ | ⟨k', rfl⟩
    · exact absurd ((hlsFun_zero j).trans (hlsFun_zero j').symm) hne
    · exact hls_dist_dec j k'
    · have hswap : dist6 (hlsOneVec k) (hlsZeroVec j') = dist6 (hlsZeroVec j') (hlsOneVec k) := by
        simp only [dist6, bne_comm']
      exact hswap ▸ hls_dist_dec j' k
    · exact absurd ((hlsFun_one k).trans (hlsFun_one k').symm) hne
  have hbd := spectralAdversary_le_div_of_hammingDist_ge (by decide : 0 < 2) hhd
  rw [Fintype.card_fin] at hbd
  linarith

/-- Integer-scaled entries `(5 * Γ)[x, y]` with `(a, b, c) = (3, -1, 1) / 5` on distinguishing pairs
of Hamming weight `3` ([HoyerLeeSpalek2007], Theorem 21 rational choice). -/
def hlsPairInt (x y : BitString 6) : ℤ :=
  if hlsPromiseBool x && hlsPromiseBool y && (hlsFun x != hlsFun y) then
    let d := dist6 x y
    if d = 2 then 3 else if d = 4 then -1 else if d = 6 then 1 else 0
  else 0

private def hlsBlockVal (j k : Fin 10) : ℤ :=
  let d := dist6 (hlsZeroVec j) (hlsOneVec k)
  if d == 2 then 3 else if d == 4 then -1 else if d == 6 then 1 else 0

private theorem hlsPairInt_zero_one (j k : Fin 10) :
    hlsPairInt (hlsZeroVec j) (hlsOneVec k) = hlsBlockVal j k := by
  have hpz : hlsPromiseBool (hlsZeroVec j) = true := beq_iff_eq.mpr (hls_zero_wt_dec j)
  have hpo : hlsPromiseBool (hlsOneVec k) = true := beq_iff_eq.mpr (hls_one_wt_dec k)
  simp only [hlsPairInt, hlsBlockVal, hpz, hpo, hlsFun_zero, hlsFun_one,
    Bool.and_self, Bool.false_bne, ↓reduceIte, beq_iff_eq]

private theorem hlsBlockVal_symm (j k : Fin 10) : hlsBlockVal j k = hlsBlockVal k j := by
  have hd : dist6 (hlsZeroVec j) (hlsOneVec k) = dist6 (hlsZeroVec k) (hlsOneVec j) := by
    have hbit (a b : Bool) : (a != !b) = (b != !a) := by cases a <;> cases b <;> rfl
    simp only [dist6, hlsOneVec, hbit]
  simp only [hlsBlockVal, hd]

private def hlsDiffBlockInt (i : Fin 6) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun j k => if hlsZeroVec j i = hlsZeroVec k i then hlsBlockVal j k else 0

private theorem hlsDiffBlockInt_isSymm (i : Fin 6) : (hlsDiffBlockInt i)ᵀ = hlsDiffBlockInt i := by
  ext j k
  simp only [Matrix.transpose_apply, hlsDiffBlockInt, Matrix.of_apply, hlsBlockVal_symm k j,
    eq_comm]

private theorem hlsDiffBlockInt_tmul_row_dec (i : Fin 6) (j : Fin 10) :
    ∑ k : Fin 10, |((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) j k| ≤ 25 := by
  have hent : ∀ k : Fin 10, ((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) j k =
      if j = k then 21 else if hlsZeroVec j i = hlsZeroVec k i then 1 else 0 := by
    have hd : allFin (fun i : Fin 6 => allFin (fun j : Fin 10 => allFin (fun k : Fin 10 =>
        !(decide (j.val ≤ k.val) && (hlsZeroVec j i == hlsZeroVec k i)) ||
          (sumFin (fun l : Fin 10 =>
            if hlsZeroVec l i == hlsZeroVec j i then hlsBlockVal l j * hlsBlockVal l k
            else 0) == (if j == k then 21 else 1))))) = true := by decide
    have hupper (a b : Fin 10) (hab : a.val ≤ b.val) (hb : hlsZeroVec a i = hlsZeroVec b i) :
        ((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) a b = if a = b then 21 else 1 := by
      have h := forall_of_allFin (forall_of_allFin (forall_of_allFin hd i) a) b
      simp only [decide_eq_true hab, hb, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_or, beq_iff_eq] at h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hlsDiffBlockInt, Matrix.of_apply,
        hb, sum_eq_sumFin]
      refine (congrArg sumFin (funext fun l => ?_)).trans (by simpa only [beq_iff_eq] using h)
      split_ifs <;> simp
    intro k
    by_cases hbit : hlsZeroVec j i = hlsZeroVec k i
    · simp only [hbit, ↓reduceIte]
      rcases le_total j.val k.val with hjk | hkj
      · exact hupper j k hjk hbit
      · have hsym : ((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) j k =
            ((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) k j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
        rw [hsym, hupper k j hkj hbit.symm]
        by_cases heq : j = k <;> simp [heq, eq_comm]
    · have hjne : j ≠ k := fun h => hbit (congrArg (fun u => hlsZeroVec u i) h)
      simp only [hjne, hbit, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply,
        hlsDiffBlockInt, Matrix.of_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      cases hlj : hlsZeroVec l i <;> cases hji : hlsZeroVec j i <;> cases hki : hlsZeroVec k i <;>
        simp_all
  have h5 : allFin (fun i : Fin 6 => allFin (fun j : Fin 10 =>
      sumFin (fun k : Fin 10 => if hlsZeroVec j i == hlsZeroVec k i then 1 else 0) == 5)) = true :=
    by decide
  have hcnt : ∑ k : Fin 10, (if hlsZeroVec j i = hlsZeroVec k i then (1 : ℤ) else 0) = 5 := by
    rw [sum_eq_sumFin]
    simpa only [beq_iff_eq] using
      of_decide_eq_true (forall_of_allFin (forall_of_allFin h5 i) j)
  have hterm (k : Fin 10) :
      |((hlsDiffBlockInt i)ᵀ * hlsDiffBlockInt i) j k| =
        (if j = k then 20 else 0) + (if hlsZeroVec j i = hlsZeroVec k i then 1 else 0) := by
    rw [hent k]; split_ifs <;> simp_all
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (mem_univ j), hcnt]
  omega

noncomputable def hlsMatrix : Matrix (BitString 6) (BitString 6) ℝ :=
  Matrix.of fun x y => (hlsPairInt x y : ℝ) / 5

private theorem hlsPairInt_symm (x y : BitString 6) : hlsPairInt x y = hlsPairInt y x := by
  have hd : dist6 x y = dist6 y x := by simp only [dist6, bne_comm']
  simp only [hlsPairInt, hd, Bool.and_comm (hlsPromiseBool x), bne_comm' (hlsFun x)]

theorem hlsMatrix_isSymm : hlsMatrix.IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, hlsMatrix, Matrix.of_apply, hlsPairInt_symm]

theorem hlsMatrix_isAdversary : IsAdversaryMatrix hlsPromise hlsFun hlsMatrix := by
  intro x y hne
  by_cases hcond : (hlsPromiseBool x && hlsPromiseBool y && (hlsFun x != hlsFun y)) = true
  · simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
  · rw [hlsMatrix, Matrix.of_apply, hlsPairInt, Bool.eq_false_iff.2 hcond] at hne; simp at hne

private theorem hls_disjoint : Disjoint (image hlsZeroVec univ) (image hlsOneVec univ) := by
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  obtain ⟨j, _, rfl⟩ := mem_image.1 hx
  obtain ⟨k, _, hk⟩ := mem_image.1 hy
  exact hls_disjoint_dec j k hk.symm

private theorem hls_union :
    image hlsZeroVec univ ∪ image hlsOneVec univ =
      univ.filter (fun x => hlsPromiseBool x = true) := by
  ext x
  simp only [mem_union, mem_image, mem_univ, true_and, mem_filter]
  exact ⟨by rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
            · exact beq_iff_eq.mpr (hls_zero_wt_dec j)
            · exact beq_iff_eq.mpr (hls_one_wt_dec k),
    hls_partition_dec x⟩

private theorem hlsPairInt_eq_zero_of_not_one (j : Fin 10) {y : BitString 6}
    (hy : y ∉ image hlsOneVec univ) : hlsPairInt (hlsZeroVec j) y = 0 := by
  by_cases hpy : hlsPromiseBool y = true
  · rcases hls_partition_dec y hpy with ⟨j', rfl⟩ | ⟨k, rfl⟩
    · simp [hlsPairInt, hlsFun_zero]
    · exact absurd (mem_image_of_mem hlsOneVec (mem_univ k)) hy
  · simp [hlsPairInt, hpy]

private theorem hlsPairInt_eq_zero_of_not_zero (k : Fin 10) {y : BitString 6}
    (hy : y ∉ image hlsZeroVec univ) : hlsPairInt (hlsOneVec k) y = 0 := by
  by_cases hpy : hlsPromiseBool y = true
  · rcases hls_partition_dec y hpy with ⟨j, rfl⟩ | ⟨k', rfl⟩
    · exact absurd (mem_image_of_mem hlsZeroVec (mem_univ j)) hy
    · simp [hlsPairInt, hlsFun_one]
  · simp [hlsPairInt, hpy]

private theorem opNorm_toEuclideanCLM_le_one_of_int_bounds (B : Matrix (Fin 10) (Fin 10) ℤ)
    (hrow : ∀ j : Fin 10, ∑ k : Fin 10, |(Bᵀ * B) j k| ≤ 25) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun j k => (B j k : ℝ) / 5)‖ ≤ 1 := by
  have hcol (k : Fin 10) : ∑ j : Fin 10, |(Bᵀ * B) j k| ≤ 25 := by
    have hsym (j : Fin 10) : (Bᵀ * B) j k = (Bᵀ * B) k j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    simpa only [hsym] using hrow k
  let M : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun j k => (B j k : ℝ) / 5
  have hent (j k : Fin 10) : (Mᵀ * M) j k = (((Bᵀ * B) j k : ℤ) : ℝ) / 25 := by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Int.cast_sum,
      Int.cast_mul, sum_div]
    exact sum_congr rfl fun l _ => by ring
  have hsum_le (g : Fin 10 → ℤ) (hg : ∑ x : Fin 10, |g x| ≤ 25) :
      ∑ x : Fin 10, |(g x : ℝ) / 25| ≤ 1 := by
    calc ∑ x : Fin 10, |(g x : ℝ) / 25|
        = (∑ x : Fin 10, |(g x : ℝ)|) / 25 := by
            rw [sum_div]
            exact sum_congr rfl fun x _ => by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
      _ ≤ 25 / 25 := div_le_div_of_nonneg_right (by exact_mod_cast hg) (by norm_num)
      _ = 1 := by norm_num
  have hMtM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Mᵀ * M)‖ ≤ 1 :=
    (Matrix.opNorm_toEuclideanCLM_le_sqrt (Mᵀ * M) zero_le_one zero_le_one
      (fun j => by simpa only [hent j] using hsum_le _ (hrow j))
      (fun k => by simpa only [hent] using hsum_le _ (hcol k))).trans (by simp)
  open scoped Matrix.Norms.L2Operator in
  exact by
    have hsq : ‖M‖ ^ 2 ≤ 1 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self M,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.l2_opNorm_toEuclideanCLM (Mᵀ * M)]
      exact hMtM
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact (sq_le_one_iff₀ (norm_nonneg M)).1 hsq

theorem hlsMatrix_maxDiffNorm_le_one : maxDiffNorm hlsMatrix ≤ 1 := by
  refine (maxDiffNorm_le_iff zero_le_one).2 fun i => ?_
  let M : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun j k => (hlsDiffBlockInt i j k : ℝ) / 5
  have hM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ 1 :=
    opNorm_toEuclideanCLM_le_one_of_int_bounds (hlsDiffBlockInt i) (hlsDiffBlockInt_tmul_row_dec i)
  have hMsym : Mᵀ = M := by
    ext j k
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    rw [show hlsDiffBlockInt i k j = hlsDiffBlockInt i j k from
      congrFun (congrFun (hlsDiffBlockInt_isSymm i) j) k]
  refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_).trans (by simp)
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  let vZ : EuclideanSpace ℝ (Fin 10) := WithLp.toLp 2 fun j => v.ofLp (hlsZeroVec j)
  let vO : EuclideanSpace ℝ (Fin 10) := WithLp.toLp 2 fun k => v.ofLp (hlsOneVec k)
  let A := hlsMatrix.hadamard (diffMatrix i)
  have hA_zero_row (j : Fin 10) :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp (hlsZeroVec j) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M vO).ofLp j := by
    change ∑ y : BitString 6, A (hlsZeroVec j) y * v.ofLp y = ∑ k : Fin 10, M j k * vO.ofLp k
    rw [← sum_subset (subset_univ (image hlsOneVec univ)) fun y _ hy => by
        simp [A, Matrix.hadamard_apply, hlsMatrix, hlsPairInt_eq_zero_of_not_one j hy],
      sum_image fun _ _ _ _ hk => hls_one_inj hk]
    refine sum_congr rfl fun k _ => ?_
    simp only [A, Matrix.hadamard_apply, diffMatrix_apply, hlsMatrix, Matrix.of_apply,
      hlsPairInt_zero_one, M, hlsDiffBlockInt, hlsOneVec, vO]
    by_cases hb : hlsZeroVec j i = hlsZeroVec k i <;> simp [hb]
  have hA_one_row (k : Fin 10) :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp (hlsOneVec k) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M vZ).ofLp k := by
    change ∑ y : BitString 6, A (hlsOneVec k) y * v.ofLp y = ∑ j : Fin 10, M k j * vZ.ofLp j
    rw [← sum_subset (subset_univ (image hlsZeroVec univ)) fun y _ hy => by
        simp [A, Matrix.hadamard_apply, hlsMatrix, hlsPairInt_eq_zero_of_not_zero k hy],
      sum_image fun _ _ _ _ hj => hls_zero_inj hj]
    refine sum_congr rfl fun j _ => ?_
    have hsym : hlsPairInt (hlsOneVec k) (hlsZeroVec j) = hlsBlockVal k j :=
      (hlsPairInt_symm _ _).trans ((hlsPairInt_zero_one j k).trans (hlsBlockVal_symm j k))
    simp only [A, Matrix.hadamard_apply, diffMatrix_apply, hlsMatrix, Matrix.of_apply,
      hsym, M, hlsDiffBlockInt, hlsOneVec, vZ]
    by_cases hb : hlsZeroVec k i = hlsZeroVec j i <;> simp [hb]
  have hsum_A : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M vO‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M vZ‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [← sum_subset (subset_univ (image hlsZeroVec univ ∪ image hlsOneVec univ)) fun x _ hx => by
        rw [hls_union, mem_filter] at hx
        have hfalse : hlsPromiseBool x = false :=
          Bool.eq_false_iff.2 fun hb => hx ⟨mem_univ _, hb⟩
        have h0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp x = 0 := by
          change ∑ y : BitString 6, A x y * v.ofLp y = 0
          exact sum_eq_zero fun y _ => by
            simp [A, Matrix.hadamard_apply, hlsMatrix, hlsPairInt, hfalse]
        simp [h0],
      sum_union hls_disjoint, sum_image (fun _ _ _ _ hj => hls_zero_inj hj),
      sum_image (fun _ _ _ _ hk => hls_one_inj hk)]
    exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => by rw [hA_zero_row j])
      (sum_congr rfl fun k _ => by rw [hA_one_row k])
  have hsum_v : ‖vO‖ ^ 2 + ‖vZ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, vZ, vO]
    rw [add_comm, ← sum_image (f := fun x => v.ofLp x ^ 2) (fun _ _ _ _ hj => hls_zero_inj hj),
      ← sum_image (f := fun x => v.ofLp x ^ 2) (fun _ _ _ _ hk => hls_one_inj hk),
      ← sum_union hls_disjoint]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hle (w : EuclideanSpace ℝ (Fin 10)) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 := (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg w))
    simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith [hsum_A, hle vO, hle vZ, hsum_v]

theorem hlsMatrix_opNorm_ge : (16 / 5 : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hlsMatrix‖ := by
  let u : EuclideanSpace ℝ (BitString 6) :=
    WithLp.toLp 2 fun x => if hlsPromiseBool x then 1 / √20 else 0
  have hcard : #(univ.filter fun x => hlsPromiseBool x = true) = 20 := by
    rw [← hls_union, card_union_of_disjoint hls_disjoint,
      card_image_of_injective _ hls_zero_inj, card_image_of_injective _ hls_one_inj]; norm_num
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm (x : BitString 6) :
        u.ofLp x ^ 2 = if hlsPromiseBool x = true then (1 / √20 : ℝ) ^ 2 else 0 := by
      simp only [u]; split_ifs <;> simp
    simp_rw [hterm, ← sum_filter]
    rw [sum_const, hcard, nsmul_eq_mul, one_div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hu : ‖u‖ = 1 := (sq_eq_one_iff.mp hu_sq).resolve_right (by linarith [norm_nonneg u])
  have hrow16 (j : Fin 10) : ∑ k : Fin 10, hlsBlockVal j k = 16 := by
    rw [sum_eq_sumFin]
    have hd : allFin (fun j : Fin 10 => sumFin (fun k : Fin 10 => hlsBlockVal j k) == 16) = true :=
      by decide
    exact of_decide_eq_true (forall_of_allFin hd j)
  have hsum_all : ∑ x : BitString 6, ∑ y : BitString 6, (hlsPairInt x y : ℝ) = 320 := by
    have hz_row (j : Fin 10) : ∑ y : BitString 6, (hlsPairInt (hlsZeroVec j) y : ℝ) = 16 := by
      rw [← sum_subset (subset_univ (image hlsOneVec univ)) fun y _ hy => by
          simp [hlsPairInt_eq_zero_of_not_one j hy],
        sum_image fun _ _ _ _ hk => hls_one_inj hk]
      exact_mod_cast (sum_congr rfl fun k _ => hlsPairInt_zero_one j k).trans (hrow16 j)
    have ho_row (k : Fin 10) : ∑ y : BitString 6, (hlsPairInt (hlsOneVec k) y : ℝ) = 16 := by
      rw [← sum_subset (subset_univ (image hlsZeroVec univ)) fun y _ hy => by
          simp [hlsPairInt_eq_zero_of_not_zero k hy],
        sum_image fun _ _ _ _ hj => hls_zero_inj hj]
      have heq : ∑ j : Fin 10, hlsPairInt (hlsOneVec k) (hlsZeroVec j) =
          ∑ j : Fin 10, hlsBlockVal k j :=
        sum_congr rfl fun j _ =>
          (hlsPairInt_symm _ _).trans ((hlsPairInt_zero_one j k).trans (hlsBlockVal_symm j k))
      exact_mod_cast heq.trans (hrow16 k)
    rw [← sum_subset (subset_univ (image hlsZeroVec univ ∪ image hlsOneVec univ)) fun x _ hx => by
        rw [hls_union, mem_filter] at hx
        have hf : hlsPromiseBool x = false := Bool.eq_false_iff.2 fun hb => hx ⟨mem_univ _, hb⟩
        exact sum_eq_zero fun y _ => by simp [hlsPairInt, hf],
      sum_union hls_disjoint, sum_image (fun _ _ _ _ hj => hls_zero_inj hj),
      sum_image (fun _ _ _ _ hk => hls_one_inj hk)]
    simp only [hz_row, ho_row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hray : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) hlsMatrix u) = 16 / 5 := by
    rw [Matrix.inner_toEuclideanCLM]; simp only [dotProduct, Matrix.mulVec, mul_sum, u]
    have heach (x y : BitString 6) :
        (if hlsPromiseBool x then 1 / √20 else 0) *
          (hlsMatrix x y * (if hlsPromiseBool y then 1 / √20 else 0)) =
          (hlsPairInt x y : ℝ) / 100 := by
      by_cases hx : hlsPromiseBool x = true <;> by_cases hy : hlsPromiseBool y = true
      · simp only [hx, hy, ↓reduceIte, hlsMatrix, Matrix.of_apply]
        calc (1 / √20) * (((hlsPairInt x y : ℝ) / 5) * (1 / √20))
            = (hlsPairInt x y : ℝ) / (5 * (√20 * √20)) := by ring
          _ = (hlsPairInt x y : ℝ) / 100 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
      · simp [Bool.eq_false_iff.2 hy, hlsMatrix, hlsPairInt]
      · simp [Bool.eq_false_iff.2 hx, hlsMatrix, hlsPairInt]
      · simp [Bool.eq_false_iff.2 hx, hlsMatrix, hlsPairInt]
    simp_rw [heach, ← sum_div, hsum_all]; norm_num
  have habs := Matrix.abs_inner_toEuclideanCLM_le_opNorm hlsMatrix hu.le hu.le
  rw [hray] at habs; norm_num at habs; exact habs

/-- **Strict separation of nonnegative and negative-weight adversaries**
([HoyerLeeSpalek2007], §7.2): `ADV(f_hw3) ≤ 3 < 16/5 ≤ ADV±(f_hw3)`. -/
theorem sixteen_fifths_le_generalAdversary_hls :
    (16 / 5 : ℝ) ≤ generalAdversary hlsPromise hlsFun := by
  have hm_pos : 0 < maxDiffNorm hlsMatrix := (maxDiffNorm_nonneg _).lt_of_ne fun h0 => by
    have hnorm := hlsMatrix_opNorm_ge
    rw [eq_zero_of_maxDiffNorm_eq_zero hlsMatrix_isAdversary h0.symm, map_zero, norm_zero] at hnorm
    linarith
  calc (16 / 5 : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hlsMatrix‖ / 1 := by
        simpa using hlsMatrix_opNorm_ge
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) hlsMatrix‖ / maxDiffNorm hlsMatrix :=
        div_le_div_of_nonneg_left (norm_nonneg _) hm_pos hlsMatrix_maxDiffNorm_le_one
    _ ≤ generalAdversary hlsPromise hlsFun :=
        le_generalAdversary hlsMatrix_isSymm hlsMatrix_isAdversary

theorem spectralAdversary_lt_generalAdversary_hls :
    spectralAdversary hlsPromise hlsFun < generalAdversary hlsPromise hlsFun :=
  lt_of_le_of_lt spectralAdversary_hls_le_three
    (lt_of_lt_of_le (by norm_num) sixteen_fifths_le_generalAdversary_hls)

/-! ### Non-Boolean finite alphabet `Fin 3` instance and relational boundary witnesses -/

def ternary1 (x : BitString 1) : Fin 3 := if x 0 then 1 else 2

def ternary1Out : Fin 3 → Finset (Fin 1 × Bool × Unit)
  | 0 => ∅ | 1 => {(0, true, ())} | 2 => {(0, false, ())}

example :
    (1 - 2 * √((0 : ℝ) * (1 - 0)) - 0) * generalAdversary (fun _ => True) ternary1 ≤ 2 * (1 : ℕ) :=
  one_sub_mul_generalAdversary_le readBit norm_ψ₀ 1 ternary1Out
    (fun a b hab => by fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide)
    le_rfl (by norm_num) fun x _ => by
      cases hx : x 0
      · have hc : ternary1Out (ternary1 x) = acceptᶜ := by
          simp only [ternary1, ternary1Out, hx]; decide
        rw [hc, measureProb_compl, norm_run, norm_ψ₀, one_pow, measureProb_readBit, hx,
          bitVal_false]
      · have ha : ternary1Out (ternary1 x) = accept := by simp [ternary1, ternary1Out, hx, accept]
        rw [ha, measureProb_readBit, hx, bitVal_true]; norm_num

/-- Boundary witness: `missingSym` on `Fin 2 → ZMod 3` is genuinely relational (`0, 0` accepts both
`1` and `2`), and `IsRelAdversaryMatrix` rejects both diagonal entries on dead inputs and nonzero
entries between inputs sharing a valid output. -/
private abbrev missingSym (x : Fin 2 → ZMod 3) (b : ZMod 3) : Prop := x 0 ≠ b ∧ x 1 ≠ b

example : missingSym (fun _ => 0) 1 ∧ missingSym (fun _ => 0) 2 := by decide

example :
    ¬ IsRelAdversaryMatrix (fun _ : Fin 2 → ZMod 3 => True) (fun _ (_ : ZMod 3) => False)
        (1 : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℝ) := fun h =>
  (h (fun _ => 0) (fun _ => 0) (by simp)).2.2.1 rfl

example :
    ¬ IsRelAdversaryMatrix (fun _ => True) missingSym
        (Matrix.of fun x y : Fin 2 → ZMod 3 =>
          if (x = (fun _ => 0) ∧ y = ![0, 1]) ∨ (x = ![0, 1] ∧ y = (fun _ => 0)) then (1 : ℝ)
          else 0) := fun h =>
  (h (fun _ => 0) ![0, 1] (by simp)).2.2.2 2 (by decide)

end CslibFrontierTests.QuantumGeneralAdversary
