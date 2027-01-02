/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Coupling
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` Coupling Engine for Salted 1-Round Even-Mansour

This module proves the concrete `(P, T)`-`BF-ROM` adaptive chosen-plaintext PRF bound
`bfrom_saltedEM_le` for single-key salted 1-round Even-Mansour `E_{a, k}(x) = H(a, x + k) + k`
over `BitString m` against a uniform random function `f : BitString m -> BitString m`, reusing the
cylinder and oracle-independent trace helpers from `SaltedEvenMansour.Coupling`.

## Main results

* `Cslib.Crypto.AIROM.SaltedEvenMansour.bfrom_saltedEM_le`
-/

public section

namespace Cslib.Crypto.AIROM.SaltedEvenMansour

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

private abbrev ROComp (Salt : Type) (m : ℕ) :=
  ProbOracleComp (fun _ : Salt × BitString m => BitString m)

private abbrev BOracle (Salt : Type) (m P : ℕ) :=
  BitFixingOracle (Salt × BitString m) (BitString m) P

private abbrev Adv (Salt State : Type) (m : ℕ) :=
  Salt × Option (State × BitString m) → ROComp Salt m ((BitString m × State) ⊕ Bool)

private abbrev TraceDist (Salt : Type) (m : ℕ) :=
  PMF (Finset (Salt × BitString m) × Finset (BitString m))

private abbrev IdealCont (Salt : Type) (m : ℕ) :=
  (BitString m → BitString m) → ROComp Salt m Bool

private theorem cylinderAcc_congr_vals {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R]
    (μ : PMF (D → R)) (J : Finset D) {z₁ z₂ : D → R}
    (h : ∀ u ∈ J, z₁ u = z₂ u) (prog : ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z₁ prog = cylinderAcc μ J z₂ prog := by
  unfold cylinderAcc
  refine Finset.sum_congr rfl fun H _ => ?_
  have heq : (∀ u ∈ J, H u = z₁ u) ↔ (∀ u ∈ J, H u = z₂ u) :=
    forall₂_congr fun u hu => by rw [h u hu]
  exact if_congr heq rfl rfl

private theorem abs_avg_sub_le {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 ≤ c) (f g h : ι → ℝ)
    (hle : ∀ i, |f i - g i| ≤ h i) :
    |c * ∑ i, f i - c * ∑ i, g i| ≤ c * ∑ i, h i := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hle i)) hc

private theorem sum_badKey_le {Salt : Type} [DecidableEq Salt] {m : ℕ}
    (F : Finset (Salt × BitString m)) (a : Salt)
    (J₁ : Finset (Salt × BitString m)) (J₂ : Finset (BitString m)) :
    (∑ k : BitString m, if IsBadKey F a k J₁ J₂ then (1 : ℝ) else 0) ≤
      (J₂.card : ℝ) * (((F.filter fun u => u.1 = a).card : ℝ) + (J₁.card : ℝ)) := by
  let bad := J₂.biUnion fun x => (F.filter (fun u => u.1 = a) ∪ J₁).image fun u => u.2 + x
  have hsum : (∑ k : BitString m, if IsBadKey F a k J₁ J₂ then (1 : ℝ) else 0) ≤
      ∑ k : BitString m, if k ∈ bad then (1 : ℝ) else 0 := Finset.sum_le_sum fun k _ => by
    by_cases h : IsBadKey F a k J₁ J₂
    · obtain ⟨x, hx, hm⟩ := h
      have hk : k ∈ bad := Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨(a, x + k),
        Finset.mem_union.mpr (hm.imp (fun h' => Finset.mem_filter.mpr ⟨h', rfl⟩) id),
        by rw [add_comm x k, BitString.add_cancel_right]⟩⟩
      rw [ite_eq_left ⟨x, hx, hm⟩, ite_eq_left hk]
    · rw [ite_eq_right h]
      positivity
  have hcast : (bad.card : ℝ) ≤
      (J₂.card : ℝ) * (((F.filter fun u => u.1 = a).card : ℝ) + J₁.card) := by
    exact_mod_cast Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ =>
      Finset.card_image_le.trans (Finset.card_union_le _ _)).trans_eq (by simp)
  exact (hsum.trans_eq (by simp)).trans hcast

private theorem saltedPrfLoop_eq_bind {Salt State : Type} {m : ℕ} (a : Salt)
    (f : BitString m → ROComp Salt m (BitString m)) (B : Adv Salt State m)
    (r : ℕ) (st : Option (State × BitString m)) :
    AdaptivePRF.saltedPrfLoop a f B r st =
      B (a, st) >>= fun resp => match resp with
        | .inr b => pure b
        | .inl (x, st') => match r with
          | 0 => pure false
          | r' + 1 => f x >>= fun y => AdaptivePRF.saltedPrfLoop a f B r' (some (st', y)) := by
  conv_lhs => unfold AdaptivePRF.saltedPrfLoop
  congr 1
  funext resp
  cases resp <;> rfl

section FintypeSalt

variable {Salt State : Type} [Fintype Salt] [DecidableEq Salt] {m P : ℕ}

private theorem idealCyl_query_inl (O : BOracle Salt m P)
    (J₁ : Finset (Salt × BitString m)) (z₁ : Salt × BitString m → BitString m)
    (J₂ : Finset (BitString m)) (z₂ : BitString m → BitString m) (d : ℕ)
    (cont : Fin (d + 1) → (BitString m → BitString m) → ROComp Salt m Bool) :
    idealCyl O J₁ z₁ J₂ z₂ (fun f => OracleComp.query (Sum.inl d) >>= fun c => cont c f) =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), idealCyl O J₁ z₁ J₂ z₂ (fun f => cont c f) := by
  unfold idealCyl
  rw [← Finset.mul_sum, mul_left_comm]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hJ : ∀ x ∈ J₂, f x = z₂ x
  · rw [ite_eq_left hJ, cylinderAcc_query_inl]
    simp_rw [Finset.mul_sum, ite_eq_left hJ]
    exact Finset.sum_congr rfl fun c _ => by ring
  · simp [ite_eq_right hJ]

private theorem abs_cyl_congr_le (O : BOracle Salt m P) (a : Salt) (k : BitString m)
    {J₁ : Finset (Salt × BitString m)} {z₁ : Salt × BitString m → BitString m}
    {J₂ : Finset (BitString m)} {z₂ : BitString m → BitString m}
    {p₁ p₂ : ROComp Salt m Bool} {q₁ q₂ : (BitString m → BitString m) → ROComp Salt m Bool}
    {b : ℝ}
    (hr : cylinderAcc O.toPMF (combSet a k J₁ J₂) (combVals k J₁ z₁ z₂) p₁ =
      cylinderAcc O.toPMF (combSet a k J₁ J₂) (combVals k J₁ z₁ z₂) p₂)
    (hi : ∀ f, cylinderAcc O.toPMF J₁ z₁ (q₁ f) = cylinderAcc O.toPMF J₁ z₁ (q₂ f))
    (hle : |realCyl O a k J₁ z₁ J₂ z₂ p₂ - idealCyl O J₁ z₁ J₂ z₂ q₂| ≤ b) :
    |realCyl O a k J₁ z₁ J₂ z₂ p₁ - idealCyl O J₁ z₁ J₂ z₂ q₁| ≤ b := by
  simpa only [realCyl, idealCyl, hr, hi] using hle

private theorem abs_uniform_split_le (O : BOracle Salt m P) (a : Salt) (k : BitString m)
    {r i : ℝ} {μ : BitString m → TraceDist Salt m}
    (h : ((∀ y, ∀ pair ∈ (μ y).support, IsBadKey O.fixed a k pair.1 pair.2) ∧
        (0 ≤ r ∧ r ≤ 1) ∧ (0 ≤ i ∧ i ≤ 1)) ∨
      ∃ r' i' : BitString m → ℝ, r = ((2 : ℝ) ^ m)⁻¹ * ∑ y, r' y ∧
        i = ((2 : ℝ) ^ m)⁻¹ * ∑ y, i' y ∧ ∀ y, |r' y - i' y| ≤ badProb O.fixed a k (μ y)) :
    |r - i| ≤ badProb O.fixed a k ((PMF.uniformOfFintype (BitString m)).bind μ) := by
  rcases h with ⟨hbad, hr01, hi01⟩ | ⟨r', i', rfl, rfl, hle⟩
  · rw [badProb_eq_one_of_support O.fixed a k fun pair hp => by
      obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
      exact hbad y pair hy]
    exact abs_le.mpr ⟨by linarith [hr01.1, hi01.2], by linarith [hr01.2, hi01.1]⟩
  · rw [badProb_bind]
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat, ← Finset.mul_sum]
    exact abs_avg_sub_le ((2 : ℝ) ^ m)⁻¹ (by positivity) r' i' _ hle

private theorem realCyl_split_ro (O : BOracle Salt m P) (a : Salt) (k : BitString m)
    {J₁ : Finset (Salt × BitString m)} (z₁ : Salt × BitString m → BitString m)
    (J₂ : Finset (BitString m)) (z₂ : BitString m → BitString m)
    {q : Salt × BitString m} (hq : q ∉ J₁) (hnot : ∀ x ∈ J₂, q ≠ (a, x + k))
    (cont : BitString m → ROComp Salt m Bool) :
    realCyl O a k J₁ z₁ J₂ z₂ (OracleComp.query (Sum.inr q) >>= cont) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ y : BitString m,
        realCyl O a k (insert q J₁) (Function.update z₁ q y) J₂ z₂ (cont y) := by
  have hnotC : q ∉ combSet a k J₁ J₂ := fun hm =>
    (Finset.mem_union.mp hm).elim hq fun hmE => by
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmE
      exact hnot x hx heq.symm
  have hcard : (insert q J₁).card + J₂.card = J₁.card + J₂.card + 1 := by
    rw [Finset.card_insert_of_notMem hq]
    omega
  unfold realCyl
  rw [cylinderAcc_split_coord O.toPMF _ hnotC]
  simp_rw [← combSet_insert_ro, ← combVals_update_ro, hcard, pow_succ, ← Finset.mul_sum]
  field_simp

private theorem realCyl_split_enc (O : BOracle Salt m P) (a : Salt) (k : BitString m)
    {J₁ : Finset (Salt × BitString m)} (z₁ : Salt × BitString m → BitString m)
    {J₂ : Finset (BitString m)} (z₂ : BitString m → BitString m)
    {x : BitString m} (hx : x ∉ J₂) (hnot : (a, x + k) ∉ J₁)
    (cont : BitString m → ROComp Salt m Bool) :
    realCyl O a k J₁ z₁ J₂ z₂ (evalM a k x >>= cont) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ y : BitString m,
        realCyl O a k J₁ z₁ (insert x J₂) (Function.update z₂ x y) (cont y) := by
  have hnotC : (a, x + k) ∉ combSet a k J₁ J₂ := fun hm =>
    (Finset.mem_union.mp hm).elim hnot fun hmE => (Finset.mem_image.mp hmE).elim
      fun _ ⟨hx', heq⟩ => hx ((shift_pair_injective a k heq) ▸ hx')
  simp only [realCyl, evalM, bind_assoc, pure_bind]
  change _ * cylinderAcc O.toPMF _ _ (OracleComp.query (Sum.inr (a, x + k)) >>= _) = _
  rw [cylinderAcc_split_coord O.toPMF _ hnotC, ← Equiv.sum_comp (Equiv.addRight k)]
  simp_rw [Finset.card_insert_of_notMem hx, ← add_assoc, pow_succ, ← Finset.mul_sum]
  rw [← mul_assoc, show ((2 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ m) ^ (J₁.card + J₂.card) * (2 : ℝ) ^ m) =
    ((2 : ℝ) ^ m) ^ (J₁.card + J₂.card) by field_simp]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  change cylinderAcc _ _ (Function.update _ _ (y + k)) (cont (y + k + k)) = _
  rw [BitString.add_cancel_right, combSet_insert_enc]
  exact cylinderAcc_congr_vals O.toPMF _ (fun u hu =>
    (combVals_update_enc_on a k z₁ z₂ hnot y u (combSet_insert_enc a k x J₁ J₂ ▸ hu)).symm) _

private theorem abs_step_le_badProb {α : Type} (O : BOracle Salt m P) (a : Salt) (k : BitString m)
    (cR : α → ROComp Salt m Bool) (cI : α → IdealCont Salt m) (cT)
    (hmono : ∀ v J₁ z₁ J₂ z₂, ∀ p ∈ (cT v J₁ z₁ J₂ z₂).support, J₁ ⊆ p.1 ∧ J₂ ⊆ p.2)
    (hbase : ∀ v J₁ z₁ J₂ z₂, Disjoint J₁ O.fixed → ¬ IsBadKey O.fixed a k J₁ J₂ →
      |realCyl O a k J₁ z₁ J₂ z₂ (cR v) - idealCyl O J₁ z₁ J₂ z₂ (cI v)| ≤
        badProb O.fixed a k (cT v J₁ z₁ J₂ z₂))
    (p : ROComp Salt m α) (J₁ z₁ J₂ z₂) (hro : Disjoint J₁ O.fixed)
    (hgood : ¬ IsBadKey O.fixed a k J₁ J₂) :
    |realCyl O a k J₁ z₁ J₂ z₂ (p >>= cR) -
        idealCyl O J₁ z₁ J₂ z₂ (fun f => p >>= fun v => cI v f)| ≤
      badProb O.fixed a k (idealTraceProg O cT J₁ z₁ J₂ z₂ p) := by
  induction p using OracleComp.induction generalizing J₁ z₁ J₂ z₂ with
  | pure v => exact hbase v _ _ _ _ hro hgood
  | query_bind q cont ih =>
    rw [show (PFunctor.FreeM.bind (OracleComp.query q) cont >>= cR) =
      OracleComp.query q >>= fun r => cont r >>= cR from rfl]
    simp_rw [show ∀ f, (PFunctor.FreeM.bind (OracleComp.query q) cont >>= fun v => cI v f) =
      OracleComp.query q >>= fun r => cont r >>= fun v => cI v f from fun _ => rfl]
    cases q with
    | inl d =>
      rw [show realCyl O a k J₁ z₁ J₂ z₂ _ = ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1),
          realCyl O a k J₁ z₁ J₂ z₂ (cont c >>= cR) from by
        unfold realCyl
        rw [cylinderAcc_query_inl, mul_left_comm, Finset.mul_sum],
        idealCyl_query_inl, idealTraceProg_query_inl, badProb_bind]
      simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin, ← Finset.mul_sum]
      exact abs_avg_sub_le _ (by positivity) _ _ _ fun c => ih c J₁ z₁ J₂ z₂ hro hgood
    | inr q =>
      rw [idealTraceProg_query_inr]
      split_ifs with hF hR
      · have hs := fun H hH => (O.mem_support_toPMF_iff H).mp hH
        exact abs_cyl_congr_le O a k (cylinderAcc_query_inr_fixed O.toPMF _ _ hs hF _)
          (fun f => cylinderAcc_query_inr_fixed O.toPMF J₁ z₁ hs hF _)
          (ih (O.vals q) J₁ z₁ J₂ z₂ hro hgood)
      · exact abs_cyl_congr_le O a k ((cylinderAcc_query_inr_mem O.toPMF (J := combSet a k J₁ J₂)
            _ (Finset.mem_union_left _ hR) _).trans (by simp [combVals, hR]))
          (fun f => cylinderAcc_query_inr_mem O.toPMF z₁ hR _) (ih (z₁ q) J₁ z₁ J₂ z₂ hro hgood)
      · refine abs_uniform_split_le O a k ?_
        by_cases hhit : ∃ x ∈ J₂, q = (a, x + k)
        · obtain ⟨x, hx, rfl⟩ := hhit
          exact Or.inl ⟨fun y pair hp =>
            let ⟨h1, h2⟩ := idealTraceProg_mono O cT hmono (cont y) _ _ J₂ z₂ pair hp
            ⟨x, h2 hx, Or.inr (h1 (Finset.mem_insert_self _ _))⟩,
            realCyl_mem_Icc O z₁ z₂ hro hgood _, idealCyl_mem_Icc O z₁ J₂ z₂ hro _⟩
        · exact Or.inr ⟨_, _, realCyl_split_ro O a k z₁ J₂ z₂ hR (fun x hx e => hhit ⟨x, hx, e⟩) _,
            by simpa only [bind_assoc] using
              idealCyl_split_ro O z₁ J₂ z₂ hR fun y f => cont y >>= fun v => cI v f,
            fun y => ih y (insert q J₁) (Function.update z₁ q y) J₂ z₂
              (Finset.disjoint_insert_left.mpr ⟨hF, hro⟩) fun ⟨x, hx, hm⟩ =>
              hm.elim (fun h => hgood ⟨x, hx, Or.inl h⟩) fun h => (Finset.mem_insert.mp h).elim
                (fun e => hhit ⟨x, hx, e.symm⟩) fun h' => hgood ⟨x, hx, Or.inr h'⟩⟩

private theorem abs_loop_base_bool (O : BOracle Salt m P) {a : Salt} {k : BitString m}
    {A₁ : Finset (Salt × BitString m)} (w₁ : Salt × BitString m → BitString m)
    {A₂ : Finset (BitString m)} (w₂ : BitString m → BitString m)
    (hA₁ : Disjoint A₁ O.fixed) (hAg : ¬ IsBadKey O.fixed a k A₁ A₂)
    (b : Bool) (μ : TraceDist Salt m) :
    |realCyl O a k A₁ w₁ A₂ w₂ (pure b) - idealCyl O A₁ w₁ A₂ w₂ (fun _ => pure b)| ≤
      badProb O.fixed a k μ := by
  cases b
  · simp [realCyl, idealCyl, cylinderAcc_pure_false, badProb_nonneg]
  · have hR : realCyl O a k A₁ w₁ A₂ w₂ (pure true) = 1 := by
      unfold realCyl
      rw [cylinderAcc_pure_true, O.toPMF_cylinder_toReal (disjoint_combSet hA₁ hAg),
        card_combSet hAg, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    have hI : idealCyl O A₁ w₁ A₂ w₂ (fun _ => pure true) = 1 := by
      have hsum : (∑ f : BitString m → BitString m, if ∀ x ∈ A₂, f x = w₂ x then
            (uniformOracle (BitString m) (BitString m) f).toReal else 0) =
          1 / ((2 : ℝ) ^ m) ^ A₂.card := by
        rw [show (1 : ℝ) / ((2 : ℝ) ^ m) ^ A₂.card =
              1 / (Fintype.card (BitString m) : ℝ) ^ A₂.card by
            rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat],
          ← uniformOracle_cylinder_toReal A₂ w₂, Probability.PMF.toOuterMeasure_apply_toReal]
        exact Finset.sum_congr rfl fun f _ => by by_cases h : ∀ x ∈ A₂, f x = w₂ x <;> simp [h]
      unfold idealCyl
      simp_rw [cylinderAcc_pure_true, O.toPMF_cylinder_toReal hA₁, BitString.card,
        Nat.cast_pow, Nat.cast_ofNat]
      trans ((2 : ℝ) ^ m) ^ (A₁.card + A₂.card) *
          ((1 / ((2 : ℝ) ^ m) ^ A₂.card) * (1 / ((2 : ℝ) ^ m) ^ A₁.card))
      · congr 1
        rw [← hsum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      · rw [pow_add]
        field_simp
    rw [hR, hI, sub_self, abs_zero]
    exact badProb_nonneg _ _ _ _

private theorem realCyl_evalM_mem (O : BOracle Salt m P) (a : Salt) (k : BitString m)
    {A₁ : Finset (Salt × BitString m)} (w₁ : Salt × BitString m → BitString m)
    {A₂ : Finset (BitString m)} (w₂ : BitString m → BitString m)
    {x : BitString m} (hx : x ∈ A₂) (hAg : ¬ IsBadKey O.fixed a k A₁ A₂)
    (cont : BitString m → ROComp Salt m Bool) :
    realCyl O a k A₁ w₁ A₂ w₂ (evalM a k x >>= cont) =
      realCyl O a k A₁ w₁ A₂ w₂ (cont (w₂ x)) := by
  have hmem : (a, x + k) ∈ combSet a k A₁ A₂ :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hval : combVals k A₁ w₁ w₂ (a, x + k) + k = w₂ x := by
    simp [combVals, show (a, x + k) ∉ A₁ from fun h => hAg ⟨x, hx, Or.inr h⟩,
      BitString.add_cancel_right]
  unfold realCyl evalM
  simp only [bind_assoc, pure_bind]
  change _ * cylinderAcc O.toPMF _ _ (OracleComp.query (Sum.inr (a, x + k)) >>= _) = _
  rw [cylinderAcc_query_inr_mem O.toPMF _ hmem, hval]

private theorem abs_enc_fresh_le (O : BOracle Salt m P) (a : Salt) (k : BitString m)
    (contR : BitString m → ROComp Salt m Bool)
    (contI : BitString m → (BitString m → BitString m) → ROComp Salt m Bool)
    (contT : BitString m → Finset (Salt × BitString m) → (Salt × BitString m → BitString m) →
      Finset (BitString m) → (BitString m → BitString m) → TraceDist Salt m)
    (hmono : ∀ y A₁ w₁ A₂ w₂ pair, pair ∈ (contT y A₁ w₁ A₂ w₂).support →
      A₁ ⊆ pair.1 ∧ A₂ ⊆ pair.2)
    (A₁ : Finset (Salt × BitString m)) (w₁ : Salt × BitString m → BitString m)
    (A₂ : Finset (BitString m)) (w₂ : BitString m → BitString m)
    (hA₁ : Disjoint A₁ O.fixed) (hAg : ¬ IsBadKey O.fixed a k A₁ A₂) {x : BitString m}
    (hx : x ∉ A₂)
    (ih : ∀ y, ¬ IsBadKey O.fixed a k A₁ (insert x A₂) →
      |realCyl O a k A₁ w₁ (insert x A₂) (Function.update w₂ x y) (contR y) -
          idealCyl O A₁ w₁ (insert x A₂) (Function.update w₂ x y) (fun f => contI y f)| ≤
        badProb O.fixed a k (contT y A₁ w₁ (insert x A₂) (Function.update w₂ x y))) :
    |realCyl O a k A₁ w₁ A₂ w₂ (evalM a k x >>= contR) -
        idealCyl O A₁ w₁ A₂ w₂ (fun f => (pure (f x) : ROComp Salt m _) >>= fun y => contI y f)| ≤
      badProb O.fixed a k ((PMF.uniformOfFintype (BitString m)).bind fun y =>
        contT y A₁ w₁ (insert x A₂) (Function.update w₂ x y)) := by
  refine abs_uniform_split_le O a k ?_
  by_cases hhit : (a, x + k) ∈ O.fixed ∨ (a, x + k) ∈ A₁
  · left
    exact ⟨fun y pair hp => let ⟨h1, h2⟩ := hmono y A₁ w₁ (insert x A₂) _ pair hp
      ⟨x, h2 (Finset.mem_insert_self _ _), hhit.imp id fun h => h1 h⟩,
      realCyl_mem_Icc O w₁ w₂ hA₁ hAg _, idealCyl_mem_Icc O w₁ A₂ w₂ hA₁ _⟩
  · right
    push Not at hhit
    have hAg' : ¬ IsBadKey O.fixed a k A₁ (insert x A₂) := fun ⟨x', hx', hm⟩ =>
      (Finset.mem_insert.mp hx').elim (fun e => hm.elim (e ▸ hhit.1) (e ▸ hhit.2))
        fun hx'' => hAg ⟨x', hx'', hm⟩
    exact ⟨_, _, realCyl_split_enc O a k w₁ w₂ hx hhit.2 contR,
      by simpa only [pure_bind] using idealCyl_split_enc O A₁ w₁ w₂ hx contI,
      fun y => ih y hAg'⟩

private theorem abs_loop_le_badProb (O : BOracle Salt m P) (a : Salt) (k : BitString m)
    (B : Adv Salt State m) (r : ℕ) (st J₁ z₁ J₂ z₂) (hro : Disjoint J₁ O.fixed)
    (hgood : ¬ IsBadKey O.fixed a k J₁ J₂) :
    |realCyl O a k J₁ z₁ J₂ z₂ (AdaptivePRF.saltedPrfLoop a (evalM a k) B r st) -
        idealCyl O J₁ z₁ J₂ z₂
          (fun f => AdaptivePRF.saltedPrfLoop a (fun x => pure (f x)) B r st)| ≤
      badProb O.fixed a k (idealTraceLoop O a B r st J₁ z₁ J₂ z₂) := by
  induction r generalizing st J₁ z₁ J₂ z₂ with
  | zero =>
    let cR : (BitString m × State) ⊕ Bool → ROComp Salt m Bool := fun resp => match resp with
      | .inr b => pure b | .inl (_, _) => pure false
    rw [saltedPrfLoop_eq_bind]
    simp_rw [saltedPrfLoop_eq_bind (r := 0)]
    unfold idealTraceLoop
    exact abs_step_le_badProb O a k cR (fun r _ => cR r) (fun _ A₁ _ A₂ _ => PMF.pure (A₁, A₂))
      (fun _ A₁ _ A₂ _ pair hp => by simp_all)
      (fun r A₁ w₁ A₂ w₂ hA₁ hAg => by cases r <;> exact abs_loop_base_bool O w₁ w₂ hA₁ hAg _ _)
      (B (a, st)) J₁ z₁ J₂ z₂ hro hgood
  | succ r' ih =>
    let cR : (BitString m × State) ⊕ Bool → ROComp Salt m Bool := fun resp => match resp with
      | .inr b => pure b
      | .inl (x, st') =>
        evalM a k x >>= fun y => AdaptivePRF.saltedPrfLoop a (evalM a k) B r' (some (st', y))
    let cI : (BitString m × State) ⊕ Bool → IdealCont Salt m := fun resp f => match resp with
      | .inr b => pure b
      | .inl (x, st') => (pure (f x) : ROComp Salt m _) >>= fun y =>
          AdaptivePRF.saltedPrfLoop a (fun w => pure (f w)) B r' (some (st', y))
    let cT : (BitString m × State) ⊕ Bool → _ → _ → _ → _ → TraceDist Salt m :=
      fun resp A₁ w₁ A₂ w₂ => match resp with
      | .inr _ => PMF.pure (A₁, A₂)
      | .inl (x, st') => if x ∈ A₂ then idealTraceLoop O a B r' (some (st', w₂ x)) A₁ w₁ A₂ w₂
        else (PMF.uniformOfFintype (BitString m)).bind fun y =>
          idealTraceLoop O a B r' (some (st', y)) A₁ w₁ (insert x A₂) (Function.update w₂ x y)
    rw [saltedPrfLoop_eq_bind]
    simp_rw [saltedPrfLoop_eq_bind (r := r' + 1)]
    unfold idealTraceLoop
    refine abs_step_le_badProb O a k cR cI cT (fun resp A₁ w₁ A₂ w₂ pair hp => by
      rcases resp with ⟨x, st'⟩ | _
      · dsimp only [cT] at hp
        split_ifs at hp with hx
        · exact idealTraceLoop_mono O a B r' _ A₁ w₁ A₂ w₂ pair hp
        · obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
          have h := idealTraceLoop_mono O a B r' _ A₁ w₁ (insert x A₂) _ pair hy
          exact ⟨h.1, (Finset.subset_insert x A₂).trans h.2⟩
      · simp_all [cT]) (fun resp A₁ w₁ A₂ w₂ hA₁ hAg => by
      rcases resp with ⟨x, st'⟩ | b
      · dsimp only [cR, cI, cT]
        split_ifs with hx
        · simp_rw [pure_bind]
          rw [realCyl_evalM_mem O a k w₁ w₂ hx hAg, idealCyl_enc_mem O A₁ w₁ w₂ hx
            fun y f => AdaptivePRF.saltedPrfLoop a (fun w => pure (f w)) B r' (some (st', y))]
          exact ih (some (st', w₂ x)) A₁ w₁ A₂ w₂ hA₁ hAg
        · exact abs_enc_fresh_le O a k _ _ (fun y => idealTraceLoop O a B r' (some (st', y)))
            (fun y => idealTraceLoop_mono O a B r' (some (st', y))) A₁ w₁ A₂ w₂ hA₁ hAg hx
            fun y hAg' => ih _ A₁ w₁ (insert x A₂) (Function.update w₂ x y) hA₁ hAg'
      · exact abs_loop_base_bool O w₁ w₂ hA₁ hAg b _)
      (B (a, st)) J₁ z₁ J₂ z₂ hro hgood

private theorem sum_badProb_loop_le {q T : ℕ} (O : BOracle Salt m P) (a : Salt)
    {B : Adv Salt State m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (∑ k : BitString m, badProb O.fixed a k
        (idealTraceLoop O a B q none ∅ (fun _ => 0) ∅ (fun _ => 0))) ≤
      (q : ℝ) * (((O.fixed.filter fun u => u.1 = a).card : ℝ) + (((q + 1) * T : ℕ) : ℝ)) := by
  set μ := idealTraceLoop O a B q none ∅ (fun _ => 0) ∅ (fun _ => 0)
  unfold badProb
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  trans ∑ pair, (μ pair).toReal * ((q : ℝ) *
      (((O.fixed.filter fun u => u.1 = a).card : ℝ) + (((q + 1) * T : ℕ) : ℝ)))
  · refine Finset.sum_le_sum fun pair _ => ?_
    by_cases hp : pair ∈ μ.support
    · obtain ⟨h1, h2⟩ := idealTraceLoop_card_le O a hB q _ _ _ _ _ pair hp
      simp only [Finset.card_empty, zero_add] at h1 h2
      exact mul_le_mul_of_nonneg_left ((sum_badKey_le _ _ _ _).trans (by gcongr))
        ENNReal.toReal_nonneg
    · simp [(μ.apply_eq_zero_iff pair).mpr hp]
  · rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

section NonemptySalt

variable [Nonempty Salt]

private theorem ideal_exp_eq_avg {q : ℕ} (O : BOracle Salt m P) (B : Adv Salt State m) :
    Pr[bfromGame O (saltedEMIdealExp q) B] = (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      idealCyl O ∅ (fun _ => 0) ∅ (fun _ => 0)
        (fun f => AdaptivePRF.saltedPrfLoop a (fun x => pure (f x)) B q none) := by
  rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedEMIdealExp, AdaptivePRF.saltedPrfRandExperiment, run_bind, run_sample,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [idealCyl, Finset.card_empty, add_zero, pow_zero, one_mul, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, ↓reduceIte, cylinderAcc_empty, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal, uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun H _ => by ring

private theorem real_exp_eq_avg {q : ℕ} (O : BOracle Salt m P) (B : Adv Salt State m) :
    Pr[bfromGame O (saltedEMRealExp q) B] = (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      ((2 : ℝ) ^ m)⁻¹ * ∑ k : BitString m,
        realCyl O a k ∅ (fun _ => 0) ∅ (fun _ => 0)
          (AdaptivePRF.saltedPrfLoop a (evalM a k) B q none) := by
  rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedEMRealExp, AdaptivePRF.saltedPrfRealExperiment, run_bind, run_sample,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [realCyl, Finset.card_empty, add_zero, pow_zero, one_mul, combSet, Finset.image_empty,
    Finset.union_empty, cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => by ring

end NonemptySalt

end FintypeSalt

end Helpers

/-! ### Main `BF-ROM` Bound -/

/-- **BF-ROM Salted Single-Key Even-Mansour PRF Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x BitString m -> BitString m`, every adaptive `q`-encryption-query distinguisher making at
most `T` random-oracle queries per round distinguishes `H(a, x + k) + k` from an independent
uniform random function with advantage at most
`q * P / (|Salt| * 2 ^ m) + q * (q + 1) * T / 2 ^ m`. -/
theorem bfrom_saltedEM_le {Salt State : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    {m P q T : ℕ} (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedEMRealExp q) B)
        (bfromGame O (saltedEMIdealExp q) B) : ℝ) ≤
      (q : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hsumR : ∑ a : Salt, ((O.fixed.filter fun u => u.1 = a).card : ℝ) ≤ P := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := O.fixed)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm.trans_le O.card_le
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    real_exp_eq_avg O B, ideal_exp_eq_avg O B]
  refine (abs_avg_sub_le (Fintype.card Salt : ℝ)⁻¹ (by positivity) _ _
    (fun a => ((2 : ℝ) ^ m)⁻¹ * ((q : ℝ) *
      (((O.fixed.filter fun u => u.1 = a).card : ℝ) + (((q + 1) * T : ℕ) : ℝ)))) fun a => ?_).trans
    ?_
  · rw [show idealCyl O ∅ (fun _ => 0) ∅ (fun _ => 0)
          (fun f => AdaptivePRF.saltedPrfLoop a (fun x => pure (f x)) B q none) =
        ((2 : ℝ) ^ m)⁻¹ * ∑ _k : BitString m,
          idealCyl O ∅ (fun _ => 0) ∅ (fun _ => 0)
            (fun f => AdaptivePRF.saltedPrfLoop a (fun x => pure (f x)) B q none) from by
      rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]]
    exact (abs_avg_sub_le ((2 : ℝ) ^ m)⁻¹ (by positivity) _ _ _ fun k =>
      abs_loop_le_badProb O a k B q none ∅ (fun _ => 0) ∅ (fun _ => 0)
        (Finset.disjoint_empty_left _) (fun ⟨_, hx, _⟩ => absurd hx (Finset.notMem_empty _))).trans
      (mul_le_mul_of_nonneg_left (sum_badProb_loop_le O a hB) (by positivity))
  · simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [show (Fintype.card Salt : ℝ)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * ((q : ℝ) *
          ((∑ a : Salt, ((O.fixed.filter fun u => u.1 = a).card : ℝ)) +
            (Fintype.card Salt : ℝ) * (((q + 1) * T : ℕ) : ℝ)))) =
        (q : ℝ) * (∑ a : Salt, ((O.fixed.filter fun u => u.1 = a).card : ℝ)) /
            ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
          (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m by field_simp [hS_pos.ne']]
    gcongr

end Cslib.Crypto.AIROM.SaltedEvenMansour
