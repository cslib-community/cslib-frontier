/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Coupling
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

variable {Salt State : Type} {m P : ℕ}

private theorem abs_avg_sub_le {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 ≤ c) (f g h : ι → ℝ)
    (hle : ∀ i, |f i - g i| ≤ h i) :
    |c * ∑ i, f i - c * ∑ i, g i| ≤ c * ∑ i, h i := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hle i)) hc

private theorem abs_step_inr_fresh_le [Fintype Salt] [DecidableEq Salt] {α : Type}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt) (k : BitString m)
    (cR : α → ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool)
    (cI : α → (BitString m → BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool)
    (cT)
    (hmono : ∀ v J₁ z₁ J₂ z₂, ∀ pair ∈ (cT v J₁ z₁ J₂ z₂).support, J₁ ⊆ pair.1 ∧ J₂ ⊆ pair.2)
    {q : Salt × BitString m} {cont : BitString m → ProbOracleComp _ α}
    {J₁ : Finset (Salt × BitString m)} {z₁ : Salt × BitString m → BitString m}
    {J₂ : Finset (BitString m)} {z₂ : BitString m → BitString m}
    (hF : q ∉ O.fixed) (hR : q ∉ J₁) (hro : Disjoint J₁ O.fixed)
    (hgood : ¬ IsBadKey O.fixed a k J₁ J₂)
    (ih : ∀ y J₁' z₁', Disjoint J₁' O.fixed → ¬ IsBadKey O.fixed a k J₁' J₂ →
      |realCyl O a k J₁' z₁' J₂ z₂ (cont y >>= cR) -
          idealCyl O J₁' z₁' J₂ z₂ (fun f => cont y >>= fun v => cI v f)| ≤
        badProb O.fixed a k (idealTraceProg O cT J₁' z₁' J₂ z₂ (cont y))) :
    |realCyl O a k J₁ z₁ J₂ z₂ ((OracleComp.query (Sum.inr q) >>= cont) >>= cR) -
        idealCyl O J₁ z₁ J₂ z₂
          (fun f => (OracleComp.query (Sum.inr q) >>= cont) >>= fun v => cI v f)| ≤
      badProb O.fixed a k ((PMF.uniformOfFintype (BitString m)).bind fun y =>
        idealTraceProg O cT (insert q J₁) (Function.update z₁ q y) J₂ z₂ (cont y)) := by
  by_cases hhit : ∃ x ∈ J₂, q = (a, x + k)
  · obtain ⟨x, hx, rfl⟩ := hhit
    have hb1 : badProb O.fixed a k ((PMF.uniformOfFintype (BitString m)).bind fun y =>
        idealTraceProg O cT (insert (a, x + k) J₁) (Function.update z₁ (a, x + k) y)
          J₂ z₂ (cont y)) = 1 :=
      badProb_eq_one_of_support O.fixed a k fun pair hp => by
        obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
        obtain ⟨h1, h2⟩ := idealTraceProg_mono O cT hmono (cont y)
          (insert (a, x + k) J₁) (Function.update z₁ (a, x + k) y) J₂ z₂ pair hy
        exact ⟨x, h2 hx, Or.inr (h1 (Finset.mem_insert_self _ _))⟩
    have hrb := realCyl_mem_Icc O z₁ z₂ hro hgood
      ((OracleComp.query (Sum.inr (a, x + k)) >>= cont) >>= cR)
    have hib := idealCyl_mem_Icc O z₁ J₂ z₂ hro
      (fun f => (OracleComp.query (Sum.inr (a, x + k)) >>= cont) >>= fun v => cI v f)
    rw [hb1, abs_le]
    exact ⟨by linarith [hrb.1, hib.2], by linarith [hrb.2, hib.1]⟩
  · have hnotC : q ∉ combSet a k J₁ J₂ := fun hm =>
      (Finset.mem_union.mp hm).elim hR fun hmE => by
        obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hmE
        exact hhit ⟨x, hx, heq.symm⟩
    have hro' : Disjoint (insert q J₁) O.fixed := Finset.disjoint_insert_left.mpr ⟨hF, hro⟩
    have hgood' : ¬ IsBadKey O.fixed a k (insert q J₁) J₂ := fun ⟨x, hx, hm⟩ =>
      hm.elim (fun h => hgood ⟨x, hx, Or.inl h⟩) fun h =>
        (Finset.mem_insert.mp h).elim (fun heq => hhit ⟨x, hx, heq.symm⟩)
          fun h' => hgood ⟨x, hx, Or.inr h'⟩
    have hcard : (insert q J₁).card + J₂.card = J₁.card + J₂.card + 1 := by
      rw [Finset.card_insert_of_notMem hR]
      omega
    have hr : realCyl O a k J₁ z₁ J₂ z₂ ((OracleComp.query (Sum.inr q) >>= cont) >>= cR) =
        ((2 : ℝ) ^ m)⁻¹ * ∑ y : BitString m,
          realCyl O a k (insert q J₁) (Function.update z₁ q y) J₂ z₂ (cont y >>= cR) := by
      unfold realCyl
      rw [bind_assoc, cylinderAcc_split_coord O.toPMF _ hnotC]
      simp_rw [← combSet_insert_ro, ← combVals_update_ro, hcard, pow_succ, ← Finset.mul_sum]
      field_simp
    have hi : idealCyl O J₁ z₁ J₂ z₂
          (fun f => (OracleComp.query (Sum.inr q) >>= cont) >>= fun v => cI v f) =
        ((2 : ℝ) ^ m)⁻¹ * ∑ y : BitString m,
          idealCyl O (insert q J₁) (Function.update z₁ q y) J₂ z₂
            (fun f => cont y >>= fun v => cI v f) := by
      simp only [bind_assoc]
      exact idealCyl_split_ro O z₁ J₂ z₂ hR fun y f => cont y >>= fun v => cI v f
    rw [hr, hi, badProb_bind]
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← Finset.mul_sum]
    exact abs_avg_sub_le ((2 : ℝ) ^ m)⁻¹ (by positivity) _ _ _ fun y =>
      ih y (insert q J₁) (Function.update z₁ q y) hro' hgood'

private theorem abs_step_le_badProb [Fintype Salt] [DecidableEq Salt] {α : Type}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt) (k : BitString m)
    (cR : α → ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool)
    (cI : α → (BitString m → BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool)
    (cT)
    (hmono : ∀ v J₁ z₁ J₂ z₂, ∀ pair ∈ (cT v J₁ z₁ J₂ z₂).support, J₁ ⊆ pair.1 ∧ J₂ ⊆ pair.2)
    (hbase : ∀ v J₁ z₁ J₂ z₂, Disjoint J₁ O.fixed → ¬ IsBadKey O.fixed a k J₁ J₂ →
      |realCyl O a k J₁ z₁ J₂ z₂ (cR v) - idealCyl O J₁ z₁ J₂ z₂ (fun f => cI v f)| ≤
        badProb O.fixed a k (cT v J₁ z₁ J₂ z₂))
    (p : ProbOracleComp (fun _ : Salt × BitString m => BitString m) α) :
    ∀ J₁ z₁ J₂ z₂, Disjoint J₁ O.fixed → ¬ IsBadKey O.fixed a k J₁ J₂ →
      |realCyl O a k J₁ z₁ J₂ z₂ (p >>= cR) -
          idealCyl O J₁ z₁ J₂ z₂ (fun f => p >>= fun v => cI v f)| ≤
        badProb O.fixed a k (idealTraceProg O cT J₁ z₁ J₂ z₂ p) := by
  induction p using OracleComp.induction with
  | pure v =>
    intro J₁ z₁ J₂ z₂ hro hgood
    rw [idealTraceProg_pure, pure_bind]
    exact hbase v J₁ z₁ J₂ z₂ hro hgood
  | query_bind q cont ih =>
    intro J₁ z₁ J₂ z₂ hro hgood
    cases q with
    | inl d =>
      have hba : (PFunctor.FreeM.bind (OracleComp.query (Sum.inl d)) cont >>= cR) =
          (OracleComp.query (Sum.inl d) >>= fun c => cont c >>= cR) := rfl
      have hr : realCyl O a k J₁ z₁ J₂ z₂
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl d)) cont >>= cR) =
          ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1),
            realCyl O a k J₁ z₁ J₂ z₂ (cont c >>= cR) := by
        unfold realCyl
        rw [hba, cylinderAcc_query_inl, mul_left_comm, Finset.mul_sum]
      have hi : idealCyl O J₁ z₁ J₂ z₂
            (fun f => PFunctor.FreeM.bind (OracleComp.query (Sum.inl d)) cont >>= fun v => cI v f) =
          ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1),
            idealCyl O J₁ z₁ J₂ z₂ (fun f => cont c >>= fun v => cI v f) := by
        unfold idealCyl
        have hbf (f : BitString m → BitString m) :
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl d)) cont >>= fun v => cI v f) =
              (OracleComp.query (Sum.inl d) >>= fun c => cont c >>= fun v => cI v f) := rfl
        simp_rw [hbf]
        have hs : (∑ f : BitString m → BitString m, if ∀ x ∈ J₂, f x = z₂ x then
              (uniformOracle (BitString m) (BitString m) f).toReal * cylinderAcc O.toPMF J₁ z₁
                (OracleComp.query (Sum.inl d) >>= fun c => cont c >>= fun v => cI v f) else 0) =
            ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), ∑ f : BitString m → BitString m,
              if ∀ x ∈ J₂, f x = z₂ x then
                (uniformOracle (BitString m) (BitString m) f).toReal *
                  cylinderAcc O.toPMF J₁ z₁ (cont c >>= fun v => cI v f) else 0 := by
          trans ∑ f : BitString m → BitString m, ∑ c : Fin (d + 1),
              ((d + 1 : ℕ) : ℝ)⁻¹ * if ∀ x ∈ J₂, f x = z₂ x then
                (uniformOracle (BitString m) (BitString m) f).toReal *
                  cylinderAcc O.toPMF J₁ z₁ (cont c >>= fun v => cI v f) else 0
          · refine Finset.sum_congr rfl fun f _ => ?_
            by_cases hJ : ∀ x ∈ J₂, f x = z₂ x
            · rw [ite_eq_left hJ, cylinderAcc_query_inl, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [ite_eq_left hJ]
              ring
            · simp [hJ]
          · rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
        rw [hs, mul_left_comm]
        exact congrArg (((d + 1 : ℕ) : ℝ)⁻¹ * ·) (Finset.mul_sum _ _ _)
      rw [hr, hi, idealTraceProg_query_inl, badProb_bind]
      simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
      rw [← Finset.mul_sum]
      exact abs_avg_sub_le ((d + 1 : ℕ) : ℝ)⁻¹ (by positivity) _ _ _
        fun c => ih c J₁ z₁ J₂ z₂ hro hgood
    | inr q =>
      rw [idealTraceProg_query_inr]
      have hbaR : (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont >>= cR) =
          (OracleComp.query (Sum.inr q) >>= fun r => cont r >>= cR) := rfl
      have hbaI (f : BitString m → BitString m) :
          (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont >>= fun v => cI v f) =
            (OracleComp.query (Sum.inr q) >>= fun r => cont r >>= fun v => cI v f) := rfl
      by_cases hF : q ∈ O.fixed
      · rw [ite_eq_left hF]
        have hs := fun H hH => (O.mem_support_toPMF_iff H).mp hH
        have hr : realCyl O a k J₁ z₁ J₂ z₂
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont >>= cR) =
            realCyl O a k J₁ z₁ J₂ z₂ (cont (O.vals q) >>= cR) := by
          unfold realCyl
          rw [hbaR, cylinderAcc_query_inr_fixed O.toPMF _ _ hs hF]
        have hi : idealCyl O J₁ z₁ J₂ z₂
              (fun f => PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont >>=
                fun v => cI v f) =
            idealCyl O J₁ z₁ J₂ z₂ (fun f => cont (O.vals q) >>= fun v => cI v f) := by
          unfold idealCyl
          congr 1
          refine Finset.sum_congr rfl fun f _ => ?_
          dsimp only
          rw [hbaI f, cylinderAcc_query_inr_fixed O.toPMF _ _ hs hF]
        rw [hr, hi]
        exact ih (O.vals q) J₁ z₁ J₂ z₂ hro hgood
      · rw [ite_eq_right hF]
        by_cases hR : q ∈ J₁
        · rw [ite_eq_left hR]
          have hmem : q ∈ combSet a k J₁ J₂ := Finset.mem_union_left _ hR
          have hval : combVals k J₁ z₁ z₂ q = z₁ q := by simp [combVals, hR]
          have hr : realCyl O a k J₁ z₁ J₂ z₂
                (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont >>= cR) =
              realCyl O a k J₁ z₁ J₂ z₂ (cont (z₁ q) >>= cR) := by
            unfold realCyl
            rw [hbaR, cylinderAcc_query_inr_mem O.toPMF _ hmem, hval]
          have hi : idealCyl O J₁ z₁ J₂ z₂
                (fun f => PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont >>=
                  fun v => cI v f) =
              idealCyl O J₁ z₁ J₂ z₂ (fun f => cont (z₁ q) >>= fun v => cI v f) := by
            unfold idealCyl
            congr 1
            refine Finset.sum_congr rfl fun f _ => ?_
            dsimp only
            rw [hbaI f, cylinderAcc_query_inr_mem O.toPMF z₁ hR]
          rw [hr, hi]
          exact ih (z₁ q) J₁ z₁ J₂ z₂ hro hgood
        · rw [ite_eq_right hR]
          exact abs_step_inr_fresh_le O a k cR cI cT hmono hF hR hro hgood
            fun y J₁' z₁' h1 h2 => ih y J₁' z₁' J₂ z₂ h1 h2

private theorem abs_loop_enc_fresh_le [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt) (k : BitString m)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool))
    {r' : ℕ} {x : BitString m} {st' : State}
    {A₁ : Finset (Salt × BitString m)} {w₁ : Salt × BitString m → BitString m}
    {A₂ : Finset (BitString m)} {w₂ : BitString m → BitString m}
    (hx : x ∉ A₂) (hA₁ : Disjoint A₁ O.fixed) (hAg : ¬ IsBadKey O.fixed a k A₁ A₂)
    (ih : ∀ y, ¬ IsBadKey O.fixed a k A₁ (insert x A₂) →
      |realCyl O a k A₁ w₁ (insert x A₂) (Function.update w₂ x y)
          (emLoop a (evalM a k) B r' (some (st', y))) -
        idealCyl O A₁ w₁ (insert x A₂) (Function.update w₂ x y)
          (fun f => emLoop a (fun w => pure (f w)) B r' (some (st', y)))| ≤
        badProb O.fixed a k (idealTraceLoop O a B r' (some (st', y)) A₁ w₁
          (insert x A₂) (Function.update w₂ x y))) :
    |realCyl O a k A₁ w₁ A₂ w₂
        (evalM a k x >>= fun y => emLoop a (evalM a k) B r' (some (st', y))) -
      idealCyl O A₁ w₁ A₂ w₂
        (fun f => (pure (f x) : ProbOracleComp _ _) >>= fun y =>
          emLoop a (fun w => pure (f w)) B r' (some (st', y)))| ≤
      badProb O.fixed a k ((PMF.uniformOfFintype (BitString m)).bind fun y =>
        idealTraceLoop O a B r' (some (st', y)) A₁ w₁ (insert x A₂) (Function.update w₂ x y)) := by
  by_cases hhit : (a, x + k) ∈ O.fixed ∨ (a, x + k) ∈ A₁
  · have hb1 : badProb O.fixed a k ((PMF.uniformOfFintype (BitString m)).bind fun y =>
        idealTraceLoop O a B r' (some (st', y)) A₁ w₁ (insert x A₂) (Function.update w₂ x y)) =
        1 := badProb_eq_one_of_support O.fixed a k fun pair hp => by
      obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
      obtain ⟨h1, h2⟩ := idealTraceLoop_mono O a B r' (some (st', y))
        A₁ w₁ (insert x A₂) (Function.update w₂ x y) pair hy
      exact ⟨x, h2 (Finset.mem_insert_self _ _), hhit.imp id fun h => h1 h⟩
    have hrb := realCyl_mem_Icc O w₁ w₂ hA₁ hAg
      (evalM a k x >>= fun y => emLoop a (evalM a k) B r' (some (st', y)))
    have hib := idealCyl_mem_Icc O w₁ A₂ w₂ hA₁
      (fun f => (pure (f x) : ProbOracleComp _ _) >>= fun y =>
        emLoop a (fun w => pure (f w)) B r' (some (st', y)))
    rw [hb1, abs_le]
    exact ⟨by linarith [hrb.1, hib.2], by linarith [hrb.2, hib.1]⟩
  · push Not at hhit
    have hnotC : (a, x + k) ∉ combSet a k A₁ A₂ := fun hm =>
      (Finset.mem_union.mp hm).elim hhit.2 fun hmE => by
        obtain ⟨x', hx', heq⟩ := Finset.mem_image.mp hmE
        exact hx ((shift_pair_injective a k heq) ▸ hx')
    have hAg' : ¬ IsBadKey O.fixed a k A₁ (insert x A₂) := fun ⟨x', hx', hm⟩ =>
      (Finset.mem_insert.mp hx').elim
        (fun heq => hm.elim (heq ▸ hhit.1) (heq ▸ hhit.2))
        fun hx'' => hAg ⟨x', hx'', hm⟩
    have hr : realCyl O a k A₁ w₁ A₂ w₂
          (evalM a k x >>= fun y => emLoop a (evalM a k) B r' (some (st', y))) =
        ((2 : ℝ) ^ m)⁻¹ * ∑ y : BitString m,
          realCyl O a k A₁ w₁ (insert x A₂) (Function.update w₂ x y)
            (emLoop a (evalM a k) B r' (some (st', y))) := by
      unfold realCyl evalM
      simp only [bind_assoc, pure_bind]
      change _ * cylinderAcc O.toPMF _ _ (OracleComp.query (Sum.inr (a, x + k)) >>= _) = _
      rw [cylinderAcc_split_coord O.toPMF _ hnotC, ← Equiv.sum_comp (Equiv.addRight k)]
      have hcard : A₁.card + (insert x A₂).card = A₁.card + A₂.card + 1 := by
        rw [Finset.card_insert_of_notMem hx]
        omega
      simp_rw [hcard, pow_succ, ← Finset.mul_sum]
      have hfac : ((2 : ℝ) ^ m) ^ (A₁.card + A₂.card) =
          ((2 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ m) ^ (A₁.card + A₂.card) * (2 : ℝ) ^ m) := by field_simp
      calc ((2 : ℝ) ^ m) ^ (A₁.card + A₂.card) *
              ∑ y : BitString m, cylinderAcc O.toPMF (insert (a, x + k) (combSet a k A₁ A₂))
                (Function.update (combVals k A₁ w₁ w₂) (a, x + k) (Equiv.addRight k y))
                (emLoop a (evalM a k) B r' (some (st', Equiv.addRight k y + k)))
          = ((2 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ m) ^ (A₁.card + A₂.card) * (2 : ℝ) ^ m) *
              ∑ y : BitString m, cylinderAcc O.toPMF (combSet a k A₁ (insert x A₂))
                (combVals k A₁ w₁ (Function.update w₂ x y))
                (emLoop a (evalM a k) B r' (some (st', y))) := by
            rw [← hfac]
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            change cylinderAcc _ _ (Function.update _ _ (y + k))
              (emLoop a (evalM a k) B r' (some (st', y + k + k))) = _
            rw [BitString.add_cancel_right, combSet_insert_enc]
            exact cylinderAcc_congr_vals O.toPMF _ (fun u hu =>
              (combVals_update_enc_on a k w₁ w₂ hhit.2 y u
                (combSet_insert_enc a k x A₁ A₂ ▸ hu)).symm) _
        _ = _ := by
          rw [mul_assoc]
          rfl
    have hi : idealCyl O A₁ w₁ A₂ w₂
          (fun f => (pure (f x) : ProbOracleComp _ _) >>= fun y =>
            emLoop a (fun w => pure (f w)) B r' (some (st', y))) =
        ((2 : ℝ) ^ m)⁻¹ * ∑ y : BitString m,
          idealCyl O A₁ w₁ (insert x A₂) (Function.update w₂ x y)
            (fun f => emLoop a (fun w => pure (f w)) B r' (some (st', y))) := by
      simp only [pure_bind]
      exact idealCyl_split_enc O A₁ w₁ w₂ hx
        fun y f => emLoop a (fun w => pure (f w)) B r' (some (st', y))
    rw [hr, hi, badProb_bind]
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← Finset.mul_sum]
    exact abs_avg_sub_le ((2 : ℝ) ^ m)⁻¹ (by positivity) _ _ _ fun y => ih y hAg'

private theorem abs_loop_base_true [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) {a : Salt} {k : BitString m}
    {A₁ : Finset (Salt × BitString m)} (w₁ : Salt × BitString m → BitString m)
    {A₂ : Finset (BitString m)} (w₂ : BitString m → BitString m)
    (hA₁ : Disjoint A₁ O.fixed) (hAg : ¬ IsBadKey O.fixed a k A₁ A₂) :
    realCyl O a k A₁ w₁ A₂ w₂ (pure true) = idealCyl O A₁ w₁ A₂ w₂ (fun _ => pure true) := by
  have hI : idealCyl O A₁ w₁ A₂ w₂ (fun _ => pure true) = 1 := by
    unfold idealCyl
    have h1 : ∀ _f : BitString m → BitString m,
        cylinderAcc O.toPMF A₁ w₁ (pure true) = 1 / ((2 : ℝ) ^ m) ^ A₁.card := fun _ => by
      rw [cylinderAcc_pure_true, O.toPMF_cylinder_toReal hA₁, BitString.card,
        Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (∑ f : BitString m → BitString m,
        if ∀ x ∈ A₂, f x = w₂ x then (uniformOracle (BitString m) (BitString m) f).toReal else 0) =
        1 / ((2 : ℝ) ^ m) ^ A₂.card := by
      rw [← unif_cylinder_bitString A₂ w₂, Probability.PMF.toOuterMeasure_apply_toReal]
      exact Finset.sum_congr rfl fun f _ => by by_cases h : ∀ x ∈ A₂, f x = w₂ x <;> simp [h]
    have hmul : (∑ f : BitString m → BitString m,
        if ∀ x ∈ A₂, f x = w₂ x then
          (uniformOracle (BitString m) (BitString m) f).toReal *
            cylinderAcc O.toPMF A₁ w₁ (pure true)
        else 0) =
        (∑ f : BitString m → BitString m,
          if ∀ x ∈ A₂, f x = w₂ x then (uniformOracle (BitString m) (BitString m) f).toReal
          else 0) * (1 / ((2 : ℝ) ^ m) ^ A₁.card) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun f _ => by
        rw [h1 f]
        split_ifs <;> ring
    rw [hmul, h2, pow_add]
    field_simp
  have hR : realCyl O a k A₁ w₁ A₂ w₂ (pure true) = 1 := by
    unfold realCyl
    rw [cylinderAcc_pure_true, O.toPMF_cylinder_toReal (disjoint_combSet hA₁ hAg),
      card_combSet hAg, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [hR, hI]

private theorem abs_loop_enc_mem_eq [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt) (k : BitString m)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool))
    {r' : ℕ} {x : BitString m} {st' : State}
    {A₁ : Finset (Salt × BitString m)} {w₁ : Salt × BitString m → BitString m}
    {A₂ : Finset (BitString m)} {w₂ : BitString m → BitString m}
    (hx : x ∈ A₂) (hAg : ¬ IsBadKey O.fixed a k A₁ A₂) :
    realCyl O a k A₁ w₁ A₂ w₂
        (evalM a k x >>= fun y => emLoop a (evalM a k) B r' (some (st', y))) =
      realCyl O a k A₁ w₁ A₂ w₂ (emLoop a (evalM a k) B r' (some (st', w₂ x))) ∧
    idealCyl O A₁ w₁ A₂ w₂
        (fun f => (pure (f x) : ProbOracleComp _ _) >>= fun y =>
          emLoop a (fun w => pure (f w)) B r' (some (st', y))) =
      idealCyl O A₁ w₁ A₂ w₂
        (fun f => emLoop a (fun w => pure (f w)) B r' (some (st', w₂ x))) := by
  have hmem : (a, x + k) ∈ combSet a k A₁ A₂ :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hnotR : (a, x + k) ∉ A₁ := fun h => hAg ⟨x, hx, Or.inr h⟩
  have hval : combVals k A₁ w₁ w₂ (a, x + k) + k = w₂ x := by
    simp [combVals, hnotR, BitString.add_cancel_right]
  refine ⟨?_, ?_⟩
  · unfold realCyl evalM
    simp only [bind_assoc, pure_bind]
    change _ * cylinderAcc O.toPMF _ _ (OracleComp.query (Sum.inr (a, x + k)) >>= _) = _
    rw [cylinderAcc_query_inr_mem O.toPMF _ hmem, hval]
  · simp only [pure_bind]
    exact idealCyl_enc_mem O A₁ w₁ w₂ hx
      fun y f => emLoop a (fun w => pure (f w)) B r' (some (st', y))

private theorem abs_loop_succ_le_badProb [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt) (k : BitString m)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool))
    (r' : ℕ)
    (ih : ∀ st J₁ z₁ J₂ z₂, Disjoint J₁ O.fixed → ¬ IsBadKey O.fixed a k J₁ J₂ →
      |realCyl O a k J₁ z₁ J₂ z₂ (emLoop a (evalM a k) B r' st) -
          idealCyl O J₁ z₁ J₂ z₂ (fun f => emLoop a (fun x => pure (f x)) B r' st)| ≤
        badProb O.fixed a k (idealTraceLoop O a B r' st J₁ z₁ J₂ z₂))
    (st : Option (State × BitString m))
    (J₁ : Finset (Salt × BitString m)) (z₁ : Salt × BitString m → BitString m)
    (J₂ : Finset (BitString m)) (z₂ : BitString m → BitString m)
    (hro : Disjoint J₁ O.fixed) (hgood : ¬ IsBadKey O.fixed a k J₁ J₂) :
    |realCyl O a k J₁ z₁ J₂ z₂ (emLoop a (evalM a k) B (r' + 1) st) -
        idealCyl O J₁ z₁ J₂ z₂ (fun f => emLoop a (fun x => pure (f x)) B (r' + 1) st)| ≤
      badProb O.fixed a k (idealTraceLoop O a B (r' + 1) st J₁ z₁ J₂ z₂) :=
  let cR : ((BitString m × State) ⊕ Bool) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool := fun resp =>
    match resp with
    | Sum.inr b => pure b
    | Sum.inl (x, st') => evalM a k x >>= fun y => emLoop a (evalM a k) B r' (some (st', y))
  let cI : ((BitString m × State) ⊕ Bool) → (BitString m → BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool := fun resp f =>
    match resp with
    | Sum.inr b => pure b
    | Sum.inl (x, st') =>
      (pure (f x) : ProbOracleComp _ _) >>= fun y =>
        emLoop a (fun w => pure (f w)) B r' (some (st', y))
  let cT : ((BitString m × State) ⊕ Bool) →
      Finset (Salt × BitString m) → (Salt × BitString m → BitString m) →
      Finset (BitString m) → (BitString m → BitString m) →
      PMF (Finset (Salt × BitString m) × Finset (BitString m)) := fun resp A₁ w₁ A₂ w₂ =>
    match resp with
    | Sum.inr _ => PMF.pure (A₁, A₂)
    | Sum.inl (x, st') =>
      if x ∈ A₂ then idealTraceLoop O a B r' (some (st', w₂ x)) A₁ w₁ A₂ w₂
      else (PMF.uniformOfFintype (BitString m)).bind fun y =>
        idealTraceLoop O a B r' (some (st', y)) A₁ w₁ (insert x A₂) (Function.update w₂ x y)
  by
  unfold emLoop idealTraceLoop
  change |realCyl O a k J₁ z₁ J₂ z₂ (B (a, st) >>= cR) -
      idealCyl O J₁ z₁ J₂ z₂ (fun f => B (a, st) >>= fun v => cI v f)| ≤
    badProb O.fixed a k (idealTraceProg O cT J₁ z₁ J₂ z₂ (B (a, st)))
  exact abs_step_le_badProb O a k cR cI cT
    (fun resp A₁ w₁ A₂ w₂ pair hp => by
      cases resp with
      | inr _ =>
        simp only [cT, PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not] at hp
        subst hp
        exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
      | inl xs =>
        dsimp only [cT] at hp
        by_cases hx : xs.1 ∈ A₂
        · rw [ite_eq_left hx] at hp
          exact idealTraceLoop_mono O a B r' (some (xs.2, w₂ xs.1)) A₁ w₁ A₂ w₂ pair hp
        · rw [ite_eq_right hx] at hp
          obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
          obtain ⟨h1, h2⟩ := idealTraceLoop_mono O a B r' (some (xs.2, y))
            A₁ w₁ (insert xs.1 A₂) (Function.update w₂ xs.1 y) pair hy
          exact ⟨h1, (Finset.subset_insert xs.1 A₂).trans h2⟩)
    (fun resp A₁ w₁ A₂ w₂ hA₁ hAg => by
      cases resp with
      | inr b => cases b
                 · simp [cR, cI, realCyl, idealCyl, cylinderAcc_pure_false, badProb_nonneg]
                 · dsimp only [cR, cI]
                   rw [abs_loop_base_true O w₁ w₂ hA₁ hAg, sub_self, abs_zero]
                   exact badProb_nonneg _ _ _ _
      | inl xs =>
        dsimp only [cR, cI, cT]
        by_cases hx : xs.1 ∈ A₂
        · rw [ite_eq_left hx]
          obtain ⟨hr, hi⟩ := abs_loop_enc_mem_eq O a k B (r' := r') (st' := xs.2) hx hAg
          rw [hr, hi]
          exact ih (some (xs.2, w₂ xs.1)) A₁ w₁ A₂ w₂ hA₁ hAg
        · rw [ite_eq_right hx]
          exact abs_loop_enc_fresh_le O a k B hx hA₁ hAg fun y hAg' =>
            ih (some (xs.2, y)) A₁ w₁ (insert xs.1 A₂) (Function.update w₂ xs.1 y) hA₁ hAg')
    (B (a, st)) J₁ z₁ J₂ z₂ hro hgood

private theorem abs_loop_le_badProb [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt) (k : BitString m)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool))
    (r : ℕ) :
    ∀ st J₁ z₁ J₂ z₂, Disjoint J₁ O.fixed → ¬ IsBadKey O.fixed a k J₁ J₂ →
      |realCyl O a k J₁ z₁ J₂ z₂ (emLoop a (evalM a k) B r st) -
          idealCyl O J₁ z₁ J₂ z₂ (fun f => emLoop a (fun x => pure (f x)) B r st)| ≤
        badProb O.fixed a k (idealTraceLoop O a B r st J₁ z₁ J₂ z₂) := by
  induction r with
  | zero =>
    intro st J₁ z₁ J₂ z₂ hro hgood
    let cR : ((BitString m × State) ⊕ Bool) →
        ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool := fun resp =>
      match resp with
      | Sum.inr b => pure b
      | Sum.inl (_, _) => pure false
    let cI : ((BitString m × State) ⊕ Bool) → (BitString m → BitString m) →
        ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool := fun resp _ => cR resp
    let cT : ((BitString m × State) ⊕ Bool) →
        Finset (Salt × BitString m) → (Salt × BitString m → BitString m) →
        Finset (BitString m) → (BitString m → BitString m) →
        PMF (Finset (Salt × BitString m) × Finset (BitString m)) := fun _ A₁ _ A₂ _ =>
      PMF.pure (A₁, A₂)
    unfold emLoop idealTraceLoop
    refine (abs_step_le_badProb O a k cR cI cT
      (fun _ A₁ _ A₂ _ pair hp => by
        simp only [cT, PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not] at hp
        subst hp
        exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩)
      (fun resp A₁ w₁ A₂ w₂ hA₁ hAg => by
        cases resp with
        | inl _ => simp [cR, cI, realCyl, idealCyl, cylinderAcc_pure_false, badProb_nonneg]
        | inr b => cases b
                   · simp [cR, cI, realCyl, idealCyl, cylinderAcc_pure_false, badProb_nonneg]
                   · dsimp only [cR, cI]
                     rw [abs_loop_base_true O w₁ w₂ hA₁ hAg, sub_self, abs_zero]
                     exact badProb_nonneg _ _ _ _)
      (B (a, st)) J₁ z₁ J₂ z₂ hro hgood)
  | succ r' ih =>
    intro st J₁ z₁ J₂ z₂ hro hgood
    exact abs_loop_succ_le_badProb O a k B r' ih st J₁ z₁ J₂ z₂ hro hgood

private theorem sum_badKey_le [DecidableEq Salt]
    (F : Finset (Salt × BitString m)) (a : Salt)
    (J_ro : Finset (Salt × BitString m)) (J_enc : Finset (BitString m)) :
    (∑ k : BitString m, if IsBadKey F a k J_ro J_enc then (1 : ℝ) else 0) ≤
      (J_enc.card : ℝ) * (((F.filter fun u => u.1 = a).card : ℝ) + (J_ro.card : ℝ)) := by
  let U : Finset (Salt × BitString m) := (F ∪ J_ro).filter fun u => u.1 = a
  let badSet : Finset (BitString m) := J_enc.biUnion fun x => U.image fun u => u.2 + x
  have hsub : ∀ k : BitString m, IsBadKey F a k J_ro J_enc → k ∈ badSet := by
    rintro k ⟨x, hx, hm⟩
    have hu : (a, x + k) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hm, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨(a, x + k), hu, ?_⟩⟩
    dsimp only
    rw [add_comm x k, add_assoc, BitString.add_self, add_zero]
  have hsum : (∑ k : BitString m, if IsBadKey F a k J_ro J_enc then (1 : ℝ) else 0) ≤
      (badSet.card : ℝ) := by
    calc _ ≤ ∑ k : BitString m, if k ∈ badSet then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun k _ => by
              by_cases h : IsBadKey F a k J_ro J_enc
              · simp [h, hsub k h]
              · rw [ite_eq_right h]
                split_ifs <;> norm_num
      _ = (badSet.card : ℝ) := by simp
  have hU : U.card ≤ (F.filter fun u => u.1 = a).card + J_ro.card := by
    have : U ⊆ (F.filter fun u => u.1 = a) ∪ J_ro := fun u hu => by
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      rcases Finset.mem_union.mp hu1 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hu2⟩)
      · exact Finset.mem_union_right _ h
    exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have hbad : badSet.card ≤ J_enc.card * ((F.filter fun u => u.1 = a).card + J_ro.card) :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans hU).trans_eq (by simp)
  exact hsum.trans (Nat.cast_le.mpr hbad |>.trans_eq (by
    push_cast
    rfl))

private theorem sum_badProb_loop_le [Fintype Salt] [DecidableEq Salt] {q T : ℕ}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt)
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (∑ k : BitString m, badProb O.fixed a k
        (idealTraceLoop O a B q none ∅ (fun _ => 0) ∅ (fun _ => 0))) ≤
      (q : ℝ) * (((O.fixed.filter fun u => u.1 = a).card : ℝ) + (((q + 1) * T : ℕ) : ℝ)) := by
  let μ := idealTraceLoop O a B q none ∅ (fun _ => 0) ∅ (fun _ => 0)
  unfold badProb
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc ∑ pair, (μ pair).toReal *
          ∑ k : BitString m, (if IsBadKey O.fixed a k pair.1 pair.2 then (1 : ℝ) else 0)
      ≤ ∑ pair, (μ pair).toReal *
          ((q : ℝ) * (((O.fixed.filter fun u => u.1 = a).card : ℝ) +
            (((q + 1) * T : ℕ) : ℝ))) := Finset.sum_le_sum fun pair _ => by
        by_cases hp : pair ∈ μ.support
        · obtain ⟨h1, h2⟩ := idealTraceLoop_card_le O a hB q none ∅ (fun _ => 0) ∅ (fun _ => 0)
            pair hp
          simp only [Finset.card_empty, zero_add] at h1 h2
          exact mul_le_mul_of_nonneg_left
            ((sum_badKey_le O.fixed a pair.1 pair.2).trans (by
              have h1' : (pair.1.card : ℝ) ≤ (((q + 1) * T : ℕ) : ℝ) := by exact_mod_cast h1
              have h2' : (pair.2.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
              gcongr))
            ENNReal.toReal_nonneg
        · simp [(μ.apply_eq_zero_iff pair).mpr hp]
    _ = _ := by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private theorem ideal_exp_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {q : ℕ}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    Pr[bfromGame O (saltedEMIdealExp q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        idealCyl O ∅ (fun _ => 0) ∅ (fun _ => 0)
          (fun f => emLoop a (fun x => pure (f x)) B q none) := by
  rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedEMIdealExp, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [idealCyl, Finset.card_empty, add_zero, pow_zero, one_mul, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, ↓reduceIte, cylinderAcc_empty, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal, uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun H _ => by ring

private theorem real_exp_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {q : ℕ}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    Pr[bfromGame O (saltedEMRealExp q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ((2 : ℝ) ^ m)⁻¹ * ∑ k : BitString m,
          realCyl O a k ∅ (fun _ => 0) ∅ (fun _ => 0) (emLoop a (evalM a k) B q none) := by
  rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedEMRealExp, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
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
  have hbad_sum : ∑ a : Salt, (O.fixed.filter fun u => u.1 = a).card ≤ P :=
    (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := O.fixed) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _).symm.trans_le O.card_le
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    real_exp_eq_avg O B, ideal_exp_eq_avg O B]
  refine (abs_avg_sub_le (Fintype.card Salt : ℝ)⁻¹ (by positivity) _ _
    (fun a => ((2 : ℝ) ^ m)⁻¹ * ((q : ℝ) *
      (((O.fixed.filter fun u => u.1 = a).card : ℝ) + (((q + 1) * T : ℕ) : ℝ)))) fun a => ?_).trans
    ?_
  · have hconst : idealCyl O ∅ (fun _ => 0) ∅ (fun _ => 0)
          (fun f => emLoop a (fun x => pure (f x)) B q none) =
        ((2 : ℝ) ^ m)⁻¹ * ∑ _k : BitString m,
          idealCyl O ∅ (fun _ => 0) ∅ (fun _ => 0)
            (fun f => emLoop a (fun x => pure (f x)) B q none) := by
      rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]
    conv_lhs => rw [hconst]
    exact (abs_avg_sub_le ((2 : ℝ) ^ m)⁻¹ (by positivity) _ _ _ fun k =>
      abs_loop_le_badProb O a k B q none ∅ (fun _ => 0) ∅ (fun _ => 0)
        (Finset.disjoint_empty_left _) (fun ⟨_, hx, _⟩ => absurd hx (Finset.notMem_empty _))).trans
      (mul_le_mul_of_nonneg_left (sum_badProb_loop_le O a hB) (by positivity))
  · have hsumR : ∑ a : Salt, ((O.fixed.filter fun u => u.1 = a).card : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast hbad_sum
    calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ((2 : ℝ) ^ m)⁻¹ * ((q : ℝ) *
            (((O.fixed.filter fun u => u.1 = a).card : ℝ) + (((q + 1) * T : ℕ) : ℝ)))
        = (q : ℝ) * (∑ a : Salt, ((O.fixed.filter fun u => u.1 = a).card : ℝ)) /
              ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
            (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          field_simp [hS_pos.ne']
      _ ≤ _ := by gcongr

end Cslib.Crypto.AIROM.SaltedEvenMansour
