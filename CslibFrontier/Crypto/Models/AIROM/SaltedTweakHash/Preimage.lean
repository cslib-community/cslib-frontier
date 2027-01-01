/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakHash.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Tweakable Multi-Target Preimage Resistance in the `BF-ROM` and `AI-ROM`

This module proves that when the `m` tweaks `tw : Fin m → Tweak` are pairwise distinct
(`Function.Injective tw`), neither the presampling term nor the online query term in multi-target
preimage resistance suffers an `m`-factor blowup:

* Concrete `(P, T)`-`BF-ROM` bound `P / (|Salt| * |R|) + (T + 1) / |R|` (and exact `0` at `m = 0`).
* Concrete `(S, T)`-`AI-ROM` bounds with `hP : 1 ≤ P`, in the standard regime
  `(S + slack) * (T + 1) ≤ P`, and a junk-free pure-ROM `S = 0` corollary `(T + 1) / |R|`.
* Asymptotic `Negligible` lift requiring no `PolynomiallyBounded m`, no `PolynomiallyBounded S`,
  and no redundant `2 ^ n ≤ |Salt n|` lower bound.

## Main results

* `Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtPreimage_zero_targets`: exact `0`
  success probability at `m = 0`.
* `Cslib.Crypto.AIROM.SaltedTweakHash.bfrom_saltedTweakMtPreimage_le`: concrete `(P, T)`-`BF-ROM`
  bound `P / (|Salt| * |R|) + (T + 1) / |R|`.
* `Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtPreimage_le`,
  `Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtPreimage_le_two`: concrete
  `(S, T)`-`AI-ROM` presampling bounds.
* `Cslib.Crypto.AIROM.SaltedTweakHash.airom_saltedTweakMtPreimage_zero_advice`: junk-free
  pure-ROM `S = 0` bound `(T + 1) / |R|`.
* `Cslib.Crypto.AIROM.SaltedTweakHash.negligible_airom_saltedTweakMtPreimage`: asymptotic
  `Negligible` multi-target preimage resistance.
-/

namespace Cslib.Crypto.AIROM.SaltedTweakHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Shared Helpers: Distinct-Tweak Bad-Event Average and Target-Hit Cylinder Bound -/

private theorem card_filter_eval_eq {γ : Type} [Fintype γ] [DecidableEq γ]
    {m : ℕ} (i₀ : Fin m) (v : γ) :
    (Finset.univ.filter fun vs : Fin m → γ => vs i₀ = v).card =
      Fintype.card γ ^ (m - 1) := by
  let e : {vs : Fin m → γ // vs i₀ = v} ≃ ({j : Fin m // j ≠ i₀} → γ) :=
    { toFun := fun vs j => vs.val j.val
      invFun := fun g =>
        ⟨fun j => if hj : j = i₀ then v else g ⟨j, hj⟩, by simp⟩
      left_inv := fun ⟨vs, hvs⟩ => by
        apply Subtype.ext
        funext j
        by_cases hj : j = i₀
        · subst hj
          simp [hvs]
        · simp [hj]
      right_inv := fun g => by
        funext ⟨j, hj⟩
        simp [hj] }
  have hcoe : (Finset.univ.filter fun vs : Fin m → γ => vs i₀ = v).card =
      Fintype.card {vs : Fin m → γ // vs i₀ = v} := by
    rw [Fintype.card_subtype]
  rw [hcoe, Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_subtype_compl, Fintype.card_unique (α := {j : Fin m // j = i₀}), Fintype.card_fin]

private theorem sum_exists_tweak_eq_le {Salt Tweak X γ : Type}
    [Fintype Salt] [DecidableEq Salt] [DecidableEq Tweak]
    [Fintype γ] [Nonempty γ] [DecidableEq γ]
    {m : ℕ} (tw : Fin m → Tweak) (htw : Function.Injective tw)
    (proj : Salt × Tweak × X → γ) (u : Salt × Tweak × X) :
    ∑ a : Salt, ∑ vs : Fin m → γ,
      (if ∃ i : Fin m, u.1 = a ∧ u.2.1 = tw i ∧ proj u = vs i then (1 : ℝ) else 0) ≤
    (Fintype.card (Fin m → γ) : ℝ) / (Fintype.card γ : ℝ) := by
  classical
  have hG_pos : (0 : ℝ) < Fintype.card γ := by exact_mod_cast Fintype.card_pos (α := γ)
  by_cases htw_u : ∃ i₀ : Fin m, u.2.1 = tw i₀
  · obtain ⟨i₀, hi₀⟩ := htw_u
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
      subst h0
      exact i₀.elim0
    have hrewrite (a : Salt) (vs : Fin m → γ) :
        (∃ i : Fin m, u.1 = a ∧ u.2.1 = tw i ∧ proj u = vs i) ↔
          u.1 = a ∧ vs i₀ = proj u := by
      refine ⟨fun ⟨i, ha, ht, hp⟩ => ?_, fun ⟨ha, hp⟩ => ⟨i₀, ha, hi₀, hp.symm⟩⟩
      have hEq : i = i₀ := htw (ht.symm.trans hi₀)
      subst hEq
      exact ⟨ha, hp.symm⟩
    simp_rw [hrewrite]
    rw [Finset.sum_eq_single u.1]
    · simp only [true_and, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_filter_eval_eq i₀ (proj u)]
      have hcard_eq : (Fintype.card (Fin m → γ) : ℝ) =
          (Fintype.card γ : ℝ) ^ (m - 1) * (Fintype.card γ : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hm1]
      rw [hcard_eq, mul_div_cancel_right₀ _ hG_pos.ne']
      exact_mod_cast le_rfl
    · intro a _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hzero : ∀ (a : Salt) (vs : Fin m → γ),
        ¬ ∃ i : Fin m, u.1 = a ∧ u.2.1 = tw i ∧ proj u = vs i := by
      rintro a vs ⟨i, _, ht, _⟩
      exact htw_u ⟨i, ht⟩
    simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
    positivity

/-- Average fraction of `(a, vs) ∈ Salt × (Fin m → γ)` matching at least one fixed coordinate
`u ∈ O.fixed` along an injective tweak tuple `tw : Fin m → Tweak`: at most
`P / (|Salt| * |γ|)` with no `m` factor. -/
public theorem avg_exists_tweak_eq_le {Salt Tweak X R γ : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [DecidableEq Tweak]
    [Fintype γ] [Nonempty γ] [DecidableEq γ]
    {m P : ℕ} (O : BitFixingOracle (Salt × Tweak × X) R P)
    (tw : Fin m → Tweak) (htw : Function.Injective tw)
    (proj : Salt × Tweak × X → γ) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      ((Fintype.card (Fin m → γ) : ℝ)⁻¹ * ∑ vs : Fin m → γ,
        if ∃ u ∈ O.fixed, ∃ i : Fin m,
            match u with | (s, t, x) => s = a ∧ t = tw i ∧ proj (s, t, x) = vs i
        then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card γ : ℝ)) := by
  classical
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hG_pos : (0 : ℝ) < Fintype.card γ := by exact_mod_cast Fintype.card_pos (α := γ)
  have hGm_pos : (0 : ℝ) < Fintype.card (Fin m → γ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → γ)
  have hiff (a : Salt) (vs : Fin m → γ) :
      (∃ u ∈ O.fixed, ∃ i : Fin m,
          match u with | (s, t, x) => s = a ∧ t = tw i ∧ proj (s, t, x) = vs i) ↔
        ∃ u ∈ O.fixed, ∃ i : Fin m, u.1 = a ∧ u.2.1 = tw i ∧ proj u = vs i :=
    ⟨fun ⟨⟨s, t, x⟩, h, i, hi⟩ => ⟨(s, t, x), h, i, hi⟩,
     fun ⟨⟨s, t, x⟩, h, i, hi⟩ => ⟨(s, t, x), h, i, hi⟩⟩
  simp_rw [hiff]
  have hpt (a : Salt) (vs : Fin m → γ) :
      (if ∃ u ∈ O.fixed, ∃ i : Fin m, u.1 = a ∧ u.2.1 = tw i ∧ proj u = vs i
        then (1 : ℝ) else 0) ≤
      ∑ u ∈ O.fixed, if ∃ i : Fin m, u.1 = a ∧ u.2.1 = tw i ∧ proj u = vs i
        then (1 : ℝ) else 0 := by
    by_cases h : ∃ u ∈ O.fixed, ∃ i : Fin m, u.1 = a ∧ u.2.1 = tw i ∧ proj u = vs i
    · obtain ⟨u₀, hu₀, hi₀⟩ := h
      rw [ite_eq_left ⟨u₀, hu₀, hi₀⟩]
      exact (ite_eq_left (t := (1 : ℝ)) (e := (0 : ℝ)) hi₀).symm.trans_le
        (Finset.single_le_sum (f := fun u : Salt × Tweak × X =>
          if ∃ i : Fin m, u.1 = a ∧ u.2.1 = tw i ∧ proj u = vs i then (1 : ℝ) else 0)
          (fun _ _ => by positivity) hu₀)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun _ _ => by positivity
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card (Fin m → γ) : ℝ)⁻¹ *
          ∑ u ∈ O.fixed, ∑ a : Salt, ∑ vs : Fin m → γ,
            if ∃ i : Fin m, u.1 = a ∧ u.2.1 = tw i ∧ proj u = vs i then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum]
        gcongr
        refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun vs _ => hpt a vs).trans_eq ?_
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ((Fintype.card (Fin m → γ) : ℝ)⁻¹ *
          ∑ _u ∈ O.fixed, (Fintype.card (Fin m → γ) : ℝ) / (Fintype.card γ : ℝ)) := by
        gcongr with u _
        exact sum_exists_tweak_eq_le tw htw proj u
    _ = (O.fixed.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card γ : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, inv_mul_eq_div, inv_mul_eq_div]
        field_simp [hS_pos.ne', hG_pos.ne', hGm_pos.ne']
    _ ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card γ : ℝ)) := by
        gcongr
        exact_mod_cast O.card_le

/-- Multi-target preimage verification continuation for fixed salt `a` and targets `ys`. -/
@[expose] public noncomputable def mtHitTarget {Salt Tweak X R : Type} [DecidableEq R]
    {m : ℕ} (tw : Fin m → Tweak) (a : Salt) (ys : Fin m → R)
    (p : ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X))) :
    ProbOracleComp (fun _ : Salt × Tweak × X => R) Bool := do
  match ← p with
  | none => return false
  | some (i, x') =>
    let y' ← ProbOracleComp.query (a, tw i, x')
    return decide (y' = ys i)

private def NoTargetHit {Salt Tweak X R : Type} {m : ℕ}
    (tw : Fin m → Tweak) (a : Salt) (ys : Fin m → R)
    (J : Finset (Salt × Tweak × X)) (z : Salt × Tweak × X → R) : Prop :=
  ∀ u ∈ J, ∀ i : Fin m, u.1 = a → u.2.1 = tw i → z u ≠ ys i

section CylinderTargetHit

variable {Salt Tweak X R : Type}
  [Fintype Salt] [DecidableEq Salt]
  [Fintype Tweak] [DecidableEq Tweak]
  [Fintype X] [DecidableEq X]
  [Fintype R] [Nonempty R] [DecidableEq R]

private theorem cylinderAcc_query_mtHit_le {m P k : ℕ}
    (O : BitFixingOracle (Salt × Tweak × X) R P)
    {tw : Fin m → Tweak} (htw : Function.Injective tw) {a : Salt} {ys : Fin m → R}
    {J : Finset (Salt × Tweak × X)} (hJI : Disjoint J O.fixed) {z : Salt × Tweak × X → R}
    (hyI : NoTargetHit tw a ys O.fixed O.vals) (hyJ : NoTargetHit tw a ys J z)
    {q : Salt × Tweak × X}
    (f : R → ProbOracleComp (fun _ : Salt × Tweak × X => R) Bool)
    (hstep : ∀ J' z' r, Disjoint J' O.fixed → NoTargetHit tw a ys J' z' →
      (∀ i : Fin m, q.1 = a → q.2.1 = tw i → r ≠ ys i) →
      cylinderAcc O.toPMF J' z' (f r) ≤ (k : ℝ) / (Fintype.card R : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      ((k + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  have hk_le : (k : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) ≤
      ((k + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
  by_cases hqI : q ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun _ h => (O.mem_support_toPMF_iff _).mp h) hqI]
    exact (hstep J z (O.vals q) hJI hyJ (hyI q hqI)).trans hk_le
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    exact (hstep J z (z q) hJI hyJ (hyJ q hqJ)).trans hk_le
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hupd (r : R) (hr : ∀ i : Fin m, q.1 = a → q.2.1 = tw i → r ≠ ys i) :
      NoTargetHit tw a ys (insert q J) (Function.update z q r) := by
    intro u hu i hua hutw
    rcases Finset.mem_insert.mp hu with rfl | huJ
    · simp [hr i hua hutw]
    · simp [show u ≠ q from fun e => hqJ (e ▸ huJ), hyJ u huJ i hua hutw]
  rw [cylinderAcc_split_coord O.toPMF z hqJ f]
  by_cases hm : ∃ i₀ : Fin m, q.1 = a ∧ q.2.1 = tw i₀
  · obtain ⟨i₀, hqa, hqtw⟩ := hm
    refine (Finset.sum_le_sum (g := fun r =>
      (if r = ys i₀ then 1 / (Fintype.card R : ℝ) ^ (J.card + 1) else 0) +
        (k : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 2)) fun r _ => ?_).trans_eq ?_
    · by_cases hry : r = ys i₀
      · rw [ite_eq_left hry, ← Finset.card_insert_of_notMem hqJ,
          ← O.toPMF_cylinder_toReal hJI' (Function.update z q r)]
        exact (cylinderAcc_le_cylinder _ _ _ _).trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hry, zero_add]
        have hr_all : ∀ i : Fin m, q.1 = a → q.2.1 = tw i → r ≠ ys i := fun i _ hitw => by
          have : i = i₀ := htw (hitw.symm.trans hqtw)
          exact this ▸ hry
        exact (hstep _ _ r hJI' (hupd r hr_all) hr_all).trans_eq
          (by rw [Finset.card_insert_of_notMem hqJ])
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ite_eq_left (Finset.mem_univ _), pow_succ _ (J.card + 1), ← mul_div_assoc,
        mul_comm (Fintype.card R : ℝ),
        mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
        ← add_div, Nat.cast_add, Nat.cast_one, add_comm]
  · refine (Finset.sum_le_sum (g := fun _ => (k : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 2))
      fun r _ => ?_).trans ?_
    · have hr_all : ∀ i : Fin m, q.1 = a → q.2.1 = tw i → r ≠ ys i := fun i hua hutw =>
        absurd ⟨i, hua, hutw⟩ hm
      exact (hstep _ _ r hJI' (hupd r hr_all) hr_all).trans_eq
        (by rw [Finset.card_insert_of_notMem hqJ])
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ _ (J.card + 1),
        ← mul_div_assoc, mul_comm (Fintype.card R : ℝ),
        mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      exact hk_le

/-- Cylinder acceptance bound for `mtHitTarget` on an injective tweak tuple: at most
`(k + 1) / |R| ^ (|J| + 1)` with no `m` factor. -/
public theorem cylinderAcc_mtHitTarget_le {m P k : ℕ}
    (O : BitFixingOracle (Salt × Tweak × X) R P)
    {tw : Fin m → Tweak} (htw : Function.Injective tw) {a : Salt} {ys : Fin m → R}
    (hyI : ∀ s t x, (s, t, x) ∈ O.fixed → ∀ i : Fin m, s = a → t = tw i → O.vals (s, t, x) ≠ ys i)
    {p : ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X))}
    (hp : p.IsQueryBounded k) :
    ∀ J, Disjoint J O.fixed → ∀ z,
      (∀ s t x, (s, t, x) ∈ J → ∀ i : Fin m, s = a → t = tw i → z (s, t, x) ≠ ys i) →
      cylinderAcc O.toPMF J z (mtHitTarget tw a ys p) ≤
        ((k + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  have hyI' : NoTargetHit tw a ys O.fixed O.vals := fun ⟨s, t, x⟩ => hyI s t x
  induction hp with
  | pure res n =>
    intro J hJI z hyJ
    cases res with
    | none =>
      simp only [mtHitTarget, pure_bind, cylinderAcc_pure_false]
      positivity
    | some pair =>
      rcases pair with ⟨i, x'⟩
      simp only [mtHitTarget, pure_bind, ProbOracleComp.query]
      exact cylinderAcc_query_mtHit_le (k := n) O htw hJI hyI' (fun ⟨s, t, x⟩ => hyJ s t x) _
        fun _ _ _ _ _ hr =>
          le_of_eq_of_le (by rw [decide_eq_false (hr i rfl rfl), cylinderAcc_pure_false])
            (by positivity)
  | liftBind q cont n _ ih =>
    intro J hJI z hyJ
    simp only [mtHitTarget, bind_assoc]
    cases q with
    | inl d =>
      rw [cylinderAcc_query_inl, Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J hJI z hyJ)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      exact cylinderAcc_query_mtHit_le (k := n + 1) O htw hJI hyI' (fun ⟨s, t, x⟩ => hyJ s t x) _
        fun J' z' r hJ' hyJ' _ => ih r J' hJ' z' (fun s t x => hyJ' (s, t, x))

/-! ### `BF-ROM` Multi-Target Preimage Bounds -/

/-- Exact `0` success probability in the `BF-ROM` multi-target preimage game when `m = 0`. -/
public theorem bfrom_saltedTweakMtPreimage_zero_targets [Nonempty Salt] {P : ℕ}
    (O : BitFixingOracle (Salt × Tweak × X) R P)
    (tw : Fin 0 → Tweak)
    (B : Salt × (Fin 0 → R) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin 0 × X))) :
    Game.succProbability (bfromGame O (saltedTweakMtPreimageExperiment tw) B) = 0 := by
  have hzero (p : ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin 0 × X)))
      (H : Salt × Tweak × X → R) (a : Salt) (ys : Fin 0 → R) :
      Pr[(mtHitTarget tw a ys p).run fun q => pure (H q)] = 0 := by
    induction p using OracleComp.induction with
    | pure res =>
      cases res with
      | none => simp [mtHitTarget]
      | some pair => exact pair.1.elim0
    | query_bind q cont ih =>
      simp only [mtHitTarget]
      cases q with
      | inl d =>
        change Pr[ProbOracleComp.run (OracleComp.query (Sum.inl d) >>=
          fun c => mtHitTarget tw a ys (cont c)) fun q => pure (H q)] = 0
        rw [prob_run_query_inl]
        simp [ih]
      | inr q =>
        change Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>=
          fun r => mtHitTarget tw a ys (cont r)) fun q => pure (H q)] = 0
        rw [prob_run_query_inr, ih]
  rw [← NNReal.coe_eq_zero, Game.coe_succProbability, bfromGame,
    ← cylinderAcc_empty O.toPMF O.vals, saltedTweakMtPreimageExperiment]
  simp_rw [cylinderAcc_sample_unif_eq]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ =>
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ys _ => ?_))
  rw [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  exact Finset.sum_eq_zero fun H _ => by
    change (O.toPMF H).toReal * Pr[(mtHitTarget tw a ys (B (a, ys))).run fun q => pure (H q)] = 0
    rw [hzero, mul_zero]

/-- **BF-ROM Salted Tweakable Multi-Target Preimage Bound.** Against any `P`-bit-fixing oracle
`O` on `Salt × Tweak × X → R` and any injective tuple `tw : Fin m → Tweak`, every `T`-query
algorithm wins the `m`-target preimage game with probability at most
`P / (|Salt| * |R|) + (T + 1) / |R|`, with no `m` factor. Valid for all `m, P, T : ℕ`. -/
public theorem bfrom_saltedTweakMtPreimage_le [Nonempty Salt] {m P T : ℕ}
    (O : BitFixingOracle (Salt × Tweak × X) R P)
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (B : Salt × (Fin m → R) →
      ProbOracleComp (fun _ : Salt × Tweak × X => R) (Option (Fin m × X)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedTweakMtPreimageExperiment tw) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hRm_pos : (0 : ℝ) < Fintype.card (Fin m → R) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → R)
  rw [Game.coe_succProbability, bfromGame, ← cylinderAcc_empty O.toPMF O.vals,
    saltedTweakMtPreimageExperiment]
  simp_rw [cylinderAcc_sample_unif_eq]
  change (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
    (Fintype.card (Fin m → R) : ℝ)⁻¹ * ∑ ys : Fin m → R,
      cylinderAcc O.toPMF ∅ O.vals (mtHitTarget tw a ys (B (a, ys))) ≤ _
  have hterm (a : Salt) (ys : Fin m → R) :
      cylinderAcc O.toPMF ∅ O.vals (mtHitTarget tw a ys (B (a, ys))) ≤
        (if ∃ u ∈ O.fixed, ∃ i : Fin m,
            match u with | (s, t, x) => s = a ∧ t = tw i ∧ O.vals (s, t, x) = ys i
          then (1 : ℝ) else 0) + ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    by_cases hbad : ∃ u ∈ O.fixed, ∃ i : Fin m,
        match u with | (s, t, x) => s = a ∧ t = tw i ∧ O.vals (s, t, x) = ys i
    · rw [ite_eq_left hbad, cylinderAcc_empty]
      exact (Probability.PMF.toReal_apply_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hbad, zero_add]
      have hno : ∀ s t x, (s, t, x) ∈ O.fixed →
          ∀ i : Fin m, s = a → t = tw i → O.vals (s, t, x) ≠ ys i :=
        fun s t x hu i hs ht hEq => hbad ⟨(s, t, x), hu, i, hs, ht, hEq⟩
      simpa only [Finset.card_empty, zero_add, pow_one] using
        cylinderAcc_mtHitTarget_le O htw hno (hB (a, ys)) ∅ (Finset.disjoint_empty_left _)
          O.vals (fun _ _ _ h => absurd h (Finset.notMem_empty _))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ys _ => hterm a ys)
      (by positivity)) (by positivity)).trans ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_add, inv_mul_cancel_left₀ hRm_pos.ne']
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_add, inv_mul_cancel_left₀ hS_pos.ne']
  exact add_le_add (avg_exists_tweak_eq_le O tw htw O.vals) le_rfl

/-! ### `AI-ROM` Multi-Target Preimage Bounds -/

/-- **AI-ROM Salted Tweakable Multi-Target Preimage Bound.** Valid for all `m, S, T : ℕ`,
`1 ≤ P`, and `0 < slack`. Neither factor inside the bound depends on `m`. -/
public theorem airom_saltedTweakMtPreimage_le [Nonempty Salt] {m S T P : ℕ}
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (A : AIROMAdversary (Salt × Tweak × X) R S (Salt × (Fin m → R)) (Option (Fin m × X)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedTweakMtPreimageGame tw A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedTweakMtPreimageGame
  exact airom_to_bfrom_search_of_le (saltedTweakMtPreimageExperiment tw)
    (fun _ hB => isQueryBounded_saltedTweakMtPreimageExperiment tw hB) A hA hP hslack
    fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedTweakMtPreimage_le O htw (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Tweakable Multi-Target Preimage Bound in the Standard Regime
`(S + slack) * (T + 1) ≤ P`.** -/
public theorem airom_saltedTweakMtPreimage_le_two [Nonempty Salt] {m S T P : ℕ}
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (A : AIROMAdversary (Salt × Tweak × X) R S (Salt × (Fin m → R)) (Option (Fin m × X)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedTweakMtPreimageGame tw A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc (Salt × Tweak × X) R P T
        (saltedTweakMtPreimageExperiment tw) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    let bound : ℝ≥0 := (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card R : ℝ≥0)) +
      ((T + 1 : ℕ) : ℝ≥0) / (Fintype.card R : ℝ≥0)
    have hle : bfromMaxSucc (Salt × Tweak × X) R P T
        (saltedTweakMtPreimageExperiment tw) ≤ bound :=
      bfromMaxSucc_le fun O B hB => by
        rw [← NNReal.coe_le_coe]
        simpa [bound] using bfrom_saltedTweakMtPreimage_le O htw B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedTweakMtPreimageGame
  exact (airom_to_bfrom_search_two (saltedTweakMtPreimageExperiment tw)
    (fun _ hB => isQueryBounded_saltedTweakMtPreimageExperiment tw hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

/-- **Pure-ROM (`S = 0`) Salted Tweakable Multi-Target Preimage Bound.** Junk-free corollary
with no presampling budget `P` and no failure `slack`: `(T + 1) / |R|`. -/
public theorem airom_saltedTweakMtPreimage_zero_advice [Nonempty Salt] {m T : ℕ}
    {tw : Fin m → Tweak} (htw : Function.Injective tw)
    (A : AIROMAdversary (Salt × Tweak × X) R 0 (Salt × (Fin m → R)) (Option (Fin m × X)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedTweakMtPreimageGame tw A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  unfold saltedTweakMtPreimageGame
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) _ A
    (fun _ => Classical.choice ‹Nonempty R›) Fin.elim0]
  simpa using bfrom_saltedTweakMtPreimage_le
    ⟨∅, Nat.zero_le 0, _⟩ htw _ (hA.online_bounded _)

end CylinderTargetHit

/-! ### Asymptotic Multi-Target Preimage Resistance -/

/-- **Asymptotic `AI-ROM` Salted Tweakable Multi-Target Preimage Resistance.** Holds for any
target-count sequence `m` (not even required to be polynomially bounded), any advice schedule `S`
with `Negligible (S n / (|Salt n| * |R n|))`, polynomially bounded query budget `T`, and
eventually `2 ^ n ≤ |R n|`, with no redundant `2 ^ n ≤ |Salt n|` assumption. -/
public theorem negligible_airom_saltedTweakMtPreimage {Salt Tweak X R : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (Tweak n)] [∀ n, DecidableEq (Tweak n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {m S T : ℕ → ℕ} {tw : ∀ n, Fin (m n) → Tweak n}
    (htw : ∀ n, Function.Injective (tw n))
    (hT : PolynomiallyBounded T)
    (hSR : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0))))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (Salt n × Tweak n × X n) (R n) (S n)
      (Salt n × (Fin (m n) → R n)) (Option (Fin (m n) × X n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedTweakMtPreimageGame (tw n) (A n))) := by
  let polyS : ℕ → ℕ := fun n => 2 * (T n + 1)
  let polyR : ℕ → ℕ := fun n => 2 * (n + 2) * (T n + 1)
  have hTexp : PolynomiallyBounded (fun n => T n + 1) := hT.add (.const 1)
  have hpolyS : PolynomiallyBounded polyS := (PolynomiallyBounded.const 2).mul hTexp
  have hpolyR : PolynomiallyBounded polyR :=
    ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 2))).mul hTexp
  have hneg : Negligible (fun n =>
      (polyS n : ℝ≥0) * ((S n : ℝ≥0) /
          ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0))) +
        (polyR n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    ((hSR.polynomiallyBounded_mul hpolyS).add (by negligible)).add (by negligible)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hR] with n hRn
  let P : ℕ := (S n + (n + 1)) * (T n + 1)
  have hb := airom_saltedTweakMtPreimage_le_two (htw n) (A n) (hA n) (P := P)
    (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    (le_of_eq (by
      simp only [P]
      push_cast
      ring))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  have hS1 : (1 : ℝ) ≤ (Fintype.card (Salt n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Salt n)
  have hRn' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hRn
  have hSR_ge : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ) := by
    nlinarith
  have hPsplit : 2 * ((P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ))) =
      (polyS n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ))) +
        2 * ((n + 1 : ℕ) : ℝ) * ((T n + 1 : ℕ) : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ)) := by
    simp only [P, polyS]
    push_cast
    ring
  have hrest :
      2 * ((n + 1 : ℕ) : ℝ) * ((T n + 1 : ℕ) : ℝ) /
          ((Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ)) +
        2 * (((T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ)) ≤
      (polyR n : ℝ) / (2 : ℝ) ^ n := by
    calc _ ≤ 2 * ((n + 1 : ℕ) : ℝ) * ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n +
              2 * (((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by gcongr
      _ = (polyR n : ℝ) / (2 : ℝ) ^ n := by
            dsimp only [polyR]
            push_cast
            ring
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  linarith

end Cslib.Crypto.AIROM.SaltedTweakHash
