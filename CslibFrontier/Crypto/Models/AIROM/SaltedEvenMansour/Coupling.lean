/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp

/-!
# Cylinder and Trace Coupling Primitives for Salted 1-Round Even-Mansour

Internal helper module supplying the bad-key predicate `IsBadKey`, combined real/ideal cylinder
masses (`realCyl`, `idealCyl`), oracle-independent ideal trace (`idealTraceProg`,
`idealTraceLoop`), and bad-key expectation (`badProb`) consumed by
`CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Engine`.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedEvenMansour

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

variable {Salt State : Type} {m P : ℕ}

/-- Bad-key event: some recorded encryption input `x in J_enc` shifts to a fixed or queried
random-oracle point `(a, x + k)`. -/
abbrev IsBadKey (F : Finset (Salt × BitString m)) (a : Salt)
    (k : BitString m) (J_ro : Finset (Salt × BitString m)) (J_enc : Finset (BitString m)) : Prop :=
  ∃ x ∈ J_enc, (a, x + k) ∈ F ∨ (a, x + k) ∈ J_ro

/-- Combined set of recorded random-oracle points and shifted encryption inputs `(a, x + k)`. -/
@[expose] def combSet [DecidableEq Salt] (a : Salt) (k : BitString m)
    (J_ro : Finset (Salt × BitString m)) (J_enc : Finset (BitString m)) :
    Finset (Salt × BitString m) :=
  J_ro ∪ J_enc.image fun x => (a, x + k)

/-- Combined oracle values agreeing with `z_ro` on `J_ro` and mapping `(a, x + k)` to
`z_enc x + k` outside `J_ro`. -/
@[expose] def combVals [DecidableEq Salt] (k : BitString m)
    (J_ro : Finset (Salt × BitString m)) (z_ro : Salt × BitString m → BitString m)
    (z_enc : BitString m → BitString m) : Salt × BitString m → BitString m :=
  fun q => if q ∈ J_ro then z_ro q else z_enc (q.2 + k) + k

theorem shift_pair_injective (a : Salt) (k : BitString m) :
    Function.Injective (fun x : BitString m => (a, x + k)) :=
  fun _ _ h => add_right_cancel (Prod.mk.inj h).2

theorem disjoint_combSet [DecidableEq Salt]
    {F J_ro : Finset (Salt × BitString m)} {a : Salt} {k : BitString m}
    {J_enc : Finset (BitString m)} (hro : Disjoint J_ro F)
    (hgood : ¬ IsBadKey F a k J_ro J_enc) :
    Disjoint (combSet a k J_ro J_enc) F := by
  rw [combSet, Finset.disjoint_union_left]
  refine ⟨hro, Finset.disjoint_left.mpr fun q hq hqF => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  exact hgood ⟨x, hx, Or.inl hqF⟩

theorem card_combSet [DecidableEq Salt]
    {F J_ro : Finset (Salt × BitString m)} {a : Salt} {k : BitString m}
    {J_enc : Finset (BitString m)} (hgood : ¬ IsBadKey F a k J_ro J_enc) :
    (combSet a k J_ro J_enc).card = J_ro.card + J_enc.card := by
  have hdisj : Disjoint J_ro (J_enc.image fun x => (a, x + k)) :=
    Finset.disjoint_right.mpr fun q hq hqR => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact hgood ⟨x, hx, Or.inr hqR⟩
  rw [combSet, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (shift_pair_injective a k)]

theorem combSet_insert_ro [DecidableEq Salt] (a : Salt) (k : BitString m)
    (q : Salt × BitString m) (J_ro : Finset (Salt × BitString m)) (J_enc : Finset (BitString m)) :
    combSet a k (insert q J_ro) J_enc = insert q (combSet a k J_ro J_enc) := by
  ext u
  simp [combSet]

theorem combVals_update_ro [DecidableEq Salt] (k : BitString m)
    (J_ro : Finset (Salt × BitString m)) (z_ro : Salt × BitString m → BitString m)
    (z_enc : BitString m → BitString m) (q : Salt × BitString m) (y : BitString m) :
    combVals k (insert q J_ro) (Function.update z_ro q y) z_enc =
      Function.update (combVals k J_ro z_ro z_enc) q y := by
  funext u
  by_cases hu : u = q
  · subst hu
    simp [combVals]
  · simp [combVals, hu]

theorem combSet_insert_enc [DecidableEq Salt] (a : Salt) (k : BitString m)
    (x : BitString m) (J_ro : Finset (Salt × BitString m)) (J_enc : Finset (BitString m)) :
    combSet a k J_ro (insert x J_enc) = insert (a, x + k) (combSet a k J_ro J_enc) := by
  ext u
  simp [combSet, or_left_comm]

theorem combVals_update_enc_on [DecidableEq Salt] (a : Salt) (k : BitString m)
    {J_ro : Finset (Salt × BitString m)} (z_ro : Salt × BitString m → BitString m)
    {J_enc : Finset (BitString m)} (z_enc : BitString m → BitString m)
    {x : BitString m} (hx : (a, x + k) ∉ J_ro) (y : BitString m) :
    ∀ u ∈ combSet a k J_ro (insert x J_enc),
      combVals k J_ro z_ro (Function.update z_enc x y) u =
        Function.update (combVals k J_ro z_ro z_enc) (a, x + k) (y + k) u := by
  intro u hu
  by_cases heq : u = (a, x + k)
  · subst heq
    simp [combVals, hx, BitString.add_cancel_right]
  · simp only [combVals, Function.update_of_ne heq]
    split_ifs with hro
    · rfl
    · rcases Finset.mem_union.mp hu with huR | huE
      · exact absurd huR hro
      · obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp huE
        have hne : x' ≠ x := fun h => heq (congrArg (fun t => (a, t + k)) h)
        simp [BitString.add_cancel_right, Function.update_of_ne hne]

/-- Normalized real-game cylinder acceptance probability for transcript `(J_ro, z_ro)` and
`(J_enc, z_enc)` under salt `a` and key `k`. -/
@[expose] noncomputable def realCyl [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt) (k : BitString m)
    (J_ro : Finset (Salt × BitString m)) (z_ro : Salt × BitString m → BitString m)
    (J_enc : Finset (BitString m)) (z_enc : BitString m → BitString m)
    (prog : ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool) : ℝ :=
  ((2 : ℝ) ^ m) ^ (J_ro.card + J_enc.card) *
    cylinderAcc O.toPMF (combSet a k J_ro J_enc) (combVals k J_ro z_ro z_enc) prog

/-- Normalized ideal-game cylinder acceptance probability averaging over uniform random functions
consistent with `(J_enc, z_enc)`. -/
@[expose] noncomputable def idealCyl [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    (J_ro : Finset (Salt × BitString m)) (z_ro : Salt × BitString m → BitString m)
    (J_enc : Finset (BitString m)) (z_enc : BitString m → BitString m)
    (prog : (BitString m → BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool) : ℝ :=
  ((2 : ℝ) ^ m) ^ (J_ro.card + J_enc.card) *
    ∑ f : BitString m → BitString m,
      if ∀ x ∈ J_enc, f x = z_enc x then
        (uniformOracle (BitString m) (BitString m) f).toReal *
          cylinderAcc O.toPMF J_ro z_ro (prog f)
      else 0

theorem cylinderAcc_congr_vals [Fintype Salt] [DecidableEq Salt]
    (μ : PMF (Salt × BitString m → BitString m))
    (J : Finset (Salt × BitString m)) {z₁ z₂ : Salt × BitString m → BitString m}
    (h : ∀ u ∈ J, z₁ u = z₂ u)
    (prog : ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool) :
    cylinderAcc μ J z₁ prog = cylinderAcc μ J z₂ prog := by
  unfold cylinderAcc
  refine Finset.sum_congr rfl fun H _ => ?_
  have heq : (∀ u ∈ J, H u = z₁ u) ↔ (∀ u ∈ J, H u = z₂ u) :=
    forall₂_congr fun u hu => by rw [h u hu]
  exact if_congr heq rfl rfl

theorem realCyl_mem_Icc [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) {a : Salt} {k : BitString m}
    {J_ro : Finset (Salt × BitString m)} (z_ro : Salt × BitString m → BitString m)
    {J_enc : Finset (BitString m)} (z_enc : BitString m → BitString m)
    (hro : Disjoint J_ro O.fixed) (hgood : ¬ IsBadKey O.fixed a k J_ro J_enc)
    (prog : ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool) :
    0 ≤ realCyl O a k J_ro z_ro J_enc z_enc prog ∧
      realCyl O a k J_ro z_ro J_enc z_enc prog ≤ 1 := by
  refine ⟨mul_nonneg (by positivity) (cylinderAcc_nonneg _ _ _ _), ?_⟩
  have hle := cylinderAcc_le_cylinder O.toPMF (combSet a k J_ro J_enc)
    (combVals k J_ro z_ro z_enc) prog
  rw [O.toPMF_cylinder_toReal (disjoint_combSet hro hgood), card_combSet hgood,
    BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hle
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [mul_one_div, div_self (by positivity)]

theorem unif_cylinder_bitString (J : Finset (BitString m)) (z : BitString m → BitString m) :
    Pr[uniformOracle (BitString m) (BitString m), {f | ∀ x ∈ J, f x = z x}] =
      1 / ((2 : ℝ) ^ m) ^ J.card := by
  have hevent : {f : BitString m → BitString m | ∀ x ∈ J, f x = z x} =
      (fun f : BitString m → BitString m => J.restrict f) ⁻¹' {J.restrict z} := by
    ext f
    exact ⟨fun h => funext fun x => h x.val x.property, fun h x hx => congrFun h ⟨x, hx⟩⟩
  rw [uniformOracle, hevent, ← PMF.toOuterMeasure_map_apply,
    Probability.PMF.uniformOfFintype_pi_map_restrict, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  simp

theorem idealCyl_mem_Icc [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    {J_ro : Finset (Salt × BitString m)} (z_ro : Salt × BitString m → BitString m)
    (J_enc : Finset (BitString m)) (z_enc : BitString m → BitString m)
    (hro : Disjoint J_ro O.fixed)
    (prog : (BitString m → BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool) :
    0 ≤ idealCyl O J_ro z_ro J_enc z_enc prog ∧
      idealCyl O J_ro z_ro J_enc z_enc prog ≤ 1 := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => by
    split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg (cylinderAcc_nonneg _ _ _ _)
    · exact le_rfl), ?_⟩
  have hinner (f : BitString m → BitString m) :
      cylinderAcc O.toPMF J_ro z_ro (prog f) ≤ 1 / ((2 : ℝ) ^ m) ^ J_ro.card := by
    have h := cylinderAcc_le_cylinder O.toPMF J_ro z_ro (prog f)
    rwa [O.toPMF_cylinder_toReal hro, BitString.card, Nat.cast_pow, Nat.cast_ofNat] at h
  have hsum : (∑ f : BitString m → BitString m,
      if ∀ x ∈ J_enc, f x = z_enc x then
        (uniformOracle (BitString m) (BitString m) f).toReal *
          cylinderAcc O.toPMF J_ro z_ro (prog f)
      else 0) ≤ (1 / ((2 : ℝ) ^ m) ^ J_enc.card) * (1 / ((2 : ℝ) ^ m) ^ J_ro.card) := by
    calc _ ≤ ∑ f : BitString m → BitString m,
            (if ∀ x ∈ J_enc, f x = z_enc x then
              (uniformOracle (BitString m) (BitString m) f).toReal else 0) *
              (1 / ((2 : ℝ) ^ m) ^ J_ro.card) := Finset.sum_le_sum fun f _ => by
            split_ifs
            · exact mul_le_mul_of_nonneg_left (hinner f) ENNReal.toReal_nonneg
            · simp
      _ = Pr[uniformOracle (BitString m) (BitString m), {f | ∀ x ∈ J_enc, f x = z_enc x}] *
            (1 / ((2 : ℝ) ^ m) ^ J_ro.card) := by
            rw [← Finset.sum_mul, Probability.PMF.toOuterMeasure_apply_toReal]
            congr 1
            exact Finset.sum_congr rfl fun f _ => by
              by_cases h : ∀ x ∈ J_enc, f x = z_enc x <;> simp [h]
      _ = _ := by rw [unif_cylinder_bitString]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

theorem idealCyl_split_ro [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    {J_ro : Finset (Salt × BitString m)} (z_ro : Salt × BitString m → BitString m)
    (J_enc : Finset (BitString m)) (z_enc : BitString m → BitString m)
    {q : Salt × BitString m} (hq : q ∉ J_ro)
    (cont : BitString m → (BitString m → BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool) :
    idealCyl O J_ro z_ro J_enc z_enc (fun f => OracleComp.query (Sum.inr q) >>= fun r => cont r f) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ y : BitString m,
        idealCyl O (insert q J_ro) (Function.update z_ro q y) J_enc z_enc (fun f => cont y f) := by
  unfold idealCyl
  have hcard : (insert q J_ro).card + J_enc.card = J_ro.card + J_enc.card + 1 := by
    rw [Finset.card_insert_of_notMem hq]
    omega
  have hstep : (∑ f : BitString m → BitString m, if ∀ x ∈ J_enc, f x = z_enc x then
        (uniformOracle (BitString m) (BitString m) f).toReal *
          cylinderAcc O.toPMF J_ro z_ro (OracleComp.query (Sum.inr q) >>= fun r => cont r f)
        else 0) =
      ∑ y : BitString m, ∑ f : BitString m → BitString m, if ∀ x ∈ J_enc, f x = z_enc x then
        (uniformOracle (BitString m) (BitString m) f).toReal *
          cylinderAcc O.toPMF (insert q J_ro) (Function.update z_ro q y) (cont y f) else 0 := by
    trans ∑ f : BitString m → BitString m, ∑ y : BitString m, if ∀ x ∈ J_enc, f x = z_enc x then
        (uniformOracle (BitString m) (BitString m) f).toReal *
          cylinderAcc O.toPMF (insert q J_ro) (Function.update z_ro q y) (cont y f) else 0
    · refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hJ : ∀ x ∈ J_enc, f x = z_enc x
      · rw [ite_eq_left hJ, cylinderAcc_split_coord O.toPMF z_ro hq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [ite_eq_left hJ]
      · simp [hJ]
    · exact Finset.sum_comm
  rw [hstep, hcard, Finset.mul_sum]
  simp_rw [pow_succ, ← Finset.mul_sum]
  field_simp

theorem idealCyl_split_enc [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    (J_ro : Finset (Salt × BitString m)) (z_ro : Salt × BitString m → BitString m)
    {J_enc : Finset (BitString m)} (z_enc : BitString m → BitString m)
    {x : BitString m} (hx : x ∉ J_enc)
    (cont : BitString m → (BitString m → BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool) :
    idealCyl O J_ro z_ro J_enc z_enc (fun f => cont (f x) f) =
      ((2 : ℝ) ^ m)⁻¹ * ∑ y : BitString m,
        idealCyl O J_ro z_ro (insert x J_enc) (Function.update z_enc x y) (fun f => cont y f) := by
  have hsplit : (∑ f : BitString m → BitString m,
      if ∀ w ∈ J_enc, f w = z_enc w then
        (uniformOracle (BitString m) (BitString m) f).toReal *
          cylinderAcc O.toPMF J_ro z_ro (cont (f x) f) else 0) =
      ∑ y : BitString m, ∑ f : BitString m → BitString m,
        if ∀ w ∈ insert x J_enc, f w = Function.update z_enc x y w then
          (uniformOracle (BitString m) (BitString m) f).toReal *
            cylinderAcc O.toPMF J_ro z_ro (cont y f) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hJ : ∀ w ∈ J_enc, f w = z_enc w
    · rw [ite_eq_left hJ, Finset.sum_eq_single (f x)]
      · have hins : ∀ w ∈ insert x J_enc, f w = Function.update z_enc x (f x) w := fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hwJ
          · simp
          · simp [show w ≠ x from fun h => hx (h ▸ hwJ), hJ w hwJ]
        rw [ite_eq_left hins]
      · intro y _ hy
        exact ite_eq_right fun h => hy (by simpa using (h x (Finset.mem_insert_self x J_enc)).symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hJ]
      refine (Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hJ fun w hwJ => ?_).symm
      simpa [show w ≠ x from fun h => hx (h ▸ hwJ)] using h w (Finset.mem_insert_of_mem hwJ)
  unfold idealCyl
  rw [hsplit, Finset.card_insert_of_notMem hx,
    show J_ro.card + (J_enc.card + 1) = J_ro.card + J_enc.card + 1 by omega]
  simp_rw [pow_succ, ← Finset.mul_sum]
  field_simp

theorem idealCyl_enc_mem [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    (J_ro : Finset (Salt × BitString m)) (z_ro : Salt × BitString m → BitString m)
    {J_enc : Finset (BitString m)} (z_enc : BitString m → BitString m)
    {x : BitString m} (hx : x ∈ J_enc)
    (cont : BitString m → (BitString m → BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) Bool) :
    idealCyl O J_ro z_ro J_enc z_enc (fun f => cont (f x) f) =
      idealCyl O J_ro z_ro J_enc z_enc (fun f => cont (z_enc x) f) := by
  unfold idealCyl
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hJ : ∀ w ∈ J_enc, f w = z_enc w
  · dsimp only
    rw [ite_eq_left hJ, ite_eq_left hJ, hJ x hx]
  · dsimp only
    rw [ite_eq_right hJ, ite_eq_right hJ]

/-- Oracle-independent ideal trace of a single program stage, returning the recorded random-oracle
and encryption query sets. -/
@[expose] noncomputable def idealTraceProg [Fintype Salt] [DecidableEq Salt] {α : Type}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    (next : α → Finset (Salt × BitString m) → (Salt × BitString m → BitString m) →
      Finset (BitString m) → (BitString m → BitString m) →
      PMF (Finset (Salt × BitString m) × Finset (BitString m)))
    (J_ro : Finset (Salt × BitString m)) (z_ro : Salt × BitString m → BitString m)
    (J_enc : Finset (BitString m)) (z_enc : BitString m → BitString m) :
    ProbOracleComp (fun _ : Salt × BitString m => BitString m) α →
      PMF (Finset (Salt × BitString m) × Finset (BitString m))
  | .pure v => next v J_ro z_ro J_enc z_enc
  | .liftBind (.inl d) cont =>
      (PMF.uniformOfFintype (Fin (d + 1))).bind fun c =>
        idealTraceProg O next J_ro z_ro J_enc z_enc (cont c)
  | .liftBind (.inr q) cont =>
      if q ∈ O.fixed then
        idealTraceProg O next J_ro z_ro J_enc z_enc (cont (O.vals q))
      else if q ∈ J_ro then
        idealTraceProg O next J_ro z_ro J_enc z_enc (cont (z_ro q))
      else
        (PMF.uniformOfFintype (BitString m)).bind fun y =>
          idealTraceProg O next (insert q J_ro) (Function.update z_ro q y) J_enc z_enc (cont y)

theorem idealTraceProg_pure [Fintype Salt] [DecidableEq Salt] {α : Type}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (next)
    (J₁ z₁ J₂ z₂) (v : α) :
    idealTraceProg O next J₁ z₁ J₂ z₂ (pure v) = next v J₁ z₁ J₂ z₂ := rfl

theorem idealTraceProg_query_inl [Fintype Salt] [DecidableEq Salt] {α : Type}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (next)
    (J₁ z₁ J₂ z₂) (d : ℕ) (cont : Fin (d + 1) → ProbOracleComp _ α) :
    idealTraceProg O next J₁ z₁ J₂ z₂
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inl d)) cont) =
      (PMF.uniformOfFintype (Fin (d + 1))).bind fun c =>
        idealTraceProg O next J₁ z₁ J₂ z₂ (cont c) := rfl

theorem idealTraceProg_query_inr [Fintype Salt] [DecidableEq Salt] {α : Type}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (next)
    (J₁ z₁ J₂ z₂) (q : Salt × BitString m) (cont : BitString m → ProbOracleComp _ α) :
    idealTraceProg O next J₁ z₁ J₂ z₂
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) =
      if q ∈ O.fixed then idealTraceProg O next J₁ z₁ J₂ z₂ (cont (O.vals q))
      else if q ∈ J₁ then idealTraceProg O next J₁ z₁ J₂ z₂ (cont (z₁ q))
      else (PMF.uniformOfFintype (BitString m)).bind fun y =>
        idealTraceProg O next (insert q J₁) (Function.update z₁ q y) J₂ z₂ (cont y) := rfl

/-- Oracle-independent ideal trace of the adaptive `emLoop` interaction, recording random-oracle
and encryption query sets. -/
@[expose] noncomputable def idealTraceLoop [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ℕ → Option (State × BitString m) →
      Finset (Salt × BitString m) → (Salt × BitString m → BitString m) →
      Finset (BitString m) → (BitString m → BitString m) →
      PMF (Finset (Salt × BitString m) × Finset (BitString m))
  | 0, st, J₁, z₁, J₂, z₂ =>
    idealTraceProg O (fun _ A₁ _ A₂ _ => PMF.pure (A₁, A₂)) J₁ z₁ J₂ z₂ (B (a, st))
  | r' + 1, st, J₁, z₁, J₂, z₂ =>
    idealTraceProg O (fun resp A₁ w₁ A₂ w₂ => match resp with
      | Sum.inr _ => PMF.pure (A₁, A₂)
      | Sum.inl (x, st') =>
        if x ∈ A₂ then idealTraceLoop O a B r' (some (st', w₂ x)) A₁ w₁ A₂ w₂
        else (PMF.uniformOfFintype (BitString m)).bind fun y =>
          idealTraceLoop O a B r' (some (st', y)) A₁ w₁ (insert x A₂) (Function.update w₂ x y))
      J₁ z₁ J₂ z₂ (B (a, st))

/-- Probability that a trace distribution `(J_ro, J_enc)` triggers `IsBadKey F a k`. -/
@[expose] noncomputable def badProb [Fintype Salt] [DecidableEq Salt]
    (F : Finset (Salt × BitString m)) (a : Salt) (k : BitString m)
    (μ : PMF (Finset (Salt × BitString m) × Finset (BitString m))) : ℝ :=
  ∑ pair : Finset (Salt × BitString m) × Finset (BitString m),
    (μ pair).toReal * if IsBadKey F a k pair.1 pair.2 then (1 : ℝ) else 0

theorem badProb_nonneg [Fintype Salt] [DecidableEq Salt]
    (F : Finset (Salt × BitString m)) (a : Salt) (k : BitString m)
    (μ : PMF (Finset (Salt × BitString m) × Finset (BitString m))) :
    0 ≤ badProb F a k μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

theorem badProb_bind [Fintype Salt] [DecidableEq Salt] {ι : Type*} [Fintype ι]
    (F : Finset (Salt × BitString m)) (a : Salt) (k : BitString m)
    (ν : PMF ι) (g : ι → PMF (Finset (Salt × BitString m) × Finset (BitString m))) :
    badProb F a k (ν.bind g) = ∑ i : ι, (ν i).toReal * badProb F a k (g i) := by
  unfold badProb
  simp_rw [Probability.PMF.bind_apply_toReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun pair _ => by ring

theorem badProb_eq_one_of_support [Fintype Salt] [DecidableEq Salt]
    (F : Finset (Salt × BitString m)) (a : Salt) (k : BitString m)
    {μ : PMF (Finset (Salt × BitString m) × Finset (BitString m))}
    (h : ∀ pair ∈ μ.support, IsBadKey F a k pair.1 pair.2) :
    badProb F a k μ = 1 := by
  unfold badProb
  trans ∑ pair, (μ pair).toReal
  · refine Finset.sum_congr rfl fun pair _ => ?_
    by_cases hp : pair ∈ μ.support
    · rw [ite_eq_left (h pair hp), mul_one]
    · simp [(μ.apply_eq_zero_iff pair).mpr hp]
  · exact Probability.PMF.sum_toReal μ

theorem idealTraceProg_mono [Fintype Salt] [DecidableEq Salt] {α : Type}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (next)
    (hnext : ∀ v J₁ z₁ J₂ z₂, ∀ pair ∈ (next v J₁ z₁ J₂ z₂).support, J₁ ⊆ pair.1 ∧ J₂ ⊆ pair.2)
    (p : ProbOracleComp (fun _ : Salt × BitString m => BitString m) α) :
    ∀ J₁ z₁ J₂ z₂, ∀ pair ∈ (idealTraceProg O next J₁ z₁ J₂ z₂ p).support,
      J₁ ⊆ pair.1 ∧ J₂ ⊆ pair.2 := by
  induction p using OracleComp.induction with
  | pure v => exact hnext v
  | query_bind q cont ih =>
    intro J₁ z₁ J₂ z₂ pair hp
    cases q with
    | inl d =>
      rw [idealTraceProg_query_inl, PMF.mem_support_bind_iff] at hp
      obtain ⟨c, _, hc⟩ := hp
      exact ih c J₁ z₁ J₂ z₂ pair hc
    | inr q =>
      rw [idealTraceProg_query_inr] at hp
      split_ifs at hp with hF hR
      · exact ih (O.vals q) J₁ z₁ J₂ z₂ pair hp
      · exact ih (z₁ q) J₁ z₁ J₂ z₂ pair hp
      · obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
        obtain ⟨h1, h2⟩ := ih y (insert q J₁) (Function.update z₁ q y) J₂ z₂ pair hy
        exact ⟨(Finset.subset_insert q J₁).trans h1, h2⟩

theorem idealTraceProg_card_le [Fintype Salt] [DecidableEq Salt] {α : Type}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (next)
    {k : ℕ} {p : ProbOracleComp (fun _ : Salt × BitString m => BitString m) α}
    (hp : p.IsQueryBounded k) {C₁ C₂ : ℕ}
    (hnext : ∀ v J₁ z₁ J₂ z₂, ∀ pair ∈ (next v J₁ z₁ J₂ z₂).support,
      pair.1.card ≤ J₁.card + C₁ ∧ pair.2.card ≤ J₂.card + C₂) :
    ∀ J₁ z₁ J₂ z₂, ∀ pair ∈ (idealTraceProg O next J₁ z₁ J₂ z₂ p).support,
      pair.1.card ≤ J₁.card + k + C₁ ∧ pair.2.card ≤ J₂.card + C₂ := by
  induction hp with
  | pure v n =>
    intro J₁ z₁ J₂ z₂ pair hm
    obtain ⟨h1, h2⟩ := hnext v J₁ z₁ J₂ z₂ pair hm
    exact ⟨by omega, h2⟩
  | liftBind q cont n _ ih =>
    intro J₁ z₁ J₂ z₂ pair hm
    cases q with
    | inl d =>
      have hm' : pair ∈ ((PMF.uniformOfFintype (Fin (d + 1))).bind fun c =>
          idealTraceProg O next J₁ z₁ J₂ z₂ (cont c)).support := hm
      obtain ⟨c, _, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm'
      simpa [Sum.elim_inl] using ih c J₁ z₁ J₂ z₂ pair hc
    | inr q =>
      simp only [Sum.elim_inr]
      have hm' : pair ∈ (if q ∈ O.fixed then idealTraceProg O next J₁ z₁ J₂ z₂ (cont (O.vals q))
          else if q ∈ J₁ then idealTraceProg O next J₁ z₁ J₂ z₂ (cont (z₁ q))
          else (PMF.uniformOfFintype (BitString m)).bind fun y =>
            idealTraceProg O next (insert q J₁) (Function.update z₁ q y) J₂ z₂ (cont y)).support :=
        hm
      split_ifs at hm' with hF hR
      · obtain ⟨h1, h2⟩ := ih (O.vals q) J₁ z₁ J₂ z₂ pair hm'
        exact ⟨by omega, h2⟩
      · obtain ⟨h1, h2⟩ := ih (z₁ q) J₁ z₁ J₂ z₂ pair hm'
        exact ⟨by omega, h2⟩
      · obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm'
        obtain ⟨h1, h2⟩ := ih y (insert q J₁) (Function.update z₁ q y) J₂ z₂ pair hy
        have hc : (insert q J₁).card = J₁.card + 1 := Finset.card_insert_of_notMem hR
        exact ⟨by omega, h2⟩

theorem idealTraceLoop_mono [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ∀ r st J₁ z₁ J₂ z₂, ∀ pair ∈ (idealTraceLoop O a B r st J₁ z₁ J₂ z₂).support,
      J₁ ⊆ pair.1 ∧ J₂ ⊆ pair.2
  | 0, st, J₁, z₁, J₂, z₂, pair, hm =>
    idealTraceProg_mono O _ (fun _ A₁ _ A₂ _ p' hp' => by
      simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hp'
      subst hp'
      exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩) (B (a, st)) J₁ z₁ J₂ z₂ pair hm
  | r' + 1, st, J₁, z₁, J₂, z₂, pair, hm =>
    idealTraceProg_mono O _ (fun resp A₁ w₁ A₂ w₂ p' hp' => by
      cases resp with
      | inr _ =>
        simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not] at hp'
        subst hp'
        exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
      | inl xs =>
        dsimp only at hp'
        by_cases hx : xs.1 ∈ A₂
        · rw [ite_eq_left hx] at hp'
          exact idealTraceLoop_mono O a B r' (some (xs.2, w₂ xs.1)) A₁ w₁ A₂ w₂ p' hp'
        · rw [ite_eq_right hx, PMF.mem_support_bind_iff] at hp'
          obtain ⟨y, _, hy⟩ := hp'
          obtain ⟨h1, h2⟩ := idealTraceLoop_mono O a B r' (some (xs.2, y))
            A₁ w₁ (insert xs.1 A₂) (Function.update w₂ xs.1 y) p' hy
          exact ⟨h1, (Finset.subset_insert xs.1 A₂).trans h2⟩)
      (B (a, st)) J₁ z₁ J₂ z₂ pair hm

theorem idealTraceLoop_card_le [Fintype Salt] [DecidableEq Salt] {T : ℕ}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (a : Salt)
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ r st J₁ z₁ J₂ z₂, ∀ pair ∈ (idealTraceLoop O a B r st J₁ z₁ J₂ z₂).support,
      pair.1.card ≤ J₁.card + (r + 1) * T ∧ pair.2.card ≤ J₂.card + r
  | 0, st, J₁, z₁, J₂, z₂, pair, hm => by
    simpa using idealTraceProg_card_le O _ (hB (a, st)) (C₁ := 0) (C₂ := 0)
      (fun _ A₁ _ A₂ _ p' hp' => by
        simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not] at hp'
        subst hp'
        dsimp only
        exact ⟨by omega, by omega⟩) J₁ z₁ J₂ z₂ pair hm
  | r' + 1, st, J₁, z₁, J₂, z₂, pair, hm => by
    have h := idealTraceProg_card_le O _ (hB (a, st)) (C₁ := (r' + 1) * T) (C₂ := r' + 1)
      (fun resp A₁ w₁ A₂ w₂ p' hp' => by
        cases resp with
        | inr _ =>
          simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff,
            one_ne_zero, imp_false, not_not] at hp'
          subst hp'
          dsimp only
          exact ⟨by omega, by omega⟩
        | inl xs =>
          dsimp only at hp'
          by_cases hx : xs.1 ∈ A₂
          · rw [ite_eq_left hx] at hp'
            obtain ⟨h1, h2⟩ := idealTraceLoop_card_le O a hB r' (some (xs.2, w₂ xs.1))
              A₁ w₁ A₂ w₂ p' hp'
            exact ⟨h1, by omega⟩
          · rw [ite_eq_right hx, PMF.mem_support_bind_iff] at hp'
            obtain ⟨y, _, hy⟩ := hp'
            obtain ⟨h1, h2⟩ := idealTraceLoop_card_le O a hB r' (some (xs.2, y))
              A₁ w₁ (insert xs.1 A₂) (Function.update w₂ xs.1 y) p' hy
            have hc : (insert xs.1 A₂).card = A₂.card + 1 := Finset.card_insert_of_notMem hx
            exact ⟨h1, by omega⟩) J₁ z₁ J₂ z₂ pair hm
    exact ⟨by linarith [show (r' + 2) * T = T + (r' + 1) * T by ring], h.2⟩

end Helpers

end Cslib.Crypto.AIROM.SaltedEvenMansour
