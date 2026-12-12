/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerXOR.Basic
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp

/-!
# The Gluing Operation, Tensorized Cauchy–Schwarz, and Empty-Player Base Case

This module defines the gluing operation `Φ ↦ Φ.glue I` on generalized `k`-player XOR games over
`𝔽_p` ([Braverman and Minzer, §3.1 Lemma 3.1][BravermanMinzer2026]), characterizes its support
(`mem_support_glue_iff`), proves the tensorized Cauchy–Schwarz inequality
`‖Φ.tensorBias a F‖ ^ 2 ≤ ‖(Φ.glue I).tensorBias a (glueStrat I F)‖`
(`norm_tensorBias_sq_le_glue`), and establishes the `0`-player exponential-decay base case
(`norm_tensorBias_le_of_isEmpty`) when two distinct targets lie in the support.

## Main definitions

* `Cslib.PCP.GeneralizedXORGame.glueAlph`, `.gluePair`, `.glueStrat`, `.glue`: the gluing
  operation `Φ ↦ Φ.glue I` on `2(k - |I|)` players.

## Main results

* `Cslib.PCP.GeneralizedXORGame.mem_support_glue_iff`: exact support characterization of `Φ.glue I`.
* `Cslib.PCP.GeneralizedXORGame.norm_tensorBias_sq_le_glue`: tensorized Cauchy–Schwarz inequality.
* `Cslib.PCP.GeneralizedXORGame.norm_tensorBias_le_of_isEmpty`: exponential tensor-bias decay for
  `0`-player games with two distinct targets in support.

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP.GeneralizedXORGame

open Finset Real

universe u v

/-! ### The Gluing Operation and Tensorized Cauchy–Schwarz -/

section GluingOp

variable {p : ℕ} [Fact p.Prime] {P : Type u} [Fintype P] [DecidableEq P]
  {Q : P → Type v}

/-- Question alphabet family of the glued game `Φ.glue I` on `2(k - |I|)` players. -/
abbrev glueAlph (Q : P → Type v) (I : Finset P) :
    ({j : P // j ∉ I} ⊕ {j : P // j ∉ I}) → Type v :=
  Sum.elim (fun j => Q j.val) (fun j => Q j.val)

instance glueAlphFintype [∀ i, Fintype (Q i)] (I : Finset P) :
    ∀ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, Fintype (glueAlph Q I q)
  | Sum.inl j => inferInstanceAs (Fintype (Q j.val))
  | Sum.inr j => inferInstanceAs (Fintype (Q j.val))

instance glueAlph_finite [∀ i, Finite (Q i)] (I : Finset P) :
    ∀ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, Finite (glueAlph Q I q)
  | Sum.inl j => inferInstanceAs (Finite (Q j.val))
  | Sum.inr j => inferInstanceAs (Finite (Q j.val))

/-- Pair left and right `Iᶜ`-question tuples into a dependent tuple on `J ⊕ J`. -/
@[expose] def gluePair (I : Finset P)
    (e₁ e₂ : ∀ j : {j : P // j ∉ I}, Q j.val) :
    ∀ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I q
  | Sum.inl j => e₁ j
  | Sum.inr j => e₂ j

/-- Pair `F` on left copies and `conj ∘ F` on right copies for `Φ.glue I`. -/
@[expose] noncomputable def glueStrat (I : Finset P) {α : Type*}
    (F : ∀ i : P, (α → Q i) → ℂ) :
    ∀ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, (α → glueAlph Q I q) → ℂ
  | Sum.inl j => fun x => F j.val x
  | Sum.inr j => fun x => starRingEnd ℂ (F j.val x)

/-- Reassemble a challenge tuple on `P` from its `I`-part and `Iᶜ`-part. -/
private def mergeTuple (I : Finset P)
    (eI : ∀ i : {i : P // i ∈ I}, Q i.val) (eJ : ∀ j : {j : P // j ∉ I}, Q j.val) :
    ∀ i : P, Q i :=
  fun i => if h : i ∈ I then eI ⟨i, h⟩ else eJ ⟨i, h⟩

omit [Fintype P] in
private theorem mergeTuple_of_mem (I : Finset P)
    (eI : ∀ i : {i : P // i ∈ I}, Q i.val) (eJ : ∀ j : {j : P // j ∉ I}, Q j.val)
    {i : P} (hi : i ∈ I) : mergeTuple I eI eJ i = eI ⟨i, hi⟩ := by
  dsimp only [mergeTuple]
  exact dite_eq_left hi

omit [Fintype P] in
private theorem mergeTuple_of_notMem (I : Finset P)
    (eI : ∀ i : {i : P // i ∈ I}, Q i.val) (eJ : ∀ j : {j : P // j ∉ I}, Q j.val)
    {i : P} (hi : i ∉ I) : mergeTuple I eI eJ i = eJ ⟨i, hi⟩ := by
  dsimp only [mergeTuple]
  exact dite_eq_right hi

variable [∀ i, Fintype (Q i)]

/-- Equivalence splitting a tuple on `P` into its `I`-coordinates and `Iᶜ`-coordinates. -/
private def splitTupleEquiv (I : Finset P) :
    (∀ i : P, Q i) ≃ (∀ i : {i : P // i ∈ I}, Q i.val) × (∀ j : {j : P // j ∉ I}, Q j.val) where
  toFun e := (fun i => e i.val, fun j => e j.val)
  invFun pair := mergeTuple I pair.1 pair.2
  left_inv e := funext fun i => by
    by_cases hi : i ∈ I
    · exact mergeTuple_of_mem I _ _ hi
    · exact mergeTuple_of_notMem I _ _ hi
  right_inv := fun ⟨eI, eJ⟩ => Prod.ext
    (funext fun i => mergeTuple_of_mem I eI eJ i.property)
    (funext fun j => mergeTuple_of_notMem I eI eJ j.property)

/-- Equivalence splitting a glued question tuple on `J ⊕ J` into its left and right `J`-tuples. -/
private def glueTupleEquiv (I : Finset P) :
    (∀ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I q) ≃
      (∀ j : {j : P // j ∉ I}, Q j.val) × (∀ j : {j : P // j ∉ I}, Q j.val) where
  toFun e := (fun j => e (Sum.inl j), fun j => e (Sum.inr j))
  invFun pair := gluePair I pair.1 pair.2
  left_inv e := funext fun q => by cases q <;> rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Marginal probability mass of `eI` under `Φ.dist`. -/
private noncomputable def margWeight (Φ : GeneralizedXORGame p P Q) (I : Finset P)
    (eI : ∀ i : {i : P // i ∈ I}, Q i.val) : ℝ :=
  ∑ eJ : (∀ j : {j : P // j ∉ I}, Q j.val), ∑ t : ZMod p,
    (Φ.dist (mergeTuple I eI eJ, t)).toReal

private theorem margWeight_nonneg (Φ : GeneralizedXORGame p P Q) (I : Finset P)
    (eI : ∀ i : {i : P // i ∈ I}, Q i.val) : 0 ≤ margWeight Φ I eI :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

private theorem dist_toReal_le_margWeight (Φ : GeneralizedXORGame p P Q) (I : Finset P)
    (eI : ∀ i : {i : P // i ∈ I}, Q i.val) (eJ : ∀ j : {j : P // j ∉ I}, Q j.val)
    (t : ZMod p) :
    (Φ.dist (mergeTuple I eI eJ, t)).toReal ≤ margWeight Φ I eI := by
  unfold margWeight
  exact (Finset.single_le_sum (f := fun t' => (Φ.dist (mergeTuple I eI eJ, t')).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ t)).trans
    (Finset.single_le_sum
      (f := fun eJ' => ∑ t' : ZMod p, (Φ.dist (mergeTuple I eI eJ', t')).toReal)
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ eJ))

private theorem sum_margWeight (Φ : GeneralizedXORGame p P Q) (I : Finset P) :
    (∑ eI : (∀ i : {i : P // i ∈ I}, Q i.val), margWeight Φ I eI) = 1 := by
  unfold margWeight
  have h1 : (∑ eI : (∀ i : {i : P // i ∈ I}, Q i.val),
      ∑ eJ : (∀ j : {j : P // j ∉ I}, Q j.val), ∑ t : ZMod p,
        (Φ.dist (mergeTuple I eI eJ, t)).toReal) =
      ∑ q : (∀ i : P, Q i) × ZMod p, (Φ.dist q).toReal := by
    rw [Fintype.sum_prod_type]
    rw [← Fintype.sum_prod_type (f := fun pair : (∀ i : {i : P // i ∈ I}, Q i.val) ×
        (∀ j : {j : P // j ∉ I}, Q j.val) =>
          ∑ t : ZMod p, (Φ.dist (mergeTuple I pair.1 pair.2, t)).toReal)]
    exact Fintype.sum_equiv (splitTupleEquiv I).symm _ _ fun _ => rfl
  rw [h1]
  exact Cslib.Probability.PMF.sum_toReal Φ.dist

/-- Explicit real probability mass of a glued challenge `((eJ₁, eJ₂), τ)` in `Φ.glue I`. -/
private noncomputable def glueWeight (Φ : GeneralizedXORGame p P Q) (I : Finset P)
    (q : (∀ r : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I r) × ZMod p) : ℝ :=
  ∑ eI : (∀ i : {i : P // i ∈ I}, Q i.val),
    (margWeight Φ I eI)⁻¹ *
      ∑ t : ZMod p,
        (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inl j)), t)).toReal *
        (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inr j)), t - q.snd)).toReal

private theorem glueWeight_nonneg (Φ : GeneralizedXORGame p P Q) (I : Finset P)
    (q : (∀ r : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I r) × ZMod p) :
    0 ≤ glueWeight Φ I q :=
  Finset.sum_nonneg fun eI _ =>
    mul_nonneg (inv_nonneg.mpr (margWeight_nonneg Φ I eI))
      (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

private theorem sum_glueWeight (Φ : GeneralizedXORGame p P Q) (I : Finset P) :
    (∑ q : (∀ r : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I r) × ZMod p,
      glueWeight Φ I q) = 1 := by
  unfold glueWeight
  rw [Finset.sum_comm]
  have hterm (eI : ∀ i : {i : P // i ∈ I}, Q i.val) :
      (∑ q : (∀ r : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I r) × ZMod p,
        (margWeight Φ I eI)⁻¹ * ∑ t : ZMod p,
          (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inl j)), t)).toReal *
          (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inr j)), t - q.snd)).toReal) =
      margWeight Φ I eI := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hsplit :
        (∑ eJJ : (∀ r : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I r),
          ∑ τ : ZMod p, ∑ t : ZMod p,
            (Φ.dist (mergeTuple I eI (fun j => eJJ (Sum.inl j)), t)).toReal *
            (Φ.dist (mergeTuple I eI (fun j => eJJ (Sum.inr j)), t - τ)).toReal) =
        margWeight Φ I eI * margWeight Φ I eI := by
      rw [← Fintype.sum_equiv (glueTupleEquiv I).symm
        (fun pair => ∑ τ : ZMod p, ∑ t : ZMod p,
          (Φ.dist (mergeTuple I eI pair.1, t)).toReal *
          (Φ.dist (mergeTuple I eI pair.2, t - τ)).toReal)
        (fun eJJ => ∑ τ : ZMod p, ∑ t : ZMod p,
          (Φ.dist (mergeTuple I eI (fun j => eJJ (Sum.inl j)), t)).toReal *
          (Φ.dist (mergeTuple I eI (fun j => eJJ (Sum.inr j)), t - τ)).toReal)
        (fun _ => rfl), Fintype.sum_prod_type]
      unfold margWeight
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun eJ₁ _ => ?_
      have hinner (eJ₂ : ∀ j : {j : P // j ∉ I}, Q j.val) :
          (∑ τ : ZMod p, ∑ t : ZMod p,
            (Φ.dist (mergeTuple I eI eJ₁, t)).toReal *
            (Φ.dist (mergeTuple I eI eJ₂, t - τ)).toReal) =
          (∑ t : ZMod p, (Φ.dist (mergeTuple I eI eJ₁, t)).toReal) *
            (∑ t' : ZMod p, (Φ.dist (mergeTuple I eI eJ₂, t')).toReal) := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.subLeft t) _ _ fun _ => rfl
      simp_rw [hinner]
      rw [← Finset.mul_sum]
    rw [hsplit]
    by_cases hm : margWeight Φ I eI = 0
    · simp only [hm, inv_zero, mul_zero]
    · rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  simp_rw [hterm]
  exact sum_margWeight Φ I

/-- **The gluing operation** `Φ ↦ Φ.glue I` ([BravermanMinzer2026]):
condition on the players in `I`, independently sample two challenges `(e₁, t₁)` and `(e₂, t₂)`
matching on `I`, and output `((e₁|_{Iᶜ}, e₂|_{Iᶜ}), t₁ - t₂)`. -/
noncomputable def glue (Φ : GeneralizedXORGame p P Q) (I : Finset P) :
    GeneralizedXORGame p ({j : P // j ∉ I} ⊕ {j : P // j ∉ I}) (glueAlph Q I) where
  dist := PMF.ofFintype (fun q => ENNReal.ofReal (glueWeight Φ I q)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => glueWeight_nonneg Φ I q),
      sum_glueWeight Φ I, ENNReal.ofReal_one])

private theorem glue_dist_toReal (Φ : GeneralizedXORGame p P Q) (I : Finset P)
    (q : (∀ r : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I r) × ZMod p) :
    ((Φ.glue I).dist q).toReal = glueWeight Φ I q := by
  rw [glue, PMF.ofFintype_apply, ENNReal.toReal_ofReal (glueWeight_nonneg Φ I q)]

/-- Exact support characterization of the glued game `Φ.glue I`. -/
theorem mem_support_glue_iff (Φ : GeneralizedXORGame p P Q) (I : Finset P)
    (q : (∀ r : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I r) × ZMod p) :
    q ∈ (Φ.glue I).dist.support ↔
      ∃ (e₁ : ∀ i : P, Q i) (t₁ : ZMod p) (e₂ : ∀ i : P, Q i) (t₂ : ZMod p),
        (e₁, t₁) ∈ Φ.dist.support ∧ (e₂, t₂) ∈ Φ.dist.support ∧
        (∀ i ∈ I, e₁ i = e₂ i) ∧
        (∀ j : {j : P // j ∉ I}, q.fst (Sum.inl j) = e₁ j.val) ∧
        (∀ j : {j : P // j ∉ I}, q.fst (Sum.inr j) = e₂ j.val) ∧
        t₁ - t₂ = q.snd := by
  have hpos_iff : q ∈ (Φ.glue I).dist.support ↔ 0 < glueWeight Φ I q := by
    rw [PMF.mem_support_iff]
    constructor
    · intro hne
      rw [← glue_dist_toReal Φ I q]
      exact ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
    · intro hpos
      rw [← glue_dist_toReal Φ I q] at hpos
      exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  rw [hpos_iff]
  unfold glueWeight
  rw [Finset.sum_pos_iff_of_nonneg (fun eI _ =>
    mul_nonneg (inv_nonneg.mpr (margWeight_nonneg Φ I eI))
      (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
  constructor
  · rintro ⟨eI, -, hpos⟩
    have hsum_pos : 0 < ∑ t : ZMod p,
        (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inl j)), t)).toReal *
        (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inr j)), t - q.snd)).toReal :=
      pos_of_mul_pos_right hpos (inv_nonneg.mpr (margWeight_nonneg Φ I eI))
    obtain ⟨t₁, -, ht_pos⟩ := Finset.sum_pos_iff_of_nonneg (fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) |>.mp hsum_pos
    have h1_pos : 0 < (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inl j)), t₁)).toReal :=
      pos_of_mul_pos_left ht_pos ENNReal.toReal_nonneg
    have h2_pos : 0 < (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inr j)), t₁ - q.snd)).toReal :=
      pos_of_mul_pos_right ht_pos ENNReal.toReal_nonneg
    refine ⟨mergeTuple I eI (fun j => q.fst (Sum.inl j)), t₁,
      mergeTuple I eI (fun j => q.fst (Sum.inr j)), t₁ - q.snd,
      (ENNReal.toReal_pos_iff.mp h1_pos).1.ne',
      (ENNReal.toReal_pos_iff.mp h2_pos).1.ne',
      fun i hi => (mergeTuple_of_mem I eI _ hi).trans (mergeTuple_of_mem I eI _ hi).symm,
      fun j => (mergeTuple_of_notMem I eI (fun j => q.fst (Sum.inl j)) j.property).symm,
      fun j => (mergeTuple_of_notMem I eI (fun j => q.fst (Sum.inr j)) j.property).symm,
      sub_sub_cancel t₁ q.snd⟩
  · rintro ⟨e₁, t₁, e₂, t₂, h1, h2, hagree, hL, hR, hsub⟩
    let eI : ∀ i : {i : P // i ∈ I}, Q i.val := fun i => e₁ i.val
    have he1 : mergeTuple I eI (fun j => q.fst (Sum.inl j)) = e₁ := funext fun i => by
      by_cases hi : i ∈ I
      · exact mergeTuple_of_mem I eI _ hi
      · exact (mergeTuple_of_notMem I eI _ hi).trans (hL ⟨i, hi⟩)
    have he2 : mergeTuple I eI (fun j => q.fst (Sum.inr j)) = e₂ := funext fun i => by
      by_cases hi : i ∈ I
      · exact (mergeTuple_of_mem I eI _ hi).trans (hagree i hi)
      · exact (mergeTuple_of_notMem I eI _ hi).trans (hR ⟨i, hi⟩)
    have ht2 : t₁ - q.snd = t₂ := by rw [← hsub, sub_sub_cancel]
    have hp1 : 0 < (Φ.dist (e₁, t₁)).toReal := ENNReal.toReal_pos h1 (PMF.apply_ne_top _ _)
    have hp2 : 0 < (Φ.dist (e₂, t₂)).toReal := ENNReal.toReal_pos h2 (PMF.apply_ne_top _ _)
    have hm_pos : 0 < margWeight Φ I eI :=
      lt_of_lt_of_le (he1 ▸ hp1) (dist_toReal_le_margWeight Φ I eI _ t₁)
    refine ⟨eI, Finset.mem_univ eI, mul_pos (inv_pos.mpr hm_pos) ?_⟩
    have hterm_pos : 0 < (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inl j)), t₁)).toReal *
        (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inr j)), t₁ - q.snd)).toReal := by
      rw [he1, he2, ht2]
      exact mul_pos hp1 hp2
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (f := fun t =>
        (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inl j)), t)).toReal *
        (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inr j)), t - q.snd)).toReal)
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ t₁))

private noncomputable def glueFiberSum (Φ : GeneralizedXORGame p P Q) (I : Finset P)
    {α : Type*} [Fintype α] [DecidableEq α] (a : α → ZMod p) (F : ∀ i : P, (α → Q i) → ℂ)
    (eI : α → ∀ i : {i : P // i ∈ I}, Q i.val) : ℂ :=
  ∑ eJ : α → ∀ j : {j : P // j ∉ I}, Q j.val, ∑ t : α → ZMod p,
    ((∏ r : α, (Φ.dist (mergeTuple I (eI r) (eJ r), t r)).toReal : ℝ) : ℂ) *
      (∏ r : α, ZMod.stdAddChar (-(a r * t r))) *
      (∏ j : {j : P // j ∉ I}, F j.val (fun r => eJ r j))

private theorem tensorBias_eq_sum_glueFiberSum (Φ : GeneralizedXORGame p P Q) (I : Finset P)
    {α : Type*} [Fintype α] [DecidableEq α] (a : α → ZMod p)
    (F : ∀ i : P, (α → Q i) → ℂ) :
    Φ.tensorBias a F =
      ∑ eI : α → ∀ i : {i : P // i ∈ I}, Q i.val,
        (∏ i : {i : P // i ∈ I}, F i.val (fun r => eI r i)) * glueFiberSum Φ I a F eI := by
  let decomp : (α → (∀ i : P, Q i) × ZMod p) ≃
      (α → ∀ i : {i : P // i ∈ I}, Q i.val) ×
        ((α → ∀ j : {j : P // j ∉ I}, Q j.val) × (α → ZMod p)) :=
    { toFun := fun q =>
        (fun r i => (q r).fst i.val, (fun r j => (q r).fst j.val, fun r => (q r).snd))
      invFun := fun trip r => (mergeTuple I (trip.1 r) (trip.2.1 r), trip.2.2 r)
      left_inv := fun q => funext fun r => Prod.ext
        (funext fun i => by
          by_cases hi : i ∈ I
          · exact mergeTuple_of_mem I _ _ hi
          · exact mergeTuple_of_notMem I _ _ hi) rfl
      right_inv := fun ⟨eI, eJ, t⟩ => Prod.ext
        (funext fun r => funext fun i => mergeTuple_of_mem I (eI r) (eJ r) i.property)
        (Prod.ext
          (funext fun r => funext fun j => mergeTuple_of_notMem I (eI r) (eJ r) j.property)
          rfl) }
  unfold tensorBias glueFiberSum
  rw [← Fintype.sum_equiv decomp.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun eI _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun eJ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hprodP : (∏ i : P, F i (fun r => mergeTuple I (eI r) (eJ r) i)) =
      (∏ i : {i : P // i ∈ I}, F i.val (fun r => eI r i)) *
      (∏ j : {j : P // j ∉ I}, F j.val (fun r => eJ r j)) := by
    rw [← Fintype.prod_equiv (Equiv.sumCompl (· ∈ I)) _ _ (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun i _ =>
        congrArg (F i.val) (funext fun r => mergeTuple_of_mem I (eI r) (eJ r) i.property)
    · exact Finset.prod_congr rfl fun j _ =>
        congrArg (F j.val) (funext fun r => mergeTuple_of_notMem I (eI r) (eJ r) j.property)
  simp only [decomp, Equiv.coe_fn_symm_mk]
  rw [hprodP]
  ring

private theorem glueFiberSum_eq_zero_of_prod_marg_eq_zero (Φ : GeneralizedXORGame p P Q)
    (I : Finset P) {α : Type*} [Fintype α] [DecidableEq α] (a : α → ZMod p)
    (F : ∀ i : P, (α → Q i) → ℂ)
    {eI : α → ∀ i : {i : P // i ∈ I}, Q i.val}
    (h0 : (∏ r : α, margWeight Φ I (eI r)) = 0) :
    glueFiberSum Φ I a F eI = 0 := by
  obtain ⟨r₀, -, hr₀⟩ := Finset.prod_eq_zero_iff.mp h0
  unfold glueFiberSum
  refine Finset.sum_eq_zero fun eJ _ => Finset.sum_eq_zero fun t _ => ?_
  have hw0 : (Φ.dist (mergeTuple I (eI r₀) (eJ r₀), t r₀)).toReal = 0 :=
    le_antisymm ((dist_toReal_le_margWeight Φ I (eI r₀) (eJ r₀) (t r₀)).trans_eq hr₀)
      ENNReal.toReal_nonneg
  rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hw0, Complex.ofReal_zero, zero_mul, zero_mul]

private theorem sum_inv_marg_mul_norm_sq_glueFiberSum (Φ : GeneralizedXORGame p P Q)
    (I : Finset P) {α : Type*} [Fintype α] [DecidableEq α] (a : α → ZMod p)
    (F : ∀ i : P, (α → Q i) → ℂ) :
    ((∑ eI : α → ∀ i : {i : P // i ∈ I}, Q i.val,
        (∏ r : α, margWeight Φ I (eI r))⁻¹ * ‖glueFiberSum Φ I a F eI‖ ^ 2 : ℝ) : ℂ) =
      (Φ.glue I).tensorBias a (glueStrat I F) := by
  let TI := α → ∀ i : {i : P // i ∈ I}, Q i.val
  let TJ := α → ∀ j : {j : P // j ∉ I}, Q j.val
  let TT := α → ZMod p
  let pI (eI : TI) : ℝ := ∏ r : α, margWeight Φ I (eI r)
  let wt (eI : TI) (eJ : TJ) (t : TT) : ℝ :=
    ∏ r : α, (Φ.dist (mergeTuple I (eI r) (eJ r), t r)).toReal
  let fJ (eJ₁ eJ₂ : TJ) : ℂ :=
    (∏ j : {j : P // j ∉ I}, F j.val (fun r => eJ₁ r j)) *
      (∏ j : {j : P // j ∉ I}, starRingEnd ℂ (F j.val (fun r => eJ₂ r j)))
  have hlhs : ((∑ eI : TI, (pI eI)⁻¹ * ‖glueFiberSum Φ I a F eI‖ ^ 2 : ℝ) : ℂ) =
      ∑ eI : TI, ∑ eJ₁ : TJ, ∑ t₁ : TT, ∑ eJ₂ : TJ, ∑ t₂ : TT,
        (((pI eI)⁻¹ * wt eI eJ₁ t₁ * wt eI eJ₂ t₂ : ℝ) : ℂ) *
          (∏ r : α, ZMod.stdAddChar (-(a r * (t₁ r - t₂ r)))) * fJ eJ₁ eJ₂ := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun eI _ => ?_
    rw [Complex.ofReal_mul, show ((‖glueFiberSum Φ I a F eI‖ ^ 2 : ℝ) : ℂ) =
      glueFiberSum Φ I a F eI * starRingEnd ℂ (glueFiberSum Φ I a F eI) from by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    have hchar (t₁ t₂ : TT) : (∏ r : α, ZMod.stdAddChar (-(a r * t₁ r))) *
        (∏ r : α, starRingEnd ℂ (ZMod.stdAddChar (-(a r * t₂ r)))) =
        ∏ r : α, ZMod.stdAddChar (-(a r * (t₁ r - t₂ r))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => by
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]; congr 1; ring
    dsimp only [glueFiberSum]
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun eJ₁ _ => Finset.sum_congr rfl fun t₁ _ =>
      Finset.sum_congr rfl fun eJ₂ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    simp only [map_mul, map_prod, Complex.conj_ofReal, ← hchar, wt, fJ]
    push_cast
    ring
  let decompG : (α → (∀ r : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I r) × ZMod p) ≃
      TJ × (TJ × TT) :=
    { toFun := fun q =>
        (fun r j => (q r).fst (Sum.inl j), (fun r j => (q r).fst (Sum.inr j), fun r => (q r).snd))
      invFun := fun trip r => (gluePair I (trip.1 r) (trip.2.1 r), trip.2.2 r)
      left_inv := fun q => funext fun r => Prod.ext (funext fun s => by cases s <;> rfl) rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  unfold tensorBias
  rw [hlhs, ← Fintype.sum_equiv decompG.symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun eJ₁ _ => ?_
  rw [Fintype.sum_prod_type]
  have hswap1 : ∀ eI : TI,
      (∑ t₁ : TT, ∑ eJ₂ : TJ, ∑ t₂ : TT,
        (((pI eI)⁻¹ * wt eI eJ₁ t₁ * wt eI eJ₂ t₂ : ℝ) : ℂ) *
          (∏ r : α, ZMod.stdAddChar (-(a r * (t₁ r - t₂ r)))) * fJ eJ₁ eJ₂) =
      ∑ eJ₂ : TJ, ∑ τ : TT, ∑ t₁ : TT,
        (((pI eI)⁻¹ * wt eI eJ₁ t₁ * wt eI eJ₂ (t₁ - τ) : ℝ) : ℂ) *
          (∏ r : α, ZMod.stdAddChar (-(a r * τ r))) * fJ eJ₁ eJ₂ := fun eI => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun eJ₂ _ => ?_
    have hreidx (t₁ : TT) :
        (∑ t₂ : TT, (((pI eI)⁻¹ * wt eI eJ₁ t₁ * wt eI eJ₂ t₂ : ℝ) : ℂ) *
            (∏ r : α, ZMod.stdAddChar (-(a r * (t₁ r - t₂ r)))) * fJ eJ₁ eJ₂) =
        ∑ τ : TT, (((pI eI)⁻¹ * wt eI eJ₁ t₁ * wt eI eJ₂ (t₁ - τ) : ℝ) : ℂ) *
            (∏ r : α, ZMod.stdAddChar (-(a r * τ r))) * fJ eJ₁ eJ₂ :=
      Fintype.sum_equiv (Equiv.subLeft t₁) _ _ fun t₂ => by
        have hsub : t₁ - Equiv.subLeft t₁ t₂ = t₂ := sub_sub_cancel t₁ t₂
        rw [hsub]
        rfl
    simp_rw [hreidx]
    exact Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun eJ₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hw_eq : (∑ eI : TI, (pI eI)⁻¹ * ∑ t₁ : TT, wt eI eJ₁ t₁ * wt eI eJ₂ (t₁ - τ)) =
      ∏ r : α, ((Φ.glue I).dist (decompG.symm (eJ₁, eJ₂, τ) r)).toReal := by
    simp_rw [glue_dist_toReal, glueWeight]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun eI _ => ?_
    dsimp only [pI, wt]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Fintype.prod_sum]
    congr 1
    exact Finset.sum_congr rfl fun t₁ _ => (Finset.prod_mul_distrib).symm
  have hF_eq : fJ eJ₁ eJ₂ = ∏ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I},
      glueStrat I F q (fun r => (decompG.symm (eJ₁, eJ₂, τ) r).fst q) := by
    rw [Fintype.prod_sum_type]; rfl
  rw [← hw_eq, ← hF_eq]
  sum_ring [Complex.ofReal_sum, Complex.ofReal_mul, decompG, Equiv.coe_fn_symm_mk]

/-- **Tensorized Cauchy–Schwarz for gluing** ([BravermanMinzer2026]): for any finite index set `α`,
character vector `a : α → ZMod p`, and `1`-bounded player strategies `F`,
`‖Φ.tensorBias a F‖ ^ 2 ≤ ‖(Φ.glue I).tensorBias a (glueStrat I F)‖`. -/
theorem norm_tensorBias_sq_le_glue (Φ : GeneralizedXORGame p P Q) (I : Finset P)
    {α : Type*} [Fintype α] [DecidableEq α] (a : α → ZMod p)
    (F : ∀ i : P, (α → Q i) → ℂ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    ‖Φ.tensorBias a F‖ ^ 2 ≤ ‖(Φ.glue I).tensorBias a (glueStrat I F)‖ := by
  let TI := α → ∀ i : {i : P // i ∈ I}, Q i.val
  let pI (eI : TI) : ℝ := ∏ r : α, margWeight Φ I (eI r)
  have hpI_nn (eI : TI) : 0 ≤ pI eI := Finset.prod_nonneg fun r _ => margWeight_nonneg Φ I (eI r)
  have hsum_pI : ∑ eI : TI, pI eI = 1 := by
    dsimp only [pI]
    rw [← Fintype.prod_sum (fun (_ : α) (x : ∀ i : {i : P // i ∈ I}, Q i.val) => margWeight Φ I x)]
    exact Finset.prod_eq_one fun _ _ => sum_margWeight Φ I
  have htri : ‖Φ.tensorBias a F‖ ≤
      ∑ eI : TI, √(pI eI) * ((√(pI eI))⁻¹ * ‖glueFiberSum Φ I a F eI‖) := by
    rw [tensorBias_eq_sum_glueFiberSum Φ I a F]
    calc ‖∑ eI : TI, (∏ i : {i : P // i ∈ I}, F i.val (fun r => eI r i)) *
            glueFiberSum Φ I a F eI‖
        ≤ ∑ eI : TI, ‖(∏ i : {i : P // i ∈ I}, F i.val (fun r => eI r i)) *
            glueFiberSum Φ I a F eI‖ := norm_sum_le _ _
      _ ≤ ∑ eI : TI, ‖glueFiberSum Φ I a F eI‖ := by
          refine Finset.sum_le_sum fun eI _ => ?_
          rw [norm_mul]
          have hFprod : ‖∏ i : {i : P // i ∈ I}, F i.val (fun r => eI r i)‖ ≤ 1 := by
            rw [norm_prod]
            exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hF i.val _)
          exact (mul_le_mul_of_nonneg_right hFprod (norm_nonneg _)).trans_eq (one_mul _)
      _ = ∑ eI : TI, √(pI eI) * ((√(pI eI))⁻¹ * ‖glueFiberSum Φ I a F eI‖) := by
          refine Finset.sum_congr rfl fun eI _ => ?_
          rcases (hpI_nn eI).eq_or_lt with h0 | hpos
          · rw [glueFiberSum_eq_zero_of_prod_marg_eq_zero Φ I a F h0.symm, norm_zero, mul_zero,
              mul_zero]
          · rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]
  have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset TI)
    (fun eI => √(pI eI)) (fun eI => (√(pI eI))⁻¹ * ‖glueFiberSum Φ I a F eI‖)
  have hleft : (∑ eI : TI, √(pI eI) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (hpI_nn _)]
    exact hsum_pI
  have hright : (∑ eI : TI, ((√(pI eI))⁻¹ * ‖glueFiberSum Φ I a F eI‖) ^ 2) =
      ∑ eI : TI, (pI eI)⁻¹ * ‖glueFiberSum Φ I a F eI‖ ^ 2 :=
    Finset.sum_congr rfl fun eI _ => by rw [mul_pow, inv_pow, Real.sq_sqrt (hpI_nn eI)]
  rw [hleft, one_mul, hright] at hcs_raw
  calc ‖Φ.tensorBias a F‖ ^ 2
      ≤ ∑ eI : TI, (pI eI)⁻¹ * ‖glueFiberSum Φ I a F eI‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs_raw
    _ = ((Φ.glue I).tensorBias a (glueStrat I F)).re := by
        rw [← sum_inv_marg_mul_norm_sq_glueFiberSum Φ I a F, Complex.ofReal_re]
    _ ≤ ‖(Φ.glue I).tensorBias a (glueStrat I F)‖ := Complex.re_le_norm _

end GluingOp

/-! ### Base case: `0`-player generalized XOR game with two distinct targets in support -/

section EmptyPlayerBase

private theorem cos_two_pi_div_lt_one {p : ℕ} (hp : 2 ≤ p) :
    Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 2 * Real.pi / (p : ℝ) := by positivity
  have hle : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  simpa only [Real.cos_zero] using
    Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hpos.le, hle⟩ hpos

private theorem re_stdAddChar_le_cos {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    (ZMod.stdAddChar x).re ≤ Real.cos (2 * Real.pi / (p : ℝ)) := by
  have hre : (ZMod.stdAddChar x).re = Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, mul_div_assoc]
  rw [hre]
  have hx_pos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h0 =>
    hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
  have hp2 : 2 ≤ p := Nat.succ_le_of_lt (hx_pos.trans_lt x.val_lt)
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbase : 2 * Real.pi / (p : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by rw [div_le_iff₀ hp]; cast_nlinarith [hp2, hpi]⟩
  by_cases hhalf : 2 * (x.val : ℝ) ≤ p
  · refine Real.strictAntiOn_cos.antitoneOn hbase
      ⟨by positivity, by rw [div_le_iff₀ hp]; nlinarith⟩
      (div_le_div_of_nonneg_right (by cast_nlinarith [hx_pos, hpi]) hp.le)
  · push Not at hhalf
    have hθ : Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) =
        Real.cos (2 * Real.pi * ((p : ℝ) - x.val) / (p : ℝ)) := by
      have heq : 2 * Real.pi * (x.val : ℝ) / (p : ℝ) =
          2 * Real.pi - 2 * Real.pi * ((p : ℝ) - x.val) / (p : ℝ) := by
        field_simp [hp.ne']
        ring
      rw [heq, Real.cos_two_pi_sub]
    rw [hθ]
    have hsub1 : (1 : ℝ) ≤ (p : ℝ) - x.val := by
      cast_linarith [x.val_lt]
    refine Real.strictAntiOn_cos.antitoneOn hbase
      ⟨by positivity, by rw [div_le_iff₀ hp]; nlinarith⟩
      (div_le_div_of_nonneg_right (by nlinarith) hp.le)

private theorem norm_two_point_stdAddChar_le {p : ℕ} [Fact p.Prime] {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₁₂ : w₁ + w₂ ≤ 1)
    {a t₁ t₂ : ZMod p} (ha : a ≠ 0) (hne : t₁ ≠ t₂) :
    ‖(w₁ : ℂ) * ZMod.stdAddChar (-(a * t₁)) + (w₂ : ℂ) * ZMod.stdAddChar (-(a * t₂))‖ ≤
      (w₁ + w₂) - w₁ * w₂ * (1 - Real.cos (2 * Real.pi / (p : ℝ))) := by
  let δ : ℝ := 1 - Real.cos (2 * Real.pi / (p : ℝ))
  have hδ_le : δ ≤ 2 := by linarith [Real.neg_one_le_cos (2 * Real.pi / (p : ℝ))]
  set z₁ : ℂ := ZMod.stdAddChar (-(a * t₁))
  set z₂ : ℂ := ZMod.stdAddChar (-(a * t₂))
  have hdiff_ne : -(a * (t₁ - t₂)) ≠ 0 := by
    rw [neg_ne_zero]
    exact mul_ne_zero ha (sub_ne_zero.mpr hne)
  have hz12 : z₁ * starRingEnd ℂ z₂ = ZMod.stdAddChar (-(a * (t₁ - t₂))) := by
    dsimp only [z₁, z₂]
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hre_le : (z₁ * starRingEnd ℂ z₂).re ≤ 1 - δ := by
    rw [hz12]
    dsimp only [δ]
    linarith [re_stdAddChar_le_cos hdiff_ne]
  have hsq_eq : ‖(w₁ : ℂ) * z₁ + (w₂ : ℂ) * z₂‖ ^ 2 =
      w₁ ^ 2 + w₂ ^ 2 + 2 * w₁ * w₂ * (z₁ * starRingEnd ℂ z₂).re := by
    have h1 : ((‖(w₁ : ℂ) * z₁ + (w₂ : ℂ) * z₂‖ ^ 2 : ℝ) : ℂ) =
        ((w₁ : ℂ) * z₁ + (w₂ : ℂ) * z₂) * starRingEnd ℂ ((w₁ : ℂ) * z₁ + (w₂ : ℂ) * z₂) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re h1
    rw [Complex.ofReal_re] at hre
    rw [hre]
    simp only [map_add, map_mul, Complex.conj_ofReal]
    have hconj_sym : (z₂ * starRingEnd ℂ z₁).re = (z₁ * starRingEnd ℂ z₂).re := by
      have : z₂ * starRingEnd ℂ z₁ = starRingEnd ℂ (z₁ * starRingEnd ℂ z₂) := by
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [this, Complex.conj_re]
    have hexp : (((w₁ : ℂ) * z₁ + (w₂ : ℂ) * z₂) *
          ((w₁ : ℂ) * starRingEnd ℂ z₁ + (w₂ : ℂ) * starRingEnd ℂ z₂)) =
        ((w₁ : ℂ) ^ 2) * (z₁ * starRingEnd ℂ z₁) + ((w₂ : ℂ) ^ 2) * (z₂ * starRingEnd ℂ z₂) +
          ((w₁ * w₂ : ℝ) : ℂ) * (z₁ * starRingEnd ℂ z₂ + z₂ * starRingEnd ℂ z₁) := by
      push_cast; ring
    have hz_conj (x : ZMod p) : ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar x) = 1 := by
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    rw [hexp, hz_conj, hz_conj, mul_one, mul_one]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      sq, mul_zero, zero_mul, sub_zero, hconj_sym]
    ring
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ]
    linarith [Real.cos_le_one (2 * Real.pi / (p : ℝ))]
  have hw12_nn : 0 ≤ w₁ * w₂ := mul_nonneg hw₁ hw₂
  have hrhs_nn : 0 ≤ (w₁ + w₂) - w₁ * w₂ * δ := by
    have : 2 * (w₁ * w₂) ≤ (w₁ + w₂) ^ 2 / 2 := by nlinarith [sq_nonneg (w₁ - w₂)]
    nlinarith [mul_nonneg hw12_nn (sub_nonneg.mpr hδ_le),
      mul_nonneg (add_nonneg hw₁ hw₂) (sub_nonneg.mpr hw₁₂)]
  have hsq_le : ‖(w₁ : ℂ) * z₁ + (w₂ : ℂ) * z₂‖ ^ 2 ≤ ((w₁ + w₂) - w₁ * w₂ * δ) ^ 2 := by
    rw [hsq_eq]
    nlinarith [sq_nonneg (w₁ * w₂ * δ), mul_nonneg hw12_nn (sub_nonneg.mpr hre_le),
      mul_nonneg hw12_nn (mul_nonneg (sub_nonneg.mpr hw₁₂) hδ_nn)]
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp hsq_le

/-- For a `0`-player generalized XOR game whose support contains two distinct targets `t₁ ≠ t₂`,
`tensorBias` decays exponentially at a uniform rate `ρ < 1` across all nonzero character vectors. -/
theorem norm_tensorBias_le_of_isEmpty {p : ℕ} [Fact p.Prime] {P : Type u} [Fintype P]
    [DecidableEq P] [IsEmpty P] {Q : P → Type v} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q)
    (hsupp : ∃ q₁ ∈ Φ.dist.support, ∃ q₂ ∈ Φ.dist.support, q₁.snd ≠ q₂.snd) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (α : Type*) [Fintype α] [DecidableEq α] (a : α → ZMod p),
        (∀ r : α, a r ≠ 0) →
        ∀ (F : ∀ i : P, (α → Q i) → ℂ),
          ‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hne_t⟩ := hsupp
  have hne : q₁ ≠ q₂ := fun h => hne_t (congrArg Prod.snd h)
  let w₁ : ℝ := (Φ.dist q₁).toReal
  let w₂ : ℝ := (Φ.dist q₂).toReal
  have hw₁_pos : 0 < w₁ := ENNReal.toReal_pos hq₁ (PMF.apply_ne_top _ _)
  have hw₂_pos : 0 < w₂ := ENNReal.toReal_pos hq₂ (PMF.apply_ne_top _ _)
  have hw₁₂_le : w₁ + w₂ ≤ 1 := by
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => (Φ.dist q).toReal)
      (Finset.subset_univ ({q₁, q₂} : Finset _)) (fun _ _ _ => ENNReal.toReal_nonneg)
    rwa [Finset.sum_pair hne, Cslib.Probability.PMF.sum_toReal Φ.dist] at hsum
  let δ : ℝ := 1 - Real.cos (2 * Real.pi / (p : ℝ))
  have hδ_pos : 0 < δ := sub_pos.mpr (cos_two_pi_div_lt_one (Fact.out : p.Prime).two_le)
  have hδ_le : δ ≤ 2 := by linarith [Real.neg_one_le_cos (2 * Real.pi / (p : ℝ))]
  let ρ : ℝ := 1 - w₁ * w₂ * δ
  have hρ_lt : ρ < 1 := by
    have : 0 < w₁ * w₂ * δ := by positivity
    linarith
  have hρ_nn : 0 ≤ ρ := by
    have : w₁ * w₂ ≤ 1 / 4 := by nlinarith [sq_nonneg (w₁ - w₂)]
    nlinarith
  refine ⟨ρ, hρ_nn, hρ_lt, fun α _ _ a ha F => ?_⟩
  have hfactor : Φ.tensorBias a F =
      ∏ r : α, ∑ q : (∀ i : P, Q i) × ZMod p,
        ((Φ.dist q).toReal : ℂ) * ZMod.stdAddChar (-(a r * q.snd)) := by
    unfold tensorBias
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hF1 : (∏ i : P, F i (fun r => (q r).fst i)) = 1 :=
      Finset.prod_eq_one fun i _ => isEmptyElim i
    rw [hF1, mul_one, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [hfactor, norm_prod]
  have hsingle (r : α) :
      ‖∑ q : (∀ i : P, Q i) × ZMod p,
          ((Φ.dist q).toReal : ℂ) * ZMod.stdAddChar (-(a r * q.snd))‖ ≤ ρ := by
    let pairSet : Finset ((∀ i : P, Q i) × ZMod p) := {q₁, q₂}
    have hsplit : (∑ q : (∀ i : P, Q i) × ZMod p,
          ((Φ.dist q).toReal : ℂ) * ZMod.stdAddChar (-(a r * q.snd))) =
        ((w₁ : ℂ) * ZMod.stdAddChar (-(a r * q₁.snd)) +
            (w₂ : ℂ) * ZMod.stdAddChar (-(a r * q₂.snd))) +
          ∑ q ∈ pairSetᶜ, ((Φ.dist q).toReal : ℂ) * ZMod.stdAddChar (-(a r * q.snd)) := by
      rw [← Finset.sum_add_sum_compl pairSet, Finset.sum_pair hne]
    have hpair_bound := norm_two_point_stdAddChar_le hw₁_pos.le hw₂_pos.le hw₁₂_le (ha r) hne_t
    have hrest_bound :
        ‖∑ q ∈ pairSetᶜ, ((Φ.dist q).toReal : ℂ) * ZMod.stdAddChar (-(a r * q.snd))‖ ≤
          ∑ q ∈ pairSetᶜ, (Φ.dist q).toReal := by
      calc ‖∑ q ∈ pairSetᶜ, ((Φ.dist q).toReal : ℂ) * ZMod.stdAddChar (-(a r * q.snd))‖
          ≤ ∑ q ∈ pairSetᶜ, ‖((Φ.dist q).toReal : ℂ) * ZMod.stdAddChar (-(a r * q.snd))‖ :=
            norm_sum_le _ _
        _ = ∑ q ∈ pairSetᶜ, (Φ.dist q).toReal := Finset.sum_congr rfl fun q _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
              AddChar.norm_apply, mul_one]
    have htot : w₁ + w₂ + ∑ q ∈ pairSetᶜ, (Φ.dist q).toReal = 1 := by
      have h := Finset.sum_add_sum_compl pairSet (fun q => (Φ.dist q).toReal)
      rw [Finset.sum_pair hne, Cslib.Probability.PMF.sum_toReal Φ.dist] at h
      exact h
    rw [hsplit]
    calc ‖((w₁ : ℂ) * ZMod.stdAddChar (-(a r * q₁.snd)) +
              (w₂ : ℂ) * ZMod.stdAddChar (-(a r * q₂.snd))) +
            ∑ q ∈ pairSetᶜ, ((Φ.dist q).toReal : ℂ) * ZMod.stdAddChar (-(a r * q.snd))‖
        ≤ ‖(w₁ : ℂ) * ZMod.stdAddChar (-(a r * q₁.snd)) +
              (w₂ : ℂ) * ZMod.stdAddChar (-(a r * q₂.snd))‖ +
            ‖∑ q ∈ pairSetᶜ, ((Φ.dist q).toReal : ℂ) * ZMod.stdAddChar (-(a r * q.snd))‖ :=
          norm_add_le _ _
      _ ≤ ((w₁ + w₂) - w₁ * w₂ * δ) + ∑ q ∈ pairSetᶜ, (Φ.dist q).toReal :=
          add_le_add hpair_bound hrest_bound
      _ = ρ := by dsimp only [ρ]; linarith
  calc ∏ r : α, ‖∑ q : (∀ i : P, Q i) × ZMod p,
          ((Φ.dist q).toReal : ℂ) * ZMod.stdAddChar (-(a r * q.snd))‖
      ≤ ∏ _r : α, ρ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => hsingle r)
    _ = ρ ^ Fintype.card α := by rw [Finset.prod_const, Finset.card_univ]

end EmptyPlayerBase

end Cslib.PCP.GeneralizedXORGame
