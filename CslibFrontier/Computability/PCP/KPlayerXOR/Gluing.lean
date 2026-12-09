/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Order.PiLex

/-!
# The Gluing Operation, Reading Sequences, and Tensorized Cauchy–Schwarz

This module formalizes an intermediate step of [Braverman and Minzer][BravermanMinzer2026], turning
any ordered contradiction for a generalized XOR game over `𝔽_p` into an explicit exponential decay
bound on `tensorBias` across arbitrary tensor powers:

1. **The gluing operation** (`Cslib.PCP.GeneralizedXORGame.glue`): given a generalized XOR game
   `Φ` on player set `P` and a subset `I : Finset P`, produces a game on `2(k - |I|)` players
   indexed by `{j : P // j ∉ I} ⊕ {j : P // j ∉ I}` by sampling two independent challenges
   conditioned on sharing the `I`-coordinates and taking the target difference. We prove exact
   support characterization (`mem_support_glue_iff`) and the **tensorized Cauchy–Schwarz
   inequality** (`norm_tensorBias_sq_le_glue`).
2. **Reading sequences and stack invariants**: each player's free-group word in an ordered
   contradiction of length `N` produces a left-to-right stack evolution whose heights form a
   reading sequence in `Lex (Fin (N + 1) → Fin (N + 1))`.
3. **Lexicographic descent via gluing**: gluing over the nonempty set `I` of players attaining
   the lexicographic maximum reading sequence `h*` either collapses to `0` players with two
   distinct targets in its support (when `I = univ`), or yields a length-`N` ordered contradiction
   in `Φ.glue I` whose maximum reading sequence is strictly smaller than `h*`.
4. **Iterative realization and tensorized exponential decay**
   (`exists_tensorBias_decay_of_orderedContradiction`): well-founded induction on
   `Lex (Fin (N + 1) → Fin (N + 1))` combined with the `0`-player base case
   (`norm_tensorBias_le_of_isEmpty`) yields `ρ ∈ [0, 1)` depending only on `Φ` such that for all
   finite index sets `α`, nonzero characters `a : α → ZMod p`, and `1`-bounded `F`,
   `‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α`.

## Scope

This module supplies the gluing, reading-sequence lexicographic descent, and tensorized
Cauchy–Schwarz exponential-decay step toward parallel repetition for `k`-player XOR games over
`𝔽_p` ([BravermanMinzer2026]). Assembling this step together with `Basic.lean` and
`CommutingEmbedding.lean` into the top-level parallel-repetition decay theorem for
`KPlayerXORGame` is a separate step.

## Main definitions

* `Cslib.PCP.GeneralizedXORGame.glue`: the gluing operation `Φ ↦ Φ.glue I`.

## Main results

* `Cslib.PCP.GeneralizedXORGame.mem_support_glue_iff`: exact support characterization of `Φ.glue I`.
* `Cslib.PCP.GeneralizedXORGame.norm_tensorBias_sq_le_glue`: tensorized Cauchy–Schwarz inequality.
* `Cslib.PCP.GeneralizedXORGame.exists_tensorBias_decay_of_orderedContradiction`: exponential
  decay of `tensorBias` from any ordered contradiction ([BravermanMinzer2026]).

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
@[expose] def mergeTuple (I : Finset P)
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
    have hm_pos : 0 < margWeight Φ I eI := by
      unfold margWeight
      calc (0 : ℝ) < (Φ.dist (e₁, t₁)).toReal := hp1
        _ = (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inl j)), t₁)).toReal := by rw [he1]
        _ ≤ ∑ t : ZMod p, (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inl j)), t)).toReal :=
            Finset.single_le_sum
              (f := fun t => (Φ.dist (mergeTuple I eI (fun j => q.fst (Sum.inl j)), t)).toReal)
              (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ t₁)
        _ ≤ _ := Finset.single_le_sum
            (f := fun eJ => ∑ t : ZMod p, (Φ.dist (mergeTuple I eI eJ, t)).toReal)
            (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ _)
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

private theorem stdAddChar_mul_conj_self {p : ℕ} [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe,
    one_pow, Complex.ofReal_one]

private theorem stdAddChar_sub_eq_mul_conj {p : ℕ} [NeZero p] (x y : ZMod p) :
    ZMod.stdAddChar (x - y) = ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar y) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right (stdAddChar_mul_conj_self y)

private theorem cos_two_pi_div_lt_one {p : ℕ} [Fact p.Prime] :
    Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 2 * Real.pi / (p : ℝ) := by positivity
  have hle : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  simpa only [Real.cos_zero] using
    Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hpos.le, hle⟩ hpos

private theorem re_stdAddChar_le_cos {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    (ZMod.stdAddChar x).re ≤ Real.cos (2 * Real.pi / (p : ℝ)) := by
  have hre : (ZMod.stdAddChar x).re = Real.cos (2 * Real.pi * (x.val : ℝ) / (p : ℝ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, mul_div_assoc]
  rw [hre]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbase : 2 * Real.pi / (p : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by rw [div_le_iff₀ hp]; cast_nlinarith [hp2, hpi]⟩
  have hx_pos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h0 =>
    hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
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
  have hw0 : (Φ.dist (mergeTuple I (eI r₀) (eJ r₀), t r₀)).toReal = 0 := by
    have hle : (Φ.dist (mergeTuple I (eI r₀) (eJ r₀), t r₀)).toReal ≤ margWeight Φ I (eI r₀) := by
      unfold margWeight
      calc (Φ.dist (mergeTuple I (eI r₀) (eJ r₀), t r₀)).toReal
          ≤ ∑ t' : ZMod p, (Φ.dist (mergeTuple I (eI r₀) (eJ r₀), t')).toReal :=
            Finset.single_le_sum
              (f := fun t' => (Φ.dist (mergeTuple I (eI r₀) (eJ r₀), t')).toReal)
              (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (t r₀))
        _ ≤ ∑ eJ' : ∀ j : {j : P // j ∉ I}, Q j.val,
              ∑ t' : ZMod p, (Φ.dist (mergeTuple I (eI r₀) eJ', t')).toReal :=
            Finset.single_le_sum
              (f := fun eJ' => ∑ t' : ZMod p, (Φ.dist (mergeTuple I (eI r₀) eJ', t')).toReal)
              (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
              (Finset.mem_univ (eJ r₀))
    exact le_antisymm (hle.trans_eq hr₀) ENNReal.toReal_nonneg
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
    dsimp only [glueFiberSum]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun eJ₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun eJ₂ _ => ?_
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    simp only [map_mul, map_prod, Complex.conj_ofReal]
    have hchar : (∏ r : α, ZMod.stdAddChar (-(a r * t₁ r))) *
        (∏ r : α, starRingEnd ℂ (ZMod.stdAddChar (-(a r * t₂ r)))) =
        ∏ r : α, ZMod.stdAddChar (-(a r * (t₁ r - t₂ r))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => by rw [← stdAddChar_sub_eq_mul_conj]; congr 1; ring
    rw [← hchar]
    dsimp only [wt, fJ]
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
  rw [← hw_eq, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun eI _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  have hF_eq : fJ eJ₁ eJ₂ = ∏ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I},
      glueStrat I F q (fun r => (decompG.symm (eJ₁, eJ₂, τ) r).fst q) := by
    rw [Fintype.prod_sum_type]; rfl
  rw [← hF_eq]
  dsimp only [decompG, Equiv.coe_fn_symm_mk]
  push_cast
  ring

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

private theorem zmod_mul_ne_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h0
  have ha_ndvd : ¬ p ∣ a.val := fun hd =>
    ha ((ZMod.natCast_eq_zero_iff a.val p).mpr hd |>.symm.trans (ZMod.natCast_zmod_val a) |>.symm)
  have hb_ndvd : ¬ p ∣ b.val := fun hd =>
    hb ((ZMod.natCast_eq_zero_iff b.val p).mpr hd |>.symm.trans (ZMod.natCast_zmod_val b) |>.symm)
  have hab : ((a.val * b.val : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h0]
  have hdvd : p ∣ a.val * b.val := (ZMod.natCast_eq_zero_iff _ p).mp hab
  rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h | h
  · exact ha_ndvd h
  · exact hb_ndvd h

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
    exact zmod_mul_ne_zero ha (sub_ne_zero.mpr hne)
  have hz12 : z₁ * starRingEnd ℂ z₂ = ZMod.stdAddChar (-(a * (t₁ - t₂))) := by
    dsimp only [z₁, z₂]
    rw [← stdAddChar_sub_eq_mul_conj]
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
    rw [hexp, stdAddChar_mul_conj_self, stdAddChar_mul_conj_self, mul_one, mul_one]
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
  have hδ_pos : 0 < δ := sub_pos.mpr (cos_two_pi_div_lt_one (p := p))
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

/-! ### Reading Sequences, Stack Invariants, and Lexicographic Descent -/

section ReadingSequences

/-- Single stack step when reading a letter `(word r, sign r)` from left to right. -/
private def pushPop {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (st : List (Fin N)) (r : Fin N) : List (Fin N) :=
  match st with
  | [] => [r]
  | a :: rest =>
    if word a = word r ∧ sign a = !sign r then rest
    else r :: a :: rest

/-- The stack of uncancelled index positions after reading the first `r` letters (`r ≤ N`). -/
private def stackAt {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) : (r : ℕ) → r ≤ N → List (Fin N)
  | 0, _ => []
  | r + 1, hr => pushPop word sign (stackAt word sign r (Nat.le_of_succ_le hr)) ⟨r, hr⟩

private theorem stackAt_length_le {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) :
    ∀ (r : ℕ) (hr : r ≤ N), (stackAt word sign r hr).length ≤ r
  | 0, _ => le_rfl
  | r + 1, hr => by
    dsimp only [stackAt, pushPop]
    have ih := stackAt_length_le word sign r (Nat.le_of_succ_le hr)
    cases hst : stackAt word sign r (Nat.le_of_succ_le hr) with
    | nil => simp
    | cons a rest =>
      rw [hst] at ih
      dsimp only [List.length_cons] at ih ⊢
      split_ifs <;> simp <;> omega

/-- The **reading sequence** of `(word, sign)` ([BravermanMinzer2026]):
tracks the reduced-word length `(stackAt word sign r).length` for `r = 0, …, N`, ordered
lexicographically in `Lex (Fin (N + 1) → Fin (N + 1))`. -/
private def readingSeq {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) : Lex (Fin (N + 1) → Fin (N + 1)) :=
  toLex fun r : Fin (N + 1) =>
    ⟨(stackAt word sign r.val (Nat.lt_succ_iff.mp r.isLt)).length,
      Nat.lt_succ_of_le ((stackAt_length_le word sign r.val _).trans (Nat.lt_succ_iff.mp r.isLt))⟩

/-- Stack invariant in `FreeGroup α`: the reversed stack is always reduced and evaluates to the
prefix product of the first `r` letters. -/
private theorem stackAt_freeGroup_inv {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) :
    ∀ (r : ℕ) (hr : r ≤ N),
      FreeGroup.IsReduced ((stackAt word sign r hr).reverse.map fun k => (word k, sign k)) ∧
      FreeGroup.mk ((stackAt word sign r hr).reverse.map fun k => (word k, sign k)) =
        FreeGroup.mk (((List.finRange N).take r).map fun k => (word k, sign k))
  | 0, _ => ⟨by simp [stackAt, FreeGroup.IsReduced], by simp [stackAt]⟩
  | r + 1, hr => by
    obtain ⟨hred, hmk⟩ := stackAt_freeGroup_inv word sign r (Nat.le_of_succ_le hr)
    have htake : (List.finRange N).take (r + 1) = (List.finRange N).take r ++ [⟨r, hr⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    have hmk_next :
        FreeGroup.mk (((List.finRange N).take (r + 1)).map fun k => (word k, sign k)) =
        FreeGroup.mk ((stackAt word sign r (Nat.le_of_succ_le hr)).reverse.map
          fun k => (word k, sign k)) *
        FreeGroup.mk [(word ⟨r, hr⟩, sign ⟨r, hr⟩)] := by
      rw [htake, List.map_append, List.map_singleton, ← FreeGroup.mul_mk, hmk]
    dsimp only [stackAt, pushPop]
    cases hst : stackAt word sign r (Nat.le_of_succ_le hr) with
    | nil =>
      rw [hst] at hmk_next
      refine ⟨by simp [FreeGroup.IsReduced], ?_⟩
      simpa only [List.reverse_nil, List.map_nil, List.reverse_singleton, List.map_singleton,
        ← FreeGroup.one_eq_mk, one_mul] using hmk_next.symm
    | cons a rest =>
      rw [hst] at hred hmk_next
      dsimp only
      split_ifs with hcancel
      · obtain ⟨hw, hs⟩ := hcancel
        have hred' : FreeGroup.IsReduced (rest.reverse.map fun k => (word k, sign k)) := by
          rw [List.reverse_cons, List.map_append, List.map_singleton] at hred
          rw [FreeGroup.IsReduced, List.isChain_append] at hred
          exact hred.1
        refine ⟨hred', ?_⟩
        rw [hmk_next, List.reverse_cons, List.map_append, List.map_singleton,
          ← FreeGroup.mul_mk, mul_assoc]
        have hpair : FreeGroup.mk [(word a, sign a)] * FreeGroup.mk [(word ⟨r, hr⟩, sign ⟨r, hr⟩)] =
            1 := by
          rw [FreeGroup.mul_mk, hw, hs]
          exact FreeGroup.reduce.exact (by simp [FreeGroup.reduce])
        rw [hpair, mul_one]
      · have hnot : ¬ (word a = word ⟨r, hr⟩ ∧ sign a = !sign ⟨r, hr⟩) := hcancel
        have hred' : FreeGroup.IsReduced
            ((⟨r, hr⟩ :: a :: rest).reverse.map fun k => (word k, sign k)) := by
          rw [List.reverse_cons, List.map_append, List.map_singleton,
            FreeGroup.IsReduced, List.isChain_append]
          refine ⟨hred, List.isChain_singleton _, fun x hx y hy => ?_⟩
          have hy_eq : y = (word ⟨r, hr⟩, sign ⟨r, hr⟩) := (Option.mem_some_iff.mp hy).symm
          rw [hy_eq]
          have hlast : x = (word a, sign a) := by
            have hl : ((a :: rest).reverse.map fun k => (word k, sign k)).getLast? =
                some (word a, sign a) := by
              rw [List.reverse_cons, List.map_append, List.map_singleton,
                List.getLast?_append_of_ne_nil]
              · rfl
              · exact List.cons_ne_nil _ _
            rw [hl] at hx
            exact (Option.mem_some_iff.mp hx).symm
          rw [hlast]
          intro hw_eq
          by_contra hs_ne
          exact hnot ⟨hw_eq, Bool.eq_not_of_ne hs_ne⟩
        refine ⟨hred', ?_⟩
        rw [hmk_next, List.reverse_cons, List.map_append, List.map_singleton, ← FreeGroup.mul_mk]

/-- When a free-group word reduces to `1`, the final stack at `r = N` is empty. -/
private theorem stackAt_end_eq_nil {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool)
    (h1 : FreeGroup.mk (List.ofFn fun r : Fin N => (word r, sign r)) = 1) :
    stackAt word sign N le_rfl = [] := by
  obtain ⟨hred, hmk⟩ := stackAt_freeGroup_inv word sign N le_rfl
  have htake : ((List.finRange N).take N).map (fun k => (word k, sign k)) =
      List.ofFn fun r : Fin N => (word r, sign r) := by
    rw [List.take_of_length_le (by simp), List.ofFn_eq_map]
  rw [htake, h1] at hmk
  have htoWord : FreeGroup.toWord (FreeGroup.mk
      ((stackAt word sign N le_rfl).reverse.map fun k => (word k, sign k))) = [] := by
    rw [hmk, FreeGroup.toWord_one]
  rw [FreeGroup.toWord_mk, hred.reduce_eq] at htoWord
  have hrev := List.map_eq_nil_iff.mp htoWord
  exact List.reverse_eq_nil_iff.mp hrev

/-- Two words with the same sign vector and identical reading-sequence prefix up to `r` produce
the exact same stack at step `r`. -/
private theorem stackAt_eq_of_length_eq {α β : Type*} [DecidableEq α] [DecidableEq β] {N : ℕ}
    (w₁ : Fin N → α) (w₂ : Fin N → β) (sign : Fin N → Bool) :
    ∀ (r : ℕ) (hr : r ≤ N),
      (∀ (s : ℕ) (hs : s ≤ r),
        (stackAt w₁ sign s (hs.trans hr)).length = (stackAt w₂ sign s (hs.trans hr)).length) →
      stackAt w₁ sign r hr = stackAt w₂ sign r hr
  | 0, _, _ => rfl
  | r + 1, hr, hlen => by
    have hprev : stackAt w₁ sign r (Nat.le_of_succ_le hr) =
        stackAt w₂ sign r (Nat.le_of_succ_le hr) :=
      stackAt_eq_of_length_eq w₁ w₂ sign r (Nat.le_of_succ_le hr)
        fun s hs => hlen s (Nat.le_succ_of_le hs)
    have hcur := hlen (r + 1) le_rfl
    dsimp only [stackAt, pushPop] at hcur ⊢
    rw [hprev] at hcur ⊢
    cases hst : stackAt w₂ sign r (Nat.le_of_succ_le hr) with
    | nil => rfl
    | cons a rest =>
      rw [hst] at hcur
      dsimp only at hcur ⊢
      by_cases h1 : w₁ a = w₁ ⟨r, hr⟩ ∧ sign a = !sign ⟨r, hr⟩ <;>
        by_cases h2 : w₂ a = w₂ ⟨r, hr⟩ ∧ sign a = !sign ⟨r, hr⟩
      · rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_left h1, ite_eq_right h2] at hcur
        simp only [List.length_cons] at hcur
        omega
      · rw [ite_eq_right h1, ite_eq_left h2] at hcur
        simp only [List.length_cons] at hcur
        omega
      · rw [ite_eq_right h1, ite_eq_right h2]

/-- Same word prefix up to `r` yields the same stack at step `r`. -/
private theorem stackAt_eq_of_word_eq {α : Type*} [DecidableEq α] {N : ℕ}
    (w₁ w₂ : Fin N → α) (sign : Fin N → Bool) :
    ∀ (r : ℕ) (hr : r ≤ N),
      (∀ k : Fin N, k.val < r → w₁ k = w₂ k) →
      stackAt w₁ sign r hr = stackAt w₂ sign r hr
  | 0, _, _ => rfl
  | r + 1, hr, hw => by
    have hprev := stackAt_eq_of_word_eq w₁ w₂ sign r (Nat.le_of_succ_le hr)
      (fun k hk => hw k (Nat.lt_succ_of_lt hk))
    have hmem_lt : ∀ (s : ℕ) (hs : s ≤ N), ∀ k ∈ stackAt w₂ sign s hs, k.val < s := by
      intro s
      induction s with
      | zero => intro _ k hk; exact nomatch hk
      | succ s ih =>
        intro hs k hk
        dsimp only [stackAt, pushPop] at hk
        cases hst : stackAt w₂ sign s (Nat.le_of_succ_le hs) with
        | nil =>
          rw [hst] at hk
          dsimp only at hk
          rcases List.mem_singleton.mp hk with rfl
          exact Nat.lt_succ_self s
        | cons a rest =>
          rw [hst] at hk
          dsimp only at hk
          split_ifs at hk
          · exact Nat.lt_succ_of_lt (ih (Nat.le_of_succ_le hs) k
              (by rw [hst]; exact List.mem_cons_of_mem a hk))
          · rcases List.mem_cons.mp hk with rfl | hk'
            · exact Nat.lt_succ_self s
            · exact Nat.lt_succ_of_lt (ih (Nat.le_of_succ_le hs) k (by rw [hst]; exact hk'))
    dsimp only [stackAt, pushPop]
    rw [hprev]
    cases hst : stackAt w₂ sign r (Nat.le_of_succ_le hr) with
    | nil => rfl
    | cons a rest =>
      dsimp only
      have ha_lt : a.val < r := hmem_lt r (Nat.le_of_succ_le hr) a
        (by rw [hst]; exact List.mem_cons_self)
      rw [hw a (Nat.lt_succ_of_lt ha_lt), hw ⟨r, hr⟩ (Nat.lt_succ_self r)]

/-- Partner position of step `r : Fin N`: if step `r` pops index `a` from the stack, returns
`some a`; if step `r` pushes, returns `none`. -/
private def popPartner {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (r : Fin N) : Option (Fin N) :=
  match stackAt word sign r.val (Nat.le_of_lt r.isLt) with
  | [] => none
  | a :: _ =>
    if word a = word r ∧ sign a = !sign r then some a else none

private def partnerIdx {α : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (r : Fin N) : Fin N :=
  (popPartner word sign r).getD r

/-- Stack invariant for target sums: replacing push targets by `0` and pop targets by `t_r - t_a`
preserves the total signed target sum once the stack empties at `r = N`. -/
private theorem sum_glued_targets_eq {α : Type*} [DecidableEq α] {p N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (t : Fin N → ZMod p)
    (h1 : stackAt word sign N le_rfl = []) :
    (∑ r : Fin N,
      let dt := match popPartner word sign r with
        | some a => t r - t a
        | none => 0
      if sign r then dt else -dt) =
    ∑ r : Fin N, if sign r then t r else -t r := by
  let sval (k : Fin N) : ZMod p := if sign k then t k else -t k
  let gval (k : Fin N) : ZMod p :=
    let dt := match popPartner word sign k with
      | some a => t k - t a
      | none => 0
    if sign k then dt else -dt
  have hinv : ∀ (r : ℕ) (hr : r ≤ N),
      (((List.finRange N).take r).map gval).sum +
        ((stackAt word sign r hr).map sval).sum =
      (((List.finRange N).take r).map sval).sum := by
    intro r
    induction r with
    | zero => intro _; simp [stackAt]
    | succ r ih =>
      intro hr
      have htake : (List.finRange N).take (r + 1) = (List.finRange N).take r ++ [⟨r, hr⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      have hprev := ih (Nat.le_of_succ_le hr)
      rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      dsimp only [stackAt, pushPop]
      cases hst : stackAt word sign r (Nat.le_of_succ_le hr) with
      | nil =>
        rw [hst] at hprev
        have hg0 : gval ⟨r, hr⟩ = 0 := by
          dsimp only [gval, popPartner]
          rw [hst]
          dsimp only
          split_ifs <;> simp
        simp only [List.map_nil, List.sum_nil, add_zero, List.map_singleton, List.sum_singleton,
          hg0] at hprev ⊢
        rw [hprev]
      | cons a rest =>
        rw [hst] at hprev
        simp only [List.map_cons, List.sum_cons] at hprev
        dsimp only
        split_ifs with hcancel
        · obtain ⟨hw, hs⟩ := hcancel
          have hpop : popPartner word sign ⟨r, hr⟩ = some a := by
            dsimp only [popPartner]
            rw [hst]
            dsimp only
            exact ite_eq_left ⟨hw, hs⟩
          have hgpop : gval ⟨r, hr⟩ = sval ⟨r, hr⟩ + sval a := by
            dsimp only [gval, sval]
            rw [hpop]
            dsimp only
            cases hsr : sign ⟨r, hr⟩ <;> simp [hs, hsr] <;> ring
          rw [hgpop]
          linear_combination hprev
        · have hpop : popPartner word sign ⟨r, hr⟩ = none := by
            dsimp only [popPartner]
            rw [hst]
            dsimp only
            exact ite_eq_right hcancel
          have hg0 : gval ⟨r, hr⟩ = 0 := by
            dsimp only [gval]
            rw [hpop]
            dsimp only
            split_ifs <;> simp
          simp only [List.map_cons, List.sum_cons, hg0, add_zero]
          linear_combination hprev
  have hN := hinv N le_rfl
  rw [h1, List.map_nil, List.sum_nil, add_zero, List.take_of_length_le (by simp)] at hN
  have hsum_eq (f : Fin N → ZMod p) : ∑ r : Fin N, f r = ((List.finRange N).map f).sum := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [hsum_eq gval, hsum_eq sval]
  exact hN

/-- Stack invariant in `FreeGroup β`: replacing each letter `r` by `g (partnerIdx r)` yields a
word that reduces to `1` in `FreeGroup β` once `stackAt N = []`. -/
private theorem freeGroup_partner_eq_one {α β : Type*} [DecidableEq α] {N : ℕ}
    (word : Fin N → α) (sign : Fin N → Bool) (g : Fin N → β)
    (h1 : stackAt word sign N le_rfl = []) :
    FreeGroup.mk (List.ofFn fun r : Fin N => (g (partnerIdx word sign r), sign r)) = 1 := by
  classical
  have hinv : ∀ (r : ℕ) (hr : r ≤ N),
      FreeGroup.mk (((List.finRange N).take r).map fun k => (g (partnerIdx word sign k), sign k)) =
        FreeGroup.mk ((stackAt word sign r hr).reverse.map fun k => (g k, sign k)) := by
    intro r
    induction r with
    | zero => intro _; simp [stackAt]
    | succ r ih =>
      intro hr
      have htake : (List.finRange N).take (r + 1) = (List.finRange N).take r ++ [⟨r, hr⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      have hprev := ih (Nat.le_of_succ_le hr)
      rw [htake, List.map_append, List.map_singleton, ← FreeGroup.mul_mk, hprev]
      dsimp only [stackAt, pushPop]
      cases hst : stackAt word sign r (Nat.le_of_succ_le hr) with
      | nil =>
        have hp : partnerIdx word sign ⟨r, hr⟩ = ⟨r, hr⟩ := by
          dsimp only [partnerIdx, popPartner]; rw [hst]; rfl
        rw [hp]
        simp only [List.reverse_nil, List.map_nil, ← FreeGroup.one_eq_mk, one_mul,
          List.reverse_singleton, List.map_singleton]
      | cons a rest =>
        dsimp only
        split_ifs with hcancel
        · obtain ⟨hw, hs⟩ := hcancel
          have hp : partnerIdx word sign ⟨r, hr⟩ = a := by
            dsimp only [partnerIdx, popPartner]
            rw [hst]
            dsimp only
            rw [ite_eq_left ⟨hw, hs⟩]
            rfl
          rw [hp, List.reverse_cons, List.map_append, List.map_singleton, ← FreeGroup.mul_mk,
            mul_assoc]
          have hpair : FreeGroup.mk [(g a, sign a)] * FreeGroup.mk [(g a, sign ⟨r, hr⟩)] = 1 := by
            rw [FreeGroup.mul_mk, hs]
            exact FreeGroup.reduce.exact (by simp [FreeGroup.reduce])
          rw [hpair, mul_one]
        · have hp : partnerIdx word sign ⟨r, hr⟩ = ⟨r, hr⟩ := by
            dsimp only [partnerIdx, popPartner]
            rw [hst]
            dsimp only
            rw [ite_eq_right hcancel]
            rfl
          rw [hp]
          conv_rhs =>
            rw [List.reverse_cons, List.map_append, List.map_singleton, ← FreeGroup.mul_mk]
  have hN := hinv N le_rfl
  rw [h1, List.reverse_nil, List.map_nil, ← FreeGroup.one_eq_mk,
    List.take_of_length_le (by simp), ← List.ofFn_eq_map] at hN
  exact hN

/-- If two words `w₁` and `w₂` have identical stacks at steps `r` and `r + 1`, and `w₂` pops `a`
at step `r`, then `w₁ a = w₁ r`. -/
private theorem word_eq_of_popPartner {N : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]
    (w₁ : Fin N → A) (w₂ : Fin N → B) (sign : Fin N → Bool) (r a : Fin N)
    (hpop : popPartner w₂ sign r = some a)
    (hst_r : stackAt w₁ sign r.val (Nat.le_of_lt r.isLt) =
        stackAt w₂ sign r.val (Nat.le_of_lt r.isLt))
    (hst_r1 : stackAt w₁ sign (r.val + 1) r.isLt = stackAt w₂ sign (r.val + 1) r.isLt) :
    w₁ a = w₁ r := by
  dsimp only [popPartner] at hpop
  cases hst : stackAt w₂ sign r.val (Nat.le_of_lt r.isLt) with
  | nil => rw [hst] at hpop; exact nomatch hpop
  | cons a' rest =>
    rw [hst] at hpop
    dsimp only at hpop
    by_cases hcancel : w₂ a' = w₂ r ∧ sign a' = !sign r
    · rw [ite_eq_left hcancel] at hpop
      have ha : a' = a := Option.some.inj hpop
      subst ha
      have hstep1 : stackAt w₂ sign (r.val + 1) r.isLt = rest := by
        dsimp only [stackAt, pushPop]; rw [hst]; dsimp only; rw [ite_eq_left hcancel]
      have hstep2 : stackAt w₁ sign (r.val + 1) r.isLt =
          if w₁ a' = w₁ r ∧ sign a' = !sign r then rest else r :: a' :: rest := by
        dsimp only [stackAt, pushPop]; rw [hst_r, hst]
      rw [hstep1, hstep2] at hst_r1
      split_ifs at hst_r1 with h1_cancel
      · exact h1_cancel.1
      · have hlen_bad := congrArg List.length hst_r1
        simp only [List.length_cons] at hlen_bad
        omega
    · rw [ite_eq_right hcancel] at hpop
      exact nomatch hpop

/-- Right-copy lexicographic descent ([BravermanMinzer2026]): if `readingSeq wⱼ sign` is
strictly smaller than `readingSeq wStar sign`, then the partner-reindexed word
`r ↦ wⱼ (partnerIdx wStar sign r)` also has reading sequence strictly smaller than `wStar`. -/
private theorem readingSeq_partner_lt {A B : Type*} [DecidableEq A] [DecidableEq B] {N : ℕ}
    (wStar : Fin N → A) (wJ : Fin N → B) (sign : Fin N → Bool)
    (hlt : readingSeq wJ sign < readingSeq wStar sign) :
    readingSeq (fun r => wJ (partnerIdx wStar sign r)) sign < readingSeq wStar sign := by
  obtain ⟨m, hm_eq, hm_lt⟩ := hlt
  have hprefix (k : Fin N) (hk : k.val < m.val) : wJ (partnerIdx wStar sign k) = wJ k := by
    cases hpop : popPartner wStar sign k with
    | none =>
      dsimp only [partnerIdx]
      rw [hpop]
      rfl
    | some a =>
      dsimp only [partnerIdx]
      rw [hpop]
      have hk1_lt_m : k.val + 1 < m.val := by
        rcases (Nat.succ_le_of_lt hk).eq_or_lt with heq | hlt'
        · exfalso
          have hlen_k : (stackAt wJ sign k.val (Nat.le_of_lt k.isLt)).length =
              (stackAt wStar sign k.val (Nat.le_of_lt k.isLt)).length :=
            congrArg Fin.val (hm_eq ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ (Fin.mk_lt_mk.mpr hk))
          have hm_eq_k1 : m = ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := Fin.ext heq.symm
          have hlen_m : (stackAt wJ sign (k.val + 1) k.isLt).length <
              (stackAt wStar sign (k.val + 1) k.isLt).length := by
            rw [hm_eq_k1] at hm_lt
            exact Fin.mk_lt_mk.mp hm_lt
          dsimp only [popPartner] at hpop
          cases hst_w : stackAt wStar sign k.val (Nat.le_of_lt k.isLt) with
          | nil => rw [hst_w] at hpop; exact nomatch hpop
          | cons a' rest =>
            rw [hst_w] at hpop hlen_k
            dsimp only at hpop
            by_cases hcancel : wStar a' = wStar k ∧ sign a' = !sign k
            · have hw_next : (stackAt wStar sign (k.val + 1) k.isLt).length = rest.length := by
                dsimp only [stackAt, pushPop]
                rw [hst_w]
                dsimp only
                rw [ite_eq_left hcancel]
              rw [hw_next] at hlen_m
              dsimp only [stackAt, pushPop] at hlen_m
              cases hst_j : stackAt wJ sign k.val (Nat.le_of_lt k.isLt) with
              | nil => rw [hst_j] at hlen_k; simp at hlen_k
              | cons b rest' =>
                rw [hst_j] at hlen_k hlen_m
                simp only [List.length_cons] at hlen_k
                dsimp only at hlen_m
                split_ifs at hlen_m
                · omega
                · simp only [List.length_cons] at hlen_m
                  omega
            · rw [ite_eq_right hcancel] at hpop; exact nomatch hpop
        · exact hlt'
      have hst_k := stackAt_eq_of_length_eq wJ wStar sign k.val (Nat.le_of_lt k.isLt) fun s hs =>
        congrArg Fin.val (hm_eq ⟨s, Nat.lt_succ_of_le (hs.trans (Nat.le_of_lt k.isLt))⟩
          (Fin.mk_lt_mk.mpr (lt_of_le_of_lt hs hk)))
      have hst_k1 := stackAt_eq_of_length_eq wJ wStar sign (k.val + 1) k.isLt fun s hs =>
        congrArg Fin.val (hm_eq ⟨s, Nat.lt_succ_of_le (hs.trans k.isLt)⟩
          (Fin.mk_lt_mk.mpr (lt_of_le_of_lt hs hk1_lt_m)))
      exact word_eq_of_popPartner wJ wStar sign k a hpop hst_k hst_k1
  refine ⟨m, fun s hs => ?_, ?_⟩
  · have hst_eq := stackAt_eq_of_word_eq (fun r => wJ (partnerIdx wStar sign r)) wJ sign s.val
      (Nat.lt_succ_iff.mp s.isLt) (fun k hk => hprefix k (lt_trans hk (Fin.mk_lt_mk.mp hs)))
    exact (Fin.ext (congrArg List.length hst_eq)).trans (hm_eq s hs)
  · have hst_eq := stackAt_eq_of_word_eq (fun r => wJ (partnerIdx wStar sign r)) wJ sign m.val
      (Nat.lt_succ_iff.mp m.isLt) (fun k hk => hprefix k hk)
    have h1 : ofLex (readingSeq (fun r => wJ (partnerIdx wStar sign r)) sign) m =
        ofLex (readingSeq wJ sign) m := Fin.ext (congrArg List.length hst_eq)
    change ofLex (readingSeq (fun r => wJ (partnerIdx wStar sign r)) sign) m <
      ofLex (readingSeq wStar sign) m
    rw [h1]
    exact hm_lt

private theorem glued_empty_two_targets {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type u} [Fintype P] [DecidableEq P] {Q : P → Type v} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) (iStar : P)
    (I : Finset P) (hI_univ : I = Finset.univ)
    (hI_agree : ∀ i ∈ I, ∀ r a : Fin N, open scoped Classical in
      popPartner (fun k => (R.challenge k).fst iStar) R.sign r = some a →
      (R.challenge a).fst i = (R.challenge r).fst i) :
    IsEmpty ({j : P // j ∉ I} ⊕ {j : P // j ∉ I}) ∧
      ∃ q₁ ∈ (Φ.glue I).dist.support, ∃ q₂ ∈ (Φ.glue I).dist.support, q₁.snd ≠ q₂.snd := by
  classical
  let wStar : Fin N → Q iStar := fun r => (R.challenge r).fst iStar
  have hstack_end : stackAt wStar R.sign N le_rfl = [] :=
    stackAt_end_eq_nil wStar R.sign (R.word_eq_one iStar)
  have hEmp : IsEmpty ({j : P // j ∉ I} ⊕ {j : P // j ∉ I}) :=
    ⟨fun x => by
      cases x with
      | inl j => exact j.property (hI_univ ▸ Finset.mem_univ j.val)
      | inr j => exact j.property (hI_univ ▸ Finset.mem_univ j.val)⟩
  have hex_pop : ∃ r a : Fin N,
      popPartner wStar R.sign r = some a ∧ (R.challenge r).snd - (R.challenge a).snd ≠ 0 := by
    by_contra hno
    push Not at hno
    have hsum0 : (∑ r : Fin N,
        let dt := match popPartner wStar R.sign r with
          | some a => (R.challenge r).snd - (R.challenge a).snd
          | none => 0
        if R.sign r then dt else -dt) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        cases hpop : popPartner wStar R.sign r with
        | none => dsimp only; split_ifs <;> simp
        | some a => dsimp only; rw [hno r a hpop]; split_ifs <;> simp
    rw [sum_glued_targets_eq wStar R.sign (fun r => (R.challenge r).snd) hstack_end] at hsum0
    exact R.target_ne_zero hsum0
  obtain ⟨r₀, a₀, hpop₀, ht_ne⟩ := hex_pop
  refine ⟨hEmp, (fun x => isEmptyElim x, 0), ?_,
    (fun x => isEmptyElim x, (R.challenge r₀).snd - (R.challenge a₀).snd), ?_, ht_ne.symm⟩
  · rw [mem_support_glue_iff]
    exact ⟨(R.challenge r₀).fst, (R.challenge r₀).snd, (R.challenge r₀).fst, (R.challenge r₀).snd,
      R.mem_support r₀, R.mem_support r₀, fun _ _ => rfl,
      fun j => False.elim (hEmp.false (Sum.inl j)),
      fun j => False.elim (hEmp.false (Sum.inr j)), sub_self _⟩
  · rw [mem_support_glue_iff]
    exact ⟨(R.challenge r₀).fst, (R.challenge r₀).snd, (R.challenge a₀).fst, (R.challenge a₀).snd,
      R.mem_support r₀, R.mem_support a₀, fun i hi => (hI_agree i hi r₀ a₀ hpop₀).symm,
      fun j => False.elim (hEmp.false (Sum.inl j)),
      fun j => False.elim (hEmp.false (Sum.inr j)), rfl⟩

private theorem glued_orderedContradiction {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type u} [Fintype P] [DecidableEq P] {Q : P → Type v} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) (iStar : P)
    (hiStar_max : ∀ i : P, open scoped Classical in
      readingSeq (fun r => (R.challenge r).fst i) R.sign ≤
        readingSeq (fun r => (R.challenge r).fst iStar) R.sign)
    (I : Finset P)
    (hI_def : ∀ i : P, i ∈ I ↔ open scoped Classical in
      readingSeq (fun r => (R.challenge r).fst i) R.sign =
        readingSeq (fun r => (R.challenge r).fst iStar) R.sign)
    (hI_agree : ∀ i ∈ I, ∀ r a : Fin N, open scoped Classical in
      popPartner (fun k => (R.challenge k).fst iStar) R.sign r = some a →
      (R.challenge a).fst i = (R.challenge r).fst i) :
    ∃ R' : OrderedContradiction (Φ.glue I) N,
      ∀ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, open scoped Classical in
        readingSeq (fun r => (R'.challenge r).fst q) R'.sign <
          readingSeq (fun r => (R.challenge r).fst iStar) R.sign := by
  classical
  let wStar : Fin N → Q iStar := fun r => (R.challenge r).fst iStar
  have hstack_end : stackAt wStar R.sign N le_rfl = [] :=
    stackAt_end_eq_nil wStar R.sign (R.word_eq_one iStar)
  let challenge' (r : Fin N) :
      (∀ q : {j : P // j ∉ I} ⊕ {j : P // j ∉ I}, glueAlph Q I q) × ZMod p :=
    match popPartner wStar R.sign r with
    | some a =>
      (gluePair I (fun j => (R.challenge r).fst j.val) (fun j => (R.challenge a).fst j.val),
        (R.challenge r).snd - (R.challenge a).snd)
    | none =>
      (gluePair I (fun j => (R.challenge r).fst j.val) (fun j => (R.challenge r).fst j.val), 0)
  have hch'_fst_L (r : Fin N) (j : {j : P // j ∉ I}) :
      (challenge' r).fst (Sum.inl j) = (R.challenge r).fst j.val := by
    dsimp only [challenge']
    cases popPartner wStar R.sign r <;> rfl
  have hch'_fst_R (r : Fin N) (j : {j : P // j ∉ I}) :
      (challenge' r).fst (Sum.inr j) = (R.challenge (partnerIdx wStar R.sign r)).fst j.val := by
    dsimp only [challenge', partnerIdx]
    cases popPartner wStar R.sign r <;> rfl
  refine ⟨{
    challenge := challenge'
    sign := R.sign
    mem_support := fun r => by
      rw [mem_support_glue_iff]
      dsimp only [challenge']
      cases hpop : popPartner wStar R.sign r with
      | none =>
        exact ⟨(R.challenge r).fst, (R.challenge r).snd, (R.challenge r).fst, (R.challenge r).snd,
          R.mem_support r, R.mem_support r, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, sub_self _⟩
      | some a =>
        exact ⟨(R.challenge r).fst, (R.challenge r).snd, (R.challenge a).fst, (R.challenge a).snd,
          R.mem_support r, R.mem_support a, fun i hi => (hI_agree i hi r a hpop).symm,
          fun _ => rfl, fun _ => rfl, rfl⟩
    target_ne_zero := by
      have heq : (∑ r : Fin N, if R.sign r then (challenge' r).snd else -(challenge' r).snd) =
          ∑ r : Fin N, if R.sign r then (R.challenge r).snd else -(R.challenge r).snd :=
        (Finset.sum_congr rfl fun r _ => by
          dsimp only [challenge']
          cases popPartner wStar R.sign r <;> rfl).trans
          (sum_glued_targets_eq wStar R.sign (fun r => (R.challenge r).snd) hstack_end)
      rw [heq]
      exact R.target_ne_zero
    word_eq_one := fun q => by
      cases q with
      | inl j =>
        simp_rw [hch'_fst_L]
        exact R.word_eq_one j.val
      | inr j =>
        simp_rw [hch'_fst_R]
        exact freeGroup_partner_eq_one wStar R.sign (fun r => (R.challenge r).fst j.val) hstack_end
  }, fun q => ?_⟩
  cases q with
  | inl j =>
    have hword_eq : (fun r => (challenge' r).fst (Sum.inl j)) =
        fun r => (R.challenge r).fst j.val :=
      funext fun r => hch'_fst_L r j
    rw [hword_eq]
    exact lt_of_le_of_ne (hiStar_max j.val) (fun heq => j.property ((hI_def j.val).mpr heq))
  | inr j =>
    have hword_eq : (fun r => (challenge' r).fst (Sum.inr j)) =
        fun r => (R.challenge (partnerIdx wStar R.sign r)).fst j.val :=
      funext fun r => hch'_fst_R r j
    rw [hword_eq]
    exact readingSeq_partner_lt wStar (fun r => (R.challenge r).fst j.val) R.sign
      (lt_of_le_of_ne (hiStar_max j.val) (fun heq => j.property ((hI_def j.val).mpr heq)))

private theorem exists_tensorBias_decay_of_orderedContradiction_aux.{w} {p : ℕ} [Fact p.Prime]
    {N : ℕ} :
    ∀ (hBound : Lex (Fin (N + 1) → Fin (N + 1)))
      {P : Type u} [Fintype P] [DecidableEq P] [Nonempty P] {Q : P → Type v} [∀ i, Fintype (Q i)]
      (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N),
      (∀ i : P, open scoped Classical in
        readingSeq (fun r => (R.challenge r).fst i) R.sign ≤ hBound) →
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (α : Type w) [Fintype α] [DecidableEq α] (a : α → ZMod p),
          (∀ r : α, a r ≠ 0) →
          ∀ (F : ∀ i : P, (α → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
            ‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α := by
  classical
  intro hBound
  induction hBound using WellFoundedLT.induction with
  | ind hBound ih =>
    intro P _ _ _ Q _ Φ R hle
    let hPlayer (i : P) := readingSeq (fun r => (R.challenge r).fst i) R.sign
    obtain ⟨iStar, -, hiStar_max⟩ :=
      Finset.exists_max_image Finset.univ hPlayer Finset.univ_nonempty
    let hStar := hPlayer iStar
    let I : Finset P := Finset.univ.filter fun i => hPlayer i = hStar
    let wStar : Fin N → Q iStar := fun r => (R.challenge r).fst iStar
    have hI_agree (i : P) (hi : i ∈ I) (r a : Fin N) (hpop : popPartner wStar R.sign r = some a) :
        (R.challenge a).fst i = (R.challenge r).fst i := by
      have hlen_eq (s : ℕ) (hs : s ≤ N) :
          (stackAt (fun k => (R.challenge k).fst i) R.sign s hs).length =
          (stackAt wStar R.sign s hs).length :=
        congrArg (fun x => (ofLex x ⟨s, Nat.lt_succ_of_le hs⟩).val) (Finset.mem_filter.mp hi).2
      exact word_eq_of_popPartner (fun k => (R.challenge k).fst i) wStar R.sign r a hpop
        (stackAt_eq_of_length_eq _ _ _ _ _ fun s hs => hlen_eq s (hs.trans (Nat.le_of_lt r.isLt)))
        (stackAt_eq_of_length_eq _ _ _ _ _ fun s hs => hlen_eq s (hs.trans r.isLt))
    have hglue_lift (ρ₀ : ℝ) (hρ₀_nn : 0 ≤ ρ₀) (hρ₀_lt : ρ₀ < 1)
        (hdecay : ∀ (α : Type w) [Fintype α] [DecidableEq α] (a : α → ZMod p),
          (∀ r : α, a r ≠ 0) →
          ∀ (F : ∀ i : P, (α → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
            ‖(Φ.glue I).tensorBias a (glueStrat I F)‖ ≤ ρ₀ ^ Fintype.card α) :
        ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
          ∀ (α : Type w) [Fintype α] [DecidableEq α] (a : α → ZMod p),
            (∀ r : α, a r ≠ 0) →
            ∀ (F : ∀ i : P, (α → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
              ‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α := by
      refine ⟨√ρ₀, Real.sqrt_nonneg _,
        (Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using hρ₀_lt),
        fun α _ _ a ha F hF => ?_⟩
      have hsq : ‖Φ.tensorBias a F‖ ^ 2 ≤ (√ρ₀ ^ Fintype.card α) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hρ₀_nn]
        exact (norm_tensorBias_sq_le_glue Φ I a F hF).trans (hdecay α a ha F hF)
      exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)).mp hsq
    by_cases hI_univ : I = Finset.univ
    · obtain ⟨hEmp, hsupp⟩ := glued_empty_two_targets Φ R iStar I hI_univ hI_agree
      obtain ⟨ρ₀, hρ₀_nn, hρ₀_lt, hdecay₀⟩ := norm_tensorBias_le_of_isEmpty (Φ.glue I) hsupp
      exact hglue_lift ρ₀ hρ₀_nn hρ₀_lt fun α _ _ a ha F _ => hdecay₀ α a ha (glueStrat I F)
    · obtain ⟨R', hlt_all⟩ := glued_orderedContradiction Φ R iStar
        (fun i => hiStar_max i (Finset.mem_univ _)) I
        (fun i => by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; rfl) hI_agree
      have hJ_ne : Nonempty ({j : P // j ∉ I} ⊕ {j : P // j ∉ I}) := by
        obtain ⟨j, hj⟩ : ∃ j : P, j ∉ I := by
          by_contra hall; push Not at hall; exact hI_univ (Finset.eq_univ_iff_forall.mpr hall)
        exact ⟨Sum.inl ⟨j, hj⟩⟩
      obtain ⟨qMax, -, hqMax⟩ := Finset.exists_max_image Finset.univ
        (fun q => readingSeq (fun r => (R'.challenge r).fst q) R'.sign) Finset.univ_nonempty
      obtain ⟨ρ₁, hρ₁_nn, hρ₁_lt, hdecay₁⟩ := ih _ ((hlt_all qMax).trans_le (hle iStar))
        (Φ.glue I) R' (fun q => hqMax q (Finset.mem_univ q))
      exact hglue_lift ρ₁ hρ₁_nn hρ₁_lt fun α _ _ a ha F hF =>
        hdecay₁ α a ha (glueStrat I F) fun q x => by
          cases q with
          | inl j => exact hF j.val x
          | inr j => simpa only [glueStrat, Complex.norm_conj] using hF j.val x

/-- Tensorized exponential decay from an ordered contradiction ([BravermanMinzer2026]): if a
generalized XOR game `Φ` over `𝔽_p` on a nonempty player set `P` admits an ordered contradiction of
length `N`, then there exists `ρ ∈ [0, 1)` depending only on `Φ` such that
`‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α` for every finite index set `α`, nonzero character vector
`a : α → ZMod p`, and `1`-bounded `F`. -/
theorem exists_tensorBias_decay_of_orderedContradiction {p : ℕ} [Fact p.Prime] {N : ℕ}
    {P : Type u} [Fintype P] [DecidableEq P] [Nonempty P] {Q : P → Type v} [∀ i, Fintype (Q i)]
    (Φ : GeneralizedXORGame p P Q) (R : OrderedContradiction Φ N) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (α : Type*) [Fintype α] [DecidableEq α] (a : α → ZMod p),
        (∀ r : α, a r ≠ 0) →
        ∀ (F : ∀ i : P, (α → Q i) → ℂ), (∀ i x, ‖F i x‖ ≤ 1) →
          ‖Φ.tensorBias a F‖ ≤ ρ ^ Fintype.card α := by
  classical
  obtain ⟨iMax, -, hiMax⟩ := Finset.exists_max_image Finset.univ
    (fun i : P => readingSeq (fun r => (R.challenge r).fst i) R.sign) Finset.univ_nonempty
  exact exists_tensorBias_decay_of_orderedContradiction_aux _ Φ R
    (fun i => hiMax i (Finset.mem_univ i))

end ReadingSequences

end Cslib.PCP.GeneralizedXORGame
