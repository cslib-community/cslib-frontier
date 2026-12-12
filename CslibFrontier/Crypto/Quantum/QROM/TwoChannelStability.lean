/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.TwoChannel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two-Channel Compressed-Oracle Marginals, Stability, and Recording Lemmas

This module proves the exact two-channel QROM marginal equivalence, `QromRange`-free database
support-size invariants, iterative compressed-oracle stability bounds, and per-channel Recording
Lemmas on top of `CslibFrontier.Crypto.Quantum.QROM.TwoChannel` ([Zhandry2019]; [CMS2019];
[CFHL2021]).

## Main definitions

* No new public definitions; analyzes `Cslib.Crypto.QROM.TwoChannelQromAlg`,
  `Cslib.Crypto.QROM.stdTwoRun`, and `Cslib.Crypto.QROM.compTwoRun`.

## Main results

* `Cslib.Crypto.QROM.stdTwoRun_ofLp_eq`, `Cslib.Crypto.QROM.measureProb_stdTwoRun_eq_expect`,
  `Cslib.Crypto.QROM.measureProb_compTwoRun_adv_eq_expect`: exact amplitude formula and marginal
  equivalence between `compTwoRun` / `stdTwoRun` and uniform expectations over independent random
  oracles `(H₁, H₂)`.
* `Cslib.Crypto.QROM.compTwoRun_support_card_le`: per-channel database support-size invariant
  (requiring no `QromRange` witness).
* `Cslib.Crypto.QROM.norm_projTwoDB_compTwoRun_le`: iterative two-channel compressed-oracle
  stability bound.
* `Cslib.Crypto.QROM.norm_mismatch_chan1_decompBoth_le`,
  `Cslib.Crypto.QROM.norm_mismatch_chan2_decompBoth_le`: two-channel Recording Lemmas.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021
  (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

section TwoChannelStability

variable {ι₁ Y₁ ι₂ Y₂ W : Type*}
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype Y₁] [DecidableEq Y₁] [AddCommGroup Y₁]
variable [Fintype ι₂] [DecidableEq ι₂] [Fintype Y₂] [DecidableEq Y₂] [AddCommGroup Y₂]
variable [Fintype W]

omit [DecidableEq Y₁] [DecidableEq Y₂] [AddCommGroup Y₂] in
private theorem stdChan1_step_ofLp (c : ℂ)
    (U : TwoAdvState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (f : (ι₁ → Y₁) → (ι₂ → Y₂) → TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂)
    (ih : ∀ a', φ.ofLp (a', (D₁, D₂)) =
      if h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome) then
        c * (f (fun x => (D₁ x).get (h.1 x)) (fun z => (D₂ z).get (h.2 z))).ofLp a'
      else 0)
    (a : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W) :
    (liftTwoAdv U (stdChan1 φ)).ofLp (a, (D₁, D₂)) =
      if h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome) then
        c * (U (advOracleChan1 (fun x => (D₁ x).get (h.1 x))
          (f (fun x => (D₁ x).get (h.1 x)) (fun z => (D₂ z).get (h.2 z))))).ofLp a
      else 0 := by
  rw [liftTwoAdv_apply]
  by_cases h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome)
  · let H₁ : ι₁ → Y₁ := fun x => (D₁ x).get (h.1 x)
    let H₂ : ι₂ → Y₂ := fun z => (D₂ z).get (h.2 z)
    have hvec : (WithLp.toLp 2 fun a' => (stdChan1 φ).ofLp (a', (D₁, D₂))) =
        c • advOracleChan1 H₁ (f H₁ H₂) := by
      ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
      have hD₁ : D₁ x₁ = some (H₁ x₁) := (Option.some_get (h.1 x₁)).symm
      change (stdJointOracle (reindexIso chan1Equiv φ)).ofLp
          ((x₁, y₁, ((x₂, y₂, w), D₂)), D₁) = _
      rw [stdJointOracle_apply_some _ x₁ y₁ _ D₁ hD₁, reindexIso_apply]
      change φ.ofLp (((x₁, y₁ - H₁ x₁), (x₂, y₂), w), (D₁, D₂)) = _
      rw [ih]
      simp only [h, implies_true, and_self, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, advOracleChan1_apply, H₁, H₂]
    rw [hvec, map_smul]
    simp only [h, implies_true, and_self, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, H₁, H₂]
  · have hvec : (WithLp.toLp 2 fun a' => (stdChan1 φ).ofLp (a', (D₁, D₂))) = 0 := by
      ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
      change (stdJointOracle (reindexIso chan1Equiv φ)).ofLp
          ((x₁, y₁, ((x₂, y₂, w), D₂)), D₁) = 0
      cases hD₁ : D₁ x₁ with
      | none =>
        rw [stdJointOracle_apply_none _ x₁ y₁ _ D₁ hD₁, reindexIso_apply]
        change φ.ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂)) = 0
        rw [ih]
        simp only [h, ↓reduceDIte]
      | some v =>
        rw [stdJointOracle_apply_some _ x₁ y₁ _ D₁ hD₁, reindexIso_apply]
        change φ.ofLp (((x₁, y₁ - v), (x₂, y₂), w), (D₁, D₂)) = 0
        rw [ih]
        simp only [h, ↓reduceDIte]
    rw [hvec, map_zero]
    simp only [h, ↓reduceDIte, WithLp.ofLp_zero, Pi.zero_apply]

omit [DecidableEq Y₁] [AddCommGroup Y₁] [DecidableEq Y₂] in
private theorem stdChan2_step_ofLp (c : ℂ)
    (U : TwoAdvState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (f : (ι₁ → Y₁) → (ι₂ → Y₂) → TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂)
    (ih : ∀ a', φ.ofLp (a', (D₁, D₂)) =
      if h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome) then
        c * (f (fun x => (D₁ x).get (h.1 x)) (fun z => (D₂ z).get (h.2 z))).ofLp a'
      else 0)
    (a : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W) :
    (liftTwoAdv U (stdChan2 φ)).ofLp (a, (D₁, D₂)) =
      if h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome) then
        c * (U (advOracleChan2 (fun z => (D₂ z).get (h.2 z))
          (f (fun x => (D₁ x).get (h.1 x)) (fun z => (D₂ z).get (h.2 z))))).ofLp a
      else 0 := by
  let U' : TwoAdvState ι₂ Y₂ ι₁ Y₁ W →ₗᵢ[ℂ] TwoAdvState ι₂ Y₂ ι₁ Y₁ W :=
    (reindexIso swapAdvChans).toLinearIsometry.comp
      (U.comp (reindexIso swapAdvChans).symm.toLinearIsometry)
  have h1 := stdChan1_step_ofLp c U' (reindexIso swapChans φ)
    (fun H₂ H₁ => reindexIso swapAdvChans (f H₁ H₂)) D₂ D₁
    (fun ⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩ => by
      rw [reindexIso_apply]
      change φ.ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂)) = _
      rw [ih]
      by_cases h : (∀ z : ι₂, (D₂ z).isSome) ∧ (∀ x : ι₁, (D₁ x).isSome)
      · have h' : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome) := ⟨h.2, h.1⟩
        simp only [dite_eq_left_of_eq_true (eq_true h'),
          dite_eq_left_of_eq_true (eq_true h), reindexIso_apply]
        rfl
      · have h' : ¬ ((∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome)) :=
          fun ⟨h1', h2'⟩ => h ⟨h2', h1'⟩
        simp only [dite_eq_right_of_eq_false (eq_false h'),
          dite_eq_right_of_eq_false (eq_false h)])
    (swapAdvChans a)
  have hlhs : (liftTwoAdv U' (stdChan1 (reindexIso swapChans φ))).ofLp (swapAdvChans a, (D₂, D₁)) =
      (liftTwoAdv U (stdChan2 φ)).ofLp (a, (D₁, D₂)) := by
    rw [liftTwoAdv_apply, liftTwoAdv_apply]
    change (reindexIso swapAdvChans (U ((reindexIso swapAdvChans).symm _))).ofLp (swapAdvChans a) =
      _
    rw [reindexIso_apply, Equiv.symm_apply_apply]
    refine congrArg (fun v => (U v).ofLp a) ?_
    ext ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩, w'⟩
    rw [stdChan2_eq_swap]
    rfl
  rw [← hlhs, h1]
  by_cases h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome)
  · have hs : (∀ z : ι₂, (D₂ z).isSome) ∧ (∀ x : ι₁, (D₁ x).isSome) := ⟨h.2, h.1⟩
    rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true h)]
    change c * (reindexIso swapAdvChans (U ((reindexIso swapAdvChans).symm _))).ofLp
        (swapAdvChans a) = _
    rw [reindexIso_apply, Equiv.symm_apply_apply]
    refine congrArg (fun v => c * (U v).ofLp a) ?_
    ext ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩, w'⟩
    change (advOracleChan1 (fun z => (D₂ z).get (h.2 z))
        (reindexIso swapAdvChans _)).ofLp ((x₂', y₂'), (x₁', y₁'), w') = _
    rw [advOracleChan1_apply, reindexIso_apply, advOracleChan2_apply]
    rfl
  · have hs : ¬ ((∀ z : ι₂, (D₂ z).isSome) ∧ (∀ x : ι₁, (D₁ x).isSome)) :=
      fun ⟨h2', h1'⟩ => h ⟨h1', h2'⟩
    rw [dite_eq_right_of_eq_false (eq_false hs), dite_eq_right_of_eq_false (eq_false h)]

omit [DecidableEq Y₁] [DecidableEq Y₂] in
/-- Amplitude formula for `stdTwoRun A k` at basis state `(a, (D₁, D₂))`. -/
theorem stdTwoRun_ofLp_eq (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ)
    (a : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂) :
    (stdTwoRun A k).ofLp (a, (D₁, D₂)) =
      if h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome) then
        (((Real.sqrt ((Fintype.card Y₁ : ℝ) ^ Fintype.card ι₁))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ((Fintype.card Y₂ : ℝ) ^ Fintype.card ι₂))⁻¹ : ℝ) : ℂ) *
          (A.runAt (fun x => (D₁ x).get (h.1 x)) (fun z => (D₂ z).get (h.2 z)) k).ofLp a
      else 0 := by
  let c : ℂ :=
    (((Real.sqrt ((Fintype.card Y₁ : ℝ) ^ Fintype.card ι₁))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((Fintype.card Y₂ : ℝ) ^ Fintype.card ι₂))⁻¹ : ℝ) : ℂ)
  change (stdTwoRun A k).ofLp (a, (D₁, D₂)) =
    if h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome) then
      c * (A.runAt (fun x => (D₁ x).get (h.1 x)) (fun z => (D₂ z).get (h.2 z)) k).ofLp a
    else 0
  induction k generalizing a with
  | zero =>
    rw [stdTwoRun, liftTwoAdv_apply]
    by_cases h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome)
    · have hvec : (WithLp.toLp 2 fun a' => (uniformTwoKet A.init).ofLp (a', (D₁, D₂))) =
          c • A.init := by
        ext a'
        simp only [uniformTwoKet, h, implies_true, and_self, ↓reduceIte, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, c]
      rw [hvec, map_smul]
      simp only [h, implies_true, and_self, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, TwoChannelQromAlg.runAt]
    · have hvec : (WithLp.toLp 2 fun a' => (uniformTwoKet A.init).ofLp (a', (D₁, D₂))) = 0 := by
        ext a'
        simp only [uniformTwoKet, h, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
      rw [hvec, map_zero]
      simp only [h, ↓reduceDIte, WithLp.ofLp_zero, Pi.zero_apply]
  | succ k ih =>
    rw [stdTwoRun]
    cases hs : A.sched[k]? with
    | none =>
      simp only [TwoChannelQromAlg.runAt, hs]
      exact ih a
    | some b =>
      cases b
      · simp only [TwoChannelQromAlg.runAt, hs]
        exact stdChan1_step_ofLp c (A.unitary (k + 1)) (stdTwoRun A k)
          (fun H₁ H₂ => A.runAt H₁ H₂ k) D₁ D₂ ih a
      · simp only [TwoChannelQromAlg.runAt, hs]
        exact stdChan2_step_ofLp c (A.unitary (k + 1)) (stdTwoRun A k)
          (fun H₁ H₂ => A.runAt H₁ H₂ k) D₁ D₂ ih a

open Classical in
/-- **Exact Two-Channel Standard-QROM Marginal Identity**: Born probability in `stdTwoRun A k`
equals the uniform expectation over independent random oracles `(H₁, H₂)`. -/
theorem measureProb_stdTwoRun_eq_expect (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ)
    (E : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → (ι₁ → Y₁) → (ι₂ → Y₂) → Prop) :
    measureProb (stdTwoRun A k)
      (univ.filter fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) =>
        ∃ H₁ H₂, p.2 = (Option.some ∘ H₁, Option.some ∘ H₂) ∧ E p.1 H₁ H₂) =
      𝔼 H : (ι₁ → Y₁) × (ι₂ → Y₂),
        measureProb (A.runAt H.1 H.2 k) (univ.filter fun a => E a H.1 H.2) := by
  have hcard :
      (Fintype.card ((ι₁ → Y₁) × (ι₂ → Y₂)) : ℝ) =
        (Fintype.card Y₁ : ℝ) ^ Fintype.card ι₁ * (Fintype.card Y₂ : ℝ) ^ Fintype.card ι₂ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow]
  let emb : ((ι₁ → Y₁) × (ι₂ → Y₂)) → (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) :=
    fun H => (Option.some ∘ H.1, Option.some ∘ H.2)
  have hinj : Function.Injective emb := by
    rintro ⟨H₁, H₂⟩ ⟨H₁', H₂'⟩ h
    exact Prod.ext (funext fun x => Option.some.inj (congrFun (congrArg Prod.fst h) x))
      (funext fun z => Option.some.inj (congrFun (congrArg Prod.snd h) z))
  rw [measureProb, sum_filter,
    Fintype.sum_prod_type_right (f := fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => _),
    ← sum_filter_add_sum_filter_not univ (fun Ds => ∃ H, Ds = emb H)]
  have hzero :
      ∑ Ds ∈ univ.filter (fun Ds => ¬ ∃ H, Ds = emb H),
        ∑ a : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W,
          (if ∃ H₁ H₂, Ds = (Option.some ∘ H₁, Option.some ∘ H₂) ∧ E a H₁ H₂ then
            ‖(stdTwoRun A k).ofLp (a, Ds)‖ ^ 2 else 0) = 0 :=
    sum_eq_zero fun Ds hDs => sum_eq_zero fun a _ =>
      ite_eq_right_iff.mpr fun ⟨H₁, H₂, hEq, _⟩ => absurd ⟨(H₁, H₂), hEq⟩ (mem_filter.mp hDs).2
  have himg : univ.filter (fun Ds => ∃ H, Ds = emb H) = univ.image emb := by
    ext Ds
    simp only [mem_filter, mem_univ, true_and, mem_image, eq_comm]
  rw [hzero, add_zero, himg, sum_image (fun _ _ _ _ h => hinj h), Finset.expect_univ,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, mul_sum]
  refine sum_congr rfl fun ⟨H₁, H₂⟩ _ => ?_
  rw [measureProb, sum_filter, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hiff :
      (∃ H₁' H₂', emb (H₁, H₂) = (Option.some ∘ H₁', Option.some ∘ H₂') ∧ E a H₁' H₂') ↔
        E a H₁ H₂ :=
    ⟨fun ⟨H₁', H₂', hEq, hE⟩ => by
      rcases Prod.mk.inj (hinj hEq) with ⟨rfl, rfl⟩
      exact hE,
     fun hE => ⟨H₁, H₂, rfl, hE⟩⟩
  by_cases hE : E a H₁ H₂
  · simp only [hiff, hE, ↓reduceIte, emb, stdTwoRun_ofLp_eq]
    have hpos1 : (0 : ℝ) ≤ (Fintype.card Y₁ : ℝ) ^ Fintype.card ι₁ := by positivity
    have hpos2 : (0 : ℝ) ≤ (Fintype.card Y₂ : ℝ) ^ Fintype.card ι₂ := by positivity
    simp only [Function.comp_apply, Option.isSome_some, implies_true, and_self, ↓reduceDIte,
      Option.get_some, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hpos1, Real.sq_sqrt hpos2, hcard, mul_inv]
  · simp only [hiff, hE, ↓reduceIte, mul_zero]

open Classical in
/-- Marginal probability of any adversary-only event `P` in `compTwoRun A k` equals the exact
expected probability in the standard two-channel QROM. -/
theorem measureProb_compTwoRun_adv_eq_expect (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ)
    (P : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Prop) :
    measureProb (compTwoRun A k) (univ.filter fun p => P p.1) =
      𝔼 H : (ι₁ → Y₁) × (ι₂ → Y₂), measureProb (A.runAt H.1 H.2 k) (univ.filter P) := by
  have hstd_eq :
      measureProb (stdTwoRun A k) (univ.filter fun p => P p.1) =
        measureProb (stdTwoRun A k)
          (univ.filter fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) =>
            ∃ H₁ H₂, p.2 = (Option.some ∘ H₁, Option.some ∘ H₂) ∧ P p.1) := by
    rw [measureProb, measureProb, sum_filter, sum_filter]
    refine sum_congr rfl fun ⟨a, ⟨D₁, D₂⟩⟩ _ => ?_
    by_cases hfull : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome)
    · have hex : ∃ H₁ H₂, (D₁, D₂) = (Option.some ∘ H₁, Option.some ∘ H₂) :=
        ⟨fun x => (D₁ x).get (hfull.1 x), fun z => (D₂ z).get (hfull.2 z),
          Prod.ext (funext fun x => (Option.some_get (hfull.1 x)).symm)
            (funext fun z => (Option.some_get (hfull.2 z)).symm)⟩
      exact ite_congr (propext ⟨fun hP => let ⟨H₁, H₂, hE⟩ := hex; ⟨H₁, H₂, hE, hP⟩,
        fun ⟨_, _, _, hP⟩ => hP⟩) (fun _ => rfl) (fun _ => rfl)
    · have h0 : (stdTwoRun A k).ofLp (a, (D₁, D₂)) = 0 := by
        rw [stdTwoRun_ofLp_eq]
        simp only [hfull, ↓reduceDIte]
      simp only [h0, norm_zero, zero_pow two_ne_zero, ite_self]
  rw [← measureProb_stdTwoRun_eq_expect A k (fun a _ _ => P a), ← hstd_eq,
    ← norm_projOutcomes_sq, ← norm_projOutcomes_sq, stdTwoRun_eq_decompBoth_compTwoRun,
    decompBoth_comm_projAdv P (compTwoRun A k), LinearIsometryEquiv.norm_map]

private theorem card_dbSupport_update_gt {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    {D : OracleDB ι Y} {t : ℕ} (x : ι) (d : Option Y) (h : (dbSupport D).card > t + 1) :
    (dbSupport (Function.update D x d)).card > t := by
  have hle := card_dbSupport_update_le (Function.update D x d) x (D x)
  rw [Function.update_idem, Function.update_eq_self] at hle
  omega

/-- Two-channel support-size invariant: after `k` steps, channel-1 DB has size `≤ schedCountChan1`
and channel-2 DB has size `≤ schedCountChan2` (no `QromRange` witness required). -/
theorem compTwoRun_support_card_le (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ) :
    ∀ a D₁ D₂,
      ((dbSupport D₁).card > schedCountChan1 A.sched k ∨
        (dbSupport D₂).card > schedCountChan2 A.sched k) →
      (compTwoRun A k).ofLp (a, (D₁, D₂)) = 0 := by
  induction k with
  | zero =>
    intro a D₁ D₂ hbig
    rw [compTwoRun, liftTwoAdv_apply]
    have hnot : ¬ (D₁ = (fun _ => none) ∧ D₂ = (fun _ => none)) := fun ⟨h1, h2⟩ => by
      simp only [h1, h2, dbSupport_empty, card_empty, schedCountChan1_zero,
        schedCountChan2_zero] at hbig
      omega
    have hvec : (WithLp.toLp 2 fun a' => (emptyTwoKet A.init).ofLp (a', (D₁, D₂))) = 0 := by
      ext a'
      simp only [emptyTwoKet, hnot, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    rw [hvec, map_zero]
    rfl
  | succ k ih =>
    have hcnt := schedCount_succ_of_getElem? A.sched k
    rw [compTwoRun]
    cases hs : A.sched[k]? with
    | none =>
      rw [hs] at hcnt
      intro a D₁ D₂ hbig
      rw [hcnt.1, hcnt.2] at hbig
      exact ih a D₁ D₂ hbig
    | some b =>
      rw [hs] at hcnt
      intro a D₁ D₂ hbig
      cases b
      · rw [hcnt.1, hcnt.2] at hbig
        rw [liftTwoAdv_apply]
        have hvec : (WithLp.toLp 2 fun a' =>
            (compChan1 (compTwoRun A k)).ofLp (a', (D₁, D₂))) = 0 := by
          ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
          exact compJointOracle_ofLp_eq_zero_of_update
            (reindexIso chan1Equiv (compTwoRun A k)) x₁ y₁ ((x₂, y₂, w), D₂) D₁ fun d y' =>
              ih ((x₁, y'), (x₂, y₂), w) (Function.update D₁ x₁ d) D₂
                (hbig.imp (card_dbSupport_update_gt x₁ d) id)
        rw [hvec, map_zero]
        rfl
      · rw [hcnt.1, hcnt.2] at hbig
        rw [liftTwoAdv_apply]
        have hvec : (WithLp.toLp 2 fun a' =>
            (compChan2 (compTwoRun A k)).ofLp (a', (D₁, D₂))) = 0 := by
          ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
          exact compJointOracle_ofLp_eq_zero_of_update
            (reindexIso chan2Equiv (compTwoRun A k)) x₂ y₂ ((x₁, y₁, w), D₁) D₂ fun d y' =>
              ih ((x₁, y₁), (x₂, y'), w) D₁ (Function.update D₂ x₂ d)
                (hbig.imp id (card_dbSupport_update_gt x₂ d))
        rw [hvec, map_zero]
        rfl

private theorem compJointOracle_drop_extra_work {ιa Ya ιb Yb W' : Type*}
    [Fintype ιa] [DecidableEq ιa] [Fintype Ya] [DecidableEq Ya] [AddCommGroup Ya]
    [Fintype ιb] [DecidableEq ιb] [Fintype Yb] [Fintype W']
    (ξ : JointState ιa Ya ((ιb × Yb × W') × OracleDB ιb Yb))
    (xa : ιa) (ya : Ya) (xb : ιb) (yb : Yb) (w : W')
    (Da : OracleDB ιa Ya) (Db : OracleDB ιb Yb) :
    (compJointOracle ξ).ofLp ((xa, ya, ((xb, yb, w), Db)), Da) =
      (compJointOracle (WithLp.toLp 2 fun ((xa', ya', (xb', yb', w')), Da') =>
        ξ.ofLp ((xa', ya', ((xb', yb', w'), Db)), Da'))).ofLp ((xa, ya, (xb, yb, w)), Da) := by
  rw [compJointOracle_eq, compJointOracle_eq]
  simp_rw [decompAll_eq_decompList]
  rw [decompList_drop_extra_work]
  refine decompList_eq_of_eq_on_adv (W := ιb × Yb × W') (univ : Finset ιa).toList
    (fun Da' => ?_) Da
  cases hD : Da' xa with
  | none =>
    rw [stdJointOracle_apply_none _ xa ya _ Da' hD, stdJointOracle_apply_none _ xa ya _ Da' hD,
      decompList_drop_extra_work]
  | some h =>
    rw [stdJointOracle_apply_some _ xa ya _ Da' hD, stdJointOracle_apply_some _ xa ya _ Da' hD,
      decompList_drop_extra_work]

omit [DecidableEq Y₁] [AddCommGroup Y₁] [DecidableEq Y₂] [AddCommGroup Y₂] in
private theorem norm_projTwoDB_sq_eq
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad]
    (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    ‖projTwoDB Bad φ‖ ^ 2 =
      ∑ Ds : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂,
        if Bad Ds then ∑ a : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W, ‖φ.ofLp (a, Ds)‖ ^ 2 else 0 := by
  rw [projTwoDB, norm_projOutcomes_sq, measureProb, sum_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun Ds _ => ?_
  split_ifs <;> simp only [sum_const_zero]

omit [DecidableEq Y₂] [AddCommGroup Y₂] in
private theorem compChan1_transition_norm_le (R₁ : QromRange Y₁)
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad]
    (k₁ k₂ : ℕ) (B₁ : ℝ)
    (hstable₁ : ∀ (x : ι₁) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂),
      (dbSupport D₁).card ≤ k₁ → (dbSupport D₂).card ≤ k₂ →
      ∃ F : Finset Y₁, (F.card : ℝ) ≤ B₁ ∧
        ((∀ d : Option Y₁, (∀ y ∈ F, d ≠ some y) → ¬ Bad (Function.update D₁ x d, D₂)) ∨
         (∀ d : Option Y₁, (∀ y ∈ F, d ≠ some y) → Bad (Function.update D₁ x d, D₂))))
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (hnotBad : ∀ a D₁ D₂, Bad (D₁, D₂) → ψ.ofLp (a, (D₁, D₂)) = 0)
    (hcard : ∀ a D₁ D₂, (dbSupport D₁).card > k₁ ∨ (dbSupport D₂).card > k₂ →
      ψ.ofLp (a, (D₁, D₂)) = 0) :
    ‖projTwoDB Bad (compChan1 ψ)‖ ≤ Real.sqrt (6 * B₁ / (Fintype.card Y₁ : ℝ)) * ‖ψ‖ := by
  classical
  by_cases hι₁ : Nonempty ι₁
  · obtain ⟨x₀⟩ := hι₁
    obtain ⟨F₀, hF₀, _⟩ := hstable₁ x₀ (fun _ => none) (fun _ => none)
      (by simp only [dbSupport_empty, card_empty, Nat.zero_le])
      (by simp only [dbSupport_empty, card_empty, Nat.zero_le])
    have hB₁ : 0 ≤ B₁ := le_trans (Nat.cast_nonneg _) hF₀
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_projTwoDB_sq_eq,
      Fintype.sum_prod_type_right (f := fun Ds : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ => _)]
    conv_rhs =>
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right,
        Fintype.sum_prod_type_right (f := fun Ds : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ => _), mul_sum]
    refine sum_le_sum fun D₂ _ => ?_
    let sliceD₂ : JointState ι₁ Y₁ (ι₂ × Y₂ × W) :=
      WithLp.toLp 2 fun ((x₁, y₁, (x₂, y₂, w)), D₁) => ψ.ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂))
    have hcomp_slice x₁ y₁ x₂ y₂ w D₁ :
        (compChan1 ψ).ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂)) =
          (compJointOracle sliceD₂).ofLp ((x₁, y₁, (x₂, y₂, w)), D₁) :=
      compJointOracle_drop_extra_work (reindexIso chan1Equiv ψ) x₁ y₁ x₂ y₂ w D₁ D₂
    by_cases hD₂ : (dbSupport D₂).card > k₂
    · have hzero : sliceD₂ = 0 := by
        ext ⟨⟨x₁, y₁, ⟨x₂, y₂, w⟩⟩, D₁⟩
        exact hcard ((x₁, y₁), (x₂, y₂), w) D₁ D₂ (Or.inr hD₂)
      rw [sum_eq_zero fun D₁ _ => by
        split_ifs
        · exact sum_eq_zero fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩ _ => by
            simp [hcomp_slice, hzero]
        · rfl]
      positivity
    · push Not at hD₂
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (compJointOracle_transition_norm_le R₁
        (fun D₁ => Bad (D₁, D₂)) k₁ B₁ (fun x D₁ hD₁ => hstable₁ x D₁ D₂ hD₁ hD₂) sliceD₂
        (fun ⟨x₁, y₁, ⟨x₂, y₂, w⟩⟩ D₁ hB => hnotBad ((x₁, y₁), (x₂, y₂), w) D₁ D₂ hB)
        (fun ⟨x₁, y₁, ⟨x₂, y₂, w⟩⟩ D₁ hc => hcard ((x₁, y₁), (x₂, y₂), w) D₁ D₂ (Or.inl hc))) 2
      rw [mul_pow, Real.sq_sqrt (by positivity), projDB, norm_projOutcomes_sq, measureProb,
        sum_filter, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type_right (f := fun p : (ι₁ × Y₁ × (ι₂ × Y₂ × W)) × _ => _),
        Fintype.sum_prod_type_right (f := fun p : (ι₁ × Y₁ × (ι₂ × Y₂ × W)) × _ => _)] at hsq
      have hlhs : ∑ D₁, (if Bad (D₁, D₂) then ∑ a, ‖(compChan1 ψ).ofLp (a, (D₁, D₂))‖ ^ 2 else 0) =
          ∑ D₁, ∑ a, if Bad (D₁, D₂) then ‖(compJointOracle sliceD₂).ofLp (a, D₁)‖ ^ 2 else 0 :=
        sum_congr rfl fun D₁ _ => by
          split_ifs
          · exact Fintype.sum_equiv advChan1Equiv _ _ fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩ => by
              rw [hcomp_slice]
              rfl
          · simp only [sum_const_zero]
      have hrhs : ∑ D₁, ∑ a, ‖ψ.ofLp (a, (D₁, D₂))‖ ^ 2 =
          ∑ D₁, ∑ a, ‖sliceD₂.ofLp (a, D₁)‖ ^ 2 :=
        sum_congr rfl fun D₁ _ => Fintype.sum_equiv advChan1Equiv _ _ fun _ => rfl
      rw [hlhs, hrhs]
      exact hsq
  · have hzero : projTwoDB Bad (compChan1 ψ) = 0 := by
      ext ⟨⟨⟨x₁, _⟩, _, _⟩, _⟩
      exact (hι₁ ⟨x₁⟩).elim
    rw [hzero, norm_zero]
    positivity

omit [DecidableEq Y₁] [AddCommGroup Y₁] in
private theorem compChan2_transition_norm_le (R₂ : QromRange Y₂)
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad]
    (k₁ k₂ : ℕ) (B₂ : ℝ)
    (hstable₂ : ∀ (z : ι₂) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂),
      (dbSupport D₁).card ≤ k₁ → (dbSupport D₂).card ≤ k₂ →
      ∃ F : Finset Y₂, (F.card : ℝ) ≤ B₂ ∧
        ((∀ d : Option Y₂, (∀ y ∈ F, d ≠ some y) → ¬ Bad (D₁, Function.update D₂ z d)) ∨
         (∀ d : Option Y₂, (∀ y ∈ F, d ≠ some y) → Bad (D₁, Function.update D₂ z d))))
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (hnotBad : ∀ a D₁ D₂, Bad (D₁, D₂) → ψ.ofLp (a, (D₁, D₂)) = 0)
    (hcard : ∀ a D₁ D₂, (dbSupport D₁).card > k₁ ∨ (dbSupport D₂).card > k₂ →
      ψ.ofLp (a, (D₁, D₂)) = 0) :
    ‖projTwoDB Bad (compChan2 ψ)‖ ≤ Real.sqrt (6 * B₂ / (Fintype.card Y₂ : ℝ)) * ‖ψ‖ := by
  let Bad' : OracleDB ι₂ Y₂ × OracleDB ι₁ Y₁ → Prop := fun p => Bad (p.2, p.1)
  have hnorm_lhs :
      ‖projTwoDB Bad (compChan2 ψ)‖ = ‖projTwoDB Bad' (compChan1 (reindexIso swapChans ψ))‖ := by
    rw [compChan2_eq_swap, ← (reindexIso swapChans).norm_map]
    refine congrArg norm ?_
    ext ⟨⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩, ⟨D₂, D₁⟩⟩
    simp only [reindexIso_apply, projTwoDB, projOutcomes_apply, swapChans, Bad']
    rfl
  rw [hnorm_lhs, ← (reindexIso swapChans).norm_map ψ]
  exact compChan1_transition_norm_le R₂ Bad' k₂ k₁ B₂
    (fun z D₂ D₁ h2 h1 => hstable₂ z D₁ D₂ h1 h2) (reindexIso swapChans ψ)
    (fun ⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩ D₂ D₁ hB => hnotBad ((x₁, y₁), (x₂, y₂), w) D₁ D₂ hB)
    (fun ⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩ D₂ D₁ hc => hcard ((x₁, y₁), (x₂, y₂), w) D₁ D₂ hc.symm)

omit [DecidableEq Y₁] [AddCommGroup Y₁] [DecidableEq Y₂] [AddCommGroup Y₂] in
private theorem projTwoDB_liftTwoAdv
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad]
    (U : TwoAdvState ι₁ Y₁ ι₂ Y₂ W →ₗᵢ[ℂ] TwoAdvState ι₁ Y₁ ι₂ Y₂ W)
    (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
    projTwoDB Bad (liftTwoAdv U φ) = liftTwoAdv U (projTwoDB Bad φ) := by
  ext ⟨a, Ds⟩
  rw [projTwoDB, projOutcomes_apply, liftTwoAdv_apply, liftTwoAdv_apply]
  by_cases hBad : Bad Ds
  · simp only [hBad, ↓reduceIte]
    refine congrArg (fun v => (U v).ofLp a) ?_
    ext a'
    simp only [projOutcomes_apply, hBad, ↓reduceIte]
  · simp only [hBad, ↓reduceIte]
    have hvec : (WithLp.toLp 2 fun a' =>
        (projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => Bad p.2) φ).ofLp (a', Ds)) = 0 := by
      ext a'
      simp only [projOutcomes_apply, hBad, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    rw [hvec, map_zero]
    rfl

omit [DecidableEq Y₁] [AddCommGroup Y₁] [DecidableEq Y₂] [AddCommGroup Y₂] in
private theorem norm_projTwoDB_iso_step_le
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad]
    (O : TwoJointState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) {c : ℝ} (hc : 0 ≤ c)
    (htr : ‖projTwoDB Bad (O (projOutcomes (fun p => ¬ Bad p.2) φ))‖ ≤
      c * ‖projOutcomes (fun p => ¬ Bad p.2) φ‖) :
    ‖projTwoDB Bad (O φ)‖ ≤ ‖projTwoDB Bad φ‖ + c * ‖φ‖ := by
  have hadd : O φ = O (projTwoDB Bad φ) + O (projOutcomes (fun p => ¬ Bad p.2) φ) := by
    conv_lhs => rw [← projOutcomes_add_projOutcomes_not
      (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) => Bad p.2) φ]
    exact map_add ..
  rw [hadd, map_add]
  have ht1 : ‖projTwoDB Bad (O (projTwoDB Bad φ))‖ ≤ ‖projTwoDB Bad φ‖ :=
    (norm_projOutcomes_le _ _).trans_eq (O.norm_map _)
  have ht2 : ‖projTwoDB Bad (O (projOutcomes (fun p => ¬ Bad p.2) φ))‖ ≤ c * ‖φ‖ :=
    htr.trans (mul_le_mul_of_nonneg_left (norm_projOutcomes_le _ _) hc)
  exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

omit [DecidableEq ι₁] [Fintype Y₁] [AddCommGroup Y₁] [DecidableEq ι₂] [Fintype Y₂]
  [AddCommGroup Y₂] [Fintype W] in
private theorem projTwoDB_emptyTwoKet_eq_zero
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad]
    (hinit_notBad : ¬ Bad (fun _ => none, fun _ => none))
    (init : TwoAdvState ι₁ Y₁ ι₂ Y₂ W) :
    projTwoDB Bad (emptyTwoKet init) = 0 := by
  ext ⟨a, ⟨D₁, D₂⟩⟩
  rw [projTwoDB, projOutcomes_apply]
  by_cases hD : D₁ = (fun _ => none) ∧ D₂ = (fun _ => none)
  · rcases hD with ⟨rfl, rfl⟩
    simp only [hinit_notBad, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
  · simp only [emptyTwoKet, hD, ↓reduceIte, ite_self, WithLp.ofLp_zero, Pi.zero_apply]

/-- **Iterative Two-Channel Compressed-Oracle Stability Bound**: if `Bad` is false on the empty
databases and has uniform per-query stability budgets `B₁, B₂` on all reachable database sizes
`(≤ Q₁, ≤ Q₂)`, then `‖projTwoDB Bad (compTwoRun A k)‖` is bounded by
`(schedCountChan1 * √(6 * B₁ / |Y₁|) + schedCountChan2 * √(6 * B₂ / |Y₂|)) * ‖A.init‖`. -/
theorem norm_projTwoDB_compTwoRun_le (R₁ : QromRange Y₁) (R₂ : QromRange Y₂)
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad]
    (hinit_notBad : ¬ Bad (fun _ => none, fun _ => none))
    (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ) (B₁ B₂ : ℝ)
    (hstable₁ : ∀ (x : ι₁) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂),
      (dbSupport D₁).card ≤ schedCountChan1 A.sched k →
      (dbSupport D₂).card ≤ schedCountChan2 A.sched k →
      ∃ F : Finset Y₁, (F.card : ℝ) ≤ B₁ ∧
        ((∀ d : Option Y₁, (∀ y ∈ F, d ≠ some y) → ¬ Bad (Function.update D₁ x d, D₂)) ∨
         (∀ d : Option Y₁, (∀ y ∈ F, d ≠ some y) → Bad (Function.update D₁ x d, D₂))))
    (hstable₂ : ∀ (z : ι₂) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂),
      (dbSupport D₁).card ≤ schedCountChan1 A.sched k →
      (dbSupport D₂).card ≤ schedCountChan2 A.sched k →
      ∃ F : Finset Y₂, (F.card : ℝ) ≤ B₂ ∧
        ((∀ d : Option Y₂, (∀ y ∈ F, d ≠ some y) → ¬ Bad (D₁, Function.update D₂ z d)) ∨
         (∀ d : Option Y₂, (∀ y ∈ F, d ≠ some y) → Bad (D₁, Function.update D₂ z d)))) :
    ‖projTwoDB Bad (compTwoRun A k)‖ ≤
      ((schedCountChan1 A.sched k : ℝ) * Real.sqrt (6 * B₁ / (Fintype.card Y₁ : ℝ)) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * B₂ / (Fintype.card Y₂ : ℝ))) *
        ‖A.init‖ := by
  suffices hgen : ∀ m ≤ k, ‖projTwoDB Bad (compTwoRun A m)‖ ≤
      ((schedCountChan1 A.sched m : ℝ) * Real.sqrt (6 * B₁ / (Fintype.card Y₁ : ℝ)) +
        (schedCountChan2 A.sched m : ℝ) * Real.sqrt (6 * B₂ / (Fintype.card Y₂ : ℝ))) *
        ‖A.init‖ from hgen k le_rfl
  intro m hm
  induction m with
  | zero =>
    rw [compTwoRun, projTwoDB_liftTwoAdv, LinearIsometry.norm_map, schedCountChan1_zero,
      schedCountChan2_zero, projTwoDB_emptyTwoKet_eq_zero Bad hinit_notBad, norm_zero]
    norm_num
  | succ m ih =>
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have hmono1 : schedCountChan1 A.sched m ≤ schedCountChan1 A.sched k :=
      (List.take_prefix_take_left hm_le).sublist.count_le false
    have hmono2 : schedCountChan2 A.sched m ≤ schedCountChan2 A.sched k :=
      (List.take_prefix_take_left hm_le).sublist.count_le true
    have hcnt := schedCount_succ_of_getElem? A.sched m
    rw [compTwoRun]
    cases hs : A.sched[m]? with
    | none =>
      rw [hs] at hcnt
      rw [hcnt.1, hcnt.2]
      exact ih hm_le
    | some b =>
      rw [hs] at hcnt
      let φ := compTwoRun A m
      have hcard_good : ∀ a D₁ D₂, (dbSupport D₁).card > schedCountChan1 A.sched m ∨
          (dbSupport D₂).card > schedCountChan2 A.sched m →
          (projOutcomes (fun p => ¬ Bad p.2) φ).ofLp (a, (D₁, D₂)) = 0 := fun a D₁ D₂ hc => by
        simp only [projOutcomes_apply]
        split_ifs
        · rfl
        · exact compTwoRun_support_card_le A m a D₁ D₂ hc
      have hnb : ∀ a D₁ D₂, Bad (D₁, D₂) →
          (projOutcomes (fun p => ¬ Bad p.2) φ).ofLp (a, (D₁, D₂)) = 0 := fun a D₁ D₂ hB => by
        simp only [projOutcomes_apply, hB, not_true_eq_false, ↓reduceIte]
      cases b
      · rw [projTwoDB_liftTwoAdv, LinearIsometry.norm_map, hcnt.1, hcnt.2]
        have hstep := norm_projTwoDB_iso_step_le Bad compChan1 φ (Real.sqrt_nonneg _)
          (compChan1_transition_norm_le R₁ Bad _ _ B₁
            (fun x D₁ D₂ h1 h2 => hstable₁ x D₁ D₂ (h1.trans hmono1) (h2.trans hmono2)) _ hnb
            hcard_good)
        rw [norm_compTwoRun] at hstep
        have := ih hm_le
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      · rw [projTwoDB_liftTwoAdv, LinearIsometry.norm_map, hcnt.1, hcnt.2]
        have hstep := norm_projTwoDB_iso_step_le Bad compChan2 φ (Real.sqrt_nonneg _)
          (compChan2_transition_norm_le R₂ Bad _ _ B₂
            (fun z D₁ D₂ h1 h2 => hstable₂ z D₁ D₂ (h1.trans hmono1) (h2.trans hmono2)) _ hnb
            hcard_good)
        rw [norm_compTwoRun] at hstep
        have := ih hm_le
        rw [Nat.cast_add, Nat.cast_one]
        linarith

/-- Two-channel Recording Lemma on channel 1 (with optional active guard `active`). -/
theorem norm_mismatch_chan1_decompBoth_le
    (active : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Prop) [DecidablePred active]
    (slotOf : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → ι₁) (valOf : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Y₁)
    (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (hmatch : ∀ a D₁ D₂, active a → D₁ (slotOf a) ≠ some (valOf a) → φ.ofLp (a, (D₁, D₂)) = 0) :
    ‖projOutcomes
        (fun ⟨a, D₁, _⟩ => active a ∧ D₁ (slotOf a) ≠ some (valOf a))
        (decompBoth φ)‖ ≤
      Real.sqrt (2 / (Fintype.card Y₁ : ℝ)) * ‖φ‖ := by
  classical
  let φ' := projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => active p.1) φ
  have hproj_eq :
      projOutcomes (fun ⟨a, D₁, _⟩ => active a ∧ D₁ (slotOf a) ≠ some (valOf a)) (decompBoth φ) =
        projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) =>
          p.snd.fst (slotOf p.1) ≠ some (valOf p.1)) (decompBoth φ') := by
    rw [← decompBoth_comm_projAdv active φ]
    ext ⟨a, ⟨D₁, D₂⟩⟩
    simp only [projOutcomes_apply]
    split_ifs <;> tauto
  rw [hproj_eq, decompBoth, LinearIsometryEquiv.trans_apply, ← decompChan1_decompChan2_comm]
  let ψ := decompChan2 φ'
  have hmatch_ψ : ∀ a D₁ D₂, D₁ (slotOf a) ≠ some (valOf a) → ψ.ofLp (a, (D₁, D₂)) = 0 := by
    intro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩ D₁ D₂ hne
    change (decompAll (reindexIso chan2Equiv φ')).ofLp ((x₂, y₂, ((x₁, y₁, w), D₁)), D₂) = 0
    have h0 : (decompAll (0 : JointState ι₂ Y₂ ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁))).ofLp
        ((x₂, y₂, ((x₁, y₁, w), D₁)), D₂) = 0 := by
      rw [map_zero]
      rfl
    rw [← h0]
    refine decompAll_eq_of_eq_on_adv (fun D₂' => ?_) D₂
    change (if active ((x₁, y₁), (x₂, y₂), w) then
        φ.ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂')) else 0) = 0
    by_cases ha : active ((x₁, y₁), (x₂, y₂), w)
    · rw [ite_eq_left_iff.mpr fun hn => absurd ha hn]
      exact hmatch _ D₁ D₂' ha hne
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc ha]
  let slot1 : (ι₁ × Y₁ × ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂)) → ι₁ :=
    fun (x₁, y₁, ((x₂, y₂, w), _)) => slotOf ((x₁, y₁), (x₂, y₂), w)
  let val1 : (ι₁ × Y₁ × ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂)) → Y₁ :=
    fun (x₁, y₁, ((x₂, y₂, w), _)) => valOf ((x₁, y₁), (x₂, y₂), w)
  have hrec := norm_mismatch_decompAll_le slot1 val1 (reindexIso chan1Equiv ψ)
    (fun ⟨x₁, y₁, ⟨⟨x₂, y₂, w⟩, D₂⟩⟩ D₁ hne => hmatch_ψ ((x₁, y₁), (x₂, y₂), w) D₁ D₂ hne)
  have hnorm_lhs :
      ‖projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) =>
          p.snd.fst (slotOf p.1) ≠ some (valOf p.1)) (decompChan1 ψ)‖ =
        ‖projOutcomes (fun p : (ι₁ × Y₁ × ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂)) × OracleDB ι₁ Y₁ =>
          p.2 (slot1 p.1) ≠ some (val1 p.1)) (decompAll (reindexIso chan1Equiv ψ))‖ := by
    rw [← (reindexIso chan1Equiv).norm_map]
    refine congrArg norm ?_
    ext ⟨⟨x₁, y₁, ⟨⟨x₂, y₂, w⟩, D₂⟩⟩, D₁⟩
    simp only [reindexIso_apply, projOutcomes_apply, decompChan1, LinearIsometryEquiv.trans_apply]
    rfl
  rw [hnorm_lhs]
  refine hrec.trans ?_
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (norm_projOutcomes_le _ _) (Real.sqrt_nonneg _)

/-- Two-channel Recording Lemma on channel 2. -/
theorem norm_mismatch_chan2_decompBoth_le
    (slotOf : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → ι₂) (valOf : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Y₂)
    (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (hmatch : ∀ a D₁ D₂, D₂ (slotOf a) ≠ some (valOf a) → φ.ofLp (a, (D₁, D₂)) = 0) :
    ‖projOutcomes
        (fun ⟨a, _, D₂⟩ => D₂ (slotOf a) ≠ some (valOf a))
        (decompBoth φ)‖ ≤
      Real.sqrt (2 / (Fintype.card Y₂ : ℝ)) * ‖φ‖ := by
  classical
  have hswap_decomp :
      reindexIso swapChans (decompBoth φ) = decompBoth (reindexIso swapChans φ) := by
    have hinv (ξ : TwoJointState ι₁ Y₁ ι₂ Y₂ W) :
        reindexIso swapChans (reindexIso swapChans ξ) = ξ := by
      ext ⟨⟨⟨_, _⟩, ⟨_, _⟩, _⟩, ⟨_, _⟩⟩
      rfl
    rw [decompBoth, decompBoth, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      decompChan2_eq_swap, LinearIsometryEquiv.apply_symm_apply]
    have hmid : reindexIso swapChans (decompChan1 φ) = decompChan2 (reindexIso swapChans φ) := by
      rw [decompChan2_eq_swap, hinv]
      ext ⟨⟨⟨_, _⟩, ⟨_, _⟩, _⟩, ⟨_, _⟩⟩
      rfl
    rw [hmid, decompChan1_decompChan2_comm]
  have hnorm_lhs :
      ‖projOutcomes (fun ⟨a, _, D₂⟩ => D₂ (slotOf a) ≠ some (valOf a)) (decompBoth φ)‖ =
        ‖projOutcomes
            (fun ⟨a, D₂, _⟩ => True ∧ D₂ (slotOf (swapAdvChans.symm a)) ≠
              some (valOf (swapAdvChans.symm a)))
            (decompBoth (reindexIso swapChans φ))‖ := by
    rw [← (reindexIso swapChans).norm_map]
    refine congrArg norm ?_
    rw [← hswap_decomp]
    ext ⟨⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩, ⟨D₂, D₁⟩⟩
    simp only [reindexIso_apply, projOutcomes_apply, swapChans, swapAdvChans, true_and]
    rfl
  rw [hnorm_lhs, ← (reindexIso swapChans).norm_map φ]
  exact norm_mismatch_chan1_decompBoth_le (fun _ => True) (fun a => slotOf (swapAdvChans.symm a))
    (fun a => valOf (swapAdvChans.symm a)) (reindexIso swapChans φ)
    (fun ⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩ D₂ D₁ _ hne => hmatch ((x₁, y₁), (x₂, y₂), w) D₁ D₂ hne)

-- Concrete non-vacuous interleaved 2-query witness over `Y₁ = Y₂ = ZMod 8` (`|Y| = 8`):
-- `A` queries channel 1 (`false`) then channel 2 (`true`) from `|(((), 0), ((), 0), ())⟩`.
-- Exact adversary marginal for `y₁ = 0 ∧ y₂ = 0` is `1 / 64`; `Bad (D₁, D₂)` (`D₁ () = some 0`)
-- satisfies `0 < 1 / 16 ≤ ‖projTwoDB Bad (compTwoRun A 2)‖ ≤ √(6 / 8) < 1`.
private example :
    let Y := ZMod 8
    let a0 : TwoAdvReg Unit Y Unit Y Unit := (((), 0), ((), 0), ())
    let A : TwoChannelQromAlg Unit Y Unit Y Unit :=
      { sched := [false, true], init := ket a0, unitary := fun _ => LinearIsometry.id }
    let Bad : OracleDB Unit Y × OracleDB Unit Y → Prop := fun Ds => Ds.1 () = some 0
    measureProb (compTwoRun A 2) (univ.filter fun p => p.1 = a0) = 1 / 64 ∧
      (1 / 16 : ℝ) ≤ ‖projTwoDB Bad (compTwoRun A 2)‖ ∧
      ‖projTwoDB Bad (compTwoRun A 2)‖ ≤ Real.sqrt (6 / 8) ∧
      Real.sqrt (6 / 8) < 1 := by
  intro Y a0 A Bad
  have hrun (H₁ H₂ : Unit → Y) : A.runAt H₁ H₂ 2 = ket (((), H₁ ()), ((), H₂ ()), ()) := by
    ext ⟨⟨⟨⟩, y₁⟩, ⟨⟨⟩, y₂⟩, ⟨⟩⟩
    change (advOracleChan2 H₂ (advOracleChan1 H₁ (ket a0))).ofLp
      (((), y₁), ((), y₂), ()) = _
    simp only [advOracleChan2_apply, advOracleChan1_apply, ket_apply, a0, Prod.mk.injEq,
      true_and, and_true, sub_eq_zero]
  have hmarg : measureProb (compTwoRun A 2) (univ.filter fun p => p.1 = a0) = 1 / 64 := by
    have hm := measureProb_compTwoRun_adv_eq_expect A 2 (fun a => a = a0)
    have hfilt : (univ.filter fun p : TwoAdvReg Unit Y Unit Y Unit ×
        (OracleDB Unit Y × OracleDB Unit Y) => p.1 = a0) =
        @Finset.filter _ (fun p => p.1 = a0) (Classical.decPred _) univ := by
      ext p
      simp only [mem_filter, mem_univ, true_and]
    rw [hfilt, hm]
    have hpt (H : (Unit → Y) × (Unit → Y)) :
        measureProb (A.runAt H.1 H.2 2)
            (@Finset.filter _ (fun a => a = a0) (Classical.decPred _) univ) =
          if H.1 () = 0 ∧ H.2 () = 0 then (1 : ℝ) else 0 := by
      rw [hrun, measureProb, sum_filter, sum_eq_single a0
        (fun a _ ha => by simp only [ha, ↓reduceIte]) (fun h => absurd (mem_univ _) h)]
      simp only [↓reduceIte, ket_apply, a0, Prod.mk.injEq, true_and, and_true,
        eq_comm (a := (0 : Y))]
      split_ifs <;> norm_num
    simp_rw [hpt, Fintype.expect_eq_sum_div_card]
    have hsum : (∑ H : (Unit → Y) × (Unit → Y), if H.1 () = 0 ∧ H.2 () = 0 then (1 : ℝ) else 0) =
        1 := by
      rw [sum_eq_single (fun (_ : Unit) => (0 : Y), fun (_ : Unit) => (0 : Y))
        (fun ⟨H₁, H₂⟩ _ hne => ite_eq_right_iff.mpr fun ⟨h1, h2⟩ =>
          absurd (Prod.ext (funext fun () => h1) (funext fun () => h2)) hne)
        (fun h => absurd (mem_univ _) h)]
      simp only [and_self, ↓reduceIte]
    have hcard : (Fintype.card ((Unit → Y) × (Unit → Y)) : ℝ) = 64 := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_unique, pow_one, Y, ZMod.card]
      norm_num
    rw [hsum, hcard]
  have hlower : (1 / 16 : ℝ) ≤ ‖projTwoDB Bad (compTwoRun A 2)‖ := by
    let φ := projOutcomes (fun p : TwoAdvReg Unit Y Unit Y Unit × _ => p.1 = a0) (stdTwoRun A 2)
    have hφ_norm : ‖φ‖ = 1 / 8 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [norm_projOutcomes_sq, stdTwoRun_eq_decompBoth_compTwoRun, ← norm_projOutcomes_sq,
        decompBoth_comm_projAdv (fun a => a = a0), LinearIsometryEquiv.norm_map,
        norm_projOutcomes_sq, hmarg]
      norm_num
    have hmatch : ∀ a D₁ D₂, True → D₁ () ≠ some (0 : Y) → φ.ofLp (a, (D₁, D₂)) = 0 := by
      intro a D₁ D₂ _ hne
      simp only [φ, projOutcomes_apply]
      split_ifs with ha
      · subst ha
        rw [stdTwoRun_ofLp_eq]
        split_ifs with hfull
        · rw [hrun, ket_apply]
          have h0 : ¬ (a0 = (((), (D₁ ()).get (hfull.1 ())), ((), (D₂ ()).get (hfull.2 ())), ())) :=
            fun heq => hne (by
              have hy : (0 : Y) = (D₁ ()).get (hfull.1 ()) := congrArg (fun p => p.1.2) heq
              rw [hy, Option.some_get])
          simp only [h0, ↓reduceIte, mul_zero]
        · rfl
      · rfl
    have hrec := norm_mismatch_chan1_decompBoth_le (fun _ => True) (fun _ => ()) (fun _ => (0 : Y))
      φ hmatch
    have hdecomp_φ : decompBoth φ =
        projOutcomes (fun p : TwoAdvReg Unit Y Unit Y Unit × _ => p.1 = a0) (compTwoRun A 2) := by
      dsimp only [φ]
      rw [stdTwoRun_eq_decompBoth_compTwoRun, decompBoth_comm_projAdv (fun a => a = a0),
        decompBoth_involutive]
    have htri : ‖decompBoth φ‖ ≤ ‖projTwoDB Bad (decompBoth φ)‖ +
        ‖projOutcomes (fun p : TwoAdvReg Unit Y Unit Y Unit × _ => ¬ Bad p.2) (decompBoth φ)‖ := by
      conv_lhs => rw [← projOutcomes_add_projOutcomes_not
        (fun p : TwoAdvReg Unit Y Unit Y Unit × (OracleDB Unit Y × OracleDB Unit Y) => Bad p.2)
        (decompBoth φ)]
      exact norm_add_le _ _
    have hrec_eq :
        projOutcomes (fun p : TwoAdvReg Unit Y Unit Y Unit × _ => ¬ Bad p.2) (decompBoth φ) =
          projOutcomes (fun ⟨_, D₁, _⟩ => True ∧ D₁ () ≠ some (0 : Y)) (decompBoth φ) := by
      ext ⟨a, ⟨D₁, D₂⟩⟩
      simp only [projOutcomes_apply, Bad, true_and]
    have hsub : ‖projTwoDB Bad (decompBoth φ)‖ ≤ ‖projTwoDB Bad (compTwoRun A 2)‖ := by
      rw [hdecomp_φ]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [projTwoDB, norm_projOutcomes_sq, norm_projOutcomes_sq, measureProb, measureProb]
      refine sum_le_sum fun p _ => ?_
      simp only [projOutcomes_apply]
      split_ifs <;> simp only [norm_zero, zero_pow two_ne_zero, le_refl, sq_nonneg]
    rw [LinearIsometryEquiv.norm_map, hφ_norm, hrec_eq] at htri
    have hcardY : (Fintype.card Y : ℝ) = 8 := by simp [Y, ZMod.card]
    rw [hcardY, hφ_norm, show (2 : ℝ) / 8 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hrec
    linarith
  have hupper : ‖projTwoDB Bad (compTwoRun A 2)‖ ≤ Real.sqrt (6 / 8) := by
    have hst := norm_projTwoDB_compTwoRun_le (zModQromRange 8) (zModQromRange 8)
      Bad (by simp [Bad]) A 2 1 0
      (fun _ _ _ _ _ => ⟨{0}, by simp, Or.inl fun d hd => by
        simp only [Bad, Function.update_self]
        exact hd 0 (mem_singleton_self 0)⟩)
      (fun _ D₁ _ _ _ => ⟨∅, by simp, if hB : D₁ () = some 0 then
        Or.inr fun _ _ => hB else Or.inl fun _ _ => hB⟩)
    have hcardY : (Fintype.card Y : ℝ) = 8 := by simp [Y, ZMod.card]
    have hc1 : schedCountChan1 A.sched 2 = 1 := rfl
    have hc2 : schedCountChan2 A.sched 2 = 1 := rfl
    rw [hc1, hc2, hcardY, norm_ket] at hst
    simpa only [Nat.cast_one, one_mul, mul_one, mul_zero, zero_div, Real.sqrt_zero,
      add_zero] using hst
  exact ⟨hmarg, hlower, hupper, by rw [Real.sqrt_lt' one_pos]; norm_num⟩

end TwoChannelStability

end Cslib.Crypto.QROM
