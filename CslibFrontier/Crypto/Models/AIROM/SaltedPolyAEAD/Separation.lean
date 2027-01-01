/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Defs
public import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
public import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted vs. Unsalted Separation and Non-Vacuity for `SaltedPolyAEAD`

This module proves that salting is necessary against large preprocessing advice for
`SaltedPolyAEAD`, constructing zero-RO-query table-lookup adversaries (encoded via
`Cslib.BitString.fintypeEncodingOfCardLe`) that break both `INT-CTXT` (`q = 2`) and `IND$-CPA`
(`q = 1`) of the unsalted (`Salt = Unit`) scheme whenever `|Msg -> Tag| <= 2 ^ S`.

It also proves a concrete non-binary separation witness using the `2 / 37`-almost-Delta-universal
polynomial hash family `polyAEADAxuHash k (ad, c) = k * coeffPolyHash k ![ad, c]` over `ZMod 37`
with `K = Msg = HK = Tag = AD = ZMod 37`, `N = Bool`, `S = 193`, `T = 1`, and
`Salt = BitString 24` (`>= 1 / 2` unsalted vs `< 1 / 4` salted for both `INT-CTXT` and
`IND$-CPA`), together with closed `private example` `T = 1` non-vacuity witnesses for the concrete
and asymptotic theorems.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPolyAEAD.unsaltedPolyAEADIntCtxtAdversary`: zero-RO-query two-query
  preprocessing `INT-CTXT` adversary against the unsalted (`Salt = Unit`) scheme.
* `Cslib.Crypto.AIROM.SaltedPolyAEAD.unsaltedPolyAEADCpaAdversary`: zero-RO-query one-query
  preprocessing `IND$-CPA` adversary against the unsalted (`Salt = Unit`) scheme.
* `Cslib.Crypto.AIROM.SaltedPolyAEAD.polyAEADAxuHash`: concrete `2 / 37`-almost-Delta-universal
  polynomial hash family over `ZMod 37`.

## Main results

* `Cslib.Crypto.AIROM.SaltedPolyAEAD.succProbability_unsaltedPolyAEAD_intCtxt_ge`: unsalted
  `INT-CTXT` table-lookup break.
* `Cslib.Crypto.AIROM.SaltedPolyAEAD.advantage_unsaltedPolyAEAD_indCpa_ge`: unsalted `IND$-CPA`
  table-lookup break.
* `Cslib.Crypto.AIROM.SaltedPolyAEAD.isDeltaUniversalHash_polyAEADAxuHash`: `polyAEADAxuHash` is
  `2 / 37`-almost-Delta-universal.
* `Cslib.Crypto.AIROM.SaltedPolyAEAD.salted_vs_unsalted_polyAEAD_separation`: concrete `ZMod 37`
  salted-vs-unsalted separation witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted at `T = 1`).
-/

namespace Cslib.Crypto.AIROM.SaltedPolyAEAD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Unsalted Fixed-Advice Table-Lookup Adversaries -/

private noncomputable def unsaltedTable {K N AD Msg HK Tag : Type}
    [AddCommGroup Msg] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag) (iv0 : N) (ad0 : AD) (delta : Msg)
    (H : PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag) : Msg → Tag :=
  open scoped Classical in
  fun c =>
    Function.extend
      (fun k : K => (H ((), k, (.pad, iv0))).pad)
      (fun k =>
        hash (H ((), k, (.authKey, iv0))).authKey (ad0, c + delta) +
          (H ((), k, (.tagMask, iv0))).tagMask)
      (fun _ => 0) c

/-- Zero-RO-query, two-query (`enc`, then `dec`) preprocessing adversary against the unsalted
(`Salt = Unit`) `SaltedPolyAEAD` scheme, encoding its lookup table via
`BitString.fintypeEncodingOfCardLe`. -/
public noncomputable def unsaltedPolyAEADIntCtxtAdversary
    {K N AD Msg HK Tag : Type} {S : ℕ}
    [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [AddCommGroup Msg] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag) (iv0 : N) (ad0 : AD) (delta : Msg)
    (hS : Fintype.card (Msg → Tag) ≤ 2 ^ S) :
    PolyAEADAdversary Unit K N AD Msg HK Tag Bool S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (Msg → Tag) hS (unsaltedTable hash iv0 ad0 delta H)
  online σ c :=
    match c.2 with
    | none => pure (.inl (.enc iv0 ad0 0 false))
    | some (b, r) =>
      if b then pure (.inr (r.elim (fun _ => false) Option.isSome))
      else r.elim
        (fun o => o.elim (pure (.inr false)) fun ct =>
          pure (.inl (.dec
            ⟨iv0, ad0, ct.body + delta,
              Function.invFun (BitString.fintypeEncodingOfCardLe (Msg → Tag) hS) σ ct.body⟩
            true)))
        (fun _ => pure (.inr false))

/-- `unsaltedPolyAEADIntCtxtAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedPolyAEADIntCtxtAdversary_isQueryBounded
    {K N AD Msg HK Tag : Type} {S : ℕ}
    [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [AddCommGroup Msg] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag) (iv0 : N) (ad0 : AD) (delta : Msg)
    (hS : Fintype.card (Msg → Tag) ≤ 2 ^ S) :
    (unsaltedPolyAEADIntCtxtAdversary (K := K) hash iv0 ad0 delta hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedPolyAEADIntCtxtAdversary]
    cases c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      rcases p with ⟨b, r⟩
      cases b with
      | false =>
        cases r with
        | inl o =>
          cases o
          · exact OracleComp.IsCostBounded.pure _ 0
          · exact OracleComp.IsCostBounded.pure _ 0
        | inr _ => exact OracleComp.IsCostBounded.pure _ 0
      | true =>
        cases r
        · exact OracleComp.IsCostBounded.pure _ 0
        · exact OracleComp.IsCostBounded.pure _ 0

/-- Zero-RO-query, one-query (`enc`) preprocessing `IND$-CPA` adversary against the unsalted
(`Salt = Unit`) `SaltedPolyAEAD` scheme. -/
public noncomputable def unsaltedPolyAEADCpaAdversary
    {K N AD Msg HK Tag : Type} {S : ℕ}
    [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [AddCommGroup Msg] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag) (iv0 : N) (ad0 : AD)
    (hS : Fintype.card (Msg → Tag) ≤ 2 ^ S) :
    PolyAEADCpaAdversary Unit K N AD Msg HK Tag Bool S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (Msg → Tag) hS (unsaltedTable hash iv0 ad0 0 H)
  online σ c := match c.2 with
    | none => pure (.inl (iv0, ad0, 0, false))
    | some (false, some ct) =>
      open scoped Classical in
      pure (.inr (decide
        (ct.tag = Function.invFun (BitString.fintypeEncodingOfCardLe (Msg → Tag) hS) σ ct.body)))
    | _ => pure (.inr false)

/-- `unsaltedPolyAEADCpaAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedPolyAEADCpaAdversary_isQueryBounded
    {K N AD Msg HK Tag : Type} {S : ℕ}
    [Fintype Msg] [DecidableEq Msg] [Fintype Tag] [AddCommGroup Msg] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag) (iv0 : N) (ad0 : AD)
    (hS : Fintype.card (Msg → Tag) ≤ 2 ^ S) :
    (unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedPolyAEADCpaAdversary]
    cases c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      rcases p with ⟨b, o⟩
      cases b
      · cases o
        · exact OracleComp.IsCostBounded.pure _ 0
        · exact OracleComp.IsCostBounded.pure _ 0
      · cases o
        · exact OracleComp.IsCostBounded.pure _ 0
        · exact OracleComp.IsCostBounded.pure _ 0

private theorem unsalted_avg_table_hit_ge
    {K N AD Msg HK Tag : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] [AddCommGroup Tag]
    [Fintype (PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag)]
    (hash : HK → AD × Msg → Tag) (iv0 : N) (ad0 : AD) (delta : Msg) :
    ((Fintype.card Msg : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Msg : ℝ)) ^ Fintype.card K) ≤
      ∑ H : PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag,
        (uniformOracle (PolyAEADDomain Unit K N) (PolyAEADOut Msg HK Tag) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            if hash (H ((), k, (.authKey, iv0))).authKey
                  (ad0, (H ((), k, (.pad, iv0))).pad + delta) +
                (H ((), k, (.tagMask, iv0))).tagMask =
                unsaltedTable hash iv0 ad0 delta H (H ((), k, (.pad, iv0))).pad
            then (1 : ℝ) else 0) := by
  classical
  have hexp : ∑ H : PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag,
      (uniformOracle (PolyAEADDomain Unit K N) (PolyAEADOut Msg HK Tag) H).toReal *
        ((Finset.univ.image fun k : K => (H ((), k, (.pad, iv0))).pad).card : ℝ) =
      (Fintype.card Msg : ℝ) * (1 - (1 - 1 / (Fintype.card Msg : ℝ)) ^ Fintype.card K) := by
    let ePad : (PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag) ≃
        (K → Msg) ×
          ((K → HK × Tag) ×
            ({q : PolyAEADDomain Unit K N // q.2.2 ≠ (.pad, iv0)} → PolyAEADOut Msg HK Tag)) :=
      { toFun := fun H =>
          (fun k => (H ((), k, (.pad, iv0))).pad,
           (fun k => ((H ((), k, (.pad, iv0))).authKey, (H ((), k, (.pad, iv0))).tagMask),
            fun q => H q.val))
        invFun := fun ⟨fP, fKT, fRest⟩ q =>
          if h : q.2.2 = (.pad, iv0) then
            let ⟨rk, t⟩ := fKT q.2.1
            ⟨fP q.2.1, rk, t⟩
          else fRest ⟨q, h⟩
        left_inv := fun H => funext fun ⟨u, k, ri⟩ => by
          cases u
          by_cases h : ri = (.pad, iv0)
          · subst h
            cases hH : H ((), k, (.pad, iv0))
            simp [hH]
          · simp [h]
        right_inv := fun ⟨fP, fKT, fRest⟩ => by
          refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) (funext fun q => ?_))
          · simp
          · cases fKT k
            simp
          · simp [q.property] }
    let Drop := (K → HK × Tag) ×
      ({q : PolyAEADDomain Unit K N // q.2.2 ≠ (.pad, iv0)} → PolyAEADOut Msg HK Tag)
    have hcard : (Fintype.card (PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag) : ℝ) =
        (Fintype.card (K → Msg) : ℝ) * (Fintype.card Drop : ℝ) := by
      exact_mod_cast (Fintype.card_congr ePad).trans (Fintype.card_prod (K → Msg) Drop)
    have hdrop : (Fintype.card Drop : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← ePad.symm.sum_comp, Fintype.sum_prod_type]
    have hsum : ∑ fP : K → Msg, ∑ d : Drop,
        (uniformOracle (PolyAEADDomain Unit K N) (PolyAEADOut Msg HK Tag)
          (ePad.symm (fP, d))).toReal *
          ((Finset.univ.image fun k : K => (ePad.symm (fP, d) ((), k, (.pad, iv0))).pad).card :
            ℝ) =
        ∑ fP : K → Msg, (uniformOracle K Msg fP).toReal *
          ((Finset.univ.image fun k : K => fP k).card : ℝ) := by
      refine Finset.sum_congr rfl fun fP _ => ?_
      simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
        ePad, Equiv.coe_fn_symm_mk, ↓reduceDIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc]
      congr 1
      have hsub : (Fintype.card Drop : ℝ) *
          ((Fintype.card (K → Msg) : ℝ) * (Fintype.card Drop : ℝ))⁻¹ =
          (Fintype.card (K → Msg) : ℝ)⁻¹ := by
        field_simp [hdrop]
      refine (congrArg (fun x : ℝ => (Fintype.card Drop : ℝ) * x⁻¹) ?_).trans hsub
      convert hcard
    rw [hsum]
    simpa using expected_image_card_uniformOracle (R := Msg) (Function.Embedding.refl K)
  let hit (H : PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag) (k : K) : ℝ :=
    if hash (H ((), k, (.authKey, iv0))).authKey
          (ad0, (H ((), k, (.pad, iv0))).pad + delta) +
        (H ((), k, (.tagMask, iv0))).tagMask =
        unsaltedTable hash iv0 ad0 delta H (H ((), k, (.pad, iv0))).pad
    then (1 : ℝ) else 0
  change _ ≤ ∑ H,
    (uniformOracle (PolyAEADDomain Unit K N) (PolyAEADOut Msg HK Tag) H).toReal *
      ((Fintype.card K : ℝ)⁻¹ * ∑ k : K, hit H k)
  rw [show ((Fintype.card Msg : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Msg : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H,
        (uniformOracle (PolyAEADDomain Unit K N) (PolyAEADOut Msg HK Tag) H).toReal *
          ((Finset.univ.image fun k : K => (H ((), k, (.pad, iv0))).pad).card : ℝ) by
        rw [hexp]
        ring]
  rw [show (∑ H : PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag,
      (uniformOracle (PolyAEADDomain Unit K N) (PolyAEADOut Msg HK Tag) H).toReal *
        ((Fintype.card K : ℝ)⁻¹ * ∑ k : K, hit H k)) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H,
        (uniformOracle (PolyAEADDomain Unit K N) (PolyAEADOut Msg HK Tag) H).toReal *
          ∑ k : K, hit H k by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    mul_le_mul_of_nonneg_left
      (image_card_le_sum_extend
        (fun k : K => (H ((), k, (.pad, iv0))).pad)
        (fun k c =>
          hash (H ((), k, (.authKey, iv0))).authKey (ad0, c + delta) +
            (H ((), k, (.tagMask, iv0))).tagMask)
        (fun _ => 0))
      ENNReal.toReal_nonneg) (by positivity)

/-- **Unsalted `SaltedPolyAEAD` Fixed-Advice Break (`INT-CTXT`).** -/
public theorem succProbability_unsaltedPolyAEAD_intCtxt_ge
    {K N AD Msg HK Tag : Type} {S : ℕ}
    [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [DecidableEq Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag) (iv0 : N) (ad0 : AD) {delta : Msg} (hdelta : delta ≠ 0)
    (hS : Fintype.card (Msg → Tag) ≤ 2 ^ S) :
    ((Fintype.card Msg : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Msg : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (polyAEADIntCtxtGame (Salt := Unit) hash 2
        (unsaltedPolyAEADIntCtxtAdversary (K := K) hash iv0 ad0 delta hS)) : ℝ) := by
  classical
  let d : DecidableEq (PolyAEADDomain Unit K N) := inferInstance
  let : Fintype (PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag) := Pi.instFintype
  have hwin (H : PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag) :
      Pr[(polyAEADIntCtxtExp hash 2
        ((unsaltedPolyAEADIntCtxtAdversary (K := K) hash iv0 ad0 delta hS).online
          ((unsaltedPolyAEADIntCtxtAdversary (K := K) hash iv0 ad0 delta hS).preprocess H))).run
        fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if hash (H ((), k, (.authKey, iv0))).authKey
                (ad0, (H ((), k, (.pad, iv0))).pad + delta) +
              (H ((), k, (.tagMask, iv0))).tagMask =
              unsaltedTable hash iv0 ad0 delta H (H ((), k, (.pad, iv0))).pad
          then (1 : ℝ) else 0 := by
    unfold polyAEADIntCtxtExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
      inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hbody_ne : (H ((), k, (.pad, iv0))).pad + delta ≠ (H ((), k, (.pad, iv0))).pad :=
      fun h => hdelta (by simpa using congrArg (· - (H ((), k, (.pad, iv0))).pad) h)
    have hinv := Function.leftInverse_invFun
      (BitString.fintypeEncodingOfCardLe (Msg → Tag) hS).injective
      (unsaltedTable hash iv0 ad0 delta H)
    rw [polyAEADIntCtxtLoop]
    simp only [unsaltedPolyAEADIntCtxtAdversary, run_bind, run_query, pure_bind, List.map_nil,
      List.not_mem_nil, ↓reduceIte, zero_add]
    rw [polyAEADIntCtxtLoop]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.elim_some, Sum.elim_inl, run_bind, run_query,
      pure_bind, hinv, List.mem_singleton, PolyAEADCiphertext.mk.injEq, hbody_ne, false_and,
      and_false, not_false_eq_true, true_and, Bool.false_or]
    rw [polyAEADIntCtxtLoop]
    simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply]
    by_cases heq : hash (H ((), k, (.authKey, iv0))).authKey
          (ad0, (H ((), k, (.pad, iv0))).pad + delta) +
        (H ((), k, (.tagMask, iv0))).tagMask =
        unsaltedTable hash iv0 ad0 delta H (H ((), k, (.pad, iv0))).pad
    · simp only [heq.symm, decide_true, ↓reduceIte, ENNReal.toReal_one]
    · simp only [heq, Ne.symm heq, decide_false, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero]
  rw [Game.coe_succProbability, polyAEADIntCtxtGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal]
  simp_rw [hwin]
  exact unsalted_avg_table_hit_ge hash iv0 ad0 delta

private theorem unsaltedCpa_real_prob
    {K N AD Msg HK Tag : Type} {S : ℕ}
    [Fintype K] [Nonempty K]
    [Fintype Msg] [DecidableEq Msg] [AddCommGroup Msg]
    [Fintype Tag] [DecidableEq Tag] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag) (iv0 : N) (ad0 : AD)
    (hS : Fintype.card (Msg → Tag) ≤ 2 ^ S)
    (H : PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag) :
    Pr[(polyAEADCpaRealExp hash 1
      ((unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS).online
        ((unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS).preprocess H))).run
      fun x => pure (H x)] =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        if hash (H ((), k, (.authKey, iv0))).authKey
              (ad0, (H ((), k, (.pad, iv0))).pad + 0) +
            (H ((), k, (.tagMask, iv0))).tagMask =
            unsaltedTable hash iv0 ad0 0 H (H ((), k, (.pad, iv0))).pad
        then (1 : ℝ) else 0 := by
  classical
  unfold polyAEADCpaRealExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
    inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [polyAEADCpaRealLoop]
  simp only [unsaltedPolyAEADCpaAdversary, run_bind, run_query, pure_bind, List.not_mem_nil,
    ↓reduceIte, zero_add]
  have hinv := Function.leftInverse_invFun
    (BitString.fintypeEncodingOfCardLe (Msg → Tag) hS).injective
    (unsaltedTable hash iv0 ad0 0 H)
  rw [polyAEADCpaRealLoop]
  simp only [pure_bind, run_pure, ProbComp.eval_pure, PMF.pure_apply, hinv, add_zero]
  by_cases heq : hash (H ((), k, (.authKey, iv0))).authKey (ad0, (H ((), k, (.pad, iv0))).pad) +
      (H ((), k, (.tagMask, iv0))).tagMask =
      unsaltedTable hash iv0 ad0 0 H (H ((), k, (.pad, iv0))).pad
  · simp only [heq, decide_true, ↓reduceIte, ENNReal.toReal_one]
  · simp only [heq, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]

private theorem unsaltedCpa_ideal_prob
    {K N AD Msg HK Tag : Type} {S : ℕ}
    [Fintype Msg] [Nonempty Msg] [DecidableEq Msg] [AddCommGroup Msg]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag) (iv0 : N) (ad0 : AD)
    (hS : Fintype.card (Msg → Tag) ≤ 2 ^ S)
    (H : PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag) :
    Pr[(polyAEADCpaIdealExp 1
      ((unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS).online
        ((unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS).preprocess H))).run
      fun x => pure (H x)] = 1 / (Fintype.card Tag : ℝ) := by
  classical
  have hM : (Fintype.card Msg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT : (Fintype.card Tag : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv := Function.leftInverse_invFun
    (BitString.fintypeEncodingOfCardLe (Msg → Tag) hS).injective
    (unsaltedTable hash iv0 ad0 0 H)
  unfold polyAEADCpaIdealExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
    inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  rw [polyAEADCpaIdealLoop]
  simp only [unsaltedPolyAEADCpaAdversary, run_bind, pure_bind, run_sample, List.not_mem_nil,
    ↓reduceIte, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
  have hinner (c : Msg) :
      (∑ t : Tag,
        Pr[(polyAEADCpaIdealLoop () ((unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS).online
          ((unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS).preprocess H)) 0 [iv0]
          (some (false, some ⟨iv0, ad0, c, t⟩))).run fun x => pure (H x)]) = 1 := by
    rw [Finset.sum_eq_single (unsaltedTable hash iv0 ad0 0 H c)]
    · simp [polyAEADCpaIdealLoop, unsaltedPolyAEADCpaAdversary, hinv]
    · intro t _ hne
      simp [polyAEADCpaIdealLoop, unsaltedPolyAEADCpaAdversary, hinv, decide_eq_false hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [unsaltedPolyAEADCpaAdversary] at hinner
  rw [Finset.sum_congr rfl fun c _ => congrArg (· / (Fintype.card Tag : ℝ)) (hinner c),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hM, hT]

/-- **Unsalted `SaltedPolyAEAD` Fixed-Advice Break (`IND$-CPA`).** -/
public theorem advantage_unsaltedPolyAEAD_indCpa_ge
    {K N AD Msg HK Tag : Type} {S : ℕ}
    [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [DecidableEq Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag) (iv0 : N) (ad0 : AD)
    (hS : Fintype.card (Msg → Tag) ≤ 2 ^ S) :
    ((Fintype.card Msg : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Msg : ℝ)) ^ Fintype.card K) -
      1 / (Fintype.card Tag : ℝ) ≤
      (Game.advantage
        (polyAEADCpaRealGame (Salt := Unit) hash 1
          (unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS))
        (polyAEADCpaIdealGame (Salt := Unit) 1
          (unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS)) : ℝ) := by
  classical
  let dr : DecidableEq (PolyAEADDomain Unit K N) := inferInstance
  let : Fintype (PolyAEADDomain Unit K N → PolyAEADOut Msg HK Tag) := Pi.instFintype
  have hre : (Game.succProbability (polyAEADCpaRealGame (Salt := Unit) hash 1
      (unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS)) : ℝ) =
      ∑ H, (uniformOracle (PolyAEADDomain Unit K N) (PolyAEADOut Msg HK Tag) H).toReal *
        ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if hash (H ((), k, (.authKey, iv0))).authKey
                (ad0, (H ((), k, (.pad, iv0))).pad + 0) +
              (H ((), k, (.tagMask, iv0))).tagMask =
              unsaltedTable hash iv0 ad0 0 H (H ((), k, (.pad, iv0))).pad
          then (1 : ℝ) else 0) := by
    rw [polyAEADCpaRealGame, airomGame_congr_decEq _ dr, airomGame, Game.coe_succProbability,
      Probability.PMF.bind_apply_toReal]
    exact Finset.sum_congr rfl fun H _ =>
      congrArg (_ * ·) (unsaltedCpa_real_prob hash iv0 ad0 hS H)
  have hie : (Game.succProbability (polyAEADCpaIdealGame (Salt := Unit) 1
      (unsaltedPolyAEADCpaAdversary (K := K) hash iv0 ad0 hS)) : ℝ) =
      1 / (Fintype.card Tag : ℝ) := by
    rw [polyAEADCpaIdealGame, airomGame_congr_decEq _ dr, airomGame, Game.coe_succProbability,
      Probability.PMF.bind_apply_toReal]
    exact (Finset.sum_congr rfl fun H _ =>
      congrArg (_ * ·) (unsaltedCpa_ideal_prob hash iv0 ad0 hS H)).trans
        (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  rw [Game.coe_advantage, hre, hie]
  exact (sub_le_sub_right (unsalted_avg_table_hit_ge hash iv0 ad0 0) _).trans (le_abs_self _)

/-! ### Concrete `ZMod 37` Polynomial-Hash Separation Witness -/

/-- Concrete `2 / 37`-almost-Delta-universal polynomial hash family over `ZMod 37`:
`k * coeffPolyHash k ![ad, c]`, reusing `Cslib.Probability.isDeltaUniversalHash_mul_coeffPolyHash`.
-/
public def polyAEADAxuHash (k : ZMod 37) (x : ZMod 37 × ZMod 37) : ZMod 37 :=
  k * @Cslib.Probability.coeffPolyHash (ZMod 37) (@ZMod.instField 37 ⟨by decide⟩) k 2 ![x.1, x.2]

/-- `polyAEADAxuHash` is `2 / 37`-almost-Delta-universal over `ZMod 37`. -/
public theorem isDeltaUniversalHash_polyAEADAxuHash :
    IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 37)) polyAEADAxuHash (2 / 37 : ℝ≥0) := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have h := Cslib.Probability.isDeltaUniversalHash_mul_coeffPolyHash (F := ZMod 37) 2
  have hpre := h.precompose (encode := fun x : ZMod 37 × ZMod 37 => ![x.1, x.2]) fun a b hab => by
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  convert hpre using 1
  · funext k x
    unfold polyAEADAxuHash
    congr 1
  · rw [ZMod.card, ENNReal.coe_div (by norm_num : (37 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
    simp

/-- `|ZMod 37 -> ZMod 37| <= 2 ^ 193`. -/
public theorem card_zmod37_fun_le : Fintype.card (ZMod 37 → ZMod 37) ≤ 2 ^ 193 := by
  rw [Fintype.card_fun, ZMod.card]
  norm_num

/-- **Salted vs. Unsalted `SaltedPolyAEAD` Separation Witness.** Instantiated over the non-binary
additive group `ZMod 37` with `polyAEADAxuHash` (`eps = 2 / 37`), `K = Msg = HK = Tag = AD =
ZMod 37`, `N = Bool`, `S = 193`, and `T = 1`: unsalted (`Salt = Unit`) `SaltedPolyAEAD` is broken
with `INT-CTXT` (`q = 2`) probability and `IND$-CPA` (`q = 1`) advantage at least `1 / 2`, whereas
every `(193, 1)`-`AI-ROM` adversary against the salted scheme with `Salt = BitString 24` achieves
both strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_polyAEAD_separation :
    ((unsaltedPolyAEADIntCtxtAdversary (K := ZMod 37) (N := Bool)
        polyAEADAxuHash false 0 1 card_zmod37_fun_le).IsQueryBounded 1 ∧
      (unsaltedPolyAEADCpaAdversary (K := ZMod 37) (N := Bool)
        polyAEADAxuHash false 0 card_zmod37_fun_le).IsQueryBounded 1 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (polyAEADIntCtxtGame (Salt := Unit) polyAEADAxuHash 2
        (unsaltedPolyAEADIntCtxtAdversary (K := ZMod 37) (N := Bool)
          polyAEADAxuHash false 0 1 card_zmod37_fun_le)) : ℝ) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (polyAEADCpaRealGame (Salt := Unit) polyAEADAxuHash 1
          (unsaltedPolyAEADCpaAdversary (K := ZMod 37) (N := Bool)
            polyAEADAxuHash false 0 card_zmod37_fun_le))
        (polyAEADCpaIdealGame (Salt := Unit) 1
          (unsaltedPolyAEADCpaAdversary (K := ZMod 37) (N := Bool)
            polyAEADAxuHash false 0 card_zmod37_fun_le)) : ℝ)) ∧
    (∀ {State : Type}
      (A₁ : PolyAEADAdversary (BitString 24) (ZMod 37) Bool (ZMod 37) (ZMod 37) (ZMod 37)
        (ZMod 37) State 193)
      (A₂ : PolyAEADCpaAdversary (BitString 24) (ZMod 37) Bool (ZMod 37) (ZMod 37) (ZMod 37)
        (ZMod 37) State 193),
      A₁.IsQueryBounded 1 → A₂.IsQueryBounded 1 →
      (Game.succProbability (polyAEADIntCtxtGame polyAEADAxuHash 2 A₁) : ℝ) < 1 / 4 ∧
      (Game.advantage (polyAEADCpaRealGame polyAEADAxuHash 1 A₂)
        (polyAEADCpaIdealGame 1 A₂) : ℝ) < 1 / 4) := by
  have hZ : Fintype.card (ZMod 37) = 37 := ZMod.card 37
  have hSalt : Fintype.card (BitString 24) = 2 ^ 24 := by rw [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by norm_num [Real.rpow_neg zero_le_two]
  have hexp_le : (1 - (1 / 37 : ℝ)) ^ 37 ≤ 2 / 5 := by
    have h1 : 1 - (1 / 37 : ℝ) ≤ Real.exp (-(1 / 37 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 37 : ℝ))]
    exact ((pow_le_pow_left₀ (by norm_num) h1 37).trans_eq (by
      rw [← Real.exp_natCast_mul, show ((37 : ℕ) : ℝ) * -(1 / 37 : ℝ) = -1 by norm_num])).trans
      (by rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.exp_one_gt_d9])
  constructor
  · have hdelta : (1 : ZMod 37) ≠ 0 := by decide
    refine ⟨AIROMAdversary.isQueryBounded_of_forall fun σ c =>
        ((unsaltedPolyAEADIntCtxtAdversary_isQueryBounded (K := ZMod 37) (N := Bool)
          polyAEADAxuHash false 0 1 card_zmod37_fun_le).online_bounded σ c).mono (Nat.zero_le 1),
      AIROMAdversary.isQueryBounded_of_forall fun σ c =>
        ((unsaltedPolyAEADCpaAdversary_isQueryBounded (K := ZMod 37) (N := Bool)
          polyAEADAxuHash false 0 card_zmod37_fun_le).online_bounded σ c).mono (Nat.zero_le 1),
      (by linarith [show (37 / 37 : ℝ) = 1 by norm_num] :
          (1 / 2 : ℝ) ≤ (37 / 37 : ℝ) * (1 - (1 - 1 / 37) ^ 37)).trans
        (by simpa only [hZ, Nat.cast_ofNat] using
          (succProbability_unsaltedPolyAEAD_intCtxt_ge (K := ZMod 37) (N := Bool)
            polyAEADAxuHash false 0 hdelta card_zmod37_fun_le)),
      (by linarith [show (37 / 37 : ℝ) = 1 by norm_num] :
          (1 / 2 : ℝ) ≤ (37 / 37 : ℝ) * (1 - (1 - 1 / 37) ^ 37) - 1 / 37).trans
        (by simpa only [hZ, Nat.cast_ofNat] using
          (advantage_unsaltedPolyAEAD_indCpa_ge (K := ZMod 37) (N := Bool)
            polyAEADAxuHash false 0 card_zmod37_fun_le))⟩
  · intro State A₁ A₂ hA₁ hA₂
    have hlog : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    constructor
    · have hb := airom_saltedPolyAEAD_intCtxt_le isDeltaUniversalHash_polyAEADAxuHash
        (q := 2) (T := 1) (P := 32000) (slack := 8) A₁ hA₁ (by norm_num) (by norm_num)
      rw [hSalt, hZ, h2pow] at hb
      push_cast at hb
      rw [show max (2 / 37 : ℝ) (1 / 37) = 2 / 37 by norm_num] at hb
      change (Game.succProbability (polyAEADIntCtxtGame polyAEADAxuHash 2 A₁) : ℝ) ≤ _ at hb
      linarith
    · have hb := airom_saltedPolyAEAD_indCpa_le (q := 1) (T := 1) (P := 32000) (slack := 8)
        polyAEADAxuHash A₂ hA₂ (by norm_num) (by norm_num)
      rw [hSalt, hZ, h2pow] at hb
      push_cast at hb
      rw [Game.coe_advantage, ← Real.dist_eq]
      rw [show dist _ _ = dist (Game.succProbability (polyAEADCpaRealGame polyAEADAxuHash 1 A₂) : ℝ)
          (Game.succProbability (polyAEADCpaIdealGame 1 A₂) : ℝ) by
        rw [NNReal.dist_eq, Real.dist_eq]] at hb
      linarith

/-! ### Closed `T = 1` Non-Vacuity Witnesses -/

private noncomputable def dummyCpaAdv (S : ℕ) : PolyAEADCpaAdversary (BitString 1) (ZMod 37) Bool
    (ZMod 37) (ZMod 37) (ZMod 37) (ZMod 37) Unit S :=
  { preprocess := fun _ _ => false, online := fun _ _ => pure (.inr false) }

private noncomputable def dummyIntAdv (S : ℕ) : PolyAEADAdversary (BitString 1) (ZMod 37) Bool
    (ZMod 37) (ZMod 37) (ZMod 37) (ZMod 37) Unit S :=
  { preprocess := fun _ _ => false, online := fun _ _ => pure (.inr false) }

private example :
    (Game.advantage (polyAEADCpaRealGame polyAEADAxuHash 1 (dummyCpaAdv 0))
      (polyAEADCpaIdealGame 1 (dummyCpaAdv 0)) : ℝ) ≤ ((1 + 1) * 1 : ℕ) / (37 : ℝ) := by
  simpa [ZMod.card] using rom_saltedPolyAEAD_indCpa_le (q := 1) (T := 1)
    polyAEADAxuHash (dummyCpaAdv 0)
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 1)

private example :
    (Game.succProbability (polyAEADIntCtxtGame polyAEADAxuHash 1 (dummyIntAdv 0)) : ℝ) ≤
      (1 * 1 : ℕ) / (37 : ℝ) + (1 : ℝ) * max ((2 / 37 : ℝ≥0) : ℝ) (1 / (37 : ℝ)) := by
  simpa [ZMod.card] using rom_saltedPolyAEAD_intCtxt_le (q := 1) (T := 1)
    isDeltaUniversalHash_polyAEADAxuHash (dummyIntAdv 0)
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 1)

private example :
    (Game.succProbability (polyAEADIntCtxtGame polyAEADAxuHash 1 (dummyIntAdv 4)) : ℝ) ≤
      2 * ((20 : ℝ) / ((Fintype.card (BitString 1) : ℝ) * (37 : ℝ)) +
        ((1 * 1 : ℕ) : ℝ) / (37 : ℝ) +
        (1 : ℝ) * max ((2 / 37 : ℝ≥0) : ℝ) (1 / (37 : ℝ))) + (2 : ℝ) ^ (-(1 : ℝ)) := by
  simpa [ZMod.card] using airom_saltedPolyAEAD_intCtxt_two_le (q := 1) (T := 1) (P := 20)
    (slack := 1) isDeltaUniversalHash_polyAEADAxuHash (dummyIntAdv 4)
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 1)
    (by norm_num)

private example :
    let SK : ℝ := (Fintype.card (BitString 1) : ℝ) * (37 : ℝ)
    let num : ℝ := ((4 : ℝ) + 1) * ((1 * (1 + 3) : ℕ) : ℝ)
    (Game.succProbability (polyAEADIntCtxtGame polyAEADAxuHash 1 (dummyIntAdv 4)) : ℝ) ≤
      2 * (Real.sqrt (num / SK) + 1 / SK + ((1 * 1 : ℕ) : ℝ) / (37 : ℝ) +
        (1 : ℝ) * max ((2 / 37 : ℝ≥0) : ℝ) (1 / (37 : ℝ))) + (2 : ℝ) ^ (-(1 : ℝ)) := by
  simpa [ZMod.card] using airom_saltedPolyAEAD_intCtxt_sqrt_le (q := 1) (T := 1)
    (slack := 1) isDeltaUniversalHash_polyAEADAxuHash (dummyIntAdv 4)
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 1)
    (by norm_num)

private example :
    let adv : (lam : ℕ) → PolyAEADCpaAdversary (BitString lam) (BitString lam) Bool Unit
        (BitString lam) (BitString lam) (BitString lam) Unit lam :=
      fun _ => { preprocess := fun _ => fun _ => false, online := fun _ _ => pure (.inr false) }
    Negligible (fun lam =>
      Game.advantage
        (polyAEADCpaRealGame (fun _ _ => 0) 1 (adv lam))
        (polyAEADCpaIdealGame 1 (adv lam))) := by
  intro adv
  have hK : Negligible fun lam => (1 : ℝ≥0) / (Fintype.card (BitString lam) : ℝ≥0) := by
    simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, one_div]
    negligible
  have hSK : Negligible fun lam =>
      (lam : ℝ≥0) / ((Fintype.card (BitString lam) : ℝ≥0) *
        (Fintype.card (BitString lam) : ℝ≥0)) := by
    refine fun d => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hK.polynomiallyBounded_mul (PolynomiallyBounded.id)) d)
      (Filter.Eventually.of_forall fun _ => zero_le)
      (Filter.Eventually.of_forall fun lam => ?_)
    refine mul_le_mul' le_rfl ?_
    simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ lam := one_le_pow₀ (by norm_num)
    exact (div_le_div_of_nonneg_left zero_le (by positivity)
      (le_mul_of_one_le_left (by positivity) h1)).trans_eq (by rw [mul_one_div])
  exact negligible_airom_saltedPolyAEAD_indCpa (S := id) (q := fun _ => 1) (T := fun _ => 1)
    (fun _ _ _ => 0) (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 1)
    hSK hK adv (Filter.Eventually.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 1)

end Cslib.Crypto.AIROM.SaltedPolyAEAD
