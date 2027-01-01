/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.SliceHit
import CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.XexBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle XEX Tweakable PRF: `BF-ROM` and `AI-ROM` Bounds

This module proves concrete adaptive distinguishing advantage bounds for the salted XEX-style
tweakable PRF (`tweakableEval`) against a uniform tweakable random function in both the
`(P, T)`-bit-fixing random oracle model (`BF-ROM`) and the `(S, T)`-auxiliary-input random oracle
model (`AI-ROM`), together with a balanced square-root `AI-ROM` bound and an asymptotic
`Negligible` corollary accepting canonical `n`-bit parameters (`Salt n = K n = BitString n`).

As noted in `CslibFrontier.Crypto.Models.AIROM.SaltedTweakable.Defs`, because the underlying
random oracle `H` is a uniform function rather than a random permutation, these bounds govern
forward-query tweakable PRF security, not strong tweakable PRP security with inverse queries.

## Main results

* `Cslib.Crypto.AIROM.SaltedTweakable.bfrom_saltedTweakable_le`: `(P, T)`-`BF-ROM` adaptive
  distinguishing bound `P / (|Salt| * |K|) + (q + 1) * T / |K| + q.choose 2 / 2 ^ m`, valid for
  all `P, q, T : Nat` (including `0`).
* `Cslib.Crypto.AIROM.SaltedTweakable.airom_saltedTweakable_le`: `(S, T)`-`AI-ROM` linear
  presampling bound for `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedTweakable.airom_saltedTweakable_sqrt_le`: balanced square-root
  `(S, T)`-`AI-ROM` bound valid for all `S, q, T : Nat` and arbitrary `slack : Real`.
* `Cslib.Crypto.AIROM.SaltedTweakable.negligible_airom_saltedTweakable`: asymptotic `Negligible`
  tweakable PRF security under `Filter.Eventually` parameter assumptions.
-/

namespace Cslib.Crypto.AIROM.SaltedTweakable

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section Helpers

variable {Salt K Tweak State : Type} {m : ℕ}

private theorem isQueryBounded_simulate_zero {Q Q' α : Type} {spec : Q → Type} {spec' : Q' → Type}
    (handler : (q : Q) → ProbOracleComp spec' (spec q))
    (h0 : ∀ q, (handler q).IsQueryBounded 0)
    (p : ProbOracleComp spec α) :
    (ProbOracleComp.simulate handler p).IsQueryBounded 0 := by
  induction p using OracleComp.induction with
  | pure v => exact .pure v 0
  | query_bind q cont ih =>
    cases q with
    | inl n =>
      change (ProbOracleComp.simulate handler (OracleComp.query (Sum.inl n) >>= cont)
        ).IsQueryBounded 0
      rw [simulate_bind]
      have hq : ProbOracleComp.simulate handler (OracleComp.query (Sum.inl n)) =
          ProbOracleComp.sample (ProbComp.unifFin n) := rfl
      rw [hq]
      exact (OracleComp.IsCostBounded.bind (m := 0) (IsQueryBounded.sample (ProbComp.unifFin n))
        fun c => ih c).mono (by omega)
    | inr q =>
      change (ProbOracleComp.simulate handler (ProbOracleComp.query q >>= cont)).IsQueryBounded 0
      rw [simulate_bind, simulate_query]
      exact (h0 q).bind fun v => ih v

private noncomputable def blindXexLoop
    (H : TweakableDomain Salt K Tweak m → BitString m) (a : Salt)
    (B : TweakableAlg Salt K Tweak State m) :
    ℕ → Option (State × BitString m) →
      ProbOracleComp (fun _ : Tweak × BitString m => BitString m) Bool
  | r, st => do
    let resp ← ProbOracleComp.simulate (fun q => ProbOracleComp.sample (pure (H q))) (B (a, st))
    match resp with
    | Sum.inr b => return b
    | Sum.inl ((t, x), st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let y ← ProbOracleComp.query (t, x)
        blindXexLoop H a B r' (some (st', y))

private theorem isQueryBounded_blindXexLoop
    (H : TweakableDomain Salt K Tweak m → BitString m) (a : Salt)
    (B : TweakableAlg Salt K Tweak State m) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      (blindXexLoop H a B r st).IsQueryBounded r
  | 0, st => by
    unfold blindXexLoop
    refine (OracleComp.IsCostBounded.bind (m := 0)
      (isQueryBounded_simulate_zero _ (fun _ => IsQueryBounded.sample _) _) ?_).mono (by omega)
    rintro (p | b)
    · exact .pure false 0
    · exact .pure b 0
  | r' + 1, st => by
    unfold blindXexLoop
    refine (OracleComp.IsCostBounded.bind (m := r' + 1)
      (isQueryBounded_simulate_zero _ (fun _ => IsQueryBounded.sample _) _) ?_).mono (by omega)
    rintro (⟨⟨t, x⟩, st'⟩ | b)
    · exact ((IsQueryBounded.query (t, x)).bind fun y =>
        isQueryBounded_blindXexLoop H a B r' (some (st', y))).mono (Nat.add_comm 1 r').le
    · exact .pure b _

private theorem run_blindXexLoop_eq_ideal
    (H : TweakableDomain Salt K Tweak m → BitString m)
    (g : Tweak × BitString m → BitString m) (a : Salt)
    (B : TweakableAlg Salt K Tweak State m) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      (blindXexLoop H a B r st).run (fun p => pure (g p)) =
        (saltedXexIdealLoop a g B r st).run fun q => pure (H q)
  | r, st => by
    unfold blindXexLoop saltedXexIdealLoop
    simp only [run_bind, run_simulate, run_sample]
    congr 1
    funext resp
    cases resp with
    | inr b => simp
    | inl p =>
      cases r with
      | zero => simp
      | succ r' =>
        exact run_blindXexLoop_eq_ideal H g a B r' (some (p.2, g p.1))

private noncomputable def hitXexLoop [DecidableEq Salt] [DecidableEq K]
    (H : TweakableDomain Salt K Tweak m → BitString m)
    (f : Tweak ⊕ BitString m → BitString m) (a : Salt) (k : K)
    (B : TweakableAlg Salt K Tweak State m) :
    ℕ → Option (State × BitString m) → ProbComp Bool
  | r, st =>
    evalFlag H a k false (B (a, st)) fun resp =>
      match resp with
      | Sum.inr _ => pure false
      | Sum.inl ((t, x), st') =>
        match r with
        | 0 => pure false
        | r' + 1 =>
          hitXexLoop H f a k B r'
            (some (st', xexFn (fun t' => f (Sum.inl t')) (fun x' => f (Sum.inr x')) (t, x)))

private theorem saltedXexRealLoop_plant_sub_blind_le_hit [DecidableEq Salt] [DecidableEq K]
    (H : TweakableDomain Salt K Tweak m → BitString m)
    (f : Tweak ⊕ BitString m → BitString m) (a : Salt) (k : K)
    (B : TweakableAlg Salt K Tweak State m) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      |Pr[(saltedXexRealLoop a k B r st).run fun q => pure (plantOracle a k H f q)] -
        Pr[(blindXexLoop H a B r st).run fun p =>
          pure (xexFn (fun t' => f (Sum.inl t')) (fun x' => f (Sum.inr x')) p)]| ≤
        Pr[hitXexLoop H f a k B r st]
  | r, st => by
    let xex := xexFn (fun t' => f (Sum.inl t')) (fun x' => f (Sum.inr x'))
    let c₁ : TweakableOutput Tweak State m →
        ProbOracleComp (fun _ : TweakableDomain Salt K Tweak m => BitString m) Bool
      | .inr b => pure b
      | .inl ((t, x), st') => match r with
        | 0 => pure false
        | r' + 1 => tweakableEvalM a k t x >>= fun y =>
            saltedXexRealLoop a k B r' (some (st', y))
    let c₂ : TweakableOutput Tweak State m →
        ProbOracleComp (fun _ : TweakableDomain Salt K Tweak m => BitString m) Bool
      | .inr b => pure b
      | .inl ((t, x), st') => match r with
        | 0 => pure false
        | r' + 1 => ProbOracleComp.sample
            ((blindXexLoop H a B r' (some (st', xex (t, x)))).run fun p => pure (xex p))
    have hblind : Pr[(blindXexLoop H a B r st).run fun p => pure (xex p)] =
        Pr[(B (a, st) >>= c₂).run fun q => pure (H q)] := by
      rw [blindXexLoop, run_bind, run_simulate, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext ?_))
      rintro (⟨⟨t, x⟩, st'⟩ | b) <;>
        cases r <;> simp [c₂, run_bind, run_query, run_pure, run_sample]
    rw [saltedXexRealLoop, hitXexLoop, hblind]
    refine abs_plant_sub_blind_le_hit H f a k c₁ c₂ _ ?_
    rintro (⟨⟨t, x⟩, st'⟩ | b)
    · cases r with
      | zero => simp [c₁, c₂, run_pure]
      | succ r' =>
        have hev : tweakableEval (plantOracle a k H f) a k t x = xex (t, x) := by
          simp [tweakableEval, plantOracle, xex, xexFn]
        simpa [c₁, c₂, run_bind, run_tweakableEvalM, run_sample, hev] using
          saltedXexRealLoop_plant_sub_blind_le_hit H f a k B r' (some (st', xex (t, x)))
    · simp [c₁, c₂, run_pure]

private theorem sum_hitXexLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K]
    {T : ℕ} (H : TweakableDomain Salt K Tweak m → BitString m)
    (f : Tweak ⊕ BitString m → BitString m) (a : Salt)
    {B : TweakableAlg Salt K Tweak State m} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      ∑ k : K, Pr[hitXexLoop H f a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, st => by
    unfold hitXexLoop
    refine (sum_evalFlag_le H a (hB (a, st)) _ (C := 0) fun resp => ?_).trans_eq (by simp)
    cases resp <;> simp
  | r' + 1, st => by
    unfold hitXexLoop
    refine (sum_evalFlag_le H a (hB (a, st)) _ (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp =>
      ?_).trans_eq (by
        push_cast
        ring)
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | inl p =>
      exact sum_hitXexLoop_le H f a hB r' (some (p.2,
        xexFn (fun t' => f (Sum.inl t')) (fun x' => f (Sum.inr x')) p.1))

private theorem sum_uniform_sumElim [Fintype Tweak] [DecidableEq Tweak]
    (φ : (Tweak ⊕ BitString m → BitString m) → ℝ) :
    ∑ f : Tweak ⊕ BitString m → BitString m,
        (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal * φ f =
      ∑ mask : Tweak → BitString m, (uniformOracle Tweak (BitString m) mask).toReal *
        ∑ block : BitString m → BitString m,
          (uniformOracle (BitString m) (BitString m) block).toReal * φ (Sum.elim mask block) := by
  let e : (Tweak → BitString m) × (BitString m → BitString m) ≃
      (Tweak ⊕ BitString m → BitString m) :=
    (Equiv.sumArrowEquivProdArrow Tweak (BitString m) (BitString m)).symm
  have hmap : (PMF.uniformOfFintype ((Tweak → BitString m) × (BitString m → BitString m))).map e =
      uniformOracle (Tweak ⊕ BitString m) (BitString m) := by
    simpa [uniformOracle] using Probability.PMF.uniformOfFintype_map_equiv e
  rw [← hmap, Probability.PMF.sum_map_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mask _ => Finset.sum_congr rfl fun block _ => ?_
  have hw : (PMF.uniformOfFintype ((Tweak → BitString m) × (BitString m → BitString m))
      (mask, block)).toReal =
      (uniformOracle Tweak (BitString m) mask).toReal *
        (uniformOracle (BitString m) (BitString m) block).toReal := by
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_prod,
      Nat.cast_mul, mul_inv]
  rw [hw, mul_assoc]
  rfl

private theorem bfrom_saltedTweakable_perH_le
    [DecidableEq Salt] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {q : ℕ}
    (H : TweakableDomain Salt K Tweak m → BitString m)
    (B : TweakableAlg Salt K Tweak State m) (a : Salt) (k : K) :
    |(∑ f : Tweak ⊕ BitString m → BitString m,
        (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
          Pr[(saltedXexRealLoop a k B q none).run fun x => pure (plantOracle a k H f x)]) -
      ∑ g : Tweak × BitString m → BitString m,
        (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
          Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)]| ≤
      ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m +
        ∑ f : Tweak ⊕ BitString m → BitString m,
          (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
            Pr[hitXexLoop H f a k B q none] := by
  let bterm := ∑ f : Tweak ⊕ BitString m → BitString m,
    (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
      Pr[(blindXexLoop H a B q none).run fun p =>
        pure (xexFn (fun t' => f (Sum.inl t')) (fun x' => f (Sum.inr x')) p)]
  have htri := abs_sub_le (∑ f, (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
      Pr[(saltedXexRealLoop a k B q none).run fun x => pure (plantOracle a k H f x)]) bterm
    (∑ g, (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
      Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)])
  have hhit : |(∑ f, (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
        Pr[(saltedXexRealLoop a k B q none).run fun x => pure (plantOracle a k H f x)]) -
        bterm| ≤ ∑ f, (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
        Pr[hitXexLoop H f a k B q none] := by
    dsimp only [bterm]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (saltedXexRealLoop_plant_sub_blind_le_hit H f a k B q none) ENNReal.toReal_nonneg
  have hxex : |bterm - ∑ g, (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
        Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)]| ≤
      ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    dsimp only [bterm]
    rw [sum_uniform_sumElim]
    simp_rw [← run_blindXexLoop_eq_ideal H _ a B q none, Sum.elim_inl, Sum.elim_inr]
    exact xex_prf_advantage_le (blindXexLoop H a B q none)
      (isQueryBounded_blindXexLoop H a B q none)
  linarith

private theorem bfrom_saltedTweakable_key_term_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak] {P q : ℕ}
    (O : BitFixingOracle (TweakableDomain Salt K Tweak m) (BitString m) P)
    (B : TweakableAlg Salt K Tweak State m) (a : Salt) (k : K) :
    |(∑ H, (O.toPMF H).toReal *
        Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)]) -
      ∑ H, (O.toPMF H).toReal *
        ∑ g : Tweak × BitString m → BitString m,
          (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
            Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)]| ≤
      (if k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1 then (1 : ℝ) else 0) +
        ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m +
        ∑ H, (O.toPMF H).toReal *
          ∑ f : Tweak ⊕ BitString m → BitString m,
            (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
              Pr[hitXexLoop H f a k B q none] := by
  by_cases hk : k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  · rw [ite_eq_left hk]
    have h1 : ∑ H, (O.toPMF H).toReal *
        Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)] ≤ 1 :=
      (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)
    have h2 : ∑ H, (O.toPMF H).toReal *
        ∑ g, (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
          Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)] ≤ 1 :=
      (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        ((Finset.sum_le_sum fun g _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _)).trans_eq
          (Probability.PMF.sum_toReal _))).trans_eq (Probability.PMF.sum_toReal _)
    have h01 : 0 ≤ ∑ H, (O.toPMF H).toReal *
        Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)] := by positivity
    have h02 : 0 ≤ ∑ H, (O.toPMF H).toReal *
        ∑ g, (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
          Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)] := by positivity
    have habs : |(∑ H, (O.toPMF H).toReal *
        Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)]) -
      ∑ H, (O.toPMF H).toReal *
        ∑ g, (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
          Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)]| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith [show 0 ≤ ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m by positivity,
      show 0 ≤ ∑ H, (O.toPMF H).toReal * ∑ f,
        (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
          Pr[hitXexLoop H f a k B q none] by positivity]
  · have hplant := congrArg (fun ν : PMF (TweakableDomain Salt K Tweak m → BitString m) =>
      Pr[ν.bind fun H =>
        ProbComp.eval ((saltedXexRealLoop a k B q none).run fun x => pure (H x))])
      (toPMF_bind_plantOracle O a k fun u hu =>
        hk (Finset.mem_image.mpr ⟨(a, k, u), Finset.mem_filter.mpr ⟨hu, rfl⟩, rfl⟩)).symm
    simp only [pmf_norm, Function.comp_def, Probability.PMF.bind_apply_toReal] at hplant
    rw [ite_eq_right hk, zero_add, hplant, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ H, |(O.toPMF H).toReal * _ - (O.toPMF H).toReal * _|
        = ∑ H, (O.toPMF H).toReal * |_ - _| := Finset.sum_congr rfl fun H _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ H, (O.toPMF H).toReal * (((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m +
            ∑ f, (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
              Pr[hitXexLoop H f a k B q none]) :=
          Finset.sum_le_sum fun H _ =>
            mul_le_mul_of_nonneg_left (bfrom_saltedTweakable_perH_le H B a k) ENNReal.toReal_nonneg
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            Probability.PMF.sum_toReal, one_mul]

private theorem bfrom_saltedTweakable_key_avg_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak] {P q T : ℕ}
    (O : BitFixingOracle (TweakableDomain Salt K Tweak m) (BitString m) P)
    (B : TweakableAlg Salt K Tweak State m) (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    |(Fintype.card K : ℝ)⁻¹ * ∑ k : K, ∑ H, (O.toPMF H).toReal *
        Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)] -
      ∑ H, (O.toPMF H).toReal *
        ∑ g : Tweak × BitString m → BitString m,
          (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
            Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)]| ≤
      (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card : ℝ) / (Fintype.card K : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  let idealA := ∑ H, (O.toPMF H).toReal *
    ∑ g : Tweak × BitString m → BitString m,
      (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
        Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)]
  have hpull : (Fintype.card K : ℝ)⁻¹ * ∑ k : K, ∑ H, (O.toPMF H).toReal *
        Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)] - idealA =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ((∑ H, (O.toPMF H).toReal *
          Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)]) - idealA) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hK_pos.ne']
  have hhit : ∑ k : K, ∑ H, (O.toPMF H).toReal *
      ∑ f, (uniformOracle (Tweak ⊕ BitString m) (BitString m) f).toReal *
        Pr[hitXexLoop H f a k B q none] ≤ (((q + 1) * T : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
      (sum_hitXexLoop_le H f a hB q none) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  rw [hpull, abs_mul, abs_of_nonneg (by positivity)]
  have hsum : ∑ k : K, |(∑ H, (O.toPMF H).toReal *
        Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)]) - idealA| ≤
      (badKeys.card : ℝ) + (Fintype.card K : ℝ) * (((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) +
        (((q + 1) * T : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum fun k _ => bfrom_saltedTweakable_key_term_le O B a k).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, badKeys]
    linarith
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans hsum) (by positivity)).trans_eq ?_
  dsimp only [badKeys]
  field_simp [hK_pos.ne']
  ring

private theorem negligible_div_two_pow_half {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    Negligible (fun n => ((p n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n / 2)) := by
  obtain ⟨c, hc⟩ := hp
  have hlb : PolynomiallyLowerBounded (fun n => n / 2) := ⟨2, 1, fun n => by
    simp only [pow_one]
    omega⟩
  have hbase : Negligible (fun n => (((2 ^ c * (n / 2 + 1) ^ c : ℕ) : ℝ≥0) /
      (2 : ℝ≥0) ^ (n / 2))) := by
    have hpoly : PolynomiallyBounded (fun k => 2 ^ c * (k + 1) ^ c) := by
      fun_prop
    have hneg := hpoly.negligible_div_two_pow
    simpa [Function.comp_def] using hneg.comp_polynomiallyLowerBounded hlb
  have hle : ∀ᶠ n in Filter.atTop,
      ((p n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n / 2) ≤
        ((2 ^ c * (n / 2 + 1) ^ c : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n / 2) := by
    filter_upwards [hc] with n hcn
    gcongr
    have hn : n ≤ 2 * (n / 2 + 1) := by omega
    calc p n ≤ n ^ c := hcn
      _ ≤ (2 * (n / 2 + 1)) ^ c := by gcongr
      _ = 2 ^ c * (n / 2 + 1) ^ c := mul_pow 2 (n / 2 + 1) c
  negligible eventually hle

end Helpers

/-! ### Main `BF-ROM`, `AI-ROM`, and Asymptotic Security Bounds -/

/-- **BF-ROM Salted XEX Tweakable PRF Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x K x (Tweak + BitString m) -> BitString m`, every adaptive `q`-query distinguisher making
at most `T` random-oracle queries per round distinguishes `tweakableEval` from a uniform random
function with advantage at most `P / (|Salt| * |K|) + (q + 1) * T / |K| + q.choose 2 / 2 ^ m`.
Valid for all `P, q, T : Nat`, including `0`. -/
public theorem bfrom_saltedTweakable_le {Salt K Tweak State : Type} {m P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak]
    (O : BitFixingOracle (TweakableDomain Salt K Tweak m) (BitString m) P)
    (B : TweakableAlg Salt K Tweak State m) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedXexRealExp q) B)
      (bfromGame O (saltedXexIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card ≤ P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  have hreal : Pr[bfromGame O (saltedXexRealExp q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(saltedXexRealLoop a k B q none).run fun x => pure (H x)] := by
    rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedXexRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun H _ => by ring)
  have hideal : Pr[bfromGame O (saltedXexIdealExp q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H, (O.toPMF H).toReal *
          ∑ g : Tweak × BitString m → BitString m,
            (uniformOracle (Tweak × BitString m) (BitString m) g).toReal *
              Pr[(saltedXexIdealLoop a g B q none).run fun x => pure (H x)] := by
    rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedXexIdealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => ?_
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal, hideal,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => bfrom_saltedTweakable_key_avg_le O B hB a))
    (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_add, mul_add,
    inv_mul_cancel_left₀ hSalt_pos.ne', inv_mul_cancel_left₀ hSalt_pos.ne',
    mul_div_assoc', inv_mul_eq_div, div_div]
  gcongr
  exact_mod_cast hbad_sum

/-- **AI-ROM Salted XEX Tweakable PRF Bound (linear presampling form).** For every `P >= 1` and
`slack > 0`, every `(S, T)`-`AI-ROM` adversary making at most `q` evaluation queries and `T`
random-oracle queries per round distinguishes `tweakableEval` from a uniform random function with
advantage at most
`P / (|Salt| * |K|) + (q + 1) * T / |K| + q.choose 2 / 2 ^ m +
  2 * log 2 * (S + slack) * ((q + 1) * T + 2 * q) / P + 2 ^ (-slack)`. -/
public theorem airom_saltedTweakable_le {Salt K Tweak State : Type} {m S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak]
    (A : TweakableAdv Salt K Tweak State S m) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedXexRealGame q A) (saltedXexIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have h := airom_to_bfrom_distinguish_of_le
    (saltedXexRealExp q) (saltedXexIdealExp q)
    (fun _ hB => isQueryBounded_saltedXexRealExp hB)
    (fun _ hB => isQueryBounded_saltedXexIdealExp hB)
    A hA hP hslack (fun O σ => bfrom_saltedTweakable_le O (A.online σ) (hA.online_bounded σ))
  simpa only [saltedXexRealGame, saltedXexIdealGame, add_assoc] using h

private theorem sqrt_balance_le {a SK : ℝ} (ha : 0 < a) (hSK : 0 < SK) :
    ((Nat.ceil (Real.sqrt (a * SK)) : ℕ) : ℝ) / SK +
      a / ((Nat.ceil (Real.sqrt (a * SK)) : ℕ) : ℝ) ≤ 2 * Real.sqrt (a / SK) + 1 / SK := by
  set r : ℝ := Real.sqrt (a * SK)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos ha hSK)
  have h1 : ((Nat.ceil r : ℕ) : ℝ) / SK ≤ r / SK + 1 / SK := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hr_pos.le).le hSK.le
  have h2 : a / ((Nat.ceil r : ℕ) : ℝ) ≤ a / r :=
    div_le_div_of_nonneg_left ha.le hr_pos (Nat.le_ceil r)
  have hr1 : r / SK = Real.sqrt (a / SK) := by
    rw [show r = Real.sqrt (a * SK) from rfl, Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
    field_simp [(Real.sqrt_pos.mpr hSK).ne']
    linarith [Real.mul_self_sqrt hSK.le]
  have hr2 : a / r = Real.sqrt (a / SK) := by
    rw [show r = Real.sqrt (a * SK) from rfl, Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hSK).ne']
    linarith [Real.mul_self_sqrt ha.le]
  linarith

/-- **AI-ROM Salted XEX Tweakable PRF Bound (balanced square-root form).** Valid for all
`S, q, T : Nat` (including `q = 0` and `T = 0`) and arbitrary `slack : Real`. -/
public theorem airom_saltedTweakable_sqrt_le {Salt K Tweak State : Type} {m S q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak]
    (A : TweakableAdv Salt K Tweak State S m) (hA : A.IsQueryBounded T) (slack : ℝ) :
    (Game.advantage (saltedXexRealGame q A) (saltedXexIdealGame q A) : ℝ) ≤
      2 * Real.sqrt (2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m +
        (2 : ℝ) ^ (-slack) := by
  by_cases hq : q = 0
  · subst hq
    rw [saltedXexAdvantage_zero_queries, NNReal.coe_zero]
    positivity
  · by_cases hslack : slack ≤ 0
    · have h1 := NNReal.coe_le_one.mpr (Game.advantage_le_one (saltedXexRealGame q A)
        (saltedXexIdealGame q A))
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
        Real.one_le_rpow one_le_two (neg_nonneg.mpr hslack)
      linarith [show 0 ≤ 2 * Real.sqrt (2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m by positivity]
    · push Not at hslack
      set SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
      set a : ℝ := 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ)
      have hSK_pos : 0 < SK := by positivity
      have ha_pos : 0 < a := by
        have hTexp : 0 < ((q + 1) * T + 2 * q : ℕ) := by omega
        positivity
      set P : ℕ := Nat.ceil (Real.sqrt (a * SK))
      have hP_pos : 1 ≤ P := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (mul_pos ha_pos hSK_pos))
      have hlin := airom_saltedTweakable_le (q := q) (P := P) A hA hP_pos hslack
      have hlog : 2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          (P : ℝ) ≤ a / (P : ℝ) := div_le_div_of_nonneg_right
        (by
          dsimp only [a]
          nlinarith [Real.log_two_lt_one,
            Nat.cast_nonneg (α := ℝ) ((q + 1) * T + 2 * q)]) (by positivity)
      linarith [sqrt_balance_le ha_pos hSK_pos]

private theorem saltedTweakable_dyadic_step_le {n S q T m cardSalt cardK : ℕ}
    (hSK : (S + n + 1) * 2 ^ n ≤ cardSalt * cardK)
    (hK : 2 ^ n ≤ cardK) (hm : n ≤ m) :
    let Texp := (q + 1) * T + 2 * q
    2 * Real.sqrt (2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) /
        ((cardSalt : ℝ) * (cardK : ℝ))) +
      1 / ((cardSalt : ℝ) * (cardK : ℝ)) +
      (((q + 1) * T : ℕ) : ℝ) / (cardK : ℝ) +
      ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤
      ((2 * (2 * Texp + 1) + 1 + (q + 1) * T + q * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
  intro Texp
  have hhalf : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ one_le_two (Nat.div_le_self n 2)
  have h2half : (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hSK' : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ n ≤ (cardSalt : ℝ) * (cardK : ℝ) := by
    rw [add_assoc] at hSK
    exact_mod_cast hSK
  have hSK1 : (2 : ℝ) ^ n ≤ (cardSalt : ℝ) * (cardK : ℝ) :=
    (show (2 : ℝ) ^ n = 1 * (2 : ℝ) ^ n by ring).trans_le <|
      (mul_le_mul_of_nonneg_right (by
        push_cast
        linarith) (by positivity)).trans hSK'
  have hSK1_pos : (0 : ℝ) < (cardSalt : ℝ) * (cardK : ℝ) := lt_of_lt_of_le (by positivity) hSK1
  have ht1 : Real.sqrt (2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) /
      ((cardSalt : ℝ) * (cardK : ℝ))) ≤ (2 * (Texp : ℝ) + 1) / (2 : ℝ) ^ (n / 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hSK1_pos (by positivity)]
    have hnum : 2 * (Texp : ℝ) ≤ (2 * (Texp : ℝ) + 1) ^ 2 := by nlinarith
    calc 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) * ((2 : ℝ) ^ (n / 2)) ^ 2
        = 2 * (Texp : ℝ) * (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2))) := by ring
      _ ≤ 2 * (Texp : ℝ) * (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ n) := by gcongr
      _ ≤ (2 * (Texp : ℝ) + 1) ^ 2 * ((cardSalt : ℝ) * (cardK : ℝ)) := by gcongr
  have ht2 : 1 / ((cardSalt : ℝ) * (cardK : ℝ)) ≤ 1 / (2 : ℝ) ^ (n / 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (hhalf.trans hSK1)
  have ht3 : (((q + 1) * T : ℕ) : ℝ) / (cardK : ℝ) ≤ (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (hhalf.trans (by exact_mod_cast hK))
  have ht4 : ((q.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) :=
    div_le_div₀ (by positivity)
      (by exact_mod_cast (by nlinarith [Nat.two_mul_choose_two q, Nat.sub_le q 1] :
        q.choose 2 ≤ q * q))
      (by positivity) (hhalf.trans (pow_le_pow_right₀ one_le_two hm))
  have ht5 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤ 1 / (2 : ℝ) ^ (n / 2) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have hrhs : ((2 * (2 * Texp + 1) + 1 + (q + 1) * T + q * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) =
      2 * ((2 * (Texp : ℝ) + 1) / (2 : ℝ) ^ (n / 2)) + 1 / (2 : ℝ) ^ (n / 2) +
      (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) + ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) +
      1 / (2 : ℝ) ^ (n / 2) := by
    push_cast
    ring
  linarith

/-- **Asymptotic `AI-ROM` Salted XEX Tweakable PRF Security.** For polynomially bounded `q` and
`T`, and parameter families eventually satisfying `(S n + n + 1) * 2 ^ n <= |Salt n| * |K n|`,
`2 ^ n <= |K n|`, and `n <= m n` (covering canonical `n`-bit parameters
`Salt n = K n = BitString n`, `m n = n`), every `(S n, T n)`-`AI-ROM` adversary family has
negligible distinguishing advantage. -/
public theorem negligible_airom_saltedTweakable
    {Salt K Tweak State : ℕ → Type} {m : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (Tweak n)] [∀ n, DecidableEq (Tweak n)]
    {S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ n in Filter.atTop,
      (S n + n + 1) * 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, TweakableAdv (Salt n) (K n) (Tweak n) (State n) (S n) (m n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedXexRealGame (q n) (A n)) (saltedXexIdealGame (q n) (A n))) := by
  let poly : ℕ → ℕ := fun n =>
    2 * (2 * ((q n + 1) * T n + 2 * q n) + 1) + 1 + (q n + 1) * T n + q n * q n + 1
  have hpoly : PolynomiallyBounded poly := by
    dsimp only [poly]
    fun_prop
  have hneg : Negligible (fun n => ((poly n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n / 2)) :=
    negligible_div_two_pow_half hpoly
  have hle : ∀ᶠ n in Filter.atTop,
      Game.advantage (saltedXexRealGame (q n) (A n)) (saltedXexIdealGame (q n) (A n)) ≤
        ((poly n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n / 2) := by
    filter_upwards [hSK, hK, hm] with n hSKn hKn hmn
    rw [← NNReal.coe_le_coe]
    push_cast
    exact (airom_saltedTweakable_sqrt_le (q := q n) (A n) (hA n) ((n + 1 : ℕ) : ℝ)).trans
      (saltedTweakable_dyadic_step_le hSKn hKn hmn)
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedTweakable
