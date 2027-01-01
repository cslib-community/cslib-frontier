/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC.Composition
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# PRF Security Bounds for Salted Nested Domain-Separated HMAC

This module proves adaptive `q`-query PRF distinguishing bounds for single-key salted nested
domain-separated HMAC `H(a, true, k, Sum.inl (H(a, false, k, Sum.inr m)))` in both `(P, T)`-
`BF-ROM` and `(S, T)`-`AI-ROM`, together with a balanced square-root bound and an asymptotic
`Negligible` corollary.

## Main results

* `Cslib.Crypto.AIROM.SaltedHMAC.bfrom_saltedHmacPRF_le`: unconditional `(P, T)`-`BF-ROM` PRF
  bound `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 / |Tag|` for all `P, q, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacPRF_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacPRF_le_two`: multiplicative-factor-2 `AI-ROM`
  bound handling `T_exp = 0` (`q = 0, T = 0, P = 0`) directly.
* `Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacPRF_le_sqrt`: balanced square-root `AI-ROM` bound
  valid for all `S, q, T : Nat`.
* `Cslib.Crypto.AIROM.SaltedHMAC.negligible_airom_saltedHmacPRF`: asymptotic `Negligible` PRF
  security for polynomially bounded `(q, T)` whenever `S n / (|Salt n| * |K n|)` is negligible,
  `2 ^ n <= |K n|`, and `2 ^ n <= |Tag n|`.
-/

namespace Cslib.Crypto.AIROM.SaltedHMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Key-Hit Decoupling and `BF-ROM` PRF Bound -/

section BFROM

variable {Salt K M Tag State : Type}

private def hmacEmb (a : Salt) (k : K) : M ⊕ Tag → Salt × Bool × K × (Tag ⊕ M)
  | Sum.inl m => (a, false, k, Sum.inr m)
  | Sum.inr t => (a, true, k, Sum.inl t)

private theorem hmacEmb_injective (a : Salt) (k : K) :
    Function.Injective (hmacEmb (M := M) (Tag := Tag) a k) := by
  rintro (m₁ | t₁) (m₂ | t₂) h <;> cases h <;> rfl

private theorem hmacEmb_extend_ne
    (a : Salt) (k : K) (f : M ⊕ Tag → Tag) (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag)
    (x : Salt × Bool × K × (Tag ⊕ M)) (hne : ¬ (x.1 = a ∧ x.2.2.1 = k)) :
    Function.extend (hmacEmb a k) f H₀ x = H₀ x :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => by
    cases y <;> simp only [hmacEmb] at hy <;> subst hy <;> exact hne ⟨rfl, rfl⟩

private theorem eval_realLoop_extend_eq_pure (a : Salt) (k : K)
    (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag) (fIn : M → Tag) (fOut : Tag → Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      let H := Function.extend (hmacEmb a k) (Sum.elim fIn fOut) H₀
      ProbComp.eval ((saltedHmacRealLoop a k B r st).run fun x => pure (H x)) =
        ProbComp.eval ((hmacLoop a (fun m => pure (fOut (fIn m))) B r st).run
          fun x => pure (H x))
  | 0, st => by
    dsimp only
    unfold saltedHmacRealLoop hmacLoop
    rfl
  | r' + 1, st => by
    dsimp only
    have hinj := hmacEmb_injective (M := M) (Tag := Tag) a k
    unfold saltedHmacRealLoop hmacLoop
    simp only [run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => rfl
    | inl p =>
      simp only [run_bind, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
      change ProbComp.eval ((saltedHmacRealLoop a k B r'
        (some (p.2, Function.extend (hmacEmb a k) (Sum.elim fIn fOut) H₀
          (hmacEmb a k (Sum.inr (Function.extend (hmacEmb a k) (Sum.elim fIn fOut) H₀
            (hmacEmb a k (Sum.inl p.1)))))))).run _) = _
      rw [hinj.extend_apply, hinj.extend_apply]
      exact eval_realLoop_extend_eq_pure a k H₀ fIn fOut B r' (some (p.2, fOut (fIn p.1)))

private noncomputable def compileLoop (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag) (a : Salt)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)) :
    ℕ → Option (State × Tag) → ProbOracleComp (fun _ : M => Tag) Bool
  | r, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H₀ x)) with
    | Sum.inr b => return b
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← ProbOracleComp.query m
        compileLoop H₀ a B r' (some (st', t))

private theorem isQueryBounded_compileLoop (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag) (a : Salt)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Tag)), (compileLoop H₀ a B r st).IsQueryBounded r
  | 0, st => by
    unfold compileLoop
    exact ((IsQueryBounded.sample (spec := fun _ : M => Tag) _).bind (m := 0) fun resp => by
      cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, st => by
    unfold compileLoop
    refine ((IsQueryBounded.sample (spec := fun _ : M => Tag) _).bind (m := r' + 1) fun resp =>
      ?_).mono (by omega)
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact ((IsQueryBounded.query (spec := fun _ : M => Tag) p.1).bind fun t =>
        isQueryBounded_compileLoop H₀ a B r' (some (p.2, t))).mono (by omega)

private theorem eval_hmacLoop_eq_compileLoop (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag)
    (a : Salt) (g : M → Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      ProbComp.eval ((hmacLoop a (fun m => pure (g m)) B r st).run fun x => pure (H₀ x)) =
        ProbComp.eval ((compileLoop H₀ a B r st).run fun m => pure (g m))
  | 0, st => by
    unfold hmacLoop compileLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp <;> rfl
  | r' + 1, st => by
    unfold hmacLoop compileLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => rfl
    | inl p =>
      simp only [pure_bind]
      exact eval_hmacLoop_eq_compileLoop H₀ a g B r' (some (p.2, g p.1))

private theorem adv_hmac_extend_pw_le [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag) (f : M ⊕ Tag → Tag)
    (prog : ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Bool) :
    let bad (x : Salt × Bool × K × (Tag ⊕ M)) (_ : Tag) : Bool := decide (x.1 = a ∧ x.2.2.1 = k)
    (Game.advantage
      (ProbComp.eval (prog.run fun x => pure (Function.extend (hmacEmb a k) f H₀ x)))
      (ProbComp.eval (prog.run fun x => pure (H₀ x))) : ℝ≥0∞) ≤
      ((ProbComp.eval (prog.runLog fun x => pure (H₀ x))).map
        fun z => z.2.any fun p => bad p.1 p.2) true := by
  intro bad
  have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun x => PMF.pure (H₀ x))
    (fun x => PMF.pure (Function.extend (hmacEmb a k) f H₀ x)) bad fun x _ hx => by
      rw [hmacEmb_extend_ne a k f H₀ x fun h =>
        Bool.false_ne_true (hx.symm.trans (by simp [h, bad]))]).closeTo_run prog false).map
    Prod.fst
  rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
    interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
    show (fun x => PMF.pure (H₀ x)) = fun x => ProbComp.eval (pure (H₀ x)) from rfl,
    Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
    ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun x => pure (H₀ x)) bad prog,
    PMF.toOuterMeasure_map_apply] at hclose
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact hclose

private theorem avg_adv_hmac_extend_le [Fintype K] [Nonempty K] {q T : ℕ}
    (a : Salt) (H₀ : Salt × Bool × K × (Tag ⊕ M) → Tag) (f : M ⊕ Tag → Tag)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (∑ k : K, (PMF.uniformOfFintype K) k *
      (Game.advantage
        (ProbComp.eval ((saltedHmacRealLoop a k B q none).run
          fun x => pure (Function.extend (hmacEmb a k) f H₀ x)))
        (ProbComp.eval ((hmacLoop a (fun m => pure (f (Sum.inr (f (Sum.inl m))))) B q none).run
          fun x => pure (H₀ x))) : ℝ≥0∞)) ≤
      (((q + 1) * T : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
  classical
  let prog := hmacLoop a (fun m => pure (f (Sum.inr (f (Sum.inl m))))) B q none
  let bad (k : K) (x : Salt × Bool × K × (Tag ⊕ M)) (_ : Tag) : Bool :=
    decide (x.1 = a ∧ x.2.2.1 = k)
  let logμ := ProbComp.eval (prog.runLog fun x => pure (H₀ x))
  have hrew (k : K) :
      ProbComp.eval ((saltedHmacRealLoop a k B q none).run
        fun x => pure (Function.extend (hmacEmb a k) f H₀ x)) =
      ProbComp.eval (prog.run fun x => pure (Function.extend (hmacEmb a k) f H₀ x)) := by
    have hf : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by funext x; cases x <;> rfl
    simpa only [hf, Function.comp_apply] using
      eval_realLoop_extend_eq_pure a k H₀ (f ∘ Sum.inl) (f ∘ Sum.inr) B q none
  refine (Finset.sum_le_sum (g := fun k => (PMF.uniformOfFintype K) k *
      (logμ.map fun z => z.2.any fun p => bad k p.1 p.2) true) fun k _ =>
    mul_le_mul_of_nonneg_left (hrew k ▸ adv_hmac_extend_pw_le a k H₀ f prog) zero_le).trans ?_
  rw [show (∑ k : K, (PMF.uniformOfFintype K) k *
      (logμ.map fun z => z.2.any fun p => bad k p.1 p.2) true) =
      ((PMF.uniformOfFintype K).bind fun k =>
        logμ.map fun z => z.2.any fun p => bad k p.1 p.2) true by
    rw [PMF.bind_apply, tsum_fintype]]
  have hq : prog.IsQueryBounded ((q + 1) * T) := by
    simpa only [mul_zero, add_zero] using isQueryBounded_hmacLoop (cf := 0) a
      (fun _ => .pure _ 0) hB q none
  refine (Probability.PMF.bind_uniformOfFintype_map_true_le logμ
    (fun k z => z.2.any fun p => bad k p.1 p.2)
    ((((q + 1) * T : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card K))
    fun z hz => (MeasureTheory.measure_mono fun k hk => by
      have ⟨p, hp, ha, hk'⟩ : ∃ p ∈ z.2, p.1.1 = a ∧ p.1.2.2.1 = k := by simpa [bad] using hk
      exact List.mem_filterMap.mpr ⟨p, hp, by simp [ha, hk']⟩).trans
    ((Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le (z.2.filterMap fun p =>
      if p.1.1 = a then some p.1.2.2.1 else none)).trans
      (mul_le_mul_left (Nat.cast_le.mpr
        ((List.length_filterMap_le ..).trans (hq.length_runLog_le _ z hz))) _))).trans_eq
    (by simp [div_eq_mul_inv])

private theorem adv_decouple_goodKeys_le {P q T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (O : BitFixingOracle (Salt × Bool × K × (Tag ⊕ M)) Tag P) (a : Salt)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2.1
    let gReal (k : K) : Game := O.toPMF.bind fun H =>
      ProbComp.eval ((saltedHmacRealLoop a k B q none).run fun x => pure (H x))
    let g1 : Game := O.toPMF.bind fun H₀ => (uniformOracle (M ⊕ Tag) Tag).bind fun f =>
      ProbComp.eval ((hmacLoop a (fun m => pure (f (Sum.inr (f (Sum.inl m))))) B q none).run
        fun x => pure (H₀ x))
    (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gReal k) g1 : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  intro badKeys gReal g1
  let μ := O.toPMF.bind fun H₀ => (uniformOracle (M ⊕ Tag) Tag).map fun f => (H₀, f)
  let g0 (p : (Salt × Bool × K × (Tag ⊕ M) → Tag) × (M ⊕ Tag → Tag)) (k : K) : Game :=
    ProbComp.eval ((saltedHmacRealLoop a k B q none).run
      fun x => pure (Function.extend (hmacEmb a k) p.2 p.1 x))
  let g1p (p : (Salt × Bool × K × (Tag ⊕ M) → Tag) × (M ⊕ Tag → Tag)) : Game :=
    ProbComp.eval ((hmacLoop a (fun m => pure (p.2 (Sum.inr (p.2 (Sum.inl m))))) B q none).run
      fun x => pure (p.1 x))
  have hsum_enn : ∑ k ∈ Finset.univ \ badKeys, (PMF.uniformOfFintype K) k *
      (Game.advantage (gReal k) g1 : ℝ≥0∞) ≤ (((q + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card K := by
    refine (Finset.sum_le_sum (g := fun k => (PMF.uniformOfFintype K) k * ∑ p, μ p *
        (Game.advantage (g0 p k) (g1p p) : ℝ≥0∞)) fun k hk => mul_le_mul_of_nonneg_left (by
        rw [show gReal k = μ.bind (fun p => g0 p k) by
            dsimp only [gReal, g0]
            rw [← O.toPMF_bind_bind_extend (e := hmacEmb a k) (hmacEmb_injective a k)
              fun r hr => (Finset.mem_sdiff.mp hk).2 <| by
                cases r with
                | inl m => exact Finset.mem_image.mpr ⟨(a, false, k, Sum.inr m),
                    Finset.mem_filter.mpr ⟨hr, rfl⟩, rfl⟩
                | inr t => exact Finset.mem_image.mpr ⟨(a, true, k, Sum.inl t),
                    Finset.mem_filter.mpr ⟨hr, rfl⟩, rfl⟩]
            simp [μ, pmf_norm],
          show g1 = μ.bind g1p by simp [μ, g1, g1p, pmf_norm]]
        exact (Game.coe_advantage_bind_le_tsum μ _ _).trans_eq (tsum_fintype _)) zero_le).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le).trans ?_)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun p => μ p * ((((q + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card K))
      fun p _ => ?_).trans_eq (by rw [← Finset.sum_mul, show (∑ p, μ p) = 1 from by
        simpa [tsum_fintype] using μ.tsum_coe, one_mul])
    simp_rw [mul_left_comm ((PMF.uniformOfFintype K) _) (μ p), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (avg_adv_hmac_extend_le a p.1 p.2 hB) zero_le
  simpa only [ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ENNReal.coe_ne_top, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_mul,
    Probability.PMF.uniformOfFintype_apply_toReal, ENNReal.coe_toReal, ← Finset.mul_sum] using
    ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr
      (Fintype.card_ne_zero (α := K)))) hsum_enn

private theorem avg_salt_key_le {P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (O : BitFixingOracle (Salt × Bool × K × (Tag ⊕ M)) Tag P)
    (g₁ g₂ : Salt → K → Game) {ε : ℝ}
    (hgood : ∀ a : Salt,
      let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2.1
      (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (g₁ a k) (g₂ a k) : ℝ)
        ≤ ε) :
    (Game.advantage ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype K).bind (g₁ a))
      ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype K).bind (g₂ a)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) + ε := by
  have havg {α : Type} [Fintype α] [Nonempty α] (u v : α → Game) :
      (Game.advantage ((PMF.uniformOfFintype α).bind u) ((PMF.uniformOfFintype α).bind v) : ℝ) ≤
        (Fintype.card α : ℝ)⁻¹ * ∑ x : α, (Game.advantage (u x) (v x) : ℝ) := by
    simpa [NNReal.coe_div, NNReal.coe_sum, div_eq_inv_mul] using
      NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg u v)
  have hsalt (a : Salt) :
      (Game.advantage ((PMF.uniformOfFintype K).bind (g₁ a))
        ((PMF.uniformOfFintype K).bind (g₂ a)) : ℝ) ≤
      (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.2.1).card : ℝ) /
        (Fintype.card K : ℝ) + ε := by
    let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2.1
    have hpart : ∑ k : K, (Game.advantage (g₁ a k) (g₂ a k) : ℝ) =
        ∑ k ∈ badKeys, (Game.advantage (g₁ a k) (g₂ a k) : ℝ) +
          ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (g₁ a k) (g₂ a k) : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ badKeys)]
    have hbad : (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ badKeys, (Game.advantage (g₁ a k) (g₂ a k) : ℝ) ≤
        (badKeys.card : ℝ) / (Fintype.card K : ℝ) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun _ _ =>
        NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)).trans_eq (by simp)) (by positivity)
    have h := havg (g₁ a) (g₂ a)
    rw [hpart, mul_add] at h
    linarith [hgood a]
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.2.1).card ≤ P :=
    ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm).trans O.card_le
  have hS_ne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  refine (havg _ _).trans <| (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => hsalt a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hS_ne, mul_div_assoc', inv_mul_eq_div, div_div]
  gcongr
  exact_mod_cast hbad_sum

private theorem uniformOracle_sum_split [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] {ε : Type}
    (g : (M ⊕ Tag → Tag) → PMF ε) :
    (uniformOracle (M ⊕ Tag) Tag).bind g =
      (uniformOracle M Tag).bind fun fIn =>
        (uniformOracle Tag Tag).bind fun fOut => g (Sum.elim fIn fOut) := by
  have heq : (PMF.uniformOfFintype ((M → Tag) × (Tag → Tag))).map
      (Equiv.sumArrowEquivProdArrow M Tag Tag).symm = PMF.uniformOfFintype (M ⊕ Tag → Tag) :=
    Probability.PMF.uniformOfFintype_map_equiv _
  rw [uniformOracle, ← heq, PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod,
    PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rfl

private theorem bfrom_saltedHmacPRF_salt_le {P q T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (O : BitFixingOracle (Salt × Bool × K × (Tag ⊕ M)) Tag P) (a : Salt)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2.1
    let gR (k : K) : Game := O.toPMF.bind fun H =>
      ProbComp.eval ((saltedHmacRealLoop a k B q none).run fun x => pure (H x))
    let gRand : Game := O.toPMF.bind fun H₀ => (uniformOracle M Tag).bind fun rf =>
      ProbComp.eval ((saltedHmacRandLoop a rf B q none).run fun x => pure (H₀ x))
    (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gR k) gRand : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ) := by
  intro badKeys gR gRand
  let g1 : Game := O.toPMF.bind fun H₀ => (uniformOracle (M ⊕ Tag) Tag).bind fun f =>
    ProbComp.eval ((hmacLoop a (fun m => pure (f (Sum.inr (f (Sum.inl m))))) B q none).run
      fun x => pure (H₀ x))
  have h12 : (Game.advantage g1 gRand : ℝ) ≤ (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ) :=
    Game.advantage_bind_le O.toPMF _ _ fun H₀ => by
      rw [uniformOracle_sum_split]
      simp_rw [Sum.elim_inl, Sum.elim_inr, saltedHmacRandLoop,
        eval_hmacLoop_eq_compileLoop H₀ a _ B q none]
      exact advantage_compose_uniform_le _ (isQueryBounded_compileLoop H₀ a B q none)
  have htri : ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gR k) gRand : ℝ) ≤
      ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gR k) g1 : ℝ) +
      ((Finset.univ \ badKeys).card : ℝ) * ((q.choose 2 : ℝ) / (Fintype.card Tag : ℝ)) := by
    refine (Finset.sum_le_sum (g := fun k => (Game.advantage (gR k) g1 : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ)) fun k _ => ?_).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul])
    have ht : (Game.advantage (gR k) gRand : ℝ) ≤
        (Game.advantage (gR k) g1 : ℝ) + (Game.advantage g1 gRand : ℝ) := by
      exact_mod_cast Game.advantage_triangle (gR k) g1 gRand
    linarith [h12]
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (Fintype.card K : ℝ)⁻¹)
  rw [mul_add] at hmul
  have hdec := adv_decouple_goodKeys_le (q := q) O a B hB
  change (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gR k) g1 : ℝ) ≤
    (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) at hdec
  have hcard : (Fintype.card K : ℝ)⁻¹ * (((Finset.univ \ badKeys).card : ℝ) *
      ((q.choose 2 : ℝ) / (Fintype.card Tag : ℝ))) ≤ (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ) := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      ((inv_mul_le_one₀ (by exact_mod_cast Fintype.card_pos (α := K))).mpr
        (by exact_mod_cast Finset.card_le_univ _))
  linarith [hdec, hcard]

/-- **BF-ROM Salted Nested HMAC PRF Bound.** Holds unconditionally for all `P, q, T : Nat`
(including `P = 0`, `q = 0`, and `T = 0`). -/
public theorem bfrom_saltedHmacPRF_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {P q T : ℕ} (O : BitFixingOracle (Salt × Bool × K × (Tag ⊕ M)) Tag P)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedHmacRealExp q) B)
      (bfromGame O (saltedHmacRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ) := by
  have hreal : bfromGame O (saltedHmacRealExp q) B =
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype K).bind fun k =>
        O.toPMF.bind fun H =>
          ProbComp.eval ((saltedHmacRealLoop a k B q none).run fun x => pure (H x)) := by
    simp only [saltedHmacRealExp, bfromGame, evalAgainstOracle, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm ..)
  have hrand : bfromGame O (saltedHmacRandExp q) B =
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype K).bind fun _ =>
        O.toPMF.bind fun H => (uniformOracle M Tag).bind fun rf =>
          ProbComp.eval ((saltedHmacRandLoop a rf B q none).run fun x => pure (H x)) := by
    simp only [saltedHmacRandExp, bfromGame, evalAgainstOracle, uniformOracle, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const]
    rw [PMF.bind_comm]
  rw [hreal, hrand, add_assoc]
  exact avg_salt_key_le O _ _ fun a => bfrom_saltedHmacPRF_salt_le O a B hB

end BFROM

/-! ### `AI-ROM` and Asymptotic PRF Bounds -/

section AIROM

variable {Salt K M Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- **AI-ROM Salted Nested HMAC PRF Bound.** Valid for all `P >= 1` and `slack > 0`. -/
public theorem airom_saltedHmacPRF_le {S q T P : ℕ}
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedHmacRealGame q A) (saltedHmacRandGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedHmacRealExp q) (saltedHmacRandExp q)
    (fun _ hB => isQueryBounded_saltedHmacRealExp hB)
    (fun _ hB => (isQueryBounded_saltedHmacRandExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedHmacPRF_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Nested HMAC PRF Bound in the Factor-2 Regime
`(S + slack) * ((q + 1) * T + 2 * q) <= P`.** Valid even at `q = 0, T = 0, P = 0`. -/
public theorem airom_saltedHmacPRF_le_two {S q T P : ℕ}
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.advantage (saltedHmacRealGame q A) (saltedHmacRandGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hT0 : (q + 1) * T + 2 * q = 0
  · have hq0 : q = 0 := by omega
    subst hq0
    have heq : saltedHmacRealGame 0 A = saltedHmacRandGame 0 A := by
      simp only [saltedHmacRealGame, saltedHmacRandGame, airomGame, saltedHmacRealExp,
        saltedHmacRandExp, saltedHmacRealLoop, saltedHmacRandLoop, hmacLoop, run_bind, run_sample,
        ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const]
    rw [heq, Game.advantage_self, NNReal.coe_zero]
    positivity
  · have hT_pos : (0 : ℝ) < (((q + 1) * T + 2 * q : ℕ) : ℝ) :=
      by exact_mod_cast Nat.pos_of_ne_zero hT0
    have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have h1 := airom_saltedHmacPRF_le (q := q) A hA hP hslack
    have hlin := Real.add_one_le_exp
      (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ)))
    linarith [show 2 * (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
        (P : ℝ)) = 2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
        (P : ℝ) by ring]

private theorem airom_sqrt_step {S q T Scard Kcard Tcard : ℕ} {slack adv : ℝ}
    (hScard : 0 < Scard) (hKcard : 0 < Kcard) (hslack : 0 < slack)
    (hbd : ∀ P : ℕ, 1 ≤ P →
      adv ≤ (P : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) + (q.choose 2 : ℝ) / (Tcard : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + 2 * q : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack)) :
    let T_exp : ℝ := (((q + 1) * T + 2 * q : ℕ) : ℝ)
    let SK : ℝ := (Scard : ℝ) * (Kcard : ℝ)
    adv ≤ (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
      1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
      (q.choose 2 : ℝ) / (Tcard : ℝ) + (2 : ℝ) ^ (-slack) := by
  intro T_exp SK
  set num : ℝ := ((S : ℝ) + slack) * T_exp
  set P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
  have hSK_pos : 0 < SK := by positivity
  have hnum_nn : 0 ≤ num := by positivity
  have h1 := hbd P (le_max_left _ _)
  have hlin : 1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ))) ≤
      Real.log 2 * num / (P : ℝ) := by
    have h := Real.add_one_le_exp (-(Real.log 2 * num / (P : ℝ)))
    rw [show Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ) = Real.log 2 * num / (P : ℝ) by
      dsimp only [num]; ring]
    linarith
  have hP_ge : Real.sqrt (num * SK) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * SK) + 1 := by
    rw [show (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * SK)) : ℝ) by simp [P]]
    exact max_le (by linarith [Real.sqrt_nonneg (num * SK)])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hterm1 : (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK := by
    refine (div_le_div_of_nonneg_right hP_le hSK_pos.le).trans_eq ?_
    rw [add_div, Real.sqrt_div hnum_nn, Real.sqrt_mul hnum_nn]
    field_simp [(Real.sqrt_pos.mpr hSK_pos).ne', hSK_pos.ne']
    rw [mul_add, mul_left_comm, Real.mul_self_sqrt hSK_pos.le, mul_one]
  have hterm2 : 2 * (Real.log 2 * num / (P : ℝ)) ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    by_cases hnum0 : num = 0
    · simp [hnum0]
    · have hnum_pos : 0 < num := lt_of_le_of_ne hnum_nn (Ne.symm hnum0)
      have hdiv : num / (P : ℝ) ≤ Real.sqrt (num / SK) :=
        (div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr (mul_pos hnum_pos hSK_pos))
          hP_ge).trans_eq <| by
          rw [Real.sqrt_mul hnum_nn, Real.sqrt_div hnum_nn]
          field_simp [(Real.sqrt_pos.mpr hnum_pos).ne', (Real.sqrt_pos.mpr hSK_pos).ne']
          rw [Real.sq_sqrt hnum_pos.le]
      calc 2 * (Real.log 2 * num / (P : ℝ)) = 2 * Real.log 2 * (num / (P : ℝ)) := by ring
        _ ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by gcongr
  linarith

/-- **Balanced Square-Root `AI-ROM` Salted Nested HMAC PRF Bound.** Valid for all `S, q, T : Nat`
and `slack > 0`. -/
public theorem airom_saltedHmacPRF_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + 2 * q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedHmacRealGame q A) (saltedHmacRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Tag : ℝ) + (2 : ℝ) ^ (-slack) :=
  airom_sqrt_step Fintype.card_pos Fintype.card_pos hslack fun P hP =>
    airom_saltedHmacPRF_le (q := q) (P := P) A hA hP hslack

end AIROM

private theorem prf_asymp_step {S q T Scard Kcard Tcard n : ℕ} {adv : ℝ}
    (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard) (hT : 2 ^ n ≤ Tcard)
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
          ((Scard : ℝ) * (Kcard : ℝ))) +
      1 / ((Scard : ℝ) * (Kcard : ℝ)) + (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
      (q.choose 2 : ℝ) / (Tcard : ℝ) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (((q + 1) * T + 2 * q : ℕ) : ℝ)) +
      ((1 + (q + 1) * T + q * q : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left _ hS_pos)
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + 2 * q : ℕ) : ℝ) /
      ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) *
        (((q + 1) * T + 2 * q : ℕ) : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
    gcongr
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by linarith [Real.log_two_lt_one]
  have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have ht1 : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have ht2 : (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) ≤ (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr; exact_mod_cast hK
  have hch : q.choose 2 ≤ q * q := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : (q.choose 2 : ℝ) / (Tcard : ℝ) ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hT))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  linarith [show 1 / (2 : ℝ) ^ n + (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n +
      ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n =
      ((1 + (q + 1) * T + q * q : ℕ) : ℝ) / (2 : ℝ) ^ n by push_cast; ring]

/-- **Asymptotic `AI-ROM` Salted Nested HMAC PRF Security.** Accepts canonical `n`-bit parameters
`Salt n = K n = Tag n = BitString n` with `S n <= 2 ^ n`. -/
public theorem negligible_airom_saltedHmacPRF
    {Salt K M Tag State : ℕ → Type} {S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)] [∀ n, DecidableEq (Tag n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hTag : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Tag n))
    (A : ∀ n, AIROMAdversary (Salt n × Bool × K n × (Tag n ⊕ M n)) (Tag n) (S n)
      (Salt n × Option (State n × Tag n)) ((M n × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedHmacRealGame (q n) (A n))
      (saltedHmacRandGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + 2 * q n
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n + q n * q n
  have hpoly1 : PolynomiallyBounded poly1 :=
    ((hq.add (.const 1)).mul hT).add ((PolynomiallyBounded.const 2).mul hq)
  have hpoly2 : PolynomiallyBounded poly2 :=
    ((PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)).add (hq.mul hq)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedHmacRealGame (q n) (A n))
        (saltedHmacRandGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hTag] with n hKn hTn
    exact prf_asymp_step Fintype.card_pos hKn hTn
      (airom_saltedHmacPRF_le_sqrt (q := q n) (A n) (hA n)
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedHMAC
