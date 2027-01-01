/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Security
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic AI-ROM Security Lifts for Salted Hashed-ElGamal / ECIES

This module lifts the concrete `(S, T)`-`AI-ROM` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Security` to `Negligible` advantages using the
polynomial-factor bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)` via
`Cslib.Crypto.negligible_iff_eventually_le_inv_pow`. Consequently, the `BF-ROM` `CDH` assumption
`hCDH` only ever quantifies over polynomially bounded `(P, Q)` rather than exponential `P`.

## Main results

* `Cslib.Crypto.AIROM.SaltedECIES.negligible_airom_saltedECIESRealRand`: asymptotic `IND$-CPA`
  security in the `AI-ROM`.
* `Cslib.Crypto.AIROM.SaltedECIES.negligible_airom_saltedECIESLR`: asymptotic left-vs-right
  `IND-CPA` security in the `AI-ROM`.
-/

namespace Cslib.Crypto.AIROM.SaltedECIES

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

private theorem poly_mul_negligible {f : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hf : PolynomiallyBounded f) (hε : Negligible ε) :
    Negligible (fun n => (f n : ℝ≥0) * ε n) := by
  obtain ⟨c, hbd⟩ := hf
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp hε (c + k), hbd,
    Filter.eventually_ge_atTop 1] with n hεn hf_le h1
  have hn_pos : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast h1
  calc (f n : ℝ≥0) * ε n ≤ (n : ℝ≥0) ^ c * (1 / (n : ℝ≥0) ^ (c + k)) :=
        mul_le_mul' (by exact_mod_cast hf_le) hεn
    _ = 1 / (n : ℝ≥0) ^ k := by
        rw [pow_add]
        field_simp [hn_pos.ne']

private theorem ecies_airom_term3_le {S T d n : ℕ} (hn8 : 8 ≤ n) :
    let P_d := (n + 1) ^ (d + 1) * (S + n + 1) * (2 * T + 1)
    2 * (1 - Real.exp
      (-(Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 1 : ℕ) : ℝ) / (P_d : ℝ)))) ≤
      (1 / 4 : ℝ) / (n : ℝ) ^ d := by
  intro P_d
  have hlin := Real.add_one_le_exp
    (-(Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 1 : ℕ) : ℝ) / (P_d : ℝ)))
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnum_eq : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 1 : ℕ) : ℝ) / (P_d : ℝ) =
      1 / ((n : ℝ) + 1) ^ (d + 1) := by
    simp only [P_d]
    push_cast
    have hA : (S : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
    have hB : 2 * (T : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hA, hB]
    ring
  have hpow : 8 * (n : ℝ) ^ d ≤ ((n : ℝ) + 1) ^ (d + 1) := by
    rw [pow_succ']
    exact mul_le_mul (by linarith [show (8 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn8])
      (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity) (by positivity)
  have hfrac : 2 / ((n : ℝ) + 1) ^ (d + 1) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have harg : Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 1 : ℕ) : ℝ) / (P_d : ℝ) ≤
      1 / ((n : ℝ) + 1) ^ (d + 1) := by
    rw [← hnum_eq]
    calc Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 1 : ℕ) : ℝ) / (P_d : ℝ)
        = Real.log 2 * (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 1 : ℕ) : ℝ) / (P_d : ℝ)) := by
          ring
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := one_mul _
  have h2arg : 2 * (Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 1 : ℕ) : ℝ) / (P_d : ℝ))
      ≤ 2 / ((n : ℝ) + 1) ^ (d + 1) := by
    have := mul_le_mul_of_nonneg_left harg (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [mul_one_div] using this
  linarith [hlin, h2arg, hfrac]

private def mapOnline {Salt G State Req₁ Req₂ : Type} {mLen S : ℕ}
    (f : Req₁ → Req₂) (A : SaltedECIESAdversary Salt G State Req₁ mLen S) :
    SaltedECIESAdversary Salt G State Req₂ mLen S :=
  { preprocess := A.preprocess
    online := fun σ c => A.online σ c >>= fun
      | Sum.inl (p, st) => pure (Sum.inl (f p, st))
      | Sum.inr b => pure (Sum.inr b) }

private theorem mapOnline_isQueryBounded {Salt G State Req₁ Req₂ : Type} {mLen S T : ℕ}
    (f : Req₁ → Req₂) (A : SaltedECIESAdversary Salt G State Req₁ mLen S)
    (hA : A.IsQueryBounded T) :
    (mapOnline f A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ c => by
    dsimp only [mapOnline]
    exact ((hA.online_bounded σ c).bind (m := 0) fun r => by
      cases r with
      | inl p => exact .pure (Sum.inl (f p.1, p.2)) 0
      | inr b => exact .pure (Sum.inr b) 0).mono (Nat.add_zero T).le

private theorem realLoop_mapOnline {Salt G State Req₁ Req₂ : Type} {q mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (f : Req₁ → Req₂) (sel : Req₂ → BitString mLen)
    (a : Salt) (x r : ZMod q)
    (B : SaltedECIESOnline Salt G State Req₁ mLen) :
    saltedECIESRealLoop g sel a x r
      (fun c => B c >>= fun
        | Sum.inl (p, st) => pure (Sum.inl (f p, st))
        | Sum.inr b => pure (Sum.inr b)) =
      saltedECIESRealLoop g (sel ∘ f) a x r B := by
  unfold saltedECIESRealLoop
  simp only [bind_assoc]
  refine congrArg (Bind.bind (B (a, x • g, none))) (funext fun resp => ?_)
  cases resp with
  | inr b => simp only [pure_bind]
  | inl p =>
    dsimp only
    refine congrArg (Bind.bind (ProbOracleComp.query (a, x • g, r • g, (r * x) • g)))
      (funext fun pad => ?_)
    refine congrArg (Bind.bind (B (a, x • g, some (p.2, (r • g, sel (f p.1) + pad)))))
      (funext fun resp2 => ?_)
    cases resp2 with
    | inl q => simp only [pure_bind]
    | inr b => simp only [pure_bind]

private theorem randLoop_mapOnline {Salt G State Req₁ Req₂ : Type} {q mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (f : Req₁ → Req₂) (a : Salt) (x r : ZMod q)
    (B : SaltedECIESOnline Salt G State Req₁ mLen) :
    saltedECIESRandLoop g a x r
      (fun c => B c >>= fun
        | Sum.inl (p, st) => pure (Sum.inl (f p, st))
        | Sum.inr b => pure (Sum.inr b)) =
      saltedECIESRandLoop g a x r B := by
  unfold saltedECIESRandLoop
  simp only [bind_assoc]
  refine congrArg (Bind.bind (B (a, x • g, none))) (funext fun resp => ?_)
  cases resp with
  | inr b => simp only [pure_bind]
  | inl p =>
    dsimp only
    refine congrArg (Bind.bind (ProbOracleComp.sample ($ᵗ BitString mLen)))
      (funext fun ct => ?_)
    refine congrArg (Bind.bind (B (a, x • g, some (p.2, (r • g, ct)))))
      (funext fun resp2 => ?_)
    cases resp2 with
    | inl q => simp only [pure_bind]
    | inr b => simp only [pure_bind]

private theorem le_quarter_inv_pow {x : ℝ} {y : ℝ≥0} {n d : ℕ}
    (hxy : 4 * x = (y : ℝ)) (hy : y ≤ 1 / (n : ℝ≥0) ^ d) :
    x ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by
  have hyr : (y : ℝ) ≤ 1 / (n : ℝ) ^ d := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_natCast]
      using NNReal.coe_le_coe.mpr hy
  linarith [hxy, hyr, show (1 / 4 : ℝ) / (n : ℝ) ^ d = (1 / (n : ℝ) ^ d) / 4 by ring]

section Asymptotic

variable {Salt G State : ℕ → Type} {q mLen S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Module (ZMod (q n)) (G n)] [∀ n, NeZero (q n)]

/-- **Asymptotic `AI-ROM` `IND$-CPA` Security for Salted Hashed-ElGamal.**
Uses the polynomial-factor bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)` so `hCDH` only ever quantifies over
polynomially bounded `(P, Q)`. -/
public theorem negligible_airom_saltedECIESRealRand
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective (fun k : ZMod (q n) => k • g n))
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hSaltq : Negligible (fun n => ((Fintype.card (Salt n) * (q n) ^ 2 : ℕ) : ℝ≥0)⁻¹))
    (hCDH : ∀ P Q : ℕ → ℕ, PolynomiallyBounded P → PolynomiallyBounded Q →
      Negligible (fun n => bfromMaxSucc (SaltedECIESDomain (Salt n) (G n)) (BitString (mLen n))
        (P n) (Q n) (saltedCDHExp (q n) (g n))))
    (A : ∀ n, SaltedECIESAdversary (Salt n) (G n) (State n) (BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedECIESRealGame (q n) (g n) (A n))
      (saltedECIESRandGame (q n) (g n) (A n))) := by
  refine negligible_iff_eventually_le_inv_pow.mpr fun d => ?_
  let P_d : ℕ → ℕ := fun n => (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)
  have hP_poly : PolynomiallyBounded P_d :=
    (((PolynomiallyBounded.id.add (.const 1)).pow (d + 1)).mul
      ((hS.add .id).add (.const 1))).mul (((PolynomiallyBounded.const 2).mul hT).add (.const 1))
  have hcdh_d := hCDH P_d (fun n => 2 * T n) hP_poly ((PolynomiallyBounded.const 2).mul hT)
  have h1_neg := poly_mul_negligible ((PolynomiallyBounded.const 4).mul hP_poly) hSaltq
  have h2_neg := poly_mul_negligible ((PolynomiallyBounded.const 8).mul hT) hcdh_d
  have h4_neg := poly_mul_negligible (.const 4) negligible_inv_two_pow
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp h1_neg d,
    negligible_iff_eventually_le_inv_pow.mp h2_neg d,
    negligible_iff_eventually_le_inv_pow.mp h4_neg d,
    Filter.eventually_ge_atTop 8] with n h1n h2n h4n hn8
  have hP_pos : 1 ≤ P_d n :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hb := airom_saltedECIESRealRand_le (g n) (hg n) (A n) (hA n) hP_pos
    (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
  have ht1 : (P_d n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2) ≤
      (1 / 4 : ℝ) / (n : ℝ) ^ d := le_quarter_inv_pow (by
    push_cast
    ring) h1n
  have ht2 : 2 * (T n : ℝ) * (bfromMaxSucc (SaltedECIESDomain (Salt n) (G n))
      (BitString (mLen n)) (P_d n) (2 * T n) (saltedCDHExp (q n) (g n)) : ℝ) ≤
      (1 / 4 : ℝ) / (n : ℝ) ^ d := le_quarter_inv_pow (by
    push_cast
    ring) h2n
  have ht3 := ecies_airom_term3_le (S := S n) (T := T n) (d := d) hn8
  have ht4 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d :=
    (show (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ n)⁻¹ by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_succ]
      exact inv_anti₀ (by positivity) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity])
    ).trans (le_quarter_inv_pow (by
      push_cast
      ring) h4n)
  change (Game.advantage (saltedECIESRealGame (q n) (g n) (A n))
    (saltedECIESRandGame (q n) (g n) (A n)) : ℝ) ≤ (1 / (n : ℝ≥0) ^ d : ℝ)
  have hsum : (1 / 4 : ℝ) / (n : ℝ) ^ d + (1 / 4 : ℝ) / (n : ℝ) ^ d +
      (1 / 4 : ℝ) / (n : ℝ) ^ d + (1 / 4 : ℝ) / (n : ℝ) ^ d = 1 / (n : ℝ) ^ d := by ring
  have hrhs : (1 / (n : ℝ≥0) ^ d : ℝ) = 1 / (n : ℝ) ^ d := by
    simp only [NNReal.coe_natCast]
  linarith [hb, ht1, ht2, ht3, ht4, hsum, hrhs]

/-- **Asymptotic `AI-ROM` Left-vs-Right `IND-CPA` Security for Salted Hashed-ElGamal.** -/
public theorem negligible_airom_saltedECIESLR
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective (fun k : ZMod (q n) => k • g n))
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hSaltq : Negligible (fun n => ((Fintype.card (Salt n) * (q n) ^ 2 : ℕ) : ℝ≥0)⁻¹))
    (hCDH : ∀ P Q : ℕ → ℕ, PolynomiallyBounded P → PolynomiallyBounded Q →
      Negligible (fun n => bfromMaxSucc (SaltedECIESDomain (Salt n) (G n)) (BitString (mLen n))
        (P n) (Q n) (saltedCDHExp (q n) (g n))))
    (A : ∀ n, SaltedECIESAdversary (Salt n) (G n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedECIESLRGame (q n) (g n) false (A n))
      (saltedECIESLRGame (q n) (g n) true (A n))) := by
  have hnegL := negligible_airom_saltedECIESRealRand g hg hS hT hSaltq hCDH
    (fun n => mapOnline Prod.fst (A n)) fun n => mapOnline_isQueryBounded Prod.fst (A n) (hA n)
  have hnegR := negligible_airom_saltedECIESRealRand g hg hS hT hSaltq hCDH
    (fun n => mapOnline Prod.snd (A n)) fun n => mapOnline_isQueryBounded Prod.snd (A n) (hA n)
  refine negligible_iff_eventually_le_inv_pow.mpr fun d => ?_
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp (hnegL.add hnegR) d] with n hn
  have heq_rand : saltedECIESRandGame (q n) (g n) (mapOnline Prod.fst (A n)) =
      saltedECIESRandGame (q n) (g n) (mapOnline Prod.snd (A n)) := by
    simp only [saltedECIESRandGame, airomGame, saltedECIESRandExp, mapOnline, randLoop_mapOnline]
  have heqL : saltedECIESLRGame (q n) (g n) false (A n) =
      saltedECIESRealGame (q n) (g n) (mapOnline Prod.fst (A n)) := by
    simp only [saltedECIESLRGame, saltedECIESRealGame, airomGame, saltedECIESLRExp,
      saltedECIESRealExp, mapOnline, realLoop_mapOnline]
    rfl
  have heqR : saltedECIESLRGame (q n) (g n) true (A n) =
      saltedECIESRealGame (q n) (g n) (mapOnline Prod.snd (A n)) := by
    simp only [saltedECIESLRGame, saltedECIESRealGame, airomGame, saltedECIESLRExp,
      saltedECIESRealExp, mapOnline, realLoop_mapOnline]
    rfl
  refine le_trans ?_ hn
  rw [heqL, heqR]
  have htri := Game.advantage_triangle
    (saltedECIESRealGame (q n) (g n) (mapOnline Prod.fst (A n)))
    (saltedECIESRandGame (q n) (g n) (mapOnline Prod.fst (A n)))
    (saltedECIESRealGame (q n) (g n) (mapOnline Prod.snd (A n)))
  exact htri.trans_eq (congrArg₂ (· + ·) rfl (by
    rw [heq_rand, Game.advantage_comm]))

private example
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective (fun k : ZMod (q n) => k • g n))
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hSaltq : Negligible (fun n => ((Fintype.card (Salt n) * (q n) ^ 2 : ℕ) : ℝ≥0)⁻¹))
    (hCDH : ∀ P Q : ℕ → ℕ, PolynomiallyBounded P → PolynomiallyBounded Q →
      Negligible (fun n => bfromMaxSucc (SaltedECIESDomain (Salt n) (G n)) (BitString (mLen n))
        (P n) (Q n) (saltedCDHExp (q n) (g n))))
    (A : ∀ n, SaltedECIESAdversary (Salt n) (G n) (State n) (BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage
      (saltedECIESRealGame (q n) (g n) (A n))
      (saltedECIESRandGame (q n) (g n) (A n))) :=
  negligible_airom_saltedECIESRealRand g hg hS hT hSaltq hCDH A hA

end Asymptotic

end Cslib.Crypto.AIROM.SaltedECIES
