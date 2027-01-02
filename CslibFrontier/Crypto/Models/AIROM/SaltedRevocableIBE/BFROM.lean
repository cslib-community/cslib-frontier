/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.TargetGame
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Planting

/-!
# Bit-Fixing Random Oracle Bounds for Salted Revocable IBE

Establishes concrete `(P, T)`-`BF-ROM` adaptive `IND-RID-CPA` security bounds for the Boneh-Franklin
salted revocable IBE scheme over a bilinear pairing `pair : G1 ->_l[F] G2 ->_l[F] Gt`:

* **Unconditional `T = 0` bounds**: `bfrom_saltedRevIbe_real_rand_zero_le` and
  `bfrom_saltedRevIbe_lr_zero_le` bound the `(P, 0)`-`BF-ROM` Real-vs-Random and Left-vs-Right
  advantages unconditionally by `P / |Salt|`, without requiring a `G2` generator assumption.
* **Conditional `(P, T)`-`BF-ROM` BDH reduction steps**: `bfrom_saltedRevIbe_real_rand_le_of_bdh_le`
  and `bfrom_saltedRevIbe_lr_le_of_bdh_le` bound adaptive `IND-RID-CPA` advantage against any
  `P`-bit-fixing oracle `O` by `P / |Salt| + 2 * (Q + 1) * Q * epsBdh` (Real-vs-Random) and
  `P / |Salt| + 4 * (Q + 1) * Q * epsBdh` (Left-vs-Right, charging `P / |Salt|` only once), where
  `Q = revIbeAdvQueries q1 q2 T`, assuming `saltedRevIbeBDHGame` succeeds with probability at most
  `epsBdh` against `O` and `B`.

Note on scope (tracking issue #25914): these are concrete per-adversary `BF-ROM` reduction steps
without an adversary complexity class or reduction efficiency certificate.

## Main results

* `Cslib.Crypto.AIROM.SaltedRevocableIBE.bfrom_saltedRevIbe_real_rand_zero_le`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.bfrom_saltedRevIbe_lr_zero_le`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.bfrom_saltedRevIbe_real_rand_le_of_bdh_le`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.bfrom_saltedRevIbe_lr_le_of_bdh_le`
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE

open Cslib.Probability Cslib.ProbOracleComp Internal
open scoped ENNReal NNReal Probability

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Id] [DecidableEq Id]
  [Fintype Epoch] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]

/-! ### Bit-Fixing Salt-Collision Accounting and Game Factorizations -/

omit [Field F] [Fintype F] [DecidableEq F] [Fintype Id] [DecidableEq Id]
  [Fintype Epoch] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ] in
private theorem fixed_salt_mass_le {P : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P) :
    let badSalt : Finset Salt := O.fixed.image Prod.fst
    (∑' a : Salt, PMF.uniformOfFintype Salt a * if a ∈ badSalt then (1 : ℝ≥0∞) else 0) ≤
      (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) := by
  intro badSalt
  have hcard : badSalt.card ≤ P := Finset.card_image_le.trans O.card_le
  rw [tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le

private theorem bfromGame_selExp_eq {P : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString mLen)
    (q₁ q₂ : ℕ) (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    bfromGame O (saltedRevIbeSelExp (F := F) pair g₁ sel q₁ q₂) B =
      (PMF.uniformOfFintype Fˣ).bind fun msk =>
      (PMF.uniformOfFintype Fˣ).bind fun r =>
      (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H =>
          ProbComp.eval ((saltedRevIbeRealBody pair g₁ sel q₁ q₂ (msk : F) (r : F) a B).run
            fun x => pure (H x)) := by
  unfold bfromGame evalAgainstOracle saltedRevIbeSelExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun msk => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [PMF.bind_comm]

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem bfromGame_randExp_eq {P : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (g₁ : G₁) (q₁ q₂ : ℕ) (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    bfromGame O (saltedRevIbeRandExp (F := F) g₁ q₁ q₂) B =
      (PMF.uniformOfFintype Fˣ).bind fun msk =>
      (PMF.uniformOfFintype Fˣ).bind fun r =>
      (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H =>
          ProbComp.eval ((saltedRevIbeRandBody g₁ q₁ q₂ (msk : F) (r : F) a B).run
            fun x => pure (H x)) := by
  unfold bfromGame evalAgainstOracle saltedRevIbeRandExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun msk => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [PMF.bind_comm]

omit [Fintype Id] [DecidableEq Id] [Fintype Epoch] [DecidableEq Epoch] [LE Epoch]
  [DecidableLE Epoch] [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ] in
private theorem bfrom_advantage_fresh_le {P : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (c : ℝ≥0∞) (G₁p G₂p : Fˣ → Fˣ → Salt → PMF Bool) (hit : Fˣ → Fˣ → Salt → PMF Bool)
    (hfresh : ∀ msk r a, (∀ tag, (a, tag) ∉ O.fixed) →
      (Game.advantage (G₁p msk r a) (G₂p msk r a) : ℝ≥0∞) ≤ c * hit msk r a true) :
    (Game.advantage
      ((PMF.uniformOfFintype Fˣ).bind fun msk =>
       (PMF.uniformOfFintype Fˣ).bind fun r =>
       (PMF.uniformOfFintype Salt).bind fun a => G₁p msk r a)
      ((PMF.uniformOfFintype Fˣ).bind fun msk =>
       (PMF.uniformOfFintype Fˣ).bind fun r =>
       (PMF.uniformOfFintype Salt).bind fun a => G₂p msk r a) : ℝ≥0∞) ≤
      (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) +
      c * ((PMF.uniformOfFintype Fˣ).bind fun msk =>
           (PMF.uniformOfFintype Fˣ).bind fun r =>
           (PMF.uniformOfFintype Salt).bind fun a =>
             if a ∈ O.fixed.image Prod.fst then PMF.pure false else hit msk r a) true := by
  let badSalt : Finset Salt := O.fixed.image Prod.fst
  have havg {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) (g : α → ℝ≥0∞)
      (hfg : ∀ x, f x ≤ (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) + c * g x) :
      (∑' x : α, PMF.uniformOfFintype α x * f x) ≤
        (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) + c * ∑' x : α, PMF.uniformOfFintype α x * g x := by
    refine (tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (hfg x) zero_le).trans (le_of_eq ?_)
    simp_rw [mul_add, mul_left_comm (PMF.uniformOfFintype α _)]
    rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul, ENNReal.tsum_mul_left]
  refine (Game.coe_advantage_bind_le_tsum _ _ _).trans ?_
  rw [PMF.bind_apply]
  refine havg _ _ fun msk => (Game.coe_advantage_bind_le_tsum _ _ _).trans ?_
  rw [PMF.bind_apply]
  refine havg _ _ fun r => (Game.coe_advantage_bind_le_tsum _ _ _).trans ?_
  rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  calc (∑' a : Salt, PMF.uniformOfFintype Salt a *
          (Game.advantage (G₁p msk r a) (G₂p msk r a) : ℝ≥0∞))
      ≤ ∑' a : Salt, (PMF.uniformOfFintype Salt a * (if a ∈ badSalt then (1 : ℝ≥0∞) else 0) +
          c * (PMF.uniformOfFintype Salt a *
            (if a ∈ badSalt then PMF.pure false else hit msk r a) true)) := by
        refine tsum_le_tsum fun a => ?_
        rw [← mul_left_comm, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases ha : a ∈ badSalt
        · simp only [ha, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, mul_zero, add_zero]
          exact ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)
        · simp only [ha, ↓reduceIte, zero_add]
          exact hfresh msk r a fun tag hmem => ha (Finset.mem_image.mpr ⟨(a, tag), hmem, rfl⟩)
    _ = (∑' a : Salt, PMF.uniformOfFintype Salt a * (if a ∈ badSalt then 1 else 0)) +
          ∑' a : Salt, c * (PMF.uniformOfFintype Salt a *
            (if a ∈ badSalt then PMF.pure false else hit msk r a) true) :=
        CompleteLattice.summable.tsum_add CompleteLattice.summable
    _ ≤ _ := add_le_add (fixed_salt_mass_le O) le_rfl

private theorem bfrom_sel_rand_ennreal_le {P : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString mLen)
    (q₁ q₂ : ℕ) (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    (Game.advantage (bfromGame O (saltedRevIbeSelExp (F := F) pair g₁ sel q₁ q₂) B)
      (bfromGame O (saltedRevIbeRandExp (F := F) g₁ q₁ q₂) B) : ℝ≥0∞) ≤
      (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) +
      ((PMF.uniformOfFintype Fˣ).bind fun msk =>
       (PMF.uniformOfFintype Fˣ).bind fun r =>
       (PMF.uniformOfFintype Salt).bind fun a =>
         if a ∈ O.fixed.image Prod.fst then PMF.pure false
         else O.toPMF.bind fun H =>
           ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ (msk : F) (r : F) a B H)) true := by
  rw [bfromGame_selExp_eq O pair g₁ sel q₁ q₂ B, bfromGame_randExp_eq O g₁ q₁ q₂ B]
  have h := bfrom_advantage_fresh_le (F := F) O 1
    (fun msk r a => O.toPMF.bind fun H =>
      ProbComp.eval ((saltedRevIbeRealBody pair g₁ sel q₁ q₂ (msk : F) (r : F) a B).run
        fun x => pure (H x)))
    (fun msk r a => O.toPMF.bind fun H =>
      ProbComp.eval ((saltedRevIbeRandBody g₁ q₁ q₂ (msk : F) (r : F) a B).run
        fun x => pure (H x)))
    (fun msk r a => O.toPMF.bind fun H =>
      ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ (msk : F) (r : F) a B H))
    (fun msk r a hfresh => by
      rw [one_mul]
      exact adv_realBody_randBody_le_idealHit O pair g₁ sel q₁ q₂ (msk : F) (r : F) a hfresh B)
  rw [one_mul] at h
  exact h

private theorem bfrom_lr_ennreal_le {P : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen) mLen) :
    (Game.advantage (bfromGame O (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ false) B)
      (bfromGame O (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ true) B) : ℝ≥0∞) ≤
      (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) +
      2 * ((PMF.uniformOfFintype Fˣ).bind fun msk =>
       (PMF.uniformOfFintype Fˣ).bind fun r =>
       (PMF.uniformOfFintype Salt).bind fun a =>
         if a ∈ O.fixed.image Prod.fst then PMF.pure false
         else O.toPMF.bind fun H =>
           ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ (msk : F) (r : F) a B H)) true := by
  have hL : bfromGame O (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ false) B =
      bfromGame O (saltedRevIbeSelExp (F := F) pair g₁ (fun p => cond false p.2 p.1) q₁ q₂) B :=
    rfl
  have hR : bfromGame O (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ true) B =
      bfromGame O (saltedRevIbeSelExp (F := F) pair g₁ (fun p => cond true p.2 p.1) q₁ q₂) B :=
    rfl
  rw [hL, hR, bfromGame_selExp_eq O pair g₁ _ q₁ q₂ B, bfromGame_selExp_eq O pair g₁ _ q₁ q₂ B]
  refine bfrom_advantage_fresh_le O 2 _ _ _ (fun msk r a hfresh => ?_)
  let brand := O.toPMF.bind fun H =>
    ProbComp.eval ((saltedRevIbeRandBody g₁ q₁ q₂ (msk : F) (r : F) a B).run fun x => pure (H x))
  refine (ENNReal.coe_le_coe.mpr (Game.advantage_triangle _ brand _)).trans ?_
  rw [ENNReal.coe_add, two_mul, Game.advantage_comm brand]
  exact add_le_add
    (adv_realBody_randBody_le_idealHit O pair g₁ _ q₁ q₂ (msk : F) (r : F) a hfresh B)
    (adv_realBody_randBody_le_idealHit O pair g₁ _ q₁ q₂ (msk : F) (r : F) a hfresh B)

/-! ### Unconditional `T = 0` `(P, 0)`-`BF-ROM` Bounds -/

private theorem idealHit_fresh_eq_zero_of_zero_queries {P : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    ((PMF.uniformOfFintype Fˣ).bind fun msk =>
     (PMF.uniformOfFintype Fˣ).bind fun r =>
     (PMF.uniformOfFintype Salt).bind fun a =>
       if a ∈ O.fixed.image Prod.fst then PMF.pure false
       else O.toPMF.bind fun H =>
         ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ (msk : F) (r : F) a B H)) true = 0 := by
  simp only [PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun msk => ?_
  simp only [mul_eq_zero]
  right
  refine tsum_eq_zero_iff.mpr fun r => ?_
  simp only [mul_eq_zero]
  right
  refine tsum_eq_zero_iff.mpr fun a => ?_
  simp only [mul_eq_zero]
  right
  split_ifs
  · simp
  · simp [PMF.bind_apply, eval_revIbeIdealHitBody_eq_zero_of_zero_queries pair g₁ q₁ q₂ _ _ a hB]

/-- **Unconditional `(P, 0)`-`BF-ROM` Real-vs-Random Bound.** Against any `P`-bit-fixing oracle `O`,
any zero-query (`T = 0` RO queries per round) adaptive `IND-RID-CPA` adversary has Real-vs-Random
advantage at most `P / |Salt|`. Requires no `G2` generator assumption. -/
public theorem bfrom_saltedRevIbe_real_rand_zero_le {P : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage
      (bfromGame O (saltedRevIbeRealExp (F := F) pair g₁ q₁ q₂) B)
      (bfromGame O (saltedRevIbeRandExp (F := F) g₁ q₁ q₂) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  have hreal : bfromGame O (saltedRevIbeRealExp (F := F) pair g₁ q₁ q₂) B =
      bfromGame O (saltedRevIbeSelExp (F := F) pair g₁ id q₁ q₂) B := rfl
  rw [hreal]
  have hle := bfrom_sel_rand_ennreal_le O pair g₁ id q₁ q₂ B
  rw [idealHit_fresh_eq_zero_of_zero_queries O pair g₁ q₁ q₂ hB, add_zero] at hle
  have htop : (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top P) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono htop hle

/-- **Unconditional `(P, 0)`-`BF-ROM` Left-vs-Right Bound.** Against any `P`-bit-fixing oracle `O`,
any zero-query (`T = 0` RO queries per round) adaptive `IND-RID-CPA` adversary has Left-vs-Right
advantage at most `P / |Salt|`. Requires no `G2` generator assumption. -/
public theorem bfrom_saltedRevIbe_lr_zero_le {P : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage
      (bfromGame O (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ false) B)
      (bfromGame O (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ true) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  have hle := bfrom_lr_ennreal_le O pair g₁ q₁ q₂ B
  rw [idealHit_fresh_eq_zero_of_zero_queries O pair g₁ q₁ q₂ hB, mul_zero, add_zero] at hle
  have htop : (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top P) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono htop hle

/-! ### Conditional `(P, T)`-`BF-ROM` BDH Reduction Steps -/

private theorem idealHit_fresh_le_bdh {P T : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ((PMF.uniformOfFintype Fˣ).bind fun msk =>
     (PMF.uniformOfFintype Fˣ).bind fun r =>
     (PMF.uniformOfFintype Salt).bind fun a =>
       if a ∈ O.fixed.image Prod.fst then PMF.pure false
       else O.toPMF.bind fun H =>
         ProbComp.eval (revIbeIdealHitBody pair g₁ q₁ q₂ (msk : F) (r : F) a B H)) true ≤
      ((2 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ≥0∞) *
        (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O B) : ℝ≥0∞) := by
  by_cases hT : 0 < T
  · have hQ : 0 < revIbeAdvQueries q₁ q₂ T := Nat.mul_pos (by omega) hT
    have : Nonempty (Fin (revIbeAdvQueries q₁ q₂ T)) := ⟨⟨0, hQ⟩⟩
    rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    unfold saltedRevIbeBDHGame
    simp only [hT, ↓reduceDIte]
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun msk => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun r => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_comm (PMF.uniformOfFintype F) (PMF.uniformOfFintype Salt)]
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases ha : a ∈ O.fixed.image Prod.fst
    · simp [ha]
    · simp only [ha, ↓reduceIte]
      exact eval_idealHit_le_bdh_on_fresh O pair g₁ g₂ hg₂ q₁ q₂ hT msk r a
        (fun tag hmem => ha (Finset.mem_image.mpr ⟨(a, tag), hmem, rfl⟩)) hB
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    rw [idealHit_fresh_eq_zero_of_zero_queries O pair g₁ q₁ q₂ hB]
    exact zero_le

omit [DecidableEq Salt] in
private theorem bfrom_toReal_add_mul {P : ℕ} {G₁p G₂p : PMF Bool} {k : ℕ} {p : ℝ≥0}
    (hle : (Game.advantage G₁p G₂p : ℝ≥0∞) ≤
      (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) + (k : ℝ≥0∞) * (p : ℝ≥0∞)) :
    (Game.advantage G₁p G₂p : ℝ) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + (k : ℝ) * (p : ℝ) := by
  have hdiv : (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top P) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hmul : (k : ℝ≥0∞) * (p : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ENNReal.coe_ne_top
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdiv, hmul⟩) hle
  simpa only [ENNReal.coe_toReal, ENNReal.toReal_add hdiv hmul, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_natCast] using hreal

private theorem bfrom_saltedRevIbe_real_rand_le {P T : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedRevIbeRealExp (F := F) pair g₁ q₁ q₂) B)
      (bfromGame O (saltedRevIbeRandExp (F := F) g₁ q₁ q₂) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
      ((2 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ) *
        (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O B) : ℝ) := by
  have hreal : bfromGame O (saltedRevIbeRealExp (F := F) pair g₁ q₁ q₂) B =
      bfromGame O (saltedRevIbeSelExp (F := F) pair g₁ id q₁ q₂) B := rfl
  rw [hreal]
  exact bfrom_toReal_add_mul <| (bfrom_sel_rand_ennreal_le O pair g₁ id q₁ q₂ B).trans
    (add_le_add le_rfl (idealHit_fresh_le_bdh O pair g₁ g₂ hg₂ q₁ q₂ hB))

private theorem bfrom_saltedRevIbe_lr_le {P T : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ false) B)
      (bfromGame O (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ true) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
      ((4 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ) *
        (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O B) : ℝ) := by
  have hle := (bfrom_lr_ennreal_le O pair g₁ q₁ q₂ B).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (idealHit_fresh_le_bdh O pair g₁ g₂ hg₂ q₁ q₂ hB) zero_le))
  have hmul : (2 : ℝ≥0∞) *
      (((2 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ≥0∞) *
        (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O B) : ℝ≥0∞)) =
      ((4 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ≥0∞) *
        (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O B) : ℝ≥0∞) := by
    rw [← mul_assoc]
    congr 1
    push_cast
    ring
  rw [hmul] at hle
  exact bfrom_toReal_add_mul hle

/-- **Conditional `(P, T)`-`BF-ROM` Adaptive `IND-RID-CPA` Real-vs-Random Bound.** Against any
`P`-bit-fixing oracle `O`, if `saltedRevIbeBDHGame` succeeds with probability at most `epsBdh`
against `(O, B)`, then `B`'s Real-vs-Random advantage is at most
`P / |Salt| + 2 * (Q + 1) * Q * epsBdh` where `Q = revIbeAdvQueries q1 q2 T`.
Per-adversary reduction step without an adversary complexity class or reduction efficiency
certificate (tracking issue #25914). -/
public theorem bfrom_saltedRevIbe_real_rand_le_of_bdh_le {P T : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) {epsBdh : ℝ}
    (hBdh : (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O B) : ℝ) ≤ epsBdh) :
    (Game.advantage
      (bfromGame O (saltedRevIbeRealExp (F := F) pair g₁ q₁ q₂) B)
      (bfromGame O (saltedRevIbeRandExp (F := F) g₁ q₁ q₂) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
      ((2 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ) * epsBdh :=
  (bfrom_saltedRevIbe_real_rand_le O pair g₁ g₂ hg₂ q₁ q₂ hB).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdh (Nat.cast_nonneg _)))

/-- **Conditional `(P, T)`-`BF-ROM` Adaptive `IND-RID-CPA` Left-vs-Right Bound.** Against any
`P`-bit-fixing oracle `O`, if `saltedRevIbeBDHGame` succeeds with probability at most `epsBdh`
against `(O, B)`, then `B`'s Left-vs-Right advantage is at most
`P / |Salt| + 4 * (Q + 1) * Q * epsBdh` where `Q = revIbeAdvQueries q1 q2 T`, charging `P / |Salt|`
only once. Per-adversary reduction step without an adversary complexity class or reduction
efficiency certificate (tracking issue #25914). -/
public theorem bfrom_saltedRevIbe_lr_le_of_bdh_le {P T : ℕ}
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) {epsBdh : ℝ}
    (hBdh : (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O B) : ℝ) ≤ epsBdh) :
    (Game.advantage
      (bfromGame O (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ false) B)
      (bfromGame O (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ true) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
      ((4 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ) * epsBdh :=
  (bfrom_saltedRevIbe_lr_le O pair g₁ g₂ hg₂ q₁ q₂ hB).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdh (Nat.cast_nonneg _)))

end Cslib.Crypto.AIROM.SaltedRevocableIBE
