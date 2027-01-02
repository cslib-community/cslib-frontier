/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.CDHGame
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyFinish
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.ZeroQuery
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Conditional `BF-ROM` Unforgeability Reductions for Salted PoP-BLS Multi-Signatures

Combines the single-good-salt lazy-to-eager planting engine
(`CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyFinish`) with the `T = 0` blind-MAC
bound (`CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.ZeroQuery`) to prove concrete
`(P, T)`-`BF-ROM` unforgeability bounds for adaptive `q`-signing-query (`EUF-CMA`) and key-only
(`EUF-KOA`) salted PoP-BLS multi-signatures.

Explicit reduction inequalities are kept `private`; only conditional `*_of_cdh_le` theorems
assuming an upper bound `eps_cdh` on the trapdoor-free Bellare-Rogaway co-CDH target game
(`saltedBLSPoPCDHGame` / `saltedBLSPoPKoaCDHGame`) are exported (#25914). Standalone computational
co-CDH security of salted PoP-BLS remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedBLSPoP.bfrom_saltedBLSPoP_le_of_cdh_le`: conditional `(P, T)`-`BF-ROM`
  adaptive `EUF-CMA` bound
  `P / |Salt| + ((q + 1) * (2 * T + 1) + k) / |G0| + ((q + 1) * (T + 1)) * eps_cdh`.
* `Cslib.Crypto.AIROM.SaltedBLSPoP.bfrom_saltedBLSPoPKoa_le_of_cdh_le`: conditional
  `(P, T)`-`BF-ROM` key-only `EUF-KOA` bound
  `P / |Salt| + (2 * T + 1 + k) / |G0| + (T + 1) * eps_cdh`.
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

private theorem extend_eq_blsPlantSlice {Salt M X : Type} [DecidableEq Salt]
    (a : Salt) (H0 : Salt × M → X) (h : M → X) :
    Function.extend (fun m : M => (a, m)) h H0 = blsPlantSlice a H0 h := by
  funext ⟨a', m'⟩
  by_cases ha : a' = a
  · subst ha
    have hinj : Function.Injective (fun m : M => (a', m)) := fun _ _ hm => by simpa using hm
    simp [blsPlantSlice, hinj.extend_apply]
  · have hnot : ¬ ∃ m : M, (a, m) = (a', m') := by
      rintro ⟨_, h⟩
      exact ha (congrArg Prod.fst h).symm
    simp [blsPlantSlice, ha, Function.extend_apply' _ _ _ hnot]

section MainBFROM

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

private theorem saltedBLSPoPCDHGame_succ_eq {P q T : ℕ} (hT : 0 < T)
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    (((q + 1) * (T + 1) : ℕ) : ℝ) *
        (Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ q T O B) : ℝ) =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ sk : Fˣ, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H0 : Salt × (M ⊕ G₁) → G₀, (O.toPMF H0).toReal *
          ((Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, if y = 0 then (0 : ℝ) else
            (Fintype.card F : ℝ)⁻¹ * ∑ rStar : F,
              ∑ rSig : M → F, (uniformOracle M F rSig).toReal *
                ∑ rPop : G₁ → Fˣ, (uniformOracle G₁ Fˣ rPop).toReal *
                  ∑ idx : Fin ((q + 1) * (T + 1)),
                    Pr[do
                      let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                        rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
                      return match out with
                        | none => false
                        | some w => decide (w = (sk : F) • y)]) := by
  have hQ : 0 < (q + 1) * (T + 1) := Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos T)
  have : Nonempty (Fin ((q + 1) * (T + 1))) := ⟨⟨0, hQ⟩⟩
  have hQne : (((q + 1) * (T + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [Game.coe_succProbability, saltedBLSPoPCDHGame, ite_eq_left hT]
  simp only [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal]
  rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
  refine congrArg ((Fintype.card Fˣ : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun sk _ => ?_)
  rw [Finset.mul_sum]
  have hinner (y : G₀) :
      (((q + 1) * (T + 1) : ℕ) : ℝ) * ((Fintype.card G₀ : ℝ)⁻¹ *
        ((if y = 0 then (PMF.pure false : PMF Bool) else
          (PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind fun H0 =>
            (uniformOracle M F).bind fun rSig => (uniformOracle G₁ Fˣ).bind fun rPop =>
              (PMF.uniformOfFintype F).bind fun rStar =>
                (PMF.uniformOfFintype (Fin ((q + 1) * (T + 1)))).bind fun idx =>
                  ProbComp.eval do
                    let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                      rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
                    return match out with | none => false | some w => decide (w = (sk : F) • y))
          true).toReal) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H0 : Salt × (M ⊕ G₁) → G₀,
        (O.toPMF H0).toReal * ((Fintype.card G₀ : ℝ)⁻¹ * if y = 0 then (0 : ℝ) else
          (Fintype.card F : ℝ)⁻¹ * ∑ rStar : F,
            ∑ rSig : M → F, (uniformOracle M F rSig).toReal *
              ∑ rPop : G₁ → Fˣ, (uniformOracle G₁ Fˣ rPop).toReal *
                ∑ idx : Fin ((q + 1) * (T + 1)),
                  Pr[do
                    let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                      rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
                    return match out with
                      | none => false
                      | some w => decide (w = (sk : F) • y)]) := by
    by_cases hy : y = 0
    · simp [hy]
    · simp only [hy, ↓reduceIte, Probability.PMF.bind_apply_toReal,
        Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H0 _ => ?_
      refine (Finset.sum_congr rfl fun rSig _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun rStar _ => Finset.sum_congr rfl fun rSig _ =>
        Finset.sum_congr rfl fun rPop _ => Finset.sum_congr rfl fun idx _ => by
          field_simp [hQne]
  refine (Finset.sum_congr rfl fun y _ => hinner y).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H0 _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

omit [Nonempty Salt] in
private theorem bfrom_saltedBLSPoP_term_le {P k q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T)
    (sk : Fˣ) (a : Salt) :
    ∑ H : Salt × (M ⊕ G₁) → G₀, (O.toPMF H).toReal *
        Pr[(ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
          blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
          fun x => pure (H x)] ≤
      (if a ∈ O.fixed.image Prod.fst then (1 : ℝ) else 0) +
        (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        ∑ H0 : Salt × (M ⊕ G₁) → G₀, (O.toPMF H0).toReal *
          ((Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, if y = 0 then (0 : ℝ) else
            (Fintype.card F : ℝ)⁻¹ * ∑ rStar : F,
              ∑ rSig : M → F, (uniformOracle M F rSig).toReal *
                ∑ rPop : G₁ → Fˣ, (uniformOracle G₁ Fˣ rPop).toReal *
                  ∑ idx : Fin ((q + 1) * (T + 1)),
                    Pr[do
                      let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                        rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
                      return match out with
                      | none => false
                      | some w => decide (w = (sk : F) • y)]) :=
  by
  classical
  by_cases ha : a ∈ O.fixed.image Prod.fst
  · rw [ite_eq_left ha]
    have hle1 : ∑ H : Salt × (M ⊕ G₁) → G₀, (O.toPMF H).toReal *
        Pr[(ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
          blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
          fun x => pure (H x)] ≤ 1 :=
      (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)
    have hnn : (0 : ℝ) ≤ ∑ H0 : Salt × (M ⊕ G₁) → G₀, (O.toPMF H0).toReal *
        ((Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, if y = 0 then (0 : ℝ) else
          (Fintype.card F : ℝ)⁻¹ * ∑ rStar : F,
            ∑ rSig : M → F, (uniformOracle M F rSig).toReal *
              ∑ rPop : G₁ → Fˣ, (uniformOracle G₁ Fˣ rPop).toReal *
                ∑ idx : Fin ((q + 1) * (T + 1)),
                  Pr[do
                    let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                      rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
                    return match out with
                      | none => false
                      | some w => decide (w = (sk : F) • y)]) := by
      refine Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun y _ => ?_))
      by_cases hy : y = 0
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
              (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)))
    linarith [show (0 : ℝ) ≤ (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ)
      by positivity]
  · rw [ite_eq_right ha, zero_add]
    have hres := congrArg (fun ν : PMF Bool => (ν true).toReal)
      (O.toPMF_bind_bind_extend (e := fun x : M ⊕ G₁ => (a, x))
        (fun _ _ hx => by simpa using hx)
        (fun x hx => ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩))
        fun H => ProbComp.eval
          ((ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
            blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
            fun x => pure (H x))).symm
    simp_rw [extend_eq_blsPlantSlice, Probability.PMF.bind_apply_toReal] at hres
    rw [hres, show (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) =
        (∑ H0, (O.toPMF H0).toReal) *
          ((((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ)) by
      rw [Probability.PMF.sum_toReal, one_mul], Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun H0 _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hgood := goodSalt_blsPop_le_sim (k := k) (q := q) g₀ hg₀ pair g₁ hpair sk a H0 hB
    simp only [run_bind, run_query, pure_bind, blsPlantSlice, ↓reduceIte]
    exact hgood

private theorem bfrom_saltedBLSPoP_le {P k q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedBLSPoPExp pair g₁ k q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        (((q + 1) * (T + 1) : ℕ) : ℝ) *
          (Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ q T O B) : ℝ) := by
  by_cases hT : 0 < T
  · classical
    have hbad : ((O.fixed.image Prod.fst).card : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
    have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
    have hFne : (Fintype.card Fˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Fˣ)
    rw [bfrom_saltedBLSPoP_split, saltedBLSPoPCDHGame_succ_eq hT g₀ g₁ O B]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ =>
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
        bfrom_saltedBLSPoP_term_le g₀ hg₀ pair g₁ hpair O hB sk a) (by positivity)).trans_eq
        (by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
          Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_add, mul_add, inv_mul_eq_div, ← mul_assoc,
          inv_mul_cancel₀ hSne, one_mul])) (by positivity)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
      ← mul_assoc, inv_mul_cancel₀ hFne, one_mul]
    gcongr
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    have h0 := bfrom_saltedBLSPoP_zero_le hg₁ hpair O hB (k := k) (q := q)
    have hle : 1 / (Fintype.card G₀ : ℝ) ≤
        (((q + 1) * (2 * 0 + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) := by
      gcongr
      exact_mod_cast (by omega : 1 ≤ (q + 1) * (2 * 0 + 1) + k)
    rw [saltedBLSPoPCDHGame_zero_queries]
    have hpure : (Game.succProbability (PMF.pure false) : ℝ) = 0 := by
      simp [Game.succProbability, PMF.pure_apply]
    simp only [hpure, mul_zero, add_zero]
    linarith

/-- Conditional `(P, T)`-`BF-ROM` unforgeability reduction step for adaptive `q`-signing-query
salted PoP-BLS multi-signatures with at most `k` cosigners (not a standalone computational co-CDH
security theorem; #25914). Assumes `hCdh` directly on the trapdoor-free `saltedBLSPoPCDHGame`. -/
public theorem bfrom_saltedBLSPoP_le_of_cdh_le {P k q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T)
    {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ q T O B) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (bfromGame O (saltedBLSPoPExp pair g₁ k q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        (((q + 1) * (T + 1) : ℕ) : ℝ) * eps_cdh :=
  (bfrom_saltedBLSPoP_le g₀ hg₀ pair g₁ hg₁ hpair O hB).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hCdh (by positivity)) _)

/-- Conditional `(P, T)`-`BF-ROM` unforgeability reduction step for key-only (`EUF-KOA`) salted
PoP-BLS multi-signatures with at most `k` cosigners (not a standalone computational co-CDH security
theorem; #25914). Assumes `hCdh` directly on the trapdoor-free `saltedBLSPoPKoaCDHGame`. -/
public theorem bfrom_saltedBLSPoPKoa_le_of_cdh_le {P k T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    {B : SaltedBLSPoPKoaOnline M G₁ Salt G₀} (hB : ∀ c, (B c).IsQueryBounded T)
    {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedBLSPoPKoaCDHGame (F := F) g₀ g₁ T O B) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (bfromGame O (saltedBLSPoPKoaExp pair g₁ k) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((2 * T + 1 + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        ((T + 1 : ℕ) : ℝ) * eps_cdh := by
  let B' : SaltedBLSPoPOnline M G₁ Salt G₀ Unit := fun c => do
    let (m, signers, sig, pops) ← B ⟨c.pk, c.pop, c.salt⟩
    return .forge m signers sig pops
  have hB' : ∀ c, (B' c).IsQueryBounded T := fun c =>
    ((hB ⟨c.pk, c.pop, c.salt⟩).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero T).le
  have hCdh' : (Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ 0 T O B') : ℝ) ≤
      eps_cdh := hCdh
  have h := bfrom_saltedBLSPoP_le_of_cdh_le g₀ hg₀ pair g₁ hg₁ hpair O (k := k) (q := 0) hB' hCdh'
  rw [show bfromGame O (saltedBLSPoPKoaExp pair g₁ k) B =
      bfromGame O (saltedBLSPoPExp pair g₁ k 0) B' from rfl]
  simpa only [zero_add, one_mul] using h

end MainBFROM

end Cslib.Crypto.AIROM.SaltedBLSPoP
