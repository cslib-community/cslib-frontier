/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.CDHGame
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyFinish
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.SaltSplit
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.ZeroQuery
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal `BF-ROM` Reduction Bridge for Salted PoP-BLS Multi-Signatures

Combines `goodSalt_blsPop_le_sim` (`Internal.LazyFinish`), `bfrom_salted_goodSalt_le` /
`bfrom_saltedBLSPoP_split` (`Internal.SaltSplit`), and `bfrom_saltedBLSPoP_zero_le` (`ZeroQuery`)
to prove the explicit game-to-game reduction inequality `bfrom_saltedBLSPoP_le`. Kept outside the
umbrella-exported `SaltedBLSPoP` surface (#25914).
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

section Bridge

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

omit [Nonempty Salt] in
private noncomputable def cdhSimAvg {q T : ℕ}
    (g₀ : G₀) (g₁ : G₁) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) (sk : Fˣ) : ℝ :=
  (Fintype.card G₀ : ℝ)⁻¹ * ∑ y : G₀, if y = 0 then (0 : ℝ) else
    (Fintype.card F : ℝ)⁻¹ * ∑ rStar : F,
      ∑ rSig : M → F, (uniformOracle M F rSig).toReal *
        ∑ rPop : G₁ → Fˣ, (uniformOracle G₁ Fˣ rPop).toReal *
          ∑ idx : Fin ((q + 1) * (T + 1)),
            Pr[do
              let out ← saltedBLSPoPSimLoop g₀ ((sk : F) • g₀) ((sk : F) • g₁) a H0
                rSig rPop rStar y idx.val B q none ⟨[], 0, none⟩
              return match out with | none => false | some w => decide (w = (sk : F) • y)]

omit [Fintype Salt] [Nonempty Salt] in
private theorem cdhSimAvg_nonneg {q T : ℕ} (g₀ : G₀) (g₁ : G₁) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) (sk : Fˣ) :
    0 ≤ cdhSimAvg (q := q) (T := T) g₀ g₁ a H0 B sk := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => ?_)
  by_cases hy : y = 0
  · simp [hy]
  · simp only [hy, ↓reduceIte]
    positivity

private theorem saltedBLSPoPCDHGame_succ_eq {P q T : ℕ} (hT : 0 < T)
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    (((q + 1) * (T + 1) : ℕ) : ℝ) *
        (Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ q T O B) : ℝ) =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ sk : Fˣ, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H0 : Salt × (M ⊕ G₁) → G₀, (O.toPMF H0).toReal *
          cdhSimAvg (q := q) (T := T) g₀ g₁ a H0 B sk := by
  have hQ : 0 < (q + 1) * (T + 1) := Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos T)
  have : Nonempty (Fin ((q + 1) * (T + 1))) := ⟨⟨0, hQ⟩⟩
  have hQne : (((q + 1) * (T + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [Game.coe_succProbability, saltedBLSPoPCDHGame, ite_eq_left hT]
  simp only [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
    cdhSimAvg]
  rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
  refine congrArg ((Fintype.card Fˣ : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun sk _ => ?_)
  rw [Finset.mul_sum]
  symm
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Salt × (M ⊕ G₁) → G₀))
    (t := Finset.univ (α := G₀))]
  rw [Finset.sum_comm (s := Finset.univ (α := Salt)) (t := Finset.univ (α := G₀))]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y = 0
  · simp [hy]
  · simp only [hy, ↓reduceIte, Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin, Finset.mul_sum]
    symm
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans <|
        Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by
              field_simp [hQne]
              convert rfl
              rename_i o
              cases o <;> rfl

/-- Explicit `(P, T)`-`BF-ROM` game-to-game reduction inequality for adaptive `q`-signing-query
salted PoP-BLS multi-signatures (internal bridge; #25914). -/
public theorem bfrom_saltedBLSPoP_le {P k q T : ℕ}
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
  · have hFne : (Fintype.card Fˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Fˣ)
    rw [bfrom_saltedBLSPoP_split, saltedBLSPoPCDHGame_succ_eq hT g₀ g₁ O B]
    have hsk (sk : Fˣ) := bfrom_salted_goodSalt_le O
      (fun a H => Pr[(ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
        blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none).run
        fun x => pure (H x)])
      (fun a H0 => cdhSimAvg (q := q) (T := T) g₀ g₁ a H0 B sk)
      (err := (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ))
      (fun _ _ => Probability.PMF.toReal_apply_le_one _ _) (by positivity)
      (fun a H0 => cdhSimAvg_nonneg g₀ g₁ a H0 B sk)
      fun a H0 _ => by
        simp only [run_bind, run_query, pure_bind, blsPlantSlice, plantOracle, and_self,
          ↓reduceIte, cdhSimAvg]
        convert goodSalt_blsPop_le_sim (k := k) (q := q) g₀ hg₀ pair g₁ hpair sk a H0 hB
        · simp [blsPlantSlice, plantOracle]
        · rename_i o
          cases o <;> rfl
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ => hsk sk)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
      ← mul_assoc, inv_mul_cancel₀ hFne, one_mul]
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
    subst hT0
    have h0 := bfrom_saltedBLSPoP_zero_le hg₁ hpair O hB (k := k) (q := q)
    have hle : 1 / (Fintype.card G₀ : ℝ) ≤
        (((q + 1) * (2 * 0 + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) := by
      gcongr
      exact_mod_cast (by omega : 1 ≤ (q + 1) * (2 * 0 + 1) + k)
    simp only [saltedBLSPoPCDHGame_zero_queries, NNReal.coe_zero, mul_zero, add_zero]
    linarith

end Bridge

end Cslib.Crypto.AIROM.SaltedBLSPoP
