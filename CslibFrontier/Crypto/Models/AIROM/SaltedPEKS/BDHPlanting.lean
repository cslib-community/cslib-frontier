/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.InternalGames
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.BDHStep
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Clean-Salt Hitting-to-BDH Target Planting Reduction for Salted PEKS

Internal helper module proving the core clean-salt BDOP04 reduction
(`prob_peksHit_clean_salt_le_bdh`): on any clean salt `a not in O.fixed.image Prod.fst` and fixed
`(sk, r)`, `peksHitAt` is at most `((q + 2) * T + 1) * ((q + 2) * T)` times `bdhAt`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section MainPlanting

private theorem bind_succProb_le_mul {α : Type} [Finite α] (μ : PMF α) (f g : α → Game) (C : ℝ)
    (h : ∀ x, (Game.succProbability (f x) : ℝ) ≤ C * (Game.succProbability (g x) : ℝ)) :
    (Game.succProbability (μ.bind f) : ℝ) ≤ C * (Game.succProbability (μ.bind g) : ℝ) := by
  have := Fintype.ofFinite α
  simp only [Game.coe_succProbability, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

private theorem bdhAt_reorder {P q T : ℕ} (hT : 0 < T)
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (forbid : Req → W → Bool) (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State)
    (a : Salt) (sk r : Fˣ) :
    haveI : Nonempty (Fin ((q + 2) * T + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
    Internal.bdhAt O pair g forbid q T hT B a sk r =
      O.toPMF.bind fun H0 => (uniformOracle W Tag).bind fun v1 =>
        (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
          (PMF.uniformOfFintype (Fin ((q + 2) * T + 1))).bind fun idx1 =>
            Internal.simExtractGame pair g forbid a sk r H0 v1 f2 B q T hT idx1.val := by
  have : Nonempty (Fin ((q + 2) * T + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
  unfold Internal.bdhAt Internal.simExtractGame
  have hreparam (k : G₁ → PMF Bool) :
      (PMF.uniformOfFintype G₁).bind k = (PMF.uniformOfFintype F).bind fun c => k (c • g) := by
    rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective (fun c : F => c • g) hg),
      PMF.bind_map]
    rfl
  rw [hreparam, PMF.bind_comm (PMF.uniformOfFintype F)]
  refine congrArg (O.toPMF.bind ·) (funext fun H0 => ?_)
  simp_rw [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
  rw [PMF.bind_comm (PMF.uniformOfFintype F)]
  simp_rw [bind_comm_triple (PMF.uniformOfFintype F)]
  rw [bind_comm_triple (uniformOracle W F)]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun _ => PMF.bind_comm ..)))

/-- **Clean-Salt Hitting-to-BDH Reduction.** For `0 < T`, clean salt `a not in O.fixed.image
Prod.fst`, bijective `k |-> k * g`, and `forall req, forbid req (sel req) = true`, `peksHitAt` is
at most `((q + 2) * T + 1) * ((q + 2) * T)` times `bdhAt`. -/
public theorem prob_peksHit_clean_salt_le_bdh {P q T : ℕ} (hT : 0 < T)
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (sk r : Fˣ) (ha : a ∉ O.fixed.image Prod.fst) :
    (Game.succProbability (Internal.peksHitAt O pair g forbid sel q B a (sk : F) (r : F)) : ℝ) ≤
      ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) *
        (Game.succProbability (Internal.bdhAt O pair g forbid q T hT B a sk r) : ℝ) := by
  let N := (q + 2) * T
  have : Nonempty (Fin (N + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have hlhs : Internal.peksHitAt O pair g forbid sel q B a (sk : F) (r : F) =
      O.toPMF.bind fun H0 => (uniformOracle W Tag).bind fun v1 =>
        (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
          Internal.sliceHitGame pair g forbid sel a sk r H0 v1 f2 B q := by
    rw [Internal.peksHitAt, toPMF_eq_bind_saltPlant O hg a ha]
    refine congrArg (O.toPMF.bind ·) (funext fun H0 => ?_)
    rw [PMF.bind_comm (uniformOracle W F)]
    exact congrArg ((uniformOracle W Tag).bind ·) (funext fun _ => PMF.bind_comm ..)
  rw [hlhs, bdhAt_reorder (q := q) hT O pair hg forbid B a sk r]
  refine bind_succProb_le_mul _ _ _ _ fun H0 =>
    bind_succProb_le_mul _ _ _ _ fun v1 =>
      bind_succProb_le_mul _ _ _ _ fun f2 => ?_
  have hslice := hit_clean_slice_le_sum_sim (q := q) pair g forbid sel hforbid a sk r H0 v1 f2 hB
  refine hslice.trans ((Finset.sum_le_sum fun i _ =>
    simHitGame_le_extractGame (q := q) hT pair g forbid sel hforbid a sk r H0 v1 f2 hB
      i.val).trans_eq ?_)
  rw [Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
  simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
    ← Game.coe_succProbability]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hNp1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  dsimp only [N] at hNp1 ⊢
  push_cast at hNp1 ⊢
  field_simp [hNp1]

end MainPlanting

end Cslib.Crypto.AIROM.SaltedPEKS
