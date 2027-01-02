/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.BDHStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Clean-Salt Hitting-to-BDH Target Planting Reduction for Salted PEKS

Internal helper module proving the core clean-salt BDOP04 reduction
(`prob_peksHit_clean_salt_le_bdh`): on any clean salt `a not in O.fixed.image Prod.fst` and fixed
`(sk, r)`, the pairing-hitting probability is at most `((q + 2) * T + 1) * ((q + 2) * T)` times
the clean-salt BDH target probability at `(a, sk, r)`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section MainPlanting

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

private theorem bdh_bind_reorder {P q T : ℕ} (hT : 0 < T)
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (forbid : Req → W → Bool) (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State)
    (a : Salt) (sk r : Fˣ) :
    haveI : Nonempty (Fin ((q + 2) * T + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
    haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
    ((PMF.uniformOfFintype G₁).bind fun y => O.toPMF.bind fun H0 =>
      (uniformOracle W F).bind fun α => (uniformOracle W Tag).bind fun v1 =>
        (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
          (PMF.uniformOfFintype (Fin ((q + 2) * T + 1))).bind fun idx1 =>
            (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
              ProbComp.eval do
                let out ← saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
                  y idx1.val B q [] none ⟨[], 0, none, []⟩
                return match out with
                  | none => false
                  | some log2 => match log2[idx2.val]? with
                    | none => false
                    | some t => decide (t = (r : F) • pair y ((sk : F) • g))) =
    O.toPMF.bind fun H0 => (uniformOracle W Tag).bind fun v1 =>
      (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
        (PMF.uniformOfFintype (Fin ((q + 2) * T + 1))).bind fun idx1 =>
          (PMF.uniformOfFintype F).bind fun c => (uniformOracle W F).bind fun α =>
            (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
              (ProbComp.eval (saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
                (c • g) idx1.val B q [] none ⟨[], 0, none, []⟩)).map fun out =>
                match out with
                | none => false
                | some log2 => match log2[idx2.val]? with
                  | none => false
                  | some t => decide (t = (r : F) • pair (c • g) ((sk : F) • g)) := by
  have : Nonempty (Fin ((q + 2) * T + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
  have hreparam (k : G₁ → PMF Bool) :
      (PMF.uniformOfFintype G₁).bind k = (PMF.uniformOfFintype F).bind fun c => k (c • g) := by
    rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective (fun c : F => c • g) hg),
      PMF.bind_map]
    rfl
  rw [hreparam, PMF.bind_comm (PMF.uniformOfFintype F)]
  refine congrArg (O.toPMF.bind ·) (funext fun H0 => ?_)
  let body (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
      (idx1 : Fin ((q + 2) * T + 1)) (c : F) : PMF Bool :=
    (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
      (ProbComp.eval (saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
        (c • g) idx1.val B q [] none ⟨[], 0, none, []⟩)).map fun out =>
        match out with
        | none => false
        | some log2 => match log2[idx2.val]? with
          | none => false
          | some t => decide (t = (r : F) • pair (c • g) ((sk : F) • g))
  have heval (c : F) (α : W → F) (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
      (idx1 : Fin ((q + 2) * T + 1)) :
      ((PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 => ProbComp.eval do
        let out ← saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
          (c • g) idx1.val B q [] none ⟨[], 0, none, []⟩
        return match out with
          | none => false
          | some log2 => match log2[idx2.val]? with
            | none => false
            | some t => decide (t = (r : F) • pair (c • g) ((sk : F) • g))) =
        body α v1 f2 idx1 c :=
    congrArg _ (funext fun idx2 => by simp [PMF.map])
  simp_rw [heval]
  rw [PMF.bind_comm (PMF.uniformOfFintype F)]
  have h1 (α : W → F) :
      ((PMF.uniformOfFintype F).bind fun c => (uniformOracle W Tag).bind fun v1 =>
        (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
          (PMF.uniformOfFintype (Fin ((q + 2) * T + 1))).bind fun idx1 => body α v1 f2 idx1 c) =
      (uniformOracle W Tag).bind fun v1 => (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
        (PMF.uniformOfFintype (Fin ((q + 2) * T + 1))).bind fun idx1 =>
          (PMF.uniformOfFintype F).bind fun c => body α v1 f2 idx1 c := by
    rw [PMF.bind_comm (PMF.uniformOfFintype F)]
    exact congrArg _ (funext fun v1 => (PMF.bind_comm (PMF.uniformOfFintype F) _ _).trans
      (congrArg _ (funext fun f2 => PMF.bind_comm ..)))
  simp_rw [h1]
  rw [PMF.bind_comm (uniformOracle W F)]
  exact congrArg _ (funext fun v1 => (PMF.bind_comm (uniformOracle W F) _ _).trans
    (congrArg _ (funext fun f2 => (PMF.bind_comm (uniformOracle W F) _ _).trans
      (congrArg _ (funext fun idx1 => PMF.bind_comm ..)))))

omit [Fintype G₁] [Fintype Gₜ] [Fintype Salt] in
private theorem simHitPMF_le_extract {q T : ℕ} (hT : 0 < T) (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (a : Salt) (sk r : Fˣ)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (v1 : W → Tag) (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T)
    (idx1 : ℕ) :
    let N := (q + 2) * T
    haveI : Nonempty (Fin N) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
    (((PMF.uniformOfFintype F).bind fun c =>
      simHitPMF pair g forbid a sk r H0 v1 f2 B q c idx1) true).toReal ≤
      (N : ℝ) * (((PMF.uniformOfFintype F).bind fun c => (uniformOracle W F).bind fun α =>
        (PMF.uniformOfFintype (Fin N)).bind fun idx2 =>
          (ProbComp.eval (saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
            (c • g) idx1 B q [] none ⟨[], 0, none, []⟩)).map fun out =>
              match out with
              | none => false
              | some log2 => match log2[idx2.val]? with
                | none => false
                | some t => decide (t = (r : F) • pair (c • g) ((sk : F) • g))) true).toReal := by
  intro N
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos _) hT
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold simHitPMF
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [mul_left_comm (N : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [mul_left_comm (N : ℝ)]
  refine mul_le_mul_of_nonneg_left (log2_extract_le hN _ _ fun log2 hm => ?_) ENNReal.toReal_nonneg
  simpa [N] using saltedPEKSSimLoop_log2_le g ((sk : F) • g) ((r : F) • g) forbid a H0 α v1 f2
    (c • g) idx1 hB q [] none ⟨[], 0, none, []⟩ log2 hm

/-- **Clean-Salt Hitting-to-BDH Reduction.** For `0 < T`, clean salt `a not in O.fixed.image
Prod.fst`, bijective `k |-> k * g`, and `forall req, forbid req (sel req) = true`, the pairing-
hitting probability at `(a, sk, r)` is at most `((q + 2) * T + 1) * ((q + 2) * T)` times the
clean-salt BDH target probability at `(a, sk, r)`. -/
public theorem prob_peksHit_clean_salt_le_bdh {P q T : ℕ} (hT : 0 < T)
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) {g : G₁} (hg : Function.Bijective fun k : F => k • g)
    (forbid : Req → W → Bool) (sel : Req → W)
    (hforbid : ∀ req, forbid req (sel req) = true)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (sk r : Fˣ) (ha : a ∉ O.fixed.image Prod.fst) :
    (Game.succProbability (O.toPMF.bind fun H =>
      ProbComp.eval (((simulateState logHandler (saltedPEKSTrackLoop g forbid
        (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag) (Req := Req))
        a (sk : F) (r : F) B q [] none)).run []).run fun d => pure (H d)) >>=
        fun ((_, chal), log) => match chal with
          | none => PMF.pure false
          | some req => PMF.pure (log.any fun p =>
              decide (p.1 = (a, Sum.inr ((r : F) •
                pair (peksH1 H a (sel req)) ((sk : F) • g)))))) : ℝ) ≤
      ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ) *
        (Game.succProbability (
          haveI : Nonempty (Fin ((q + 2) * T + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
          haveI : Nonempty (Fin ((q + 2) * T)) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos _) hT⟩⟩
          (PMF.uniformOfFintype G₁).bind fun y =>
            O.toPMF.bind fun H0 =>
              (uniformOracle W F).bind fun α =>
                (uniformOracle W Tag).bind fun v1 =>
                  (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
                    (PMF.uniformOfFintype (Fin ((q + 2) * T + 1))).bind fun idx1 =>
                      (PMF.uniformOfFintype (Fin ((q + 2) * T))).bind fun idx2 =>
                        ProbComp.eval do
                          let out ← saltedPEKSSimLoop g ((sk : F) • g) ((r : F) • g) forbid a H0 α
                            v1 f2 y idx1.val B q [] none ⟨[], 0, none, []⟩
                          return match out with
                            | none => false
                            | some log2 => match log2[idx2.val]? with
                              | none => false
                              | some t => decide (t = (r : F) • pair y ((sk : F) • g))) : ℝ) := by
  let N := (q + 2) * T
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos _) hT
  have : Nonempty (Fin (N + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hrhs_eq := (Game.coe_succProbability _).trans
    (congrArg (fun ν : PMF Bool => (ν true).toReal)
      (bdh_bind_reorder (q := q) hT O pair hg forbid B a sk r))
  have hlhs_eq : (Game.succProbability (O.toPMF.bind fun H =>
      sliceHitPMF pair g forbid sel a sk r H B q) : ℝ) =
      ((O.toPMF.bind fun H0 => (uniformOracle W Tag).bind fun v1 =>
        (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 =>
          (uniformOracle W F).bind fun α =>
            sliceHitPMF pair g forbid sel a sk r (saltPlant a H0 g α v1 f2) B q) true).toReal := by
    rw [Game.coe_succProbability, toPMF_eq_bind_saltPlant O hg a ha]
    exact congrArg (fun ν : PMF Bool => (ν true).toReal)
      (congrArg (O.toPMF.bind ·) (funext fun H0 => (PMF.bind_comm (uniformOracle W F) _ _).trans
        (congrArg ((uniformOracle W Tag).bind ·) (funext fun v1 => PMF.bind_comm ..))))
  refine hlhs_eq.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hrhs_eq.ge (by positivity)))
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun H0 _ => ?_
  rw [mul_left_comm ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun v1 _ => ?_
  rw [mul_left_comm ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun f2 _ => ?_
  rw [mul_left_comm ((((q + 2) * T + 1) * ((q + 2) * T) : ℕ) : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hslice := hit_clean_slice_le_sum_sim (q := q) pair g forbid sel hforbid a sk r H0 v1 f2 hB
  refine hslice.trans ((Finset.sum_le_sum fun i _ =>
    simHitPMF_le_extract (q := q) hT pair g forbid a sk r H0 v1 f2 hB i.val).trans_eq ?_)
  rw [Probability.PMF.bind_apply_toReal]
  simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hNp1 : (((N : ℝ) + 1)) ≠ 0 := by positivity
  dsimp only [N] at hNp1 ⊢
  push_cast at hNp1 ⊢
  field_simp [hNp1]

end MainPlanting

end Cslib.Crypto.AIROM.SaltedPEKS
