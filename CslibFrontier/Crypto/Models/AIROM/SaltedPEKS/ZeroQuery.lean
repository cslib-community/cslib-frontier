/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Defs
import CslibFrontier.Probability.PMF.Bind

/-!
# Zero-RO-Query Pairing-Hitting Vanishing for Salted PEKS

Proves that any `0`-RO-query online adversary has zero pairing-hitting probability in
`saltedPEKSHitExp` for every trapdoor budget `q`, bit-fixing budget `P`, and `P`-bit-fixing
oracle `O`, because trapdoor queries access only the `Sum.inl` (`H1`) branch of the salted oracle.

## Main results

* `Cslib.Crypto.AIROM.SaltedPEKS.succProbability_saltedPEKSHit_eq_zero_of_zero_queries`:
  zero-RO-query (`T = 0`) pairing-hitting probability equals `0`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section ZeroQuery

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem queriesSatisfy_postLoop_zero {a : Salt} {sk : F} {pk : G₁}
    {forbid : Req → W → Bool} {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State}
    (hB : ∀ c, (B c).IsQueryBounded 0) (req : Req) :
    ∀ (rem : ℕ) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag))),
      (saltedPEKSPostLoop forbid a sk pk B req rem st).QueriesSatisfy
        (fun d : SaltedPEKSDomain Salt W Gₜ => d.2.isLeft = true)
  | 0, _ => by
    unfold saltedPEKSPostLoop
    exact (hB _).queriesSatisfy_zero.bind fun resp => by cases resp <;> exact .pure _
  | rem' + 1, _ => by
    unfold saltedPEKSPostLoop
    refine (hB _).queriesSatisfy_zero.bind fun resp => ?_
    cases resp with
    | guess _ | challenge _ _ => exact .pure _
    | trapdoor w st' =>
      dsimp only
      by_cases hf : forbid req w
      · rw [ite_eq_left hf]
        exact .pure _
      · rw [ite_eq_right hf]
        exact (ProbOracleComp.QueriesSatisfy.query (by simp)).bind fun h =>
          queriesSatisfy_postLoop_zero hB req rem' (some (st', .inl (sk • h.1)))

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem queriesSatisfy_trackLoop_zero [Fintype Tag] [Nonempty Tag]
    {g : G₁} {forbid : Req → W → Bool} {a : Salt} {sk r : F}
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (log : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag))),
      (saltedPEKSTrackLoop g forbid (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ)
        (Salt := Salt) (W := W) (Tag := Tag) (Req := Req)) a sk r B rem log st).QueriesSatisfy
        (fun d : SaltedPEKSDomain Salt W Gₜ => d.2.isLeft = true)
  | rem, log, _ => by
    unfold saltedPEKSTrackLoop
    refine (hB _).queriesSatisfy_zero.bind fun resp => ?_
    cases resp with
    | guess _ => exact .pure _
    | challenge req stStar =>
      dsimp only
      by_cases hok : log.all (fun w => !forbid req w)
      · rw [ite_eq_left hok]
        exact (ProbOracleComp.QueriesSatisfy.sample ($ᵗ Tag)).bind fun tagStar =>
          (queriesSatisfy_postLoop_zero hB req rem
            (some (stStar, .inr ⟨r • g, tagStar⟩))).bind fun _ => .pure _
      · rw [ite_eq_right hok]
        exact .pure _
    | trapdoor w st' =>
      cases rem with
      | zero => exact .pure _
      | succ rem' =>
        exact (ProbOracleComp.QueriesSatisfy.query (by simp)).bind fun h =>
          queriesSatisfy_trackLoop_zero hB rem' (w :: log) (some (st', .inl (sk • h.1)))

/-- **Zero-RO-Query Hitting Vanishing.** Any `0`-RO-query online adversary has zero pairing-hitting
probability for every `q`, `P`, and `P`-bit-fixing oracle `O`. -/
public theorem succProbability_saltedPEKSHit_eq_zero_of_zero_queries
    [Fintype F] [DecidableEq F] [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype W] [DecidableEq W]
    [Fintype Tag] [Nonempty Tag] {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (saltedPEKSHitExp pair g forbid sel q) B) : ℝ) = 0 := by
  have hgame : bfromGame O (saltedPEKSHitExp pair g forbid sel q) B = PMF.pure false := by
    rw [bfromGame, evalAgainstOracle, saltedPEKSHitExp]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ => by
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun sk _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun r _ =>
            (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
              fun ⟨⟨b0, chal⟩, log⟩ hm => by
                cases chal with
                | none =>
                  simp only [run_pure, ProbComp.eval_pure]
                | some req =>
                  rw [run_simulateState] at hm
                  have hsat := QueriesSatisfy.forall_mem_runState_log H
                    (queriesSatisfy_trackLoop_zero hB q [] none) [] (by simp) hm
                  have hany : (log.any fun p => decide (p.1 = (a, Sum.inr ((r : F) •
                      pair (H (a, Sum.inl (sel req))).1 ((sk : F) • g))))) = false :=
                    List.any_eq_false.mpr fun p hp hEq => by
                      have hl := hsat p hp
                      rw [of_decide_eq_true hEq] at hl
                      simp at hl
                  simp only [run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure,
                    hany]).trans
              (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  rw [hgame, Game.coe_succProbability]
  simp

end ZeroQuery

end Cslib.Crypto.AIROM.SaltedPEKS
