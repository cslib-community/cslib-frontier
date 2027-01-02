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
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

omit [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag] in
private theorem queriesSatisfy_zero_bounded {α : Type}
    {p : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) α}
    (hp : p.IsQueryBounded 0) :
    p.QueriesSatisfy (fun d : SaltedPEKSDomain Salt W Gₜ => d.2.isLeft = true) :=
  hp.of_le fun q => by
    cases q with
    | inl _ => simp
    | inr d =>
      simp only [Sum.elim_inr]
      by_cases h : d.2.isLeft = true <;> simp [h]

omit [Fintype F] [DecidableEq F] [Fintype G₁] [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ]
  [DecidableEq Gₜ] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag] in
private theorem queriesSatisfy_postLoop_zero {a : Salt} {sk : F} {pk : G₁}
    {forbid : Req → W → Bool} {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State}
    (hB : ∀ c, (B c).IsQueryBounded 0) (req : Req) :
    ∀ (rem : ℕ) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag))),
      (saltedPEKSPostLoop forbid a sk pk B req rem st).QueriesSatisfy
        (fun d : SaltedPEKSDomain Salt W Gₜ => d.2.isLeft = true)
  | 0, st => by
    unfold saltedPEKSPostLoop
    exact (queriesSatisfy_zero_bounded (hB _)).bind fun resp => by cases resp <;> exact .pure _
  | rem' + 1, st => by
    unfold saltedPEKSPostLoop
    refine (queriesSatisfy_zero_bounded (hB _)).bind fun resp => ?_
    cases resp with
    | guess _ => exact .pure _
    | challenge _ _ => exact .pure _
    | trapdoor w st' =>
      dsimp only
      by_cases hf : forbid req w
      · rw [ite_eq_left hf]
        exact .pure _
      · rw [ite_eq_right hf]
        exact (ProbOracleComp.QueriesSatisfy.query (by simp)).bind fun h =>
          queriesSatisfy_postLoop_zero hB req rem' (some (st', .inl (sk • h.1)))

omit [Fintype F] [DecidableEq F] [Fintype G₁] [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ]
  [DecidableEq Gₜ] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype W] [DecidableEq W] in
private theorem queriesSatisfy_trackLoop_zero {g : G₁} {forbid : Req → W → Bool}
    {a : Salt} {sk r : F} {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (log : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag))),
      (saltedPEKSTrackLoop g forbid (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ)
        (Salt := Salt) (W := W) (Tag := Tag) (Req := Req)) a sk r B rem log st).QueriesSatisfy
        (fun d : SaltedPEKSDomain Salt W Gₜ => d.2.isLeft = true)
  | rem, log, st => by
    unfold saltedPEKSTrackLoop
    refine (queriesSatisfy_zero_bounded (hB _)).bind fun resp => ?_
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

omit [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag] in
private theorem queriesSatisfy_runState_log {α : Type}
    (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    {prog : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) α}
    (hP : prog.QueriesSatisfy (fun d : SaltedPEKSDomain Salt W Gₜ => d.2.isLeft = true)) :
    ∀ (pre : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag))
      (res : α) (log : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)),
      (∀ e ∈ pre, e.1.2.isLeft = true) →
      (res, log) ∈ (ProbComp.eval ((ProbOracleComp.runState prog fun d l =>
        pure (H d, l ++ [(d, H d)])).run pre)).support →
      ∀ e ∈ log, e.1.2.isLeft = true := by
  induction prog with
  | pure a =>
    intro pre res log hpre hm
    change (res, log) ∈ (ProbComp.eval ((ProbOracleComp.runState (pure a) _).run pre)).support at hm
    rw [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hm
    exact hm.2 ▸ hpre
  | liftBind q cont ih =>
    intro pre res log hpre hm
    obtain ⟨hq, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hP
    cases q with
    | inl m =>
      have hm' : (res, log) ∈ (ProbComp.eval (ProbComp.unifFin m >>= fun c =>
          (ProbOracleComp.runState (cont c) fun d l =>
            pure (H d, l ++ [(d, H d)])).run pre)).support := hm
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm'
      obtain ⟨c, _, hc⟩ := hm'
      exact ih c ((hcont c).mono (Nat.zero_sub _).le) pre res log hpre hc
    | inr d =>
      have hd : d.2.isLeft = true := by
        by_contra hne
        simp [hne] at hq
      have hm' : (res, log) ∈ (ProbComp.eval ((ProbOracleComp.runState (cont (H d)) fun d' l =>
          pure (H d', l ++ [(d', H d')])).run (pre ++ [(d, H d)]))).support := hm
      refine ih (H d) ((hcont (H d)).mono (Nat.zero_sub _).le) (pre ++ [(d, H d)]) res log
        (fun e he => ?_) hm'
      rcases List.mem_append.mp he with he1 | he2
      · exact hpre e he1
      · simp only [List.mem_singleton] at he2
        exact he2 ▸ hd

/-- **Zero-RO-Query Hitting Vanishing.** Any `0`-RO-query online adversary has zero pairing-hitting
probability for every `q`, `P`, and `P`-bit-fixing oracle `O`. -/
public theorem succProbability_saltedPEKSHit_eq_zero_of_zero_queries {P q : ℕ}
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
                  have hsat := queriesSatisfy_runState_log H
                    (queriesSatisfy_trackLoop_zero hB q [] none) [] (b0, some req) log (by simp) hm
                  have hany : (log.any fun p => decide (p.1 = (a, Sum.inr ((r : F) •
                      pair (H (a, Sum.inl (sel req))).1 ((sk : F) • g))))) = false :=
                    List.any_eq_false.mpr fun p hp => by
                      have hl := hsat p hp
                      intro hEq
                      have hEq' := of_decide_eq_true hEq
                      rw [hEq'] at hl
                      simp at hl
                  simp only [run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure,
                    hany]).trans
              (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  rw [hgame, Game.coe_succProbability]
  simp

end ZeroQuery

end Cslib.Crypto.AIROM.SaltedPEKS
