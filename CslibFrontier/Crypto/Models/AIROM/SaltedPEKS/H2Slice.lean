/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.InternalGames
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.InrSlice

/-!
# Clean-Salt `H2`-Slice Coupling for Salted PEKS

Internal helper module proving the pointwise clean-salt until-bad bound
`bfrom_saltedPEKS_unfixed_salt_le_hit` by planting only the `(a, Sum.inr -)` slice via
`CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.InrSlice`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedVRF
open Cslib.Crypto.AIROM.SaltedPEKS.Internal
open scoped Probability

section H2Slice

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

omit [Field F] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem sum_toReal_inrPlant_eq [Fintype Salt] [DecidableEq Salt]
    [Fintype W] [DecidableEq W] [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Tag] [Nonempty Tag] {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (a : Salt) (ha : a ∉ O.fixed.image Prod.fst)
    (g : (SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) → ℝ) :
    ∑ H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag, (O.toPMF H).toReal * g H =
      ∑ H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag, (O.toPMF H0).toReal *
        ∑ f2 : Gₜ → SaltedPEKSOut G₁ Tag,
          (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag) f2).toReal * g (inrPlant a H0 f2) := by
  classical
  have hfree : ∀ t : Gₜ, (a, (Sum.inr t : W ⊕ Gₜ)) ∉ O.fixed := fun t hm =>
    ha (Finset.mem_image.mpr ⟨(a, Sum.inr t), hm, rfl⟩)
  have hpmf : (O.toPMF.bind fun H0 =>
      (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 => PMF.pure (inrPlant a H0 f2)) =
      O.toPMF := by
    simpa only [extend_eq_inrPlant, PMF.bind_pure] using
      O.toPMF_bind_bind_extend (e := fun t : Gₜ => (a, (Sum.inr t : W ⊕ Gₜ)))
        (fun _ _ h => by simpa using h) hfree PMF.pure
  conv_lhs => rw [← hpmf]
  simp only [Probability.PMF.bind_apply_toReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f2 _ => ?_
  rw [Finset.sum_eq_single (inrPlant a H0 f2) (fun _ _ hne => by simp [PMF.pure_apply, hne])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [mul_assoc]

private noncomputable def hitH2SliceLoop [Fintype Tag] [Nonempty Tag] [DecidableEq Salt]
    [DecidableEq Gₜ] (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : F)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ℕ → List W → List Gₜ → Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)) →
      ProbOracleComp (fun _ : Gₜ => SaltedPEKSOut G₁ Tag) Bool
  | rem, log, seen, st =>
    bindTrack (ProbOracleComp.simulate (inrSliceHandler a H0) (B (a, sk • g, st))) seen
      fun resp seen' => match resp with
        | .guess _ => pure false
        | .challenge req stStar =>
          if log.all (fun w => !forbid req w) then
            ProbOracleComp.sample ($ᵗ Tag) >>= fun tagStar =>
              bindTrack (ProbOracleComp.simulate (inrSliceHandler a H0)
                (saltedPEKSPostLoop forbid a sk (sk • g) B req rem
                  (some (stStar, .inr ⟨r • g, tagStar⟩)))) seen'
                fun _ s => pure (decide (r • pair (peksH1 H0 a (sel req)) (sk • g) ∈ s))
          else pure false
        | .trapdoor w st' =>
          match rem with
          | 0 => pure false
          | rem' + 1 => hitH2SliceLoop pair g forbid sel a sk r H0 B rem' (w :: log) seen'
              (some (st', .inl (sk • peksH1 H0 a w)))

private theorem run_hitH2SliceLoop_eq_runState [Fintype Tag] [Nonempty Tag]
    [DecidableEq Salt] [DecidableEq W] [DecidableEq Gₜ]
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (a : Salt) (sk r : F) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (f2 : Gₜ → SaltedPEKSOut G₁ Tag) (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ∀ (rem : ℕ) (log : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (seen : List Gₜ) (pre : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)),
      (∀ tStar : Gₜ, decide (tStar ∈ seen) = pre.any fun q => decide (q.1 = (a, Sum.inr tStar))) →
      (hitH2SliceLoop pair g forbid sel a sk r H0 B rem log seen st).run (fun t => pure (f2 t)) =
        ((saltedPEKSTrackLoop g forbid (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ)
            (Salt := Salt) (W := W) (Tag := Tag) (Req := Req)) a sk r B rem log st).runState
          (fun d l => pure (inrPlant a H0 f2 d, l ++ [(d, inrPlant a H0 f2 d)]))).run pre >>=
          fun ((_, chal), log') => match chal with
            | none => pure false
            | some req => pure (log'.any fun q =>
                decide (q.1 = (a, Sum.inr (r • pair (peksH1 H0 a (sel req)) (sk • g)))))
  | rem, log, st, seen, pre, hseen => by
    rw [hitH2SliceLoop, saltedPEKSTrackLoop, runState_bind, StateT.run_bind, bind_assoc]
    dsimp only
    let k₂ (resp : SaltedPEKSAction W Req State)
        (pre' : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)) : ProbComp Bool :=
      ((match resp with
        | .guess b => pure (b, none)
        | .challenge req stStar =>
          if log.all (fun w => !forbid req w) then
            peksIdealChalTag req >>= fun tagStar =>
              saltedPEKSPostLoop forbid a sk (sk • g) B req rem
                (some (stStar, .inr ⟨r • g, tagStar⟩)) >>= fun b => pure (b, some req)
          else pure (false, none)
        | .trapdoor w st' => match rem with
          | 0 => pure (false, none)
          | rem' + 1 => ProbOracleComp.query (a, Sum.inl w) >>= fun h =>
              saltedPEKSTrackLoop g forbid peksIdealChalTag a sk r B rem' (w :: log)
                (some (st', .inl (sk • h.1)))).runState
        (fun d l => pure (inrPlant a H0 f2 d, l ++ [(d, inrPlant a H0 f2 d)]))).run pre' >>=
        fun ((_, chal), log') => match chal with
          | none => pure false
          | some req => pure (log'.any fun q =>
              decide (q.1 = (a, Sum.inr (r • pair (peksH1 H0 a (sel req)) (sk • g)))))
    refine run_bindTrack_inrSlice_eq_runState a H0 f2 (B (a, sk • g, st)) _ k₂ seen pre hseen
      fun resp seen' pre' hseen' => ?_
    dsimp only [k₂]
    cases resp with
    | guess _ => simp [runState_pure, StateT.run_pure]
    | challenge req stStar =>
      by_cases hok : log.all (fun w => !forbid req w)
      · simp only [hok, ↓reduceIte, peksIdealChalTag, run_bind, run_sample, runState_bind,
          runState_sample, StateT.run_bind, StateT.run_lift, pure_bind, bind_assoc, runState_pure,
          StateT.run_pure]
        refine congrArg (($ᵗ Tag) >>= ·) (funext fun tagStar =>
          run_bindTrack_inrSlice_eq_runState a H0 f2 _ _
            (fun _ pre'' => pure (pre''.any fun q =>
              decide (q.1 = (a, Sum.inr (r • pair (peksH1 H0 a (sel req)) (sk • g))))))
            seen' pre' hseen' fun _ _ _ hs => by simp [run_pure, hs])
      · simp [hok, runState_pure, StateT.run_pure]
    | trapdoor w st' =>
      cases rem with
      | zero => simp [runState_pure, StateT.run_pure]
      | succ rem' =>
        simp only [runState_bind, runState_query, StateT.run_bind, inrPlant]
        exact run_hitH2SliceLoop_eq_runState pair g forbid sel a sk r H0 f2 B rem' (w :: log)
          (some (st', .inl (sk • peksH1 H0 a w))) seen'
          (pre' ++ [((a, Sum.inl w), H0 (a, Sum.inl w))]) (fun tStar => by simp [hseen' tStar])

private theorem abs_cylinderAcc_peksLoop_sub_le [Fintype G₁] [DecidableEq G₁]
    [Fintype Gₜ] [DecidableEq Gₜ] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    [DecidableEq Salt] (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : F)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ∀ (rem : ℕ) (log : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)))
      (J : Finset Gₜ) (z : Gₜ → SaltedPEKSOut G₁ Tag) (seen : List Gₜ),
      (∀ t ∈ J, t ∈ seen) →
      |cylinderAcc (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
          (ProbOracleComp.simulate (inrSliceHandler a H0)
            (Prod.fst <$> saltedPEKSTrackLoop g forbid
              (peksRealChalTag pair g sel a sk r) a sk r B rem log st)) -
        cylinderAcc (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
          (ProbOracleComp.simulate (inrSliceHandler a H0)
            (Prod.fst <$> saltedPEKSTrackLoop g forbid
              (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W)
                (Tag := Tag) (Req := Req)) a sk r B rem log st))| ≤
        cylinderAcc (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
          (hitH2SliceLoop pair g forbid sel a sk r H0 B rem log seen st)
  | rem, log, st, J, z, seen, hinv => by
    rw [saltedPEKSTrackLoop, saltedPEKSTrackLoop, map_bind, map_bind, simulate_bind, simulate_bind,
      hitH2SliceLoop]
    refine abs_cylinderAcc_bind_sub_le _ _ _ _ J z seen fun resp J' z' seen' hsub hJ' => ?_
    have hinv' : ∀ t ∈ J', t ∈ seen' := fun t ht =>
      (hJ' t ht).elim (fun htJ => hsub t (hinv t htJ)) id
    cases resp with
    | guess _ => simp
    | challenge req stStar =>
      by_cases hok : log.all (fun w => !forbid req w)
      · simp only [hok, ↓reduceIte, peksRealChalTag, peksIdealChalTag, map_bind, map_pure,
          bind_pure, simulate_bind, simulate_query, simulate_sample,
          inrSliceHandler, pure_bind, bind_assoc]
        exact abs_cylinderAcc_snd_challenge_le (r • pair (peksH1 H0 a (sel req)) (sk • g))
          (fun tagStar => ProbOracleComp.simulate (inrSliceHandler a H0)
            (saltedPEKSPostLoop forbid a sk (sk • g) B req rem
              (some (stStar, .inr ⟨r • g, tagStar⟩)))) J' z' seen' (hinv' _)
      · simp [hok]
    | trapdoor w st' =>
      cases rem with
      | zero => simp
      | succ rem' =>
        simp only [map_bind, simulate_bind, simulate_query, inrSliceHandler, pure_bind]
        exact abs_cylinderAcc_peksLoop_sub_le pair g forbid sel a sk r H0 B rem' (w :: log)
          (some (st', .inl (sk • peksH1 H0 a w))) J' z' seen' hinv'

/-- **Clean-Salt `BF-ROM` Real-vs-Ideal-to-Hit Bound.** On any salt `a not in O.fixed.image
Prod.fst` and fixed `(sk, r)`, the distinguishing advantage between `peksRealAt` and `peksIdealAt`
is at most the pairing-hitting probability `peksHitAt`. -/
public theorem bfrom_saltedPEKS_unfixed_salt_le_hit
    [Fintype Salt] [DecidableEq Salt] [Fintype W] [DecidableEq W]
    [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ] [Fintype Tag] [Nonempty Tag] {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (a : Salt) (sk r : F)
    (ha : a ∉ O.fixed.image Prod.fst) :
    (Game.advantage
      (Internal.peksRealAt O pair g forbid sel q B a sk r)
      (Internal.peksIdealAt O g forbid q B a sk r) : ℝ) ≤
      (Game.succProbability (Internal.peksHitAt O pair g forbid sel q B a sk r) : ℝ) := by
  classical
  have hhit_eq (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
      (f2 : Gₜ → SaltedPEKSOut G₁ Tag) :
      Pr[(hitH2SliceLoop pair g forbid sel a sk r H0 B q [] [] none).run fun t => pure (f2 t)] =
        (Internal.sliceHitAt pair g forbid sel q B a sk r (inrPlant a H0 f2) true).toReal :=
    congrArg (fun ν : Game => (ν true).toReal) <| by
      dsimp only [Internal.sliceHitAt]
      rw [run_hitH2SliceLoop_eq_runState pair g forbid sel a sk r H0 f2 B q [] none [] [] (by simp),
        ProbComp.eval_bind, run_simulateState]
      exact congrArg (PMF.bind _) (funext fun ((_, chal), _) => by
        cases chal <;> simp [inrPlant, peksH1, ProbComp.eval_pure])
  simp only [Internal.peksRealAt, Internal.peksIdealAt, Internal.peksHitAt, Game.coe_advantage,
    Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
  rw [sum_toReal_inrPlant_eq O a ha (fun H =>
        Pr[(Prod.fst <$> saltedPEKSTrackLoop g forbid
          (peksRealChalTag pair g sel a sk r) a sk r B q [] none).run fun d => pure (H d)]),
    sum_toReal_inrPlant_eq O a ha (fun H =>
        Pr[(Prod.fst <$> saltedPEKSTrackLoop g forbid
          (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag)
            (Req := Req)) a sk r B q [] none).run fun d => pure (H d)]),
    sum_toReal_inrPlant_eq O a ha (fun H =>
        (Internal.sliceHitAt pair g forbid sel q B a sk r H true).toReal),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H0 _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      run_simulate_inrSliceHandler, hhit_eq] using
      abs_cylinderAcc_peksLoop_sub_le pair g forbid sel a sk r H0 B q [] none ∅
        (fun _ => (0, Classical.arbitrary Tag)) [] (fun _ hm => absurd hm (Finset.notMem_empty _)))
    ENNReal.toReal_nonneg

end H2Slice

end Cslib.Crypto.AIROM.SaltedPEKS
