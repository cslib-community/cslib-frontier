/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.InternalGames
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.InrSlice
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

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

/-! ### Shared `BF-ROM` Reduction Helpers (Internal) -/

section SharedReductionHelpers

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W]
  [Fintype Tag] [Nonempty Tag]

omit [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ]
  [DecidableEq Gₜ] [Fintype W] [DecidableEq W] [Fintype Tag] [Nonempty Tag] in
/-- Uniform-draw expectation of `Game.succProbability` equals `Game.succProbability` of the
bound game, in `ℝ`. -/
public theorem Internal.succProbability_bind_uniformOfFintype_eq_avg {α : Type}
    [Fintype α] [Nonempty α] (g : α → Game) :
    (Game.succProbability ((PMF.uniformOfFintype α).bind g) : ℝ) =
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, (Game.succProbability (g x) : ℝ) := by
  simp only [Game.coe_succProbability, Probability.PMF.bind_apply_toReal,
    Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]

omit [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ]
  [DecidableEq Gₜ] [Fintype W] [DecidableEq W] [Fintype Tag] [Nonempty Tag] in
/-- Salt-averaging bound over `(a, sk, r)` splitting fixed salts (`≤ P / |Salt|`) from unfixed
salts using `Game.advantage_bind_uniformOfFintype_le_avg` in `ℝ`. -/
public theorem Internal.advantage_bind_unfixed_salt_le {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (G₁_fn G₂_fn : Salt × Fˣ × Fˣ → Game) (rhs : Salt × Fˣ × Fˣ → ℝ)
    (hnn : ∀ x, 0 ≤ rhs x)
    (hunfixed : ∀ x, x.1 ∉ O.fixed.image Prod.fst →
      (Game.advantage (G₁_fn x) (G₂_fn x) : ℝ) ≤ rhs x) :
    (Game.advantage ((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind G₁_fn)
      ((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind G₂_fn) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Fintype.card (Salt × Fˣ × Fˣ) : ℝ)⁻¹ * ∑ x : Salt × Fˣ × Fˣ, rhs x := by
  let bad := O.fixed.image Prod.fst
  have h1 : (Game.advantage ((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind G₁_fn)
      ((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind G₂_fn) : ℝ) ≤
      (Fintype.card (Salt × Fˣ × Fˣ) : ℝ)⁻¹ *
        ∑ x : Salt × Fˣ × Fˣ, (Game.advantage (G₁_fn x) (G₂_fn x) : ℝ) := by
    have h := NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg G₁_fn G₂_fn)
    rwa [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, div_eq_inv_mul] at h
  have hsum : ∑ x : Salt × Fˣ × Fˣ, (Game.advantage (G₁_fn x) (G₂_fn x) : ℝ) ≤
      ∑ x : Salt × Fˣ × Fˣ, (if x.1 ∈ bad then (1 : ℝ) else 0) +
        ∑ x : Salt × Fˣ × Fˣ, rhs x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases ha : x.1 ∈ bad
    · simp only [ha, ↓reduceIte]
      have hle1 : (Game.advantage (G₁_fn x) (G₂_fn x) : ℝ) ≤ 1 :=
        NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
      linarith [hnn x]
    · simp only [ha, ↓reduceIte, zero_add]
      exact hunfixed x ha
  have hbad : (Fintype.card (Salt × Fˣ × Fˣ) : ℝ)⁻¹ *
      ∑ x : Salt × Fˣ × Fˣ, (if x.1 ∈ bad then (1 : ℝ) else 0) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
    have hbadSum : ∑ x : Salt × Fˣ × Fˣ, (if x.1 ∈ bad then (1 : ℝ) else 0) =
        (bad.card : ℝ) * (Fintype.card (Fˣ × Fˣ) : ℝ) := by
      rw [Fintype.sum_prod_type]
      calc ∑ a : Salt, ∑ _ : Fˣ × Fˣ, (if a ∈ bad then (1 : ℝ) else 0)
          = ∑ a : Salt, (if a ∈ bad then (1 : ℝ) else 0) * (Fintype.card (Fˣ × Fˣ) : ℝ) :=
            Finset.sum_congr rfl fun a _ => by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ = (bad.card : ℝ) * (Fintype.card (Fˣ × Fˣ) : ℝ) := by
            rw [← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcard : (bad.card : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans O.card_le
    have hpos : (Fintype.card (Fˣ × Fˣ) : ℝ) ≠ 0 := by positivity
    rw [hbadSum, Fintype.card_prod, Nat.cast_mul, ← div_eq_inv_mul,
      mul_div_mul_right _ _ hpos]
    exact div_le_div_of_nonneg_right hcard (by positivity)
  calc (Game.advantage ((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind G₁_fn)
          ((PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind G₂_fn) : ℝ)
      ≤ (Fintype.card (Salt × Fˣ × Fˣ) : ℝ)⁻¹ *
          ∑ x : Salt × Fˣ × Fˣ, (Game.advantage (G₁_fn x) (G₂_fn x) : ℝ) := h1
    _ ≤ (Fintype.card (Salt × Fˣ × Fˣ) : ℝ)⁻¹ *
          (∑ x : Salt × Fˣ × Fˣ, (if x.1 ∈ bad then (1 : ℝ) else 0) +
            ∑ x : Salt × Fˣ × Fˣ, rhs x) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (Fintype.card (Salt × Fˣ × Fˣ) : ℝ)⁻¹ *
          ∑ x : Salt × Fˣ × Fˣ, (if x.1 ∈ bad then (1 : ℝ) else 0) +
          (Fintype.card (Salt × Fˣ × Fˣ) : ℝ)⁻¹ * ∑ x : Salt × Fˣ × Fˣ, rhs x := mul_add ..
    _ ≤ (P : ℝ) / (Fintype.card Salt : ℝ) +
          (Fintype.card (Salt × Fˣ × Fˣ) : ℝ)⁻¹ * ∑ x : Salt × Fˣ × Fˣ, rhs x :=
        add_le_add hbad le_rfl

omit [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Pull sampling `(a, sk, r)` outside `O.toPMF` as a single uniform product draw. -/
public theorem Internal.bfrom_sample3_eq {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (loop : Salt → Fˣ → Fˣ →
      ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Bool) :
    evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
      let r ← ProbOracleComp.sample ($ᵗ Fˣ)
      loop a sk r) =
    (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun (a, sk, r) =>
      O.toPMF.bind fun H => ProbComp.eval ((loop a sk r).run fun d => pure (H d)) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hprod (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) :
      ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (PMF.uniformOfFintype Fˣ).bind fun r =>
          ProbComp.eval ((loop a sk r).run fun d => pure (H d))) =
      (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun (a, sk, r) =>
        ProbComp.eval ((loop a sk r).run fun d => pure (H d)) := by
    refine (congrArg _ (funext fun a => Probability.PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (Fˣ × Fˣ))
      fun (sk, r) => ProbComp.eval ((loop a sk r).run fun d => pure (H d)))).trans ?_
    exact Probability.PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (Salt × Fˣ × Fˣ))
      fun (a, sk, r) => ProbComp.eval ((loop a sk r).run fun d => pure (H d))
  exact (congrArg (O.toPMF.bind ·) (funext hprod)).trans (PMF.bind_comm ..)

/-- Expand `bfromGame O (saltedPEKSRealSelExp ...)` as a product mixture of `peksRealAt`. -/
public theorem Internal.bfrom_realSelExp_eq_bind {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    bfromGame O (saltedPEKSRealSelExp pair g forbid sel q) B =
      (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun (a, sk, r) =>
        peksRealAt O pair g forbid sel q B a (sk : F) (r : F) := by
  rw [bfromGame, saltedPEKSRealSelExp, Internal.bfrom_sample3_eq]
  rfl

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Expand `bfromGame O (saltedPEKSIdealForbidExp ...)` as a product mixture of `peksIdealAt`. -/
public theorem Internal.bfrom_idealForbidExp_eq_bind {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (g : G₁) (forbid : Req → W → Bool)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    bfromGame O (saltedPEKSIdealForbidExp (F := F) (Gₜ := Gₜ) g forbid q) B =
      (PMF.uniformOfFintype (Salt × Fˣ × Fˣ)).bind fun (a, sk, r) =>
        peksIdealAt O g forbid q B a (sk : F) (r : F) := by
  rw [bfromGame, saltedPEKSIdealForbidExp, Internal.bfrom_sample3_eq]
  rfl

omit [Fintype F] [DecidableEq F] [Nonempty Salt] in
/-- Triangle-inequality bound for left-vs-right `peksRealAt` via the shared `peksIdealAt`. -/
public theorem Internal.advantage_lr_realAt_le {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (selL selR : Req → W)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (a : Salt) (sk r : F) :
    (Game.advantage (peksRealAt O pair g forbid selL q B a sk r)
      (peksRealAt O pair g forbid selR q B a sk r) : ℝ) ≤
      (Game.advantage (peksRealAt O pair g forbid selL q B a sk r)
        (peksIdealAt O g forbid q B a sk r) : ℝ) +
      (Game.advantage (peksRealAt O pair g forbid selR q B a sk r)
        (peksIdealAt O g forbid q B a sk r) : ℝ) := by
  have h := Game.advantage_triangle
    (peksRealAt O pair g forbid selL q B a sk r)
    (peksIdealAt O g forbid q B a sk r)
    (peksRealAt O pair g forbid selR q B a sk r)
  rw [Game.advantage_comm (peksIdealAt O g forbid q B a sk r)] at h
  exact_mod_cast h

end SharedReductionHelpers

end Cslib.Crypto.AIROM.SaltedPEKS
