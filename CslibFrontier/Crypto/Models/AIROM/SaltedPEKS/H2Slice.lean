/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPEKS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.SliceTrack
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Clean-Salt `H2`-Slice Coupling for Salted PEKS

Internal helper module proving the pointwise clean-salt until-bad bound
`bfrom_saltedPEKS_unfixed_salt_le_hit` by planting only the `(a, Sum.inr -)` slice of the salted
PEKS random oracle and invoking `CslibFrontier.Crypto.Models.AIROM.SaltedVRF.SliceTrack`.

## Main results

* `Cslib.Crypto.AIROM.SaltedPEKS.bfrom_saltedPEKS_unfixed_salt_le_hit`: on any clean salt
  `a not in O.fixed.image Prod.fst` and fixed `(sk, r)`, the distinguishing advantage between real
  and ideal loops is bounded by the pairing-hitting probability at `(a, sk, r)`.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedVRF
open scoped NNReal Probability

section H2Slice

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

private def h2Plant [DecidableEq Salt] (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (f2 : Gₜ → SaltedPEKSOut G₁ Tag) : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag
  | (a', Sum.inr t) => if a' = a then f2 t else H0 (a', Sum.inr t)
  | d => H0 d

private def h2SliceHandler [DecidableEq Salt] (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) :
    SaltedPEKSDomain Salt W Gₜ →
      ProbOracleComp (fun _ : Gₜ => SaltedPEKSOut G₁ Tag) (SaltedPEKSOut G₁ Tag)
  | (a', Sum.inr t) => if a' = a then ProbOracleComp.query t else pure (H0 (a', Sum.inr t))
  | d => pure (H0 d)

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem extend_eq_h2Plant [DecidableEq Salt] (a : Salt)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (f2 : Gₜ → SaltedPEKSOut G₁ Tag) :
    Function.extend (fun t : Gₜ => (a, (Sum.inr t : W ⊕ Gₜ))) f2 H0 = h2Plant a H0 f2 := by
  funext ⟨a', q⟩
  cases q with
  | inl w => simp [h2Plant]
  | inr t =>
    by_cases ha : a' = a
    · subst ha
      have hinj : Function.Injective (fun t : Gₜ => (a', (Sum.inr t : W ⊕ Gₜ))) :=
        fun _ _ h => by simpa using h
      simp [h2Plant, hinj.extend_apply]
    · have hnot : ¬ ∃ t' : Gₜ, (a, (Sum.inr t' : W ⊕ Gₜ)) = (a', Sum.inr t) := by
        rintro ⟨_, h⟩
        exact ha (Prod.mk.inj h).1.symm
      simp [h2Plant, ha, Function.extend_apply' _ _ _ hnot]

omit [Field F] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem sum_toReal_h2Plant_eq [Fintype Salt] [DecidableEq Salt]
    [Fintype W] [DecidableEq W] [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Tag] [Nonempty Tag] {P : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (a : Salt) (ha : a ∉ O.fixed.image Prod.fst)
    (g : (SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) → ℝ) :
    ∑ H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag, (O.toPMF H).toReal * g H =
      ∑ H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag, (O.toPMF H0).toReal *
        ∑ f2 : Gₜ → SaltedPEKSOut G₁ Tag,
          (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag) f2).toReal * g (h2Plant a H0 f2) := by
  classical
  have hfree : ∀ t : Gₜ, (a, (Sum.inr t : W ⊕ Gₜ)) ∉ O.fixed := fun t hm =>
    ha (Finset.mem_image.mpr ⟨(a, Sum.inr t), hm, rfl⟩)
  have hpmf : (O.toPMF.bind fun H0 =>
      (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)).bind fun f2 => PMF.pure (h2Plant a H0 f2)) =
      O.toPMF := by
    simpa only [extend_eq_h2Plant, PMF.bind_pure] using
      O.toPMF_bind_bind_extend (e := fun t : Gₜ => (a, (Sum.inr t : W ⊕ Gₜ)))
        (fun _ _ h => by simpa using h) hfree PMF.pure
  conv_lhs => rw [← hpmf]
  simp only [Probability.PMF.bind_apply_toReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f2 _ => ?_
  rw [Finset.sum_eq_single (h2Plant a H0 f2)]
  · simp [mul_assoc]
  · intro H _ hne
    simp [PMF.pure_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem run_simulate_h2SliceHandler {α : Type} [DecidableEq Salt]
    (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (prog : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) α) :
    (ProbOracleComp.simulate (h2SliceHandler a H0) prog).run (fun t => pure (f2 t)) =
      prog.run (fun d => pure (h2Plant a H0 f2 d)) := by
  induction prog with
  | pure _ => rfl
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun c => ProbOracleComp.run
        (ProbOracleComp.simulate (h2SliceHandler a H0) (cont c)) _) =
        ProbComp.unifFin m >>= fun c => ProbOracleComp.run (cont c) _
      simp_rw [ih]
    | inr d =>
      rcases d with ⟨a', w | t⟩
      · change ProbOracleComp.run (h2SliceHandler a H0 (a', Sum.inl w) >>= fun r =>
            ProbOracleComp.simulate (h2SliceHandler a H0) (cont r)) _ =
          ProbOracleComp.run (cont (h2Plant a H0 f2 (a', Sum.inl w))) _
        simpa [h2SliceHandler, h2Plant, run_bind, run_pure] using ih (H0 (a', Sum.inl w))
      · change ProbOracleComp.run (h2SliceHandler a H0 (a', Sum.inr t) >>= fun r =>
            ProbOracleComp.simulate (h2SliceHandler a H0) (cont r)) _ =
          ProbOracleComp.run (cont (h2Plant a H0 f2 (a', Sum.inr t))) _
        by_cases ha : a' = a
        · simpa [h2SliceHandler, h2Plant, ha, run_bind, run_query] using ih (f2 t)
        · simpa [h2SliceHandler, h2Plant, ha, run_bind, run_pure] using ih (H0 (a', Sum.inr t))

omit [Field F] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem run_bindTrack_h2Slice_eq_runState {α β : Type}
    [DecidableEq Salt] [DecidableEq W] [DecidableEq Gₜ]
    (a : Salt) (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (f2 : Gₜ → SaltedPEKSOut G₁ Tag)
    (p : ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) α)
    (k₁ : α → List Gₜ → ProbOracleComp (fun _ : Gₜ => SaltedPEKSOut G₁ Tag) β)
    (k₂ : α → List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag) → ProbComp β) :
    ∀ (seen : List Gₜ) (pre : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)),
      (∀ tStar : Gₜ, decide (tStar ∈ seen) = pre.any fun q => decide (q.1 = (a, Sum.inr tStar))) →
      (∀ (v : α) (seen' : List Gₜ)
        (pre' : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)),
        (∀ tStar : Gₜ,
          decide (tStar ∈ seen') = pre'.any fun q => decide (q.1 = (a, Sum.inr tStar))) →
        (k₁ v seen').run (fun t => pure (f2 t)) = k₂ v pre') →
      (bindTrack (ProbOracleComp.simulate (h2SliceHandler a H0) p) seen k₁).run
          (fun t => pure (f2 t)) =
        ((p.runState fun d l =>
            pure (h2Plant a H0 f2 d, l ++ [(d, h2Plant a H0 f2 d)])).run pre) >>=
          fun z => k₂ z.1 z.2 := by
  induction p with
  | pure v =>
    intro seen pre hseen hk
    change (k₁ v seen).run (fun t => pure (f2 t)) =
      ((ProbOracleComp.runState (pure v) _).run pre) >>= _
    simpa [runState_pure, StateT.run_pure] using hk v seen pre hseen
  | liftBind q cont ih =>
    intro seen pre hseen hk
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun c => ProbOracleComp.run
        (bindTrack (ProbOracleComp.simulate (h2SliceHandler a H0) (cont c)) seen k₁) _) =
        (ProbComp.unifFin m >>= fun c => (ProbOracleComp.runState (cont c) _).run pre) >>= _
      rw [bind_assoc]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun c => ih c seen pre hseen hk)
    | inr d =>
      rcases d with ⟨a', w | t⟩
      · have hseen' (tStar : Gₜ) : decide (tStar ∈ seen) =
            (pre ++ [((a', Sum.inl w), H0 (a', Sum.inl w))]).any
              fun q => decide (q.1 = (a, Sum.inr tStar)) := by
          simp [hseen tStar]
        change ProbOracleComp.run (bindTrack (h2SliceHandler a H0 (a', Sum.inl w) >>= fun r =>
            ProbOracleComp.simulate (h2SliceHandler a H0) (cont r)) seen k₁) _ =
          ((ProbOracleComp.runState (cont (h2Plant a H0 f2 (a', Sum.inl w))) _).run
            (pre ++ [((a', Sum.inl w), h2Plant a H0 f2 (a', Sum.inl w))])) >>= _
        simpa [h2SliceHandler, h2Plant] using
          ih (H0 (a', Sum.inl w)) seen (pre ++ [((a', Sum.inl w), H0 (a', Sum.inl w))]) hseen' hk
      · change ProbOracleComp.run (bindTrack (h2SliceHandler a H0 (a', Sum.inr t) >>= fun r =>
            ProbOracleComp.simulate (h2SliceHandler a H0) (cont r)) seen k₁) _ =
          ((ProbOracleComp.runState (cont (h2Plant a H0 f2 (a', Sum.inr t))) _).run
            (pre ++ [((a', Sum.inr t), h2Plant a H0 f2 (a', Sum.inr t))])) >>= _
        by_cases ha : a' = a
        · subst ha
          have hseen' (tStar : Gₜ) : decide (tStar ∈ t :: seen) =
              (pre ++ [((a', Sum.inr t), f2 t)]).any
                fun q => decide (q.1 = (a', Sum.inr tStar)) := by
            simp only [List.mem_cons, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
              Prod.mk.injEq, Sum.inr.injEq, true_and, ← hseen tStar]
            by_cases ht : tStar = t <;> simp [ht, Ne.symm]
          have hbt : bindTrack (ProbOracleComp.query t >>= fun r =>
              ProbOracleComp.simulate (h2SliceHandler a' H0) (cont r)) seen k₁ =
              ProbOracleComp.query t >>= fun r =>
                bindTrack (ProbOracleComp.simulate (h2SliceHandler a' H0) (cont r)) (t :: seen)
                  k₁ := rfl
          simpa [h2SliceHandler, h2Plant, hbt, run_bind, run_query] using
            ih (f2 t) (t :: seen) (pre ++ [((a', Sum.inr t), f2 t)]) hseen' hk
        · have hseen' (tStar : Gₜ) : decide (tStar ∈ seen) =
              (pre ++ [((a', Sum.inr t), H0 (a', Sum.inr t))]).any
                fun q => decide (q.1 = (a, Sum.inr tStar)) := by
            simp [ha, hseen tStar]
          simpa [h2SliceHandler, h2Plant, ha] using
            ih (H0 (a', Sum.inr t)) seen (pre ++ [((a', Sum.inr t), H0 (a', Sum.inr t))]) hseen' hk

private noncomputable def hitH2SliceLoop [Fintype Tag] [Nonempty Tag] [DecidableEq Salt]
    [DecidableEq Gₜ] (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (a : Salt) (sk r : F)
    (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ℕ → List W → List Gₜ → Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)) →
      ProbOracleComp (fun _ : Gₜ => SaltedPEKSOut G₁ Tag) Bool
  | rem, log, seen, st =>
    let pk := sk • g
    bindTrack (ProbOracleComp.simulate (h2SliceHandler a H0) (B (a, pk, st))) seen
      fun resp seen' =>
        match resp with
        | .guess _ => pure false
        | .challenge req stStar =>
          if log.all (fun w => !forbid req w) then
            let tStar := r • pair (peksH1 H0 a (sel req)) pk
            ProbOracleComp.sample ($ᵗ Tag) >>= fun tagStar =>
              bindTrack (ProbOracleComp.simulate (h2SliceHandler a H0)
                (saltedPEKSPostLoop forbid a sk pk B req rem
                  (some (stStar, .inr ⟨r • g, tagStar⟩)))) seen'
                fun _ s => pure (decide (tStar ∈ s))
          else pure false
        | .trapdoor w st' =>
          match rem with
          | 0 => pure false
          | rem' + 1 =>
            hitH2SliceLoop pair g forbid sel a sk r H0 B rem' (w :: log) seen'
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
          (fun d l => pure (h2Plant a H0 f2 d, l ++ [(d, h2Plant a H0 f2 d)]))).run pre >>=
          fun z => match z.1.2 with
            | none => pure false
            | some req => pure (z.2.any fun q =>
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
        (fun d l => pure (h2Plant a H0 f2 d, l ++ [(d, h2Plant a H0 f2 d)]))).run pre' >>=
        fun ((_, chal), log') => match chal with
          | none => pure false
          | some req => pure (log'.any fun q =>
              decide (q.1 = (a, Sum.inr (r • pair (peksH1 H0 a (sel req)) (sk • g)))))
    refine run_bindTrack_h2Slice_eq_runState a H0 f2 (B (a, sk • g, st)) _ k₂ seen pre hseen
      fun resp seen' pre' hseen' => ?_
    dsimp only [k₂]
    cases resp with
    | guess _ => simp [runState_pure, StateT.run_pure]
    | challenge req stStar =>
      by_cases hok : log.all (fun w => !forbid req w)
      · simp only [hok, ↓reduceIte, peksIdealChalTag, run_bind, run_sample, runState_bind,
          runState_sample, StateT.run_bind, StateT.run_lift, pure_bind, bind_assoc, runState_pure,
          StateT.run_pure]
        refine congrArg (($ᵗ Tag) >>= ·) (funext fun tagStar => ?_)
        exact run_bindTrack_h2Slice_eq_runState a H0 f2 _ _
          (fun _ pre'' => pure (pre''.any fun q =>
            decide (q.1 = (a, Sum.inr (r • pair (peksH1 H0 a (sel req)) (sk • g))))))
          seen' pre' hseen' fun _ _ _ hs => by simp [run_pure, hs]
      · simp [hok, runState_pure, StateT.run_pure]
    | trapdoor w st' =>
      cases rem with
      | zero => simp [runState_pure, StateT.run_pure]
      | succ rem' =>
        have hseen'' (tStar : Gₜ) : decide (tStar ∈ seen') =
            (pre' ++ [((a, Sum.inl w), H0 (a, Sum.inl w))]).any
              fun q => decide (q.1 = (a, Sum.inr tStar)) := by
          simp [hseen' tStar]
        simp only [runState_bind, runState_query, StateT.run_bind, h2Plant]
        change (hitH2SliceLoop pair g forbid sel a sk r H0 B rem' (w :: log) seen'
            (some (st', .inl (sk • peksH1 H0 a w)))).run (fun t => pure (f2 t)) =
          (pure (H0 (a, Sum.inl w), pre' ++ [((a, Sum.inl w), H0 (a, Sum.inl w))]) >>= fun x =>
            ((saltedPEKSTrackLoop g forbid (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ)
              (Salt := Salt) (W := W) (Tag := Tag) (Req := Req)) a sk r B rem' (w :: log)
              (some (st', .inl (sk • x.1.1)))).runState _).run x.2) >>= _
        rw [pure_bind]
        exact run_hitH2SliceLoop_eq_runState pair g forbid sel a sk r H0 f2 B rem' (w :: log)
          (some (st', .inl (sk • peksH1 H0 a w))) seen'
          (pre' ++ [((a, Sum.inl w), H0 (a, Sum.inl w))]) hseen''

omit [Field F] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem cylinderAcc_sample_tag_eq_prod [Fintype G₁] [DecidableEq G₁]
    [Fintype Gₜ] [DecidableEq Gₜ] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (J : Finset Gₜ) (z : Gₜ → SaltedPEKSOut G₁ Tag)
    (post : Tag → ProbOracleComp (fun _ : Gₜ => SaltedPEKSOut G₁ Tag) Bool) :
    cylinderAcc (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
        (ProbOracleComp.sample ($ᵗ Tag) >>= post) =
      cylinderAcc (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
        (ProbOracleComp.sample ($ᵗ (SaltedPEKSOut G₁ Tag)) >>= fun y => post y.2) := by
  have h1 : ∀ f2 : Gₜ → SaltedPEKSOut G₁ Tag,
      Pr[(ProbOracleComp.sample ($ᵗ Tag) >>= post).run fun t => pure (f2 t)] =
        Pr[(ProbOracleComp.sample ($ᵗ (SaltedPEKSOut G₁ Tag)) >>= fun y => post y.2).run
          fun t => pure (f2 t)] := fun f2 => by
    let k : Tag → PMF Bool := fun u => ProbComp.eval ((post u).run fun t => pure (f2 t))
    have hprod : (PMF.uniformOfFintype (G₁ × Tag)).bind (fun y => k y.2) =
        (PMF.uniformOfFintype Tag).bind k := by
      have hm : (PMF.uniformOfFintype (G₁ × Tag)).bind (fun y => k y.2) =
          ((PMF.uniformOfFintype (G₁ × Tag)).map Prod.snd).bind k :=
        (PMF.bind_map (PMF.uniformOfFintype (G₁ × Tag)) Prod.snd k).symm
      rw [hm, Probability.PMF.uniformOfFintype_prod_map_snd]
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact congrArg (fun ν : PMF Bool => (ν true).toReal) hprod.symm
  unfold cylinderAcc
  refine Finset.sum_congr rfl fun f2 _ => ?_
  by_cases h : ∀ x ∈ J, f2 x = z x
  · rw [ite_eq_left h, ite_eq_left h, h1 f2]
  · rw [ite_eq_right h, ite_eq_right h]

omit [Field F] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem abs_cylinderAcc_peks_challenge_le [Fintype G₁] [DecidableEq G₁]
    [Fintype Gₜ] [DecidableEq Gₜ] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (tStar : Gₜ) (post : Tag → ProbOracleComp (fun _ : Gₜ => SaltedPEKSOut G₁ Tag) Bool)
    (J : Finset Gₜ) (z : Gₜ → SaltedPEKSOut G₁ Tag) (seen : List Gₜ)
    (htMem : tStar ∈ J → tStar ∈ seen) :
    |cylinderAcc (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
        (ProbOracleComp.query tStar >>= fun y => post y.2) -
      cylinderAcc (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
        (ProbOracleComp.sample ($ᵗ Tag) >>= post)| ≤
      cylinderAcc (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
        (ProbOracleComp.sample ($ᵗ Tag) >>= fun u =>
          bindTrack (post u) seen fun _ s => pure (decide (tStar ∈ s))) := by
  rw [cylinderAcc_sample_tag_eq_prod J z post,
    cylinderAcc_sample_tag_eq_prod J z fun u =>
      bindTrack (post u) seen fun _ s => pure (decide (tStar ∈ s))]
  by_cases ht : tStar ∈ J
  · have hrhs : cylinderAcc (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
        (ProbOracleComp.sample ($ᵗ (SaltedPEKSOut G₁ Tag)) >>= fun y =>
          bindTrack (post y.2) seen fun _ s => pure (decide (tStar ∈ s))) =
        Pr[uniformOracle Gₜ (SaltedPEKSOut G₁ Tag), {H | ∀ x ∈ J, H x = z x}] := by
      simp only [cylinderAcc_sample_unif_eq, cylinderAcc_bindTrack_mem _ tStar _ _ _ (htMem ht),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity : (Fintype.card (SaltedPEKSOut G₁ Tag) : ℝ) ≠ 0)]
    rw [hrhs]
    have h1 := cylinderAcc_le_cylinder (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
      (ProbOracleComp.query tStar >>= fun y => post y.2)
    have h2 := cylinderAcc_le_cylinder (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
      (ProbOracleComp.sample ($ᵗ (SaltedPEKSOut G₁ Tag)) >>= fun y => post y.2)
    have hnn1 := cylinderAcc_nonneg (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
      (ProbOracleComp.query tStar >>= fun y => post y.2)
    have hnn2 := cylinderAcc_nonneg (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
      (ProbOracleComp.sample ($ᵗ (SaltedPEKSOut G₁ Tag)) >>= fun y => post y.2)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · change |cylinderAcc _ J z (OracleComp.query (Sum.inr tStar) >>= fun y => post y.2) - _| ≤ _
    rw [cylinderAcc_split_coord _ z ht, cylinderAcc_sample_unif_eq, cylinderAcc_sample_unif_eq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ =>
      abs_cylinderAcc_insert_sub_le_bindTrack tStar y (post y.2) J ht z seen)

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
          (ProbOracleComp.simulate (h2SliceHandler a H0)
            (Prod.fst <$> saltedPEKSTrackLoop g forbid
              (peksRealChalTag pair g sel a sk r) a sk r B rem log st)) -
        cylinderAcc (uniformOracle Gₜ (SaltedPEKSOut G₁ Tag)) J z
          (ProbOracleComp.simulate (h2SliceHandler a H0)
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
    | guess b => simp
    | challenge req stStar =>
      by_cases hok : log.all (fun w => !forbid req w)
      · simp only [hok, ↓reduceIte, peksRealChalTag, peksIdealChalTag, map_bind, map_pure,
          bind_pure, simulate_bind, simulate_query, simulate_sample, simulate_pure,
          h2SliceHandler, pure_bind]
        rw [bind_assoc]
        simp only [pure_bind]
        exact abs_cylinderAcc_peks_challenge_le (r • pair (peksH1 H0 a (sel req)) (sk • g))
          (fun tagStar => ProbOracleComp.simulate (h2SliceHandler a H0)
            (saltedPEKSPostLoop forbid a sk (sk • g) B req rem
              (some (stStar, .inr ⟨r • g, tagStar⟩)))) J' z' seen' (hinv' _)
      · simp [hok]
    | trapdoor w st' =>
      cases rem with
      | zero => simp
      | succ rem' =>
        simp only [map_bind, simulate_bind, simulate_query, h2SliceHandler, pure_bind]
        exact abs_cylinderAcc_peksLoop_sub_le pair g forbid sel a sk r H0 B rem' (w :: log)
          (some (st', .inl (sk • peksH1 H0 a w))) J' z' seen' hinv'

/-- **Clean-Salt `BF-ROM` Real-vs-Ideal-to-Hit Bound.** On any salt `a not in O.fixed.image
Prod.fst` and fixed `(sk, r)`, the distinguishing advantage between real and ideal loops is at most
the pairing-hitting probability at `(a, sk, r)`. -/
public theorem bfrom_saltedPEKS_unfixed_salt_le_hit
    [Fintype Salt] [DecidableEq Salt] [Fintype W] [DecidableEq W]
    [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ] [Fintype Tag] [Nonempty Tag] {P q : ℕ}
    (O : BitFixingOracle (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) P)
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (forbid : Req → W → Bool) (sel : Req → W)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (a : Salt) (sk r : F)
    (ha : a ∉ O.fixed.image Prod.fst) :
    let hitAt (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) : Game :=
      ProbComp.eval (((simulateState logHandler (saltedPEKSTrackLoop g forbid
        (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag)
          (Req := Req)) a sk r B q [] none)).run []).run fun d => pure (H d)) >>=
        fun ((_, chal), log) => match chal with
          | none => PMF.pure false
          | some req => PMF.pure (log.any fun p =>
              decide (p.1 = (a, Sum.inr (r • pair (peksH1 H a (sel req)) (sk • g)))))
    (Game.advantage
      (O.toPMF.bind fun H => ProbComp.eval ((Prod.fst <$> saltedPEKSTrackLoop g forbid
        (peksRealChalTag pair g sel a sk r) a sk r B q [] none).run fun d => pure (H d)))
      (O.toPMF.bind fun H => ProbComp.eval ((Prod.fst <$> saltedPEKSTrackLoop g forbid
        (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag)
          (Req := Req)) a sk r B q [] none).run fun d => pure (H d))) : ℝ) ≤
      (Game.succProbability (O.toPMF.bind hitAt) : ℝ) := by
  classical
  intro hitAt
  have hhit_eq (H0 : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
      (f2 : Gₜ → SaltedPEKSOut G₁ Tag) :
      Pr[(hitH2SliceLoop pair g forbid sel a sk r H0 B q [] [] none).run fun t => pure (f2 t)] =
        (hitAt (h2Plant a H0 f2) true).toReal :=
    congrArg (fun ν : Game => (ν true).toReal) <| by
      dsimp only [hitAt]
      rw [run_hitH2SliceLoop_eq_runState pair g forbid sel a sk r H0 f2 B q [] none [] [] (by simp),
        ProbComp.eval_bind, run_simulateState]
      exact congrArg (PMF.bind _) (funext fun z => by
        cases z.1.2 <;> simp [h2Plant, peksH1, ProbComp.eval_pure])
  simp only [Game.coe_advantage, Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
  rw [sum_toReal_h2Plant_eq O a ha (fun H =>
        Pr[(Prod.fst <$> saltedPEKSTrackLoop g forbid
          (peksRealChalTag pair g sel a sk r) a sk r B q [] none).run fun d => pure (H d)]),
    sum_toReal_h2Plant_eq O a ha (fun H =>
        Pr[(Prod.fst <$> saltedPEKSTrackLoop g forbid
          (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag)
            (Req := Req)) a sk r B q [] none).run fun d => pure (H d)]),
    sum_toReal_h2Plant_eq O a ha (fun H => (hitAt H true).toReal),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H0 _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      run_simulate_h2SliceHandler, hhit_eq] using
      abs_cylinderAcc_peksLoop_sub_le pair g forbid sel a sk r H0 B q [] none ∅
        (fun _ => (0, Classical.arbitrary Tag)) [] (fun _ hm => absurd hm (Finset.notMem_empty _)))
    ENNReal.toReal_nonneg

end H2Slice

end Cslib.Crypto.AIROM.SaltedPEKS
