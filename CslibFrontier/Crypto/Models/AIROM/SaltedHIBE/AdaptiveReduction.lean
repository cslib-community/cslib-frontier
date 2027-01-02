/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Adaptive
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Reduction
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Salted Random-Oracle HIBE: Adaptive-ID Guessing Decomposition and `BF-ROM` Reduction

Proves the exact adaptive-to-selective identity-guessing decomposition for depth-`L` salted
Gentry-Silverberg HIBE and lifts it (splitting fixed salts before identity guessing so `P / |Salt|`
is not multiplied by `|HibeId L Id|`) to conditional `(P, T)`-`BF-ROM` bounds:

* `Cslib.Crypto.AIROM.SaltedHIBE.eval_hibeAdaptPostLoop_eq_post`: post-challenge equivalence
  between `hibeAdaptPostLoop` and `hibePostLoop` under `hibeAdaptToSel`.
* `Cslib.Crypto.AIROM.SaltedHIBE.succProbability_saltedHibeAdaptAt_sub_eq_sum`: exact fixed-salt
  adaptive-to-selective guessing identity on `Game.succProbability`.
* `Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeAdaptRealRand_le_of_bdh_le`: `(P, T)`-`BF-ROM`
  adaptive-ID `IND$-CPA` bound `P / |Salt| + |HibeId L Id| * ((q + 2) * T) * eps_bdh`.
* `Cslib.Crypto.AIROM.SaltedHIBE.bfrom_saltedHibeAdaptLR_le_of_bdh_le`: `(P, T)`-`BF-ROM`
  adaptive-ID left-vs-right `IND-CPA` bound `P / |Salt| + 2 * |HibeId L Id| * ((q + 2) * T) *
  eps_bdh`.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section GuessingHelpers

private theorem summable_pmf_mul_game {α : Type} (μ : PMF α) (f : α → Game) :
    Summable fun x => (μ x).toReal * ((f x) true).toReal := by
  have h : Summable fun x => (μ x * f x true).toReal :=
    ENNReal.summable_toReal ((PMF.bind_apply μ f true) ▸ PMF.apply_ne_top (μ.bind f) true)
  simpa only [ENNReal.toReal_mul] using h

private theorem bind_diff_toReal {α : Type} (μ : PMF α) (f g : α → Game) :
    ((μ.bind f) true).toReal - ((μ.bind g) true).toReal =
      ∑' x : α, (μ x).toReal * (((f x) true).toReal - ((g x) true).toReal) := by
  rw [Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum,
    ← Summable.tsum_sub (summable_pmf_mul_game μ f) (summable_pmf_mul_game μ g)]
  exact tsum_congr fun x => (mul_sub _ _ _).symm

private theorem sum_tsum_diff_comm {α ι : Type} (s : Finset ι) (μ : PMF α)
    (f g : ι → α → Game) :
    ∑ i ∈ s, ∑' x : α, (μ x).toReal * (((f i x) true).toReal - ((g i x) true).toReal) =
      ∑' x : α, (μ x).toReal * ∑ i ∈ s, (((f i x) true).toReal - ((g i x) true).toReal) := by
  have hs (i : ι) :
      Summable fun x => (μ x).toReal * (((f i x) true).toReal - ((g i x) true).toReal) :=
    ((summable_pmf_mul_game μ (f i)).sub (summable_pmf_mul_game μ (g i))).congr fun x =>
      (mul_sub _ _ _).symm
  rw [← Summable.tsum_finsetSum fun i _ => hs i]
  exact tsum_congr fun x => (Finset.mul_sum s _ _).symm

private theorem sum_bind_diff_eq_tsum {α ι : Type} (s : Finset ι) (μ : PMF α)
    (f g : ι → α → Game) :
    ∑ i ∈ s, (((μ.bind (f i)) true).toReal - ((μ.bind (g i)) true).toReal) =
      ∑' x : α, (μ x).toReal * ∑ i ∈ s, (((f i x) true).toReal - ((g i x) true).toReal) := by
  simp_rw [bind_diff_toReal]
  exact sum_tsum_diff_comm s μ f g

private theorem hibeAdaptToSel_prev_false {L mLen : ℕ} {G₁ G₂ Gₜ Salt Id State Req : Type}
    [DecidableEq Id] (idGuess : HibeId L Id)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen)
    (a : Salt) (mpk : G₁) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen)) :
    hibeAdaptToSel idGuess B
      { salt := a, mpk := mpk, prev := prev.map fun p => ((p.1, false), p.2) } =
      B { salt := a, mpk := mpk, prev := prev } >>= fun resp =>
        match resp with
        | .halt _ => pure (.halt false)
        | .extract id st' =>
          if id.isPrefixOf idGuess then pure (.halt false) else pure (.extract id (st', false))
        | .challenge target req st' =>
          if target = idGuess then pure (.challenge req (st', true)) else pure (.halt false) := by
  rcases prev with _ | ⟨st, rep⟩ <;>
    simp only [hibeAdaptToSel, Option.map_none, Option.map_some]
  all_goals
    refine congrArg (B _ >>= ·) (funext fun resp => ?_)
    cases resp with
    | halt _ => simp
    | extract _ _ => simp only [Bool.not_false, Bool.true_and]
    | challenge _ _ _ => simp

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [DecidableEq Id]

/-- After the challenge query, `hibeAdaptPostLoop` evaluates identically to `hibePostLoop`
executed on the wrapped selective adversary `hibeAdaptToSel target B`. -/
public theorem eval_hibeAdaptPostLoop_eq_post (g₁ : G₁) (target : HibeId L Id) (a : Salt) (msk : F)
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ∀ (rem : ℕ) (st : State) (reply : SaltedHibeReply G₁ G₂ mLen),
      ProbComp.eval ((hibeAdaptPostLoop g₁ target a msk B rem (some (st, reply))).run
        fun d => pure (H d)) =
        ProbComp.eval ((hibePostLoop g₁ target a msk (hibeAdaptToSel target B) rem
          (some ((st, true), reply))).run fun d => pure (H d))
  | 0, st, reply => by
    simp only [hibeAdaptPostLoop, hibePostLoop, hibeAdaptToSel, run_bind, ProbComp.eval_bind,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp <;> simp [run_pure, ProbComp.eval_pure, PMF.pure_bind]
  | rem + 1, st, reply => by
    simp only [hibeAdaptPostLoop, hibePostLoop, hibeAdaptToSel, run_bind, ProbComp.eval_bind,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | halt _ | challenge _ _ _ => simp [run_pure, ProbComp.eval_pure, PMF.pure_bind]
    | extract id st' =>
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, run_pure,
        ProbComp.eval_pure, PMF.pure_bind]
      by_cases hpref : id.isPrefixOf target = true
      · simp only [hpref, ↓reduceIte]
        exact eval_hibeAdaptPostLoop_eq_post g₁ target a msk H B rem st' (.extractKey none)
      · simp only [hpref, Bool.false_eq_true, ↓reduceIte, run_bind, ProbComp.eval_bind]
        exact congrArg (PMF.bind _) (funext fun sk =>
          eval_hibeAdaptPostLoop_eq_post g₁ target a msk H B rem st' (.extractKey (some sk)))

variable [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Id]

private theorem adaptPreLoop_challenge_diff_eq (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString mLen) (a : Salt) (msk r : F)
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen)
    (k : ℕ) (queried : List (HibeId L Id)) (target : HibeId L Id) (req : Req) (st' : State)
    (fSome fNone : HibeId L Id → SaltedHibeQuery L Id (State × Bool) Req →
      ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen) Bool)
    (hfSome_halt : ∀ g b, fSome g (.halt b) = pure b)
    (hfNone_halt : ∀ g b, fNone g (.halt b) = pure b)
    (hfSome_ch : ∀ g req' st'', fSome g (.challenge req' st'') = do
      let ct ← hibeOracleChallenge pair g₁ (some sel) a msk r g req'
      hibePostLoop g₁ g a msk (hibeAdaptToSel g B) k (some (st'', .challengeCT ct)))
    (hfNone_ch : ∀ g req' st'', fNone g (.challenge req' st'') = do
      let ct ← hibeOracleChallenge pair g₁ none a msk r g req'
      hibePostLoop g₁ g a msk (hibeAdaptToSel g B) k (some (st'', .challengeCT ct))) :
    ((ProbComp.eval ((if queried.any (fun id => id.isPrefixOf target) then pure false
      else do
        let ct ← hibeOracleChallenge pair g₁ (some sel) a msk r target req
        hibeAdaptPostLoop g₁ target a msk B k (some (st', .challengeCT ct))).run
          fun d => pure (H d))) true).toReal -
      ((ProbComp.eval ((if queried.any (fun id => id.isPrefixOf target) then pure false
      else do
        let ct ← hibeOracleChallenge pair g₁ none a msk r target req
        hibeAdaptPostLoop g₁ target a msk B k (some (st', .challengeCT ct))).run
          fun d => pure (H d))) true).toReal =
      ∑ idGuess ∈ Finset.univ.filter (fun g : HibeId L Id => !queried.any (·.isPrefixOf g)),
        ((((ProbComp.eval ((if target = idGuess then pure (.challenge req (st', true))
          else pure (.halt false) :
            ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen)
              (SaltedHibeQuery L Id (State × Bool) Req)).run fun d => pure (H d))).bind fun resp =>
          ProbComp.eval ((fSome idGuess resp).run fun d => pure (H d))) true).toReal -
        (((ProbComp.eval ((if target = idGuess then pure (.challenge req (st', true))
          else pure (.halt false) :
            ProbOracleComp (fun _ : SaltedHibeDomain L Salt Id Gₜ => SaltedHibeRange G₂ mLen)
              (SaltedHibeQuery L Id (State × Bool) Req)).run fun d => pure (H d))).bind fun resp =>
          ProbComp.eval ((fNone idGuess resp).run fun d => pure (H d))) true).toReal) := by
  by_cases hbad : queried.any (fun id => id.isPrefixOf target) = true
  · simp only [hbad, ↓reduceIte, sub_self]
    refine (Finset.sum_eq_zero fun idGuess hid => ?_).symm
    have hne : target ≠ idGuess := fun heq => by
      subst heq
      simp [hbad] at hid
    simp [hne, hfSome_halt, hfNone_halt, run_pure, ProbComp.eval_pure, PMF.pure_bind]
  · rw [Finset.sum_eq_single target]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, run_pure, ProbComp.eval_pure,
        PMF.pure_bind, hfSome_ch, hfNone_ch, run_bind, ProbComp.eval_bind]
      simp_rw [eval_hibeAdaptPostLoop_eq_post g₁ target a msk H B k st']
    · intro idGuess _ hne
      simp [hne.symm, hfSome_halt, hfNone_halt, run_pure, ProbComp.eval_pure, PMF.pure_bind]
    · intro hnot
      exact absurd (by simp [hbad]) hnot

private theorem eval_hibeAdaptPreLoop_diff_eq_sum (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString mLen) (a : Salt) (msk r : F)
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    ∀ (rem : ℕ) (prev : Option (State × SaltedHibeReply G₁ G₂ mLen)) (queried : List (HibeId L Id)),
      ((ProbComp.eval ((hibeAdaptPreLoop pair g₁ (some sel) a msk r B rem prev queried).run
          fun d => pure (H d))) true).toReal -
        ((ProbComp.eval ((hibeAdaptPreLoop pair g₁ none a msk r B rem prev queried).run
          fun d => pure (H d))) true).toReal =
      ∑ idGuess ∈ Finset.univ.filter (fun g : HibeId L Id => !queried.any (·.isPrefixOf g)),
        (((ProbComp.eval ((hibePreLoop pair g₁ (some sel) idGuess a msk r
            (hibeAdaptToSel idGuess B) rem (prev.map fun p => ((p.1, false), p.2))).run
            fun d => pure (H d))) true).toReal -
          ((ProbComp.eval ((hibePreLoop pair g₁ none idGuess a msk r
            (hibeAdaptToSel idGuess B) rem (prev.map fun p => ((p.1, false), p.2))).run
            fun d => pure (H d))) true).toReal)
  | 0, prev, queried => by
    simp only [hibeAdaptPreLoop, hibePreLoop, hibeAdaptToSel_prev_false, run_bind,
      ProbComp.eval_bind, PMF.bind_bind]
    rw [bind_diff_toReal, sum_bind_diff_eq_tsum]
    refine tsum_congr fun resp => congrArg (_ * ·) ?_
    cases resp with
    | halt _ => simp [run_pure, ProbComp.eval_pure, PMF.pure_bind]
    | extract id _ =>
      refine (sub_self _).trans (Finset.sum_eq_zero fun g _ => ?_).symm
      by_cases hp : id.isPrefixOf g = true <;>
        simp [hp, run_pure, ProbComp.eval_pure, PMF.pure_bind]
    | challenge target req st' =>
      dsimp only
      exact adaptPreLoop_challenge_diff_eq pair g₁ sel a msk r H B 0 queried target req st'
        _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  | rem + 1, prev, queried => by
    simp only [hibeAdaptPreLoop, hibePreLoop, hibeAdaptToSel_prev_false, run_bind,
      ProbComp.eval_bind, PMF.bind_bind]
    rw [bind_diff_toReal, sum_bind_diff_eq_tsum]
    refine tsum_congr fun resp => congrArg (_ * ·) ?_
    cases resp with
    | halt _ => simp [run_pure, ProbComp.eval_pure, PMF.pure_bind]
    | challenge target req st' =>
      dsimp only
      exact adaptPreLoop_challenge_diff_eq pair g₁ sel a msk r H B (rem + 1) queried target req st'
        _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    | extract id st' =>
      dsimp only
      have hfilt :
          (Finset.univ.filter (fun g : HibeId L Id => !(id :: queried).any (·.isPrefixOf g))) =
          (Finset.univ.filter (fun g : HibeId L Id => !queried.any (·.isPrefixOf g))).filter
            (fun g => !id.isPrefixOf g) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_cons, Bool.not_or,
          Bool.and_eq_true, and_comm]
      rw [run_bind, ProbComp.eval_bind, run_bind, ProbComp.eval_bind, bind_diff_toReal,
        ← Finset.sum_filter_add_sum_filter_not _ (fun g => !id.isPrefixOf g), add_comm,
        Finset.sum_eq_zero fun g hg => ?_, zero_add, ← hfilt,
        Finset.sum_congr rfl fun g hg => ?_, sum_tsum_diff_comm]
      · refine tsum_congr fun sk => congrArg (_ * ·) ?_
        simpa only [Option.map_some] using
          eval_hibeAdaptPreLoop_diff_eq_sum pair g₁ sel a msk r H B rem
            (some (st', .extractKey (some sk))) (id :: queried)
      · have hp : id.isPrefixOf g = false := by
          have h1 : (!(id :: queried).any (·.isPrefixOf g)) = true := (Finset.mem_filter.mp hg).2
          simp only [List.any_cons, Bool.not_eq_true', Bool.or_eq_false_iff] at h1
          exact h1.1
        simp only [hp, Bool.false_eq_true, ↓reduceIte, run_pure, ProbComp.eval_pure, PMF.pure_bind,
          run_bind, ProbComp.eval_bind, bind_diff_toReal]
      · have hp : id.isPrefixOf g = true := by
          have h1 : ¬(!id.isPrefixOf g) = true := (Finset.mem_filter.mp hg).2
          cases h : id.isPrefixOf g
          · simp [h] at h1
          · rfl
        simp [hp, run_pure, ProbComp.eval_pure, PMF.pure_bind]

end GuessingHelpers

section AdaptReduction

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id State Req : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Id] [Nonempty Id] [DecidableEq Id]

omit [Nonempty Salt] [Nonempty Id] in
/-- Exact fixed-salt adaptive-to-selective guessing identity on `Game.succProbability`. -/
public theorem succProbability_saltedHibeAdaptAt_sub_eq_sum {P q : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString mLen)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) (a : Salt) :
    (Game.succProbability ((PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF
            (hibeAdaptPreLoop pair g₁ (some sel) a a_sk c B q none [])) : ℝ) -
      (Game.succProbability ((PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ none a a_sk c B q none [])) : ℝ) =
      ∑ idGuess : HibeId L Id,
        ((Game.succProbability ((PMF.uniformOfFintype F).bind fun a_sk =>
            (PMF.uniformOfFintype F).bind fun c =>
              evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some sel) idGuess a a_sk c
                (hibeAdaptToSel idGuess B) q none)) : ℝ) -
          (Game.succProbability ((PMF.uniformOfFintype F).bind fun a_sk =>
            (PMF.uniformOfFintype F).bind fun c =>
              evalAgainstOracle O.toPMF (hibePreLoop pair g₁ none idGuess a a_sk c
                (hibeAdaptToSel idGuess B) q none)) : ℝ)) := by
  simp only [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a_sk _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun c _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun H _ => ?_)
  rw [← Finset.mul_sum]
  have hpt := eval_hibeAdaptPreLoop_diff_eq_sum pair g₁ sel a a_sk c H B q none []
  simp only [List.any_nil, Bool.not_false, Finset.filter_true, Option.map_none] at hpt
  exact congrArg (_ * ·) hpt

omit [Nonempty Salt] in
private theorem bfrom_unfixed_adapt_rand_le {P q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (sel : Req → BitString mLen)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) {a : Salt} (hfree : a ∉ O.fixed.image Prod.fst) :
    (Game.advantage
      ((PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ (some sel) a a_sk c B q none []))
      ((PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ none a a_sk c B q none [])) : ℝ) ≤
      ((Fintype.card (HibeId L Id) * ((q + 2) * T) : ℕ) : ℝ) *
        (Game.succProbability (saltedHibeAdaptBDHGameAt pair g₁ g₂ a q T O B) : ℝ) := by
  rw [Game.coe_advantage, succProbability_saltedHibeAdaptAt_sub_eq_sum pair g₁ sel O B a]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : ∑ idGuess : HibeId L Id,
      |(Game.succProbability ((PMF.uniformOfFintype F).bind fun a_sk =>
          (PMF.uniformOfFintype F).bind fun c =>
            evalAgainstOracle O.toPMF (hibePreLoop pair g₁ (some sel) idGuess a a_sk c
              (hibeAdaptToSel idGuess B) q none)) : ℝ) -
        (Game.succProbability ((PMF.uniformOfFintype F).bind fun a_sk =>
          (PMF.uniformOfFintype F).bind fun c =>
            evalAgainstOracle O.toPMF (hibePreLoop pair g₁ none idGuess a a_sk c
              (hibeAdaptToSel idGuess B) q none)) : ℝ)| ≤
      (((q + 2) * T : ℕ) : ℝ) * ∑ idGuess : HibeId L Id,
        (Game.succProbability
          (saltedHibeBDHGameAt pair g₁ g₂ idGuess a q T O (hibeAdaptToSel idGuess B)) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun idGuess _ => ?_
    rw [← Game.coe_advantage]
    exact bfrom_saltedHibeAt_realRand_le_of_bdh_le pair g₁ g₂ hg₂ sel idGuess O
      (hibeAdaptToSel idGuess B) (isQueryBounded_hibeAdaptToSel idGuess hB) hfree le_rfl
  refine hsum.trans_eq ?_
  rw [Game.coe_succProbability, saltedHibeAdaptBDHGameAt, Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum,
    ← Game.coe_succProbability]
  have hne : (Fintype.card (HibeId L Id) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp [hne]

omit [Nonempty Id] in
private theorem eval_adaptExp_eq_bind_salt (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel? : Option (Req → BitString mLen)) (q : ℕ)
    {P : ℕ} (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let msk ← ProbOracleComp.sample ($ᵗ F)
      let r ← ProbOracleComp.sample ($ᵗ F)
      hibeAdaptPreLoop pair g₁ sel? a msk r B q none []) =
    (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype F).bind fun a_sk =>
        (PMF.uniformOfFintype F).bind fun c =>
          evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ sel? a a_sk c B q none []) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm O.toPMF]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_comm O.toPMF]
  refine congrArg (PMF.bind _) (funext fun a_sk => ?_)
  rw [PMF.bind_comm O.toPMF]

private theorem avg_saltedHibeAdaptBDHGameAt_eq {P q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State Req mLen) :
    (Fintype.card Salt : ℝ)⁻¹ *
        ∑ a : Salt, (Game.succProbability (saltedHibeAdaptBDHGameAt pair g₁ g₂ a q T O B) : ℝ) =
      (Game.succProbability (saltedHibeAdaptBDHGame pair g₁ g₂ q T O B) : ℝ) := by
  rw [Game.coe_succProbability, saltedHibeAdaptBDHGame, Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum,
    Game.coe_succProbability]

/-- **BF-ROM Adaptive-ID Salted HIBE `IND$-CPA` Conditional Reduction Step.**
Splits fixed salts before identity guessing so `P / |Salt|` is not multiplied by `|HibeId L Id|`:
`P / |Salt| + |HibeId L Id| * ((q + 2) * T) * eps_bdh`.

**Scope disclosure:** Intermediate reduction step conditioned directly on `saltedHibeAdaptBDHGame`
without an adversary efficiency class or reduction efficiency certificate. -/
public theorem bfrom_saltedHibeAdaptRealRand_le_of_bdh_le {P q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State (BitString mLen) mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) {eps_bdh : ℝ}
    (hBdh : (Game.succProbability (saltedHibeAdaptBDHGame pair g₁ g₂ q T O B) : ℝ) ≤ eps_bdh) :
    (Game.advantage
      (bfromGame O (saltedHibeAdaptRealExp pair g₁ id q) B)
      (bfromGame O (saltedHibeAdaptRandExp pair g₁ q) B) : ℝ) ≤
    (P : ℝ) / (Fintype.card Salt : ℝ) +
      ((Fintype.card (HibeId L Id) * ((q + 2) * T) : ℕ) : ℝ) * eps_bdh := by
  rw [bfromGame_eq, bfromGame_eq, saltedHibeAdaptRealExp, saltedHibeAdaptRandExp,
    eval_adaptExp_eq_bind_salt pair g₁ (some id), eval_adaptExp_eq_bind_salt pair g₁ none]
  have h := bfrom_avg_of_unfixed_salt_le O
    (fun a => (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ (some id) a a_sk c B q none []))
    (fun a => (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ none a a_sk c B q none []))
    (c := ((Fintype.card (HibeId L Id) * ((q + 2) * T) : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (fun a => (Game.succProbability (saltedHibeAdaptBDHGameAt pair g₁ g₂ a q T O B) : ℝ))
    (fun a hfree => bfrom_unfixed_adapt_rand_le pair g₁ g₂ hg₂ id O B hB hfree)
    (fun _ => NNReal.coe_nonneg _)
  rw [avg_saltedHibeAdaptBDHGameAt_eq] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdh (Nat.cast_nonneg _)))

/-- **BF-ROM Adaptive-ID Salted HIBE Left-vs-Right `IND-CPA` Conditional Reduction Step.**
Splits fixed salts before triangle inequality and identity guessing so `P / |Salt|` is charged
once: `P / |Salt| + 2 * |HibeId L Id| * ((q + 2) * T) * eps_bdh`.

**Scope disclosure:** Intermediate reduction step conditioned directly on `saltedHibeAdaptBDHGame`
without an adversary efficiency class or reduction efficiency certificate. -/
public theorem bfrom_saltedHibeAdaptLR_le_of_bdh_le {P q T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂)
    (O : BitFixingOracle (SaltedHibeDomain L Salt Id Gₜ) (SaltedHibeRange G₂ mLen) P)
    (B : SaltedHibeAdaptOnline L Salt G₁ G₂ Gₜ Id State (BitString mLen × BitString mLen) mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) {eps_bdh : ℝ}
    (hBdh : (Game.succProbability (saltedHibeAdaptBDHGame pair g₁ g₂ q T O B) : ℝ) ≤ eps_bdh) :
    (Game.advantage
      (bfromGame O (saltedHibeAdaptLRExp pair g₁ false q) B)
      (bfromGame O (saltedHibeAdaptLRExp pair g₁ true q) B) : ℝ) ≤
    (P : ℝ) / (Fintype.card Salt : ℝ) +
      2 * ((Fintype.card (HibeId L Id) * ((q + 2) * T) : ℕ) : ℝ) * eps_bdh := by
  simp only [bfromGame_eq, saltedHibeAdaptLRExp, saltedHibeAdaptRealExp, Bool.false_eq_true,
    ↓reduceIte]
  rw [eval_adaptExp_eq_bind_salt pair g₁ (some Prod.fst),
    eval_adaptExp_eq_bind_salt pair g₁ (some Prod.snd)]
  have h := bfrom_avg_of_unfixed_salt_le O
    (fun a => (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ (some Prod.fst) a a_sk c B q none []))
    (fun a => (PMF.uniformOfFintype F).bind fun a_sk =>
      (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ (some Prod.snd) a a_sk c B q none []))
    (c := 2 * ((Fintype.card (HibeId L Id) * ((q + 2) * T) : ℕ) : ℝ)) (by positivity)
    (fun a => (Game.succProbability (saltedHibeAdaptBDHGameAt pair g₁ g₂ a q T O B) : ℝ))
    (fun a hfree => by
      let gL := (PMF.uniformOfFintype F).bind fun a_sk => (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ (some Prod.fst) a a_sk c B q none [])
      let gM := (PMF.uniformOfFintype F).bind fun a_sk => (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ none a a_sk c B q none [])
      let gR := (PMF.uniformOfFintype F).bind fun a_sk => (PMF.uniformOfFintype F).bind fun c =>
        evalAgainstOracle O.toPMF (hibeAdaptPreLoop pair g₁ (some Prod.snd) a a_sk c B q none [])
      have htri : (Game.advantage gL gR : ℝ) ≤
          (Game.advantage gL gM : ℝ) + (Game.advantage gR gM : ℝ) := by
        have ht := Game.advantage_triangle gL gM gR
        rw [Game.advantage_comm gM gR] at ht
        exact_mod_cast ht
      have hL := bfrom_unfixed_adapt_rand_le (q := q) pair g₁ g₂ hg₂ Prod.fst O B hB hfree
      have hR := bfrom_unfixed_adapt_rand_le (q := q) pair g₁ g₂ hg₂ Prod.snd O B hB hfree
      linarith)
    (fun _ => NNReal.coe_nonneg _)
  rw [avg_saltedHibeAdaptBDHGameAt_eq] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdh (by positivity)))

end AdaptReduction

end Cslib.Crypto.AIROM.SaltedHIBE
