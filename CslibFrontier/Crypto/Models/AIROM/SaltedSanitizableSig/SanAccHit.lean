/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SanAccEngine
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.NonceSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Single-Round Nonce-Tag-Hit Engine for Sanitizer-Accountability

Internal proof scaffolding for `SanitizerAccountability.lean` (not re-exported by the umbrella
module). Bounds `sanAccRoundHitLoop` for any target signing round `k < q` against any
`P`-bit-fixing oracle `O` by `P / (|Salt| * |Nonce|) + ((q + 1) * T + 4 * (q - 1)) / |Nonce| +
1 / |R|` via `NonceSlice` and `SaltedSlice.bfrom_weighted_resample_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section RoundHit

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce] [Fintype R]

private noncomputable def sanAccTargetLoop [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (x : Nonce) (mFix : FixMsg) (mMut : MutMsg)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × SanitSig Salt R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, st => do
    match ← B ⟨pkSig, a, st⟩ with
    | .forge _ m sig =>
      let t ← ProbOracleComp.query (a, .tag x m.fixed m.mutable)
      return decide (m.fixed = mFix ∧ m.mutable ≠ mMut ∧ t = sig.tag)
    | .sign pkSan m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
        sanAccTargetLoop fSig fSan pkSig a x mFix mMut B r' (some (st', sig))

private noncomputable def sanAccForgeComp
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × SanitSig Salt R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
        (Option (SanitMsg FixMsg MutMsg × SanitSig Salt R))
  | r, st => do
    match ← B ⟨pkSig, a, st⟩ with
    | .forge _ m sig => return some (m, sig)
    | .sign pkSan m st' =>
      match r with
      | 0 => return none
      | r' + 1 =>
        let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
        sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig))

private def checkTagHit [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (f : NonceSliceDom FixMsg MutMsg → R) (mFix : FixMsg) (mMut : MutMsg) :
    Option (SanitMsg FixMsg MutMsg × SanitSig Salt R) → Bool
  | none => false
  | some (m, sig) =>
    decide (m.fixed = mFix ∧ m.mutable ≠ mMut ∧ f (Sum.inr (m.fixed, m.mutable)) = sig.tag)

private noncomputable def sanAccStepOracle
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (x : Nonce) (m : SanitMsg FixMsg MutMsg) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (SanitSig Salt R) := do
  let rRand ← ProbOracleComp.sample ($ᵗ R)
  let tagCom ← ProbOracleComp.query (a, .com x)
  let tag ← ProbOracleComp.query (a, .tag x m.fixed m.mutable)
  let ch ← ProbOracleComp.query (a, .cham ⟨m.fixed, tagCom, m.mutable, tag⟩)
  let h := ch + fSan pkSan rRand
  let y ← ProbOracleComp.query (a, .sig pkSan m.fixed tagCom h)
  return ⟨a, tagCom, tag, rRand, (fSig pkSig).symm y⟩

private noncomputable def sanAccBlindOracle
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (tagCom tag : R) (m : SanitMsg FixMsg MutMsg) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (SanitSig Salt R) := do
  let rRand ← ProbOracleComp.sample ($ᵗ R)
  let ch ← ProbOracleComp.query (a, .cham ⟨m.fixed, tagCom, m.mutable, tag⟩)
  let h := ch + fSan pkSan rRand
  let y ← ProbOracleComp.query (a, .sig pkSan m.fixed tagCom h)
  return ⟨a, tagCom, tag, rRand, (fSig pkSig).symm y⟩

private noncomputable def sanAccStepLoop [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (k : ℕ) (x : Nonce)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × SanitSig Salt R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, st => do
    match ← B ⟨pkSig, a, st⟩ with
    | .forge _ _ _ => return false
    | .sign pkSan m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then do
          let sig ← sanAccStepOracle fSig fSan pkSig pkSan a x m
          sanAccTargetLoop fSig fSan pkSig a x m.fixed m.mutable B r' (some (st', sig))
        else do
          let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
          sanAccStepLoop fSig fSan pkSig a k x B r' (some (st', sig))

private noncomputable def sanAccBlindLoop [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (k : ℕ) (f : NonceSliceDom FixMsg MutMsg → R)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × SanitSig Salt R) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, st => do
    match ← B ⟨pkSig, a, st⟩ with
    | .forge _ _ _ => return false
    | .sign pkSan m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then do
          let sig ← sanAccBlindOracle fSig fSan pkSig pkSan a
            (f (Sum.inl ())) (f (Sum.inr (m.fixed, m.mutable))) m
          let out ← sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig))
          return checkTagHit f m.fixed m.mutable out
        else do
          let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
          sanAccBlindLoop fSig fSan pkSig a k f B r' (some (st', sig))

private noncomputable def sanAccHitLoop [DecidableEq Salt] [DecidableEq Nonce]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (k : ℕ) (f : NonceSliceDom FixMsg MutMsg → R) (x : Nonce)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × SanitSig Salt R) → ProbComp Bool
  | r, st =>
    evalFlagOf queryNonce H a x false (B ⟨pkSig, a, st⟩) fun
      | .forge _ _ _ => pure false
      | .sign pkSan m st' =>
        match r with
        | 0 => pure false
        | r' + 1 =>
          if r' = k then
            (sanAccBlindOracle fSig fSan pkSig pkSan a
              (f (Sum.inl ())) (f (Sum.inr (m.fixed, m.mutable))) m).run
              (fun q => pure (H q)) >>= fun sig =>
              evalFlagOf queryNonce H a x false
                (sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig))) fun _ => pure false
          else
            evalFlagOf queryNonce H a x false (saltedSanitSignOracle fSig fSan pkSig pkSan a m)
              fun res => sanAccHitLoop fSig fSan pkSig a H k f x B r' (some (st', res.1))

private theorem isQueryBounded_sanAccForgeComp {T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    {B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × SanitSig Salt R)),
      (sanAccForgeComp fSig fSan pkSig a B r st).IsQueryBounded ((r + 1) * T + 4 * r)
  | 0, st => by
    unfold sanAccForgeComp
    refine ((hB ⟨pkSig, a, st⟩).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | r' + 1, st => by
    unfold sanAccForgeComp
    have heq : T + (4 + ((r' + 1) * T + 4 * r')) = (r' + 2) * T + 4 * (r' + 1) := by ring
    refine ((hB ⟨pkSig, a, st⟩).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge _ m sig => exact .pure (some (m, sig)) (4 + ((r' + 1) * T + 4 * r'))
    | sign pkSan m st' =>
      exact (isQueryBounded_saltedSanitSignOracle (Nonce := Nonce) fSig fSan pkSig pkSan a m).bind
        fun res => isQueryBounded_sanAccForgeComp fSig fSan pkSig a hB r' (some (st', res.1))

private theorem sanAccRoundHitLoop_some_eq_targetLoop
    [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (x : Nonce) (mFix : FixMsg) (mMut : MutMsg)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r k : ℕ) (st : Option (State × SanitSig Salt R)), r ≤ k →
      sanAccRoundHitLoop fSig fSan pkSig a k B r (some (x, mFix, mMut)) st =
        sanAccTargetLoop fSig fSan pkSig a x mFix mMut B r st
  | r, k, st, hrk => by
    rw [sanAccRoundHitLoop, sanAccTargetLoop]
    refine congrArg _ (funext fun resp => ?_)
    cases resp with
    | forge _ _ _ => rfl
    | sign pkSan m st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        dsimp only
        have hne : r' ≠ k := by omega
        simp only [hne, ↓reduceIte]
        exact congrArg _ (funext fun res =>
          sanAccRoundHitLoop_some_eq_targetLoop fSig fSan pkSig a x mFix mMut B r' k
            (some (st', res.1)) (by omega))

private theorem eval_sanAccRoundHit_eq_sample_step
    [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (k : ℕ)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (st : Option (State × SanitSig Salt R)),
      ProbComp.eval ((sanAccRoundHitLoop fSig fSan pkSig a k B r none st).run
          fun q => pure (H q)) =
        (PMF.uniformOfFintype Nonce).bind fun x =>
          ProbComp.eval ((sanAccStepLoop fSig fSan pkSig a k x B r st).run fun q => pure (H q))
  | r, st => by
    rw [sanAccRoundHitLoop, run_bind, ProbComp.eval_bind]
    conv_rhs =>
      enter [2, x]
      rw [sanAccStepLoop, run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype Nonce)]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | forge _ _ _ => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
    | sign pkSan m st' =>
      cases r with
      | zero => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
      | succ r' =>
        by_cases hrk : r' = k
        · subst hrk
          simp only [↓reduceIte, saltedSanitSignOracle, sanAccStepOracle, run_bind, run_sample,
            run_query, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          refine congrArg (PMF.bind (PMF.uniformOfFintype Nonce)) (funext fun x =>
            congrArg (PMF.bind (PMF.uniformOfFintype R)) (funext fun rRand => ?_))
          rw [sanAccRoundHitLoop_some_eq_targetLoop fSig fSan pkSig a x m.fixed m.mutable B r' r' _
            le_rfl]
        · simp only [hrk, ↓reduceIte, run_bind, ProbComp.eval_bind]
          rw [PMF.bind_comm (PMF.uniformOfFintype Nonce)]
          refine congrArg (PMF.bind _) (funext fun res => ?_)
          exact eval_sanAccRoundHit_eq_sample_step fSig fSan pkSig a H k B r' (some (st', res.1))

private theorem sanAccTargetLoop_eq_forgeComp_bind
    [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq Nonce] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (f : NonceSliceDom FixMsg MutMsg → R) (x : Nonce) (mFix : FixMsg) (mMut : MutMsg)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (st : Option (State × SanitSig Salt R)),
      (sanAccTargetLoop fSig fSan pkSig a x mFix mMut B r st).run
          (fun q => pure (plantNonce a x H f q)) =
        (sanAccForgeComp fSig fSan pkSig a B r st).run
          (fun q => pure (plantNonce a x H f q)) >>= fun out =>
            pure (checkTagHit f mFix mMut out)
  | r, st => by
    rw [sanAccTargetLoop, sanAccForgeComp, run_bind, run_bind, bind_assoc]
    refine congrArg _ (funext fun resp => ?_)
    cases resp with
    | forge _ m sig =>
      simp [run_query, run_pure, plantNonce, checkTagHit]
    | sign pkSan m st' =>
      cases r with
      | zero => simp [run_pure, checkTagHit]
      | succ r' =>
        simp only [run_bind, bind_assoc]
        refine congrArg _ (funext fun res => ?_)
        exact sanAccTargetLoop_eq_forgeComp_bind fSig fSan pkSig a H f x mFix mMut B r'
          (some (st', res.1))

private theorem abs_sanAccStep_sub_blind_le
    [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq Salt] [DecidableEq Nonce] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (f : NonceSliceDom FixMsg MutMsg → R) (k : ℕ) (x : Nonce)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (st : Option (State × SanitSig Salt R)),
      |Pr[(sanAccStepLoop fSig fSan pkSig a k x B r st).run
          fun q => pure (plantNonce a x H f q)] -
        Pr[(sanAccBlindLoop fSig fSan pkSig a k f B r st).run fun q => pure (H q)]| ≤
      Pr[sanAccHitLoop fSig fSan pkSig a H k f x B r st]
  | r, st => by
    rw [sanAccStepLoop, sanAccBlindLoop, sanAccHitLoop]
    refine abs_plantOf_step_le queryNonce H (plantNonce a x H f) a x
      (plantNonce_eq_of_not_hit a x H f) _ _ _ fun resp => ?_
    cases resp with
    | forge _ _ _ => simp [run_pure]
    | sign pkSan m st' =>
      cases r with
      | zero => simp [run_pure]
      | succ r' =>
        by_cases hrk : r' = k
        · subst hrk
          have horacle : (sanAccStepOracle fSig fSan pkSig pkSan a x m).run
              (fun q => pure (plantNonce a x H f q)) =
              (sanAccBlindOracle fSig fSan pkSig pkSan a
                (f (Sum.inl ())) (f (Sum.inr (m.fixed, m.mutable))) m).run
                (fun q => pure (H q)) := by
            simp [sanAccStepOracle, sanAccBlindOracle, plantNonce]
          simp only [↓reduceIte, run_bind, horacle, ProbComp.eval_bind]
          have hpt (sig : SanitSig Salt R) :
              (Game.advantage
                (ProbComp.eval ((sanAccTargetLoop fSig fSan pkSig a x m.fixed m.mutable B r'
                  (some (st', sig))).run fun q => pure (plantNonce a x H f q)))
                (ProbComp.eval ((sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig))).run
                  (fun q => pure (H q)) >>= fun out => pure (checkTagHit f m.fixed m.mutable out)))
                : ENNReal) ≤
                ProbComp.eval (evalFlagOf queryNonce H a x false
                  (sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig)))
                  fun _ => pure false) true := by
            rw [sanAccTargetLoop_eq_forgeComp_bind]
            have hr := abs_plantOf_step_le queryNonce H (plantNonce a x H f) a x
              (plantNonce_eq_of_not_hit a x H f)
              (p := sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig)))
              (fun out => pure (checkTagHit f m.fixed m.mutable out))
              (fun out => pure (checkTagHit f m.fixed m.mutable out))
              (fun _ => pure false) (fun _ => by simp)
            rw [← Game.coe_succProbability, ← Game.coe_succProbability, ← Game.coe_advantage] at hr
            simpa only [run_bind, run_pure, ← ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] using ENNReal.ofReal_le_ofReal hr
          let μ := ProbComp.eval ((sanAccBlindOracle fSig fSan pkSig pkSan a
            (f (Sum.inl ())) (f (Sum.inr (m.fixed, m.mutable))) m).run fun q => pure (H q))
          have hbound := (Game.coe_advantage_bind_le_tsum μ
            (fun sig => ProbComp.eval ((sanAccTargetLoop fSig fSan pkSig a x m.fixed m.mutable B r'
              (some (st', sig))).run fun q => pure (plantNonce a x H f q)))
            (fun sig => ProbComp.eval ((sanAccForgeComp fSig fSan pkSig a B r'
              (some (st', sig))).run (fun q => pure (H q)) >>=
              fun out => pure (checkTagHit f m.fixed m.mutable out)))).trans
            (Probability.PMF.tsum_mul_mono_support μ fun sig _ => hpt sig)
          have hreal := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
            (Probability.PMF.tsum_mul_le_of_support μ fun _ _ => PMF.coe_le_one _ _)) hbound
          simpa only [μ, ProbComp.eval_bind, run_pure, PMF.bind_apply, ENNReal.coe_toReal,
            Game.coe_advantage, Game.coe_succProbability] using hreal
        · simp only [hrk, ↓reduceIte]
          exact abs_plantOf_step_le queryNonce H (plantNonce a x H f) a x
            (plantNonce_eq_of_not_hit a x H f) _ _ _ fun res =>
            abs_sanAccStep_sub_blind_le fSig fSan pkSig a H f k x B r' (some (st', res.1))

private theorem sum_sanAccHitLoop_le [DecidableEq Salt] [DecidableEq Nonce] {T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (k : ℕ) (f : NonceSliceDom FixMsg MutMsg → R)
    {B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × SanitSig Salt R)), k < r →
      ∑ x : Nonce, Pr[sanAccHitLoop fSig fSan pkSig a H k f x B r st] ≤
        (((r + 1) * T + 4 * (r - 1) : ℕ) : ℝ)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | r' + 1, st, hk => by
    conv_lhs =>
      enter [2, x]
      rw [sanAccHitLoop]
    refine (sum_evalFlagOf_le queryNonce H a (hB ⟨pkSig, a, st⟩) _
      (C := (((r' + 1) * T + 4 * r' : ℕ) : ℝ)) fun resp => ?_).trans (by
        push_cast
        ring_nf
        exact le_rfl)
    cases resp with
    | forge _ _ _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | sign pkSan m st' =>
      by_cases hrk : r' = k
      · subst hrk
        simp only [↓reduceIte]
        have hstep (sig : SanitSig Salt R) : ∑ x : Nonce, ProbComp.eval (evalFlagOf queryNonce H a x
            false (sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig))) fun _ => pure false)
            true ≤ ENNReal.ofReal (((r' + 1) * T + 4 * r' : ℕ) : ℝ) := by
          have hr : ∑ x : Nonce, Pr[evalFlagOf queryNonce H a x false
              (sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig))) fun _ => pure false] ≤
              (((r' + 1) * T + 4 * r' : ℕ) : ℝ) := by
            simpa using sum_evalFlagOf_le queryNonce H a
              (isQueryBounded_sanAccForgeComp fSig fSan pkSig a hB r' (some (st', sig))) _
              (C := 0) (fun _ => by simp)
          rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _] at hr
          exact (ENNReal.ofReal_toReal (ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ =>
            lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ _)))) ▸ ENNReal.ofReal_le_ofReal hr
        have henn : ∑ x : Nonce, ProbComp.eval ((sanAccBlindOracle fSig fSan pkSig pkSan a
            (f (Sum.inl ())) (f (Sum.inr (m.fixed, m.mutable))) m).run (fun q => pure (H q)) >>=
            fun sig => evalFlagOf queryNonce H a x false
              (sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig))) fun _ => pure false) true ≤
            ENNReal.ofReal (((r' + 1) * T + 4 * r' : ℕ) : ℝ) := by
          simp_rw [ProbComp.eval_bind, PMF.bind_apply]
          rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          exact (tsum_congr fun _ => (Finset.mul_sum _ _ _).symm).trans_le
            (Probability.PMF.tsum_mul_le_of_support _ fun sig _ => hstep sig)
        rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      · have hkr' : k < r' := by omega
        simp only [hrk, ↓reduceIte]
        refine (sum_evalFlagOf_le queryNonce H a
          (isQueryBounded_saltedSanitSignOracle (Nonce := Nonce) fSig fSan pkSig pkSan a m) _
          (C := (((r' + 1) * T + 4 * (r' - 1) : ℕ) : ℝ)) fun res =>
            sum_sanAccHitLoop_le fSig fSan pkSig a H k f hB r' (some (st', res.1)) hkr').trans ?_
        have hcast : (((r' + 1) * T + 4 * (r' - 1) : ℕ) : ℝ) + ((4 : ℕ) : ℝ) =
            (((r' + 1) * T + 4 * r' : ℕ) : ℝ) := by exact_mod_cast (by omega : _ = _)
        linarith

private def sanAccHitCoord [DecidableEq FixMsg] [DecidableEq MutMsg]
    (m : SanitMsg FixMsg MutMsg) :
    Option (SanitMsg FixMsg MutMsg × SanitSig Salt R) → Option (NonceSliceDom FixMsg MutMsg × R)
  | none => none
  | some (m', sig') =>
    if m'.fixed = m.fixed ∧ m'.mutable ≠ m.mutable then
      some (Sum.inr (m'.fixed, m'.mutable), sig'.tag)
    else none

private theorem sum_sanAccBlindStep_hit_le
    [Fintype FixMsg] [Fintype MutMsg] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (m : SanitMsg FixMsg MutMsg)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) (r' : ℕ) (st' : State) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        Pr[((sanAccBlindOracle fSig fSan pkSig pkSan a (f (Sum.inl ()))
          (f (Sum.inr (m.fixed, m.mutable))) m >>= fun sig =>
          sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig)) >>= fun out =>
          pure (checkTagHit f m.fixed m.mutable out)).run fun q => pure (H q))] ≤
      1 / (Fintype.card R : ℝ) := by
  let ν (tc tg : R) : PMF (Option (SanitMsg FixMsg MutMsg × SanitSig Salt R)) :=
    ProbComp.eval (((sanAccBlindOracle fSig fSan pkSig pkSan a tc tg m) >>= fun sig =>
      sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig))).run fun q => pure (H q))
  have heq (f : NonceSliceDom FixMsg MutMsg → R) :
      Pr[((sanAccBlindOracle fSig fSan pkSig pkSan a (f (Sum.inl ()))
        (f (Sum.inr (m.fixed, m.mutable))) m >>= fun sig =>
        sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig)) >>= fun out =>
        pure (checkTagHit f m.fixed m.mutable out)).run fun q => pure (H q))] =
      ∑' out, (ν (f (Sum.inl ())) (f (Sum.inr (m.fixed, m.mutable))) out).toReal *
        match sanAccHitCoord m out with
        | none => (0 : ℝ) | some (u2, y) => if f u2 = y then 1 else 0 := by
    simp only [← bind_assoc, ν, run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      Probability.PMF.bind_apply_toReal_tsum]
    refine tsum_congr fun out => congrArg (_ * ·) ?_
    cases out with
    | none => simp [checkTagHit, sanAccHitCoord]
    | some p =>
      rcases p with ⟨m', sig'⟩
      by_cases hm : m'.fixed = m.fixed ∧ m'.mutable ≠ m.mutable
      · by_cases ht : f (Sum.inr (m.fixed, m'.mutable)) = sig'.tag <;>
          simp [checkTagHit, sanAccHitCoord, hm.1, hm.2, ht]
      · have hne : ¬ (m'.fixed = m.fixed ∧ m'.mutable ≠ m.mutable ∧
            f (Sum.inr (m'.fixed, m'.mutable)) = sig'.tag) := fun ⟨h1, h2, _⟩ => hm ⟨h1, h2⟩
        simp [sanAccHitCoord, hm, checkTagHit, hne]
  simp_rw [heq]
  refine sum_uniformOracle_twoCoord_hit_le (Sum.inl ()) (Sum.inr (m.fixed, m.mutable))
    ν (sanAccHitCoord m) fun out u2 y h => ?_
  cases out with
  | none => simp [sanAccHitCoord] at h
  | some p =>
    rcases p with ⟨m', sig'⟩
    dsimp only [sanAccHitCoord] at h
    split_ifs at h with hm
    injection h with hp
    injection hp with hu2 _
    subst hu2
    exact ⟨by simp, fun heq => hm.2 (Prod.mk.inj (Sum.inr.inj heq)).2⟩

private theorem bind_sanAccBlindLoop_le
    [Fintype FixMsg] [Fintype MutMsg] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (k : ℕ)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (st : Option (State × SanitSig Salt R)),
      ((uniformOracle (NonceSliceDom FixMsg MutMsg) R).bind fun f =>
        ProbComp.eval ((sanAccBlindLoop fSig fSan pkSig a k f B r st).run
          fun q => pure (H q))) true ≤ (Fintype.card R : ENNReal)⁻¹
  | r, st => by
    conv_lhs =>
      arg 1; arg 2; ext f
      rw [sanAccBlindLoop, run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm, PMF.bind_apply]
    refine Probability.PMF.tsum_mul_le_of_support _ fun resp _ => ?_
    cases resp with
    | forge _ _ _ => simp [run_pure, ProbComp.eval_pure]
    | sign pkSan m st' =>
      cases r with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ r' =>
        by_cases hrk : r' = k
        · subst hrk
          simp only [↓reduceIte]
          have hr := sum_sanAccBlindStep_hit_le fSig fSan pkSig pkSan a H m B r' st'
          rw [one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv,
            ← Probability.PMF.bind_apply_toReal] at hr
          have hfin : ((uniformOracle (NonceSliceDom FixMsg MutMsg) R).bind fun f =>
              ProbComp.eval ((sanAccBlindOracle fSig fSan pkSig pkSan a (f (Sum.inl ()))
                (f (Sum.inr (m.fixed, m.mutable))) m >>= fun sig =>
                sanAccForgeComp fSig fSan pkSig a B r' (some (st', sig)) >>= fun out =>
                pure (checkTagHit f m.fixed m.mutable out)).run fun q => pure (H q))) true ≠ ⊤ :=
            PMF.apply_ne_top _ _
          exact (ENNReal.toReal_le_toReal hfin
            (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).mp hr
        · simp only [hrk, ↓reduceIte, run_bind, ProbComp.eval_bind]
          rw [PMF.bind_comm, PMF.bind_apply]
          exact Probability.PMF.tsum_mul_le_of_support _ fun ⟨sig, _⟩ _ =>
            bind_sanAccBlindLoop_le fSig fSan pkSig a H k B r' (some (st', sig))

private theorem sum_sanAccBlindLoop_le
    [Fintype FixMsg] [Fintype MutMsg] [DecidableEq FixMsg] [DecidableEq MutMsg] [DecidableEq R]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (k : ℕ)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (r : ℕ) (st : Option (State × SanitSig Salt R)) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        Pr[(sanAccBlindLoop fSig fSan pkSig a k f B r st).run fun q => pure (H q)] ≤
      1 / (Fintype.card R : ℝ) := by
  rw [← Probability.PMF.bind_apply_toReal, one_div, ← ENNReal.toReal_natCast,
    ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (bind_sanAccBlindLoop_le fSig fSan pkSig a H k B r st)

/-- Single-round `BF-ROM` bound for `sanAccRoundHitLoop` (for any `k < q`):
`P / (|Salt| * |Nonce|) + ((q + 1) * T + 4 * (q - 1)) / |Nonce| + 1 / |R|`. -/
public theorem bfrom_sanAccRoundHit_le
    [Fintype SanPK] [DecidableEq SanPK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [DecidableEq Nonce] [DecidableEq R]
    {P q T : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSanOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) (pkSig : SigPK) {k : ℕ} (hk : k < q) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
          Pr[(sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run fun q => pure (H q)] ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
        (((q + 1) * T + 4 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ) +
        1 / (Fintype.card R : ℝ) := by
  have hrew : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑ H, (O.toPMF H).toReal *
          Pr[(sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run fun q => pure (H q)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ x : Nonce,
        (PMF.uniformOfFintype Nonce x).toReal * ∑ H, (O.toPMF H).toReal *
          (Pr[(sanAccStepLoop fSig fSan pkSig a k x B q none).run fun q => pure (H q)] - 0) := by
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    have hpt (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) :
        Pr[(sanAccRoundHitLoop fSig fSan pkSig a k B q none none).run fun q => pure (H q)] =
          ∑ x : Nonce, (PMF.uniformOfFintype Nonce x).toReal *
            (Pr[(sanAccStepLoop fSig fSan pkSig a k x B q none).run fun q => pure (H q)] - 0) := by
      have h1 := congrArg (fun ν : PMF Bool => (ν true).toReal)
        (eval_sanAccRoundHit_eq_sample_step fSig fSan pkSig a H k B q none)
      rw [Probability.PMF.bind_apply_toReal] at h1
      simpa only [sub_zero] using h1
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun H _ => by ring
  have hmain := bfrom_weighted_resample_le O (PMF.uniformOfFintype Nonce)
    (wmax := (Fintype.card Nonce : ℝ)⁻¹)
    (fun x => (Probability.PMF.uniformOfFintype_apply_toReal x).le)
    nonceSliceEmbed nonceSliceEmbed_injective (badNonces O)
    (nonceSliceEmbed_notMem_fixed O) (sum_card_badNonces_le O)
    (fun a x H => Pr[(sanAccStepLoop fSig fSan pkSig a k x B q none).run fun q => pure (H q)])
    (fun a H f => Pr[(sanAccBlindLoop fSig fSan pkSig a k f B q none).run fun q => pure (H q)])
    (fun a x H f => Pr[sanAccHitLoop fSig fSan pkSig a H k f x B q none])
    (fun _ _ => 0) (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (budget := (((q + 1) * T + 4 * (q - 1) : ℕ) : ℝ)) (err := 1 / (Fintype.card R : ℝ))
    (fun a x H f => by
      rw [extend_eq_plantNonce]
      exact abs_sanAccStep_sub_blind_le fSig fSan pkSig a H f k x B q none)
    (fun a H => by
      have hnn : 0 ≤ ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
          Pr[(sanAccBlindLoop fSig fSan pkSig a k f B q none).run fun q => pure (H q)] :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      rw [sub_zero, abs_of_nonneg hnn]
      exact sum_sanAccBlindLoop_le fSig fSan pkSig a H k B q none)
    (fun a H f => sum_sanAccHitLoop_le fSig fSan pkSig a H k f hB q none hk)
  rw [hrew]
  exact (le_abs_self _).trans (hmain.trans_eq (by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring))

end RoundHit

end Cslib.Crypto.AIROM.SaltedSanitizableSig
