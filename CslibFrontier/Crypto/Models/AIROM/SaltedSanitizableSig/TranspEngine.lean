/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.Games
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.NonceSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Hybrid Decoupling Engine for Transparency

Internal proof scaffolding for `Transparency.lean` (not re-exported by the umbrella module).
Defines the cutoff hybrid loop `transpHybridLoop` and proves the single-step `BF-ROM` hybrid
indistinguishability bound `bfrom_transp_hybrid_step_le` via `eval_sanit_sign_eq_signFreshTag`,
`SaltedSlice.bfrom_weighted_resample_le`, and `NonceSlice`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section Engine

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype Nonce] [Nonempty Nonce] [Fintype R] [DecidableEq Salt] [DecidableEq R]

/-- Cutoff hybrid loop: answers `.lor` in World `true` (Sanitized) when remaining budget `r <= k`
and in World `false` (Fresh) when `r > k`. -/
@[expose] public noncomputable def transpHybridLoop
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (k : ℕ) (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × Option (SanitSig Salt R)) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, st => do
    match ← B ⟨pkSig, pkSan, a, st⟩ with
    | .guess bit => return bit
    | .lor mFix mMut0 mMut1 st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let sig ← transpLorOracle fSig fSan pkSig pkSan a (decide (r' + 1 ≤ k)) mFix mMut0 mMut1
        transpHybridLoop fSig fSan pkSig pkSan a k B r' (some (st', some sig))
    | .sign m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
        transpHybridLoop fSig fSan pkSig pkSan a k B r' (some (st', some sig))
    | .sanit m sig mMut' st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let res ← saltedSanitSanitOracle fSig fSan pkSig pkSan a m sig mMut'
        transpHybridLoop fSig fSan pkSig pkSan a k B r' (some (st', res))

/-- At cutoff `k = 0`, `transpHybridLoop` coincides with `transpLoop ... false` (Fresh). -/
public theorem transpHybridLoop_zero
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (st : Option (State × Option (SanitSig Salt R))),
      transpHybridLoop fSig fSan pkSig pkSan a 0 B r st =
        transpLoop fSig fSan pkSig pkSan a false B r st
  | r, st => by
    rw [transpHybridLoop, transpLoop]
    refine congrArg _ (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | lor mFix mMut0 mMut1 st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        dsimp only
        rw [decide_eq_false (Nat.not_succ_le_zero r')]
        exact congrArg _ (funext fun sig =>
          transpHybridLoop_zero fSig fSan pkSig pkSan a B r' (some (st', some sig)))
    | sign m st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        dsimp only
        exact congrArg _ (funext fun res =>
          transpHybridLoop_zero fSig fSan pkSig pkSan a B r' (some (st', some res.1)))
    | sanit m sig mMut' st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        dsimp only
        exact congrArg _ (funext fun res =>
          transpHybridLoop_zero fSig fSan pkSig pkSan a B r' (some (st', res)))

/-- Whenever `r <= k`, `transpHybridLoop` coincides with `transpLoop ... true` (Sanitized). -/
public theorem transpHybridLoop_of_le
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (k r : ℕ) (st : Option (State × Option (SanitSig Salt R))), r ≤ k →
      transpHybridLoop fSig fSan pkSig pkSan a k B r st =
        transpLoop fSig fSan pkSig pkSan a true B r st
  | k, r, st, hrk => by
    rw [transpHybridLoop, transpLoop]
    refine congrArg _ (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | lor mFix mMut0 mMut1 st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        dsimp only
        rw [decide_eq_true hrk]
        exact congrArg _ (funext fun sig =>
          transpHybridLoop_of_le fSig fSan pkSig pkSan a B k r' (some (st', some sig)) (by omega))
    | sign m st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        dsimp only
        exact congrArg _ (funext fun res =>
          transpHybridLoop_of_le fSig fSan pkSig pkSan a B k r' (some (st', some res.1)) (by omega))
    | sanit m sig mMut' st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        dsimp only
        exact congrArg _ (funext fun res =>
          transpHybridLoop_of_le fSig fSan pkSig pkSan a B k r' (some (st', res)) (by omega))

private noncomputable def transpMaskedLoop
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (k : ℕ) (side : Bool) (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × Option (SanitSig Salt R)) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, st => do
    match ← B ⟨pkSig, pkSan, a, st⟩ with
    | .guess bit =>
      match r with
      | 0 => return bit
      | r' + 1 => if r' = k then return false else return bit
    | .lor mFix mMut0 mMut1 st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then do
          let sig ← transpLorOracle fSig fSan pkSig pkSan a side mFix mMut0 mMut1
          transpHybridLoop fSig fSan pkSig pkSan a k B r' (some (st', some sig))
        else do
          let sig ← transpLorOracle fSig fSan pkSig pkSan a (decide (r' + 1 ≤ k)) mFix mMut0 mMut1
          transpMaskedLoop fSig fSan pkSig pkSan a k side B r' (some (st', some sig))
    | .sign m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then return false
        else do
          let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
          transpMaskedLoop fSig fSan pkSig pkSan a k side B r' (some (st', some sig))
    | .sanit m sig mMut' st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then return false
        else do
          let res ← saltedSanitSanitOracle fSig fSan pkSig pkSan a m sig mMut'
          transpMaskedLoop fSig fSan pkSig pkSan a k side B r' (some (st', res))

private theorem prob_bind_sub_tsum {α : Type} (p : ProbComp α) (f g : α → ProbComp Bool) :
    Pr[p >>= f] - Pr[p >>= g] = ∑' v, (ProbComp.eval p v).toReal * (Pr[f v] - Pr[g v]) := by
  have hs (k : α → ProbComp Bool) : Summable fun v => (ProbComp.eval p v).toReal * Pr[k v] :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)) (Probability.PMF.summable_toReal _)
  simp_rw [ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum, mul_sub]
  exact ((hs f).tsum_sub (hs g)).symm

private theorem transpHybridLoop_sub_eq_masked
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (k : ℕ)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (st : Option (State × Option (SanitSig Salt R))),
      Pr[(transpHybridLoop fSig fSan pkSig pkSan a k B r st).run fun q => pure (H q)] -
        Pr[(transpHybridLoop fSig fSan pkSig pkSan a (k + 1) B r st).run
          fun q => pure (H q)] =
      Pr[(transpMaskedLoop fSig fSan pkSig pkSan a k false B r st).run fun q => pure (H q)] -
        Pr[(transpMaskedLoop fSig fSan pkSig pkSan a k true B r st).run fun q => pure (H q)]
  | 0, st => by
    have h0 := transpHybridLoop_of_le fSig fSan pkSig pkSan a B k 0 st (Nat.zero_le k)
    have h1 := transpHybridLoop_of_le fSig fSan pkSig pkSan a B (k + 1) 0 st (Nat.zero_le _)
    rw [h0, h1, sub_self]
    simp_rw [transpMaskedLoop, run_bind]
    rw [prob_bind_sub_tsum]
    symm
    refine (tsum_congr fun resp => ?_).trans tsum_zero
    cases resp <;> simp [run_pure]
  | r' + 1, st => by
    rw [transpHybridLoop, transpHybridLoop, transpMaskedLoop, transpMaskedLoop,
      run_bind, run_bind, run_bind, run_bind, prob_bind_sub_tsum, prob_bind_sub_tsum]
    refine tsum_congr fun resp => congrArg (_ * ·) ?_
    cases resp with
    | guess bit => by_cases hrk : r' = k <;> simp [hrk, run_pure]
    | lor mFix mMut0 mMut1 st' =>
      by_cases hrk : r' = k
      · subst hrk
        have htail : transpHybridLoop fSig fSan pkSig pkSan a (r' + 1) B r' =
            transpHybridLoop fSig fSan pkSig pkSan a r' B r' :=
          funext fun st1 =>
            (transpHybridLoop_of_le fSig fSan pkSig pkSan a B (r' + 1) r' st1 (by omega)).trans
              (transpHybridLoop_of_le fSig fSan pkSig pkSan a B r' r' st1 le_rfl).symm
        simp [htail, run_bind]
      · have hdec : decide (r' + 1 ≤ k + 1) = decide (r' + 1 ≤ k) := by
          simp only [decide_eq_decide]
          omega
        simp only [hrk, ↓reduceIte, hdec, run_bind]
        rw [prob_bind_sub_tsum, prob_bind_sub_tsum]
        exact tsum_congr fun sig => congrArg (_ * ·)
          (transpHybridLoop_sub_eq_masked fSig fSan pkSig pkSan a H k B r' (some (st', some sig)))
    | sign m st' =>
      by_cases hrk : r' = k
      · subst hrk
        have h0 := transpHybridLoop_of_le fSig fSan pkSig pkSan a B r' r'
        have h1 := transpHybridLoop_of_le fSig fSan pkSig pkSan a B (r' + 1) r'
        simp only [↓reduceIte, run_bind, prob_bind_sub_tsum]
        refine ((tsum_congr fun res => ?_).trans tsum_zero).trans (sub_self _).symm
        simp [h0 _ le_rfl, h1 _ (by omega)]
      · simp only [hrk, ↓reduceIte, run_bind, prob_bind_sub_tsum]
        exact tsum_congr fun res => congrArg (_ * ·)
          (transpHybridLoop_sub_eq_masked fSig fSan pkSig pkSan a H k B r' (some (st', some res.1)))
    | sanit m sig mMut' st' =>
      by_cases hrk : r' = k
      · subst hrk
        have h0 := transpHybridLoop_of_le fSig fSan pkSig pkSan a B r' r'
        have h1 := transpHybridLoop_of_le fSig fSan pkSig pkSan a B (r' + 1) r'
        simp only [↓reduceIte, run_bind, prob_bind_sub_tsum]
        refine ((tsum_congr fun res => ?_).trans tsum_zero).trans (sub_self _).symm
        simp [h0 _ le_rfl, h1 _ (by omega)]
      · simp only [hrk, ↓reduceIte, run_bind, prob_bind_sub_tsum]
        exact tsum_congr fun res => congrArg (_ * ·)
          (transpHybridLoop_sub_eq_masked fSig fSan pkSig pkSan a H k B r' (some (st', res)))

private noncomputable def transpStepOracle
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (side : Bool) (x : Nonce) (mFix : FixMsg) (mMut1 : MutMsg) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (SanitSig Salt R) := do
  let rRand ← ProbOracleComp.sample ($ᵗ R)
  let tagCom ← ProbOracleComp.query (a, .com x)
  let tag ← if side then ProbOracleComp.sample ($ᵗ R)
    else ProbOracleComp.query (a, .tag x mFix mMut1)
  let ch ← ProbOracleComp.query (a, .cham ⟨mFix, tagCom, mMut1, tag⟩)
  let h := ch + fSan pkSan rRand
  let y ← ProbOracleComp.query (a, .sig pkSan mFix tagCom h)
  return ⟨a, tagCom, tag, rRand, (fSig pkSig).symm y⟩

private noncomputable def transpBlindOracle
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (side : Bool) (f : NonceSliceDom FixMsg MutMsg → R) (mFix : FixMsg) (mMut1 : MutMsg) :
    ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      (SanitSig Salt R) := do
  let rRand ← ProbOracleComp.sample ($ᵗ R)
  let tagCom := f (Sum.inl ())
  let tag ← if side then ProbOracleComp.sample ($ᵗ R)
    else pure (f (Sum.inr (mFix, mMut1)))
  let ch ← ProbOracleComp.query (a, .cham ⟨mFix, tagCom, mMut1, tag⟩)
  let h := ch + fSan pkSan rRand
  let y ← ProbOracleComp.query (a, .sig pkSan mFix tagCom h)
  return ⟨a, tagCom, tag, rRand, (fSig pkSig).symm y⟩

private noncomputable def transpStepLoop
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (k : ℕ) (side : Bool) (x : Nonce)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × Option (SanitSig Salt R)) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, st => do
    match ← B ⟨pkSig, pkSan, a, st⟩ with
    | .guess bit =>
      match r with
      | 0 => return bit
      | r' + 1 => if r' = k then return false else return bit
    | .lor mFix mMut0 mMut1 st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then do
          let sig ← transpStepOracle fSig fSan pkSig pkSan a side x mFix mMut1
          transpHybridLoop fSig fSan pkSig pkSan a k B r' (some (st', some sig))
        else do
          let sig ← transpLorOracle fSig fSan pkSig pkSan a (decide (r' + 1 ≤ k)) mFix mMut0 mMut1
          transpStepLoop fSig fSan pkSig pkSan a k side x B r' (some (st', some sig))
    | .sign m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then return false
        else do
          let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
          transpStepLoop fSig fSan pkSig pkSan a k side x B r' (some (st', some sig))
    | .sanit m sig mMut' st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then return false
        else do
          let res ← saltedSanitSanitOracle fSig fSan pkSig pkSan a m sig mMut'
          transpStepLoop fSig fSan pkSig pkSan a k side x B r' (some (st', res))

private noncomputable def transpBlindLoop
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (k : ℕ) (side : Bool) (f : NonceSliceDom FixMsg MutMsg → R)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × Option (SanitSig Salt R)) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | r, st => do
    match ← B ⟨pkSig, pkSan, a, st⟩ with
    | .guess bit =>
      match r with
      | 0 => return bit
      | r' + 1 => if r' = k then return false else return bit
    | .lor mFix mMut0 mMut1 st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then do
          let sig ← transpBlindOracle fSig fSan pkSig pkSan a side f mFix mMut1
          transpHybridLoop fSig fSan pkSig pkSan a k B r' (some (st', some sig))
        else do
          let sig ← transpLorOracle fSig fSan pkSig pkSan a (decide (r' + 1 ≤ k)) mFix mMut0 mMut1
          transpBlindLoop fSig fSan pkSig pkSan a k side f B r' (some (st', some sig))
    | .sign m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then return false
        else do
          let (sig, _) ← saltedSanitSignOracle fSig fSan pkSig pkSan a m
          transpBlindLoop fSig fSan pkSig pkSan a k side f B r' (some (st', some sig))
    | .sanit m sig mMut' st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if r' = k then return false
        else do
          let res ← saltedSanitSanitOracle fSig fSan pkSig pkSan a m sig mMut'
          transpBlindLoop fSig fSan pkSig pkSan a k side f B r' (some (st', res))

private noncomputable def transpHitLoop [DecidableEq Nonce]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (k : ℕ) (side : Bool) (f : NonceSliceDom FixMsg MutMsg → R) (x : Nonce)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → Option (State × Option (SanitSig Salt R)) → ProbComp Bool
  | r, st =>
    evalFlagOf queryNonce H a x false (B ⟨pkSig, pkSan, a, st⟩) fun
      | .guess _ => pure false
      | .lor mFix mMut0 mMut1 st' =>
        match r with
        | 0 => pure false
        | r' + 1 =>
          if r' = k then
            (transpBlindOracle fSig fSan pkSig pkSan a side f mFix mMut1).run
                (fun q => pure (H q)) >>= fun sig =>
              evalFlagOf queryNonce H a x false
                (transpHybridLoop fSig fSan pkSig pkSan a k B r' (some (st', some sig)))
                fun _ => pure false
          else
            evalFlagOf queryNonce H a x false
              (transpLorOracle fSig fSan pkSig pkSan a (decide (r' + 1 ≤ k)) mFix mMut0 mMut1)
              fun sig => transpHitLoop fSig fSan pkSig pkSan a H k side f x B r'
                (some (st', some sig))
      | .sign m st' =>
        match r with
        | 0 => pure false
        | r' + 1 =>
          if r' = k then pure false
          else
            evalFlagOf queryNonce H a x false (saltedSanitSignOracle fSig fSan pkSig pkSan a m)
              fun res => transpHitLoop fSig fSan pkSig pkSan a H k side f x B r'
                (some (st', some res.1))
      | .sanit m sig mMut' st' =>
        match r with
        | 0 => pure false
        | r' + 1 =>
          if r' = k then pure false
          else
            evalFlagOf queryNonce H a x false
              (saltedSanitSanitOracle fSig fSan pkSig pkSan a m sig mMut')
              fun res => transpHitLoop fSig fSan pkSig pkSan a H k side f x B r'
                (some (st', res))

omit [DecidableEq Salt] [DecidableEq R] in
private theorem eval_transpLor_eq_sample_step
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (side : Bool)
    (mFix : FixMsg) (mMut0 mMut1 : MutMsg) :
    ProbComp.eval ((transpLorOracle fSig fSan pkSig pkSan a side mFix mMut0 mMut1).run
        fun q => pure (H q)) =
      (PMF.uniformOfFintype Nonce).bind fun x =>
        ProbComp.eval ((transpStepOracle fSig fSan pkSig pkSan a side x mFix mMut1).run
          fun q => pure (H q)) := by
  cases side with
  | false =>
    simp [transpLorOracle, transpStepOracle, saltedSanitSignOracle, ProbComp.eval_bind,
      ProbComp.eval_uniform]
  | true =>
    simp only [transpLorOracle, transpStepOracle, saltedSanitSignOracle, ↓reduceIte, run_bind,
      run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype Nonce)) (funext fun x => ?_)
    have hft := eval_sanit_sign_eq_signFreshTag fSig fSan H pkSig pkSan a mFix mMut0 mMut1 x
    conv_rhs => rw [PMF.bind_comm (PMF.uniformOfFintype R) (PMF.uniformOfFintype R)]
    simpa only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      saltedSanitSignDet, saltedSanitSanitDet, sigChamInput, saltedSanitFreshTag,
      show ∀ c0 c1 r0 : R, c0 + fSan pkSan r0 - c1 = c0 - c1 + fSan pkSan r0 from
        fun _ _ _ => by abel] using hft

private theorem eval_transpMasked_eq_sample_step
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (k : ℕ) (side : Bool)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (st : Option (State × Option (SanitSig Salt R))),
      ProbComp.eval ((transpMaskedLoop fSig fSan pkSig pkSan a k side B r st).run
          fun q => pure (H q)) =
        (PMF.uniformOfFintype Nonce).bind fun x =>
          ProbComp.eval ((transpStepLoop fSig fSan pkSig pkSan a k side x B r st).run
            fun q => pure (H q))
  | r, st => by
    rw [transpMaskedLoop, run_bind, ProbComp.eval_bind]
    conv_rhs =>
      enter [2, x]
      rw [transpStepLoop, run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype Nonce)]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | guess bit => cases r <;> simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
    | lor mFix mMut0 mMut1 st' =>
      cases r with
      | zero => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
      | succ r' =>
        by_cases hrk : r' = k
        · subst hrk
          simp only [↓reduceIte, run_bind, ProbComp.eval_bind, eval_transpLor_eq_sample_step,
            PMF.bind_bind]
        · simp only [hrk, ↓reduceIte, run_bind, ProbComp.eval_bind]
          rw [PMF.bind_comm (PMF.uniformOfFintype Nonce)]
          exact congrArg (PMF.bind _) (funext fun sig =>
            eval_transpMasked_eq_sample_step fSig fSan pkSig pkSan a H k side B r'
              (some (st', some sig)))
    | sign m st' =>
      cases r with
      | zero => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
      | succ r' =>
        by_cases hrk : r' = k
        · subst hrk
          simp only [↓reduceIte, run_pure, ProbComp.eval_pure, PMF.bind_const]
        · simp only [hrk, ↓reduceIte, run_bind, ProbComp.eval_bind]
          rw [PMF.bind_comm (PMF.uniformOfFintype Nonce)]
          exact congrArg (PMF.bind _) (funext fun res =>
            eval_transpMasked_eq_sample_step fSig fSan pkSig pkSan a H k side B r'
              (some (st', some res.1)))
    | sanit m sig mMut' st' =>
      cases r with
      | zero => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
      | succ r' =>
        by_cases hrk : r' = k
        · subst hrk
          simp only [↓reduceIte, run_pure, ProbComp.eval_pure, PMF.bind_const]
        · simp only [hrk, ↓reduceIte, run_bind, ProbComp.eval_bind]
          rw [PMF.bind_comm (PMF.uniformOfFintype Nonce)]
          exact congrArg (PMF.bind _) (funext fun res =>
            eval_transpMasked_eq_sample_step fSig fSan pkSig pkSan a H k side B r'
              (some (st', res)))

omit [Fintype Nonce] [Nonempty Nonce] [DecidableEq R] in
private theorem eval_transpStepOracle_plant [DecidableEq Nonce]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (f : NonceSliceDom FixMsg MutMsg → R) (side : Bool) (x : Nonce)
    (mFix : FixMsg) (mMut1 : MutMsg) :
    (transpStepOracle fSig fSan pkSig pkSan a side x mFix mMut1).run
        (fun q => pure (plantNonce a x H f q)) =
      (transpBlindOracle fSig fSan pkSig pkSan a side f mFix mMut1).run
        (fun q => pure (H q)) := by
  cases side <;> simp [transpStepOracle, transpBlindOracle, plantNonce]

private theorem abs_transpStep_sub_blind_le [DecidableEq Nonce]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (f : NonceSliceDom FixMsg MutMsg → R) (k : ℕ) (side : Bool) (x : Nonce)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (st : Option (State × Option (SanitSig Salt R))),
      |Pr[(transpStepLoop fSig fSan pkSig pkSan a k side x B r st).run
          fun q => pure (plantNonce a x H f q)] -
        Pr[(transpBlindLoop fSig fSan pkSig pkSan a k side f B r st).run fun q => pure (H q)]| ≤
      Pr[transpHitLoop fSig fSan pkSig pkSan a H k side f x B r st]
  | r, st => by
    rw [transpStepLoop, transpBlindLoop, transpHitLoop]
    refine abs_plantOf_step_le queryNonce H (plantNonce a x H f) a x
      (plantNonce_eq_of_not_hit a x H f) _ _ _ fun resp => ?_
    cases r with
    | zero => cases resp <;> simp [run_pure]
    | succ r' =>
      cases resp with
      | guess _ => by_cases hrk : r' = k <;> simp [hrk, run_pure]
      | lor mFix mMut0 mMut1 st' =>
        by_cases hrk : r' = k
        · subst hrk
          simp only [↓reduceIte, run_bind, eval_transpStepOracle_plant, ProbComp.eval_bind]
          have hbound := (Game.coe_advantage_bind_le_tsum _ _ _).trans
            (Probability.PMF.tsum_mul_mono_support
              (ProbComp.eval ((transpBlindOracle fSig fSan pkSig pkSan a side f
                mFix mMut1).run fun q => pure (H q)))
              (g := fun sig => ProbComp.eval (evalFlagOf queryNonce H a x false
                (transpHybridLoop fSig fSan pkSig pkSan a r' B r' (some (st', some sig)))
                fun _ => pure false) true) fun sig _ => by
              have hr := abs_plantOf_step_le queryNonce H (plantNonce a x H f) a x
                (plantNonce_eq_of_not_hit a x H f)
                (p := transpHybridLoop fSig fSan pkSig pkSan a r' B r' (some (st', some sig)))
                pure pure (fun _ => pure false) (fun _ => by simp [run_pure])
              rw [← Game.coe_succProbability, ← Game.coe_succProbability,
                ← Game.coe_advantage] at hr
              rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal
                (by simpa only [run_bind, run_pure, bind_pure] using hr))
          have hreal := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
            (Probability.PMF.tsum_mul_le_of_support _ fun _ _ => PMF.coe_le_one _ _)) hbound
          simpa only [PMF.bind_apply, ENNReal.coe_toReal, Game.coe_advantage,
            Game.coe_succProbability] using hreal
        · simp only [hrk, ↓reduceIte]
          exact abs_plantOf_step_le queryNonce H (plantNonce a x H f) a x
            (plantNonce_eq_of_not_hit a x H f) _ _ _ fun sig =>
            abs_transpStep_sub_blind_le fSig fSan pkSig pkSan a H f k side x B r'
              (some (st', some sig))
      | sign _ st' =>
        by_cases hrk : r' = k
        · simp [hrk, run_pure]
        · simp only [hrk, ↓reduceIte]
          exact abs_plantOf_step_le queryNonce H (plantNonce a x H f) a x
            (plantNonce_eq_of_not_hit a x H f) _ _ _ fun res =>
            abs_transpStep_sub_blind_le fSig fSan pkSig pkSan a H f k side x B r'
              (some (st', some res.1))
      | sanit _ _ _ st' =>
        by_cases hrk : r' = k
        · simp [hrk, run_pure]
        · simp only [hrk, ↓reduceIte]
          exact abs_plantOf_step_le queryNonce H (plantNonce a x H f) a x
            (plantNonce_eq_of_not_hit a x H f) _ _ _ fun res =>
            abs_transpStep_sub_blind_le fSig fSan pkSig pkSan a H f k side x B r' (some (st', res))

omit [AddCommGroup R] [Nonempty Nonce] [Fintype R] [DecidableEq R] in
private theorem sum_transpHitLoop_step_le [DecidableEq Nonce] {α : Type} {T m r' : ℕ}
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (a : Salt) (hr' : 1 ≤ r')
    {p : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α}
    (hp : p.IsQueryBounded m) (hm : m ≤ 5) (next : α → Nonce → ProbComp Bool)
    (hnext : ∀ v, ∑ x : Nonce, Pr[next v x] ≤ (((r' + 1) * T + 5 * (r' - 1) : ℕ) : ℝ)) :
    ∑ x : Nonce, Pr[evalFlagOf queryNonce H a x false p (fun v => next v x)] ≤
      (((r' + 1) * T + 5 * r' : ℕ) : ℝ) := by
  refine (sum_evalFlagOf_le queryNonce H a (hp.mono hm) (fun x v => next v x) hnext).trans ?_
  have hcast : (((r' + 1) * T + 5 * (r' - 1) : ℕ) : ℝ) + ((5 : ℕ) : ℝ) =
      (((r' + 1) * T + 5 * r' : ℕ) : ℝ) := by exact_mod_cast (by omega : _ = _)
  linarith

private theorem sum_transpHitLoop_le [DecidableEq Nonce] {T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (k : ℕ) (side : Bool) (f : NonceSliceDom FixMsg MutMsg → R)
    {B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Option (SanitSig Salt R))), k < r →
      ∑ x : Nonce, Pr[transpHitLoop fSig fSan pkSig pkSan a H k side f x B r st] ≤
        (((r + 1) * T + 5 * (r - 1) : ℕ) : ℝ)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | r' + 1, st, hk => by
    conv_lhs =>
      enter [2, x]
      rw [transpHitLoop]
    refine (sum_evalFlagOf_le queryNonce H a (hB ⟨pkSig, pkSan, a, st⟩) _
      (C := (((r' + 1) * T + 5 * r' : ℕ) : ℝ)) fun resp => ?_).trans (by
        push_cast
        ring_nf
        exact le_rfl)
    cases resp with
    | guess _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | lor mFix mMut0 mMut1 st' =>
      by_cases hrk : r' = k
      · subst hrk
        simp only [↓reduceIte]
        rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
        refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
        simp_rw [ProbComp.eval_bind, PMF.bind_apply]
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine (tsum_congr fun _ => (Finset.mul_sum _ _ _).symm).trans_le
          (Probability.PMF.tsum_mul_le_of_support _ fun sig _ => ?_)
        have hqb := isQueryBounded_transpLoop fSig fSan pkSig pkSan a true hB r'
          (some (st', some sig))
        rw [← transpHybridLoop_of_le _ _ _ _ _ _ r' r' _ le_rfl] at hqb
        have hr : ∑ x : Nonce, Pr[evalFlagOf queryNonce H a x false
            (transpHybridLoop fSig fSan pkSig pkSan a r' B r' (some (st', some sig)))
            fun _ => pure false] ≤ (((r' + 1) * T + 5 * r' : ℕ) : ℝ) := by
          simpa using sum_evalFlagOf_le queryNonce H a hqb _ (C := 0) (fun _ => by simp)
        rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _] at hr
        exact (ENNReal.ofReal_toReal (ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ =>
          lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ _)))) ▸ ENNReal.ofReal_le_ofReal hr
      · simp only [hrk, ↓reduceIte]
        exact sum_transpHitLoop_step_le H a (by omega) (isQueryBounded_transpLorOracle
          (Nonce := Nonce) fSig fSan pkSig pkSan a _ mFix mMut0 mMut1) le_rfl _ fun sig =>
          sum_transpHitLoop_le fSig fSan pkSig pkSan a H k side f hB r'
            (some (st', some sig)) (by omega)
    | sign m st' =>
      by_cases hrk : r' = k
      · simp only [hrk, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
          ENNReal.toReal_zero, Finset.sum_const_zero]
        positivity
      · simp only [hrk, ↓reduceIte]
        exact sum_transpHitLoop_step_le H a (by omega) (isQueryBounded_saltedSanitSignOracle
          (Nonce := Nonce) fSig fSan pkSig pkSan a m) (by omega) _ fun res =>
          sum_transpHitLoop_le fSig fSan pkSig pkSan a H k side f hB r'
            (some (st', some res.1)) (by omega)
    | sanit m sig mMut' st' =>
      by_cases hrk : r' = k
      · simp only [hrk, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
          ENNReal.toReal_zero, Finset.sum_const_zero]
        positivity
      · simp only [hrk, ↓reduceIte]
        exact sum_transpHitLoop_step_le H a (by omega) (isQueryBounded_saltedSanitSanitOracle
          (Nonce := Nonce) fSig fSan pkSig pkSan a m sig mMut') (by omega) _ fun res =>
          sum_transpHitLoop_le fSig fSan pkSig pkSan a H k side f hB r' (some (st', res)) (by omega)

omit [Fintype Nonce] [Nonempty Nonce] [DecidableEq Salt] [DecidableEq R] in
private theorem sum_transpBlindOracle_false_eq_true [Fintype FixMsg]
    [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (mFix : FixMsg) (mMut1 : MutMsg)
    (k : SanitSig Salt R → ProbComp Bool) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        Pr[(transpBlindOracle fSig fSan pkSig pkSan a false f mFix mMut1).run
          (fun q => pure (H q)) >>= k] =
      ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        Pr[(transpBlindOracle fSig fSan pkSig pkSan a true f mFix mMut1).run
          (fun q => pure (H q)) >>= k] := by
  simp only [transpBlindOracle, run_bind, run_sample, run_query, run_pure, pure_bind,
    Bool.false_eq_true, ↓reduceIte, bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform,
    Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun rRand _ => ?_
  have hmul := congrArg ((Fintype.card R : ℝ)⁻¹ * ·) (sum_uniformOracle_coord_indep
    (show (Sum.inl () : NonceSliceDom FixMsg MutMsg) ≠ Sum.inr (mFix, mMut1) by simp) fun tc t =>
      Pr[k ⟨a, tc, t, rRand, (fSig pkSig).symm (H (a, .sig pkSan mFix tc
        (H (a, .cham ⟨mFix, tc, mMut1, t⟩) + fSan pkSan rRand)))⟩])
  simp_rw [Finset.mul_sum] at hmul ⊢
  exact (Finset.sum_congr rfl fun _ _ => by ring).trans (hmul.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))

private theorem bind_transpBlindLoop_false_eq_true
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (k : ℕ)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (r : ℕ) (st : Option (State × Option (SanitSig Salt R))),
      ((uniformOracle (NonceSliceDom FixMsg MutMsg) R).bind fun f =>
        ProbComp.eval ((transpBlindLoop fSig fSan pkSig pkSan a k false f B r st).run
          fun q => pure (H q))) true =
      ((uniformOracle (NonceSliceDom FixMsg MutMsg) R).bind fun f =>
        ProbComp.eval ((transpBlindLoop fSig fSan pkSig pkSan a k true f B r st).run
          fun q => pure (H q))) true
  | r, st => by
    conv_lhs =>
      enter [1, 2, f]
      rw [transpBlindLoop, run_bind, ProbComp.eval_bind]
    conv_rhs =>
      enter [1, 2, f]
      rw [transpBlindLoop, run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm (uniformOracle _ R)]
    conv_rhs => rw [PMF.bind_comm (uniformOracle _ R)]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun resp => congrArg (_ * ·) ?_
    cases resp with
    | guess _ => cases r <;> simp [run_pure]
    | lor mFix mMut0 mMut1 st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        by_cases hrk : r' = k
        · subst hrk
          have hr := sum_transpBlindOracle_false_eq_true fSig fSan pkSig pkSan a H mFix mMut1
            fun sig => (transpHybridLoop fSig fSan pkSig pkSan a r' B r'
              (some (st', some sig))).run fun q => pure (H q)
          simp only [ProbComp.eval_bind, ← Probability.PMF.bind_apply_toReal] at hr
          exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
            (by simpa only [↓reduceIte, run_bind, ProbComp.eval_bind] using hr)
        · simp only [hrk, ↓reduceIte, run_bind, ProbComp.eval_bind]
          rw [PMF.bind_comm (uniformOracle _ R)]
          conv_rhs => rw [PMF.bind_comm (uniformOracle _ R)]
          rw [PMF.bind_apply, PMF.bind_apply]
          exact tsum_congr fun sig => congrArg (_ * ·)
            (bind_transpBlindLoop_false_eq_true fSig fSan pkSig pkSan a H k B r'
              (some (st', some sig)))
    | sign m st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        by_cases hrk : r' = k
        · simp [hrk]
        · simp only [hrk, ↓reduceIte, run_bind, ProbComp.eval_bind]
          rw [PMF.bind_comm (uniformOracle _ R)]
          conv_rhs => rw [PMF.bind_comm (uniformOracle _ R)]
          rw [PMF.bind_apply, PMF.bind_apply]
          exact tsum_congr fun res => congrArg (_ * ·)
            (bind_transpBlindLoop_false_eq_true fSig fSan pkSig pkSan a H k B r'
              (some (st', some res.1)))
    | sanit m sig mMut' st' =>
      cases r with
      | zero => rfl
      | succ r' =>
        by_cases hrk : r' = k
        · simp [hrk]
        · simp only [hrk, ↓reduceIte, run_bind, ProbComp.eval_bind]
          rw [PMF.bind_comm (uniformOracle _ R)]
          conv_rhs => rw [PMF.bind_comm (uniformOracle _ R)]
          rw [PMF.bind_apply, PMF.bind_apply]
          exact tsum_congr fun res => congrArg (_ * ·)
            (bind_transpBlindLoop_false_eq_true fSig fSan pkSig pkSan a H k B r'
              (some (st', res)))

private theorem sum_transpBlindLoop_false_eq_true
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSig : SigPK) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) (k : ℕ)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (r : ℕ) (st : Option (State × Option (SanitSig Salt R))) :
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        Pr[(transpBlindLoop fSig fSan pkSig pkSan a k false f B r st).run fun q => pure (H q)] =
      ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
        Pr[(transpBlindLoop fSig fSan pkSig pkSan a k true f B r st).run fun q => pure (H q)] := by
  rw [← Probability.PMF.bind_apply_toReal, ← Probability.PMF.bind_apply_toReal]
  exact congrArg ENNReal.toReal
    (bind_transpBlindLoop_false_eq_true fSig fSan pkSig pkSan a H k B r st)

private theorem bfrom_transp_side_sub_ideal_le
    [Fintype SanPK] [DecidableEq SanPK] [Fintype Salt] [Nonempty Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [DecidableEq Nonce] {P q T : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) (pkSig : SigPK) (pkSan : SanPK) {k : ℕ} (hk : k < q)
    (side : Bool) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          (Pr[(transpMaskedLoop fSig fSan pkSig pkSan a k side B q none).run fun q => pure (H q)] -
            ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
              Pr[(transpBlindLoop fSig fSan pkSig pkSan a k false f B q none).run
                fun q => pure (H q)])| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
        (((q + 1) * T + 5 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ) := by
  let ideal (a : Salt) (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) : ℝ :=
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
      Pr[(transpBlindLoop fSig fSan pkSig pkSan a k false f B q none).run fun q => pure (H q)]
  have hideal (a : Salt) (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) :
      0 ≤ ideal a H ∧ ideal a H ≤ 1 :=
    ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
     (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
       (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _)⟩
  have hrew : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          (Pr[(transpMaskedLoop fSig fSan pkSig pkSan a k side B q none).run
              fun q => pure (H q)] - ideal a H) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ x : Nonce, (PMF.uniformOfFintype Nonce x).toReal *
          ∑ H, (O.toPMF H).toReal *
            (Pr[(transpStepLoop fSig fSan pkSig pkSan a k side x B q none).run
                fun q => pure (H q)] - ideal a H) := by
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    have hpt (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) :
        Pr[(transpMaskedLoop fSig fSan pkSig pkSan a k side B q none).run
            fun q => pure (H q)] - ideal a H =
          ∑ x : Nonce, (PMF.uniformOfFintype Nonce x).toReal *
            (Pr[(transpStepLoop fSig fSan pkSig pkSan a k side x B q none).run
                fun q => pure (H q)] - ideal a H) := by
      have h1 := congrArg (fun ν : PMF Bool => (ν true).toReal)
        (eval_transpMasked_eq_sample_step fSig fSan pkSig pkSan a H k side B q none)
      rw [Probability.PMF.bind_apply_toReal] at h1
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Probability.PMF.sum_toReal (PMF.uniformOfFintype Nonce), one_mul]
      exact congrArg (· - ideal a H) h1
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun H _ => by ring
  change |(_ * ∑ a : Salt, ∑ H, _ * (_ - ideal a H))| ≤ _
  rw [hrew]
  refine (bfrom_weighted_resample_le O (PMF.uniformOfFintype Nonce)
    (wmax := (Fintype.card Nonce : ℝ)⁻¹)
    (fun x => (Probability.PMF.uniformOfFintype_apply_toReal x).le)
    nonceSliceEmbed nonceSliceEmbed_injective (badNonces O)
    (nonceSliceEmbed_notMem_fixed O) (sum_card_badNonces_le O)
    (fun a x H => Pr[(transpStepLoop fSig fSan pkSig pkSan a k side x B q none).run
      fun q => pure (H q)])
    (fun a H f => Pr[(transpBlindLoop fSig fSan pkSig pkSan a k side f B q none).run
      fun q => pure (H q)])
    (fun a x H f => Pr[transpHitLoop fSig fSan pkSig pkSan a H k side f x B q none])
    ideal (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩) hideal
    (budget := (((q + 1) * T + 5 * (q - 1) : ℕ) : ℝ)) (err := 0)
    (fun a x H f => by
      rw [extend_eq_plantNonce]
      exact abs_transpStep_sub_blind_le fSig fSan pkSig pkSan a H f k side x B q none)
    (fun a H => by
      cases side
      · simp [ideal]
      · rw [← sum_transpBlindLoop_false_eq_true fSig fSan pkSig pkSan a H k B q none]
        simp [ideal])
    (fun a H f => sum_transpHitLoop_le fSig fSan pkSig pkSan a H k side f hB q none hk)).trans_eq
    (by
      simp only [add_zero, div_eq_mul_inv, mul_inv_rev]
      ring)

/-- Single hybrid-step `BF-ROM` bound between cutoff `k` and `k + 1` (for `k < q`):
`2 * (P / (|Salt| * |Nonce|) + ((q + 1) * T + 5 * (q - 1)) / |Nonce|)`. -/
public theorem bfrom_transp_hybrid_step_le
    [Fintype SanPK] [DecidableEq SanPK] [Fintype Salt] [Nonempty Salt]
    [Fintype FixMsg] [DecidableEq FixMsg] [Fintype MutMsg] [DecidableEq MutMsg]
    [DecidableEq Nonce] {P q T : ℕ} (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : TranspOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) (pkSig : SigPK) (pkSan : SanPK) {k : ℕ} (hk : k < q) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          (Pr[(transpHybridLoop fSig fSan pkSig pkSan a k B q none).run fun q => pure (H q)] -
            Pr[(transpHybridLoop fSig fSan pkSig pkSan a (k + 1) B q none).run
              fun q => pure (H q)])| ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Nonce : ℝ)) +
        (((q + 1) * T + 5 * (q - 1) : ℕ) : ℝ) / (Fintype.card Nonce : ℝ)) := by
  let ideal (a : Salt) (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) : ℝ :=
    ∑ f : NonceSliceDom FixMsg MutMsg → R, (uniformOracle _ R f).toReal *
      Pr[(transpBlindLoop fSig fSan pkSig pkSan a k false f B q none).run fun q => pure (H q)]
  have h0 := bfrom_transp_side_sub_ideal_le fSig fSan O B hB pkSig pkSan hk false
  have h1 := bfrom_transp_side_sub_ideal_le fSig fSan O B hB pkSig pkSan hk true
  have hdiff : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          (Pr[(transpHybridLoop fSig fSan pkSig pkSan a k B q none).run fun q => pure (H q)] -
            Pr[(transpHybridLoop fSig fSan pkSig pkSan a (k + 1) B q none).run
              fun q => pure (H q)]) =
      ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          (Pr[(transpMaskedLoop fSig fSan pkSig pkSan a k false B q none).run fun q => pure (H q)] -
            ideal a H)) -
      ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
          (Pr[(transpMaskedLoop fSig fSan pkSig pkSan a k true B q none).run fun q => pure (H q)] -
            ideal a H)) := by
    simp_rw [transpHybridLoop_sub_eq_masked]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ =>
      (Finset.sum_congr rfl fun _ _ => by ring).trans (Finset.sum_sub_distrib _ _))
  rw [hdiff]
  exact (abs_sub _ _).trans (by linarith)

end Engine

end Cslib.Crypto.AIROM.SaltedSanitizableSig
