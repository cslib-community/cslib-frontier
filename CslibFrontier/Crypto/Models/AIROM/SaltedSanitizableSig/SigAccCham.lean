/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SigAccProg
import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.SigAccChamCyl
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Step-1 Chameleon-Slice Coupling for Signer-Accountability

Internal proof scaffolding for `SignerAccountability.lean` (not re-exported by the umbrella
module). Relates the real Signer-Accountability experiment loop `sigAccLoop` to the trapdoor-free
programmed loop `sigAccProgModeLoop .full`:

* `prob_sigAcc_zero_eq_prog`: exact zero-loss equality at `q = 0` for every salt `a` and oracle `H`.
* `bfrom_sigAcc_goodSalt_real_le_prog`: on any unfixed salt `a` outside `O.fixed.image Prod.fst`,
  couples `sigAccLoop` to `sigAccProgModeLoop .full` up to `q * (q * (T + 3)) / |R|` by resampling
  the `(a, .cham ...)` slice and tracking observed chameleon inputs via `sliceCyl`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section ChamSlice

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype R] [DecidableEq Salt] [DecidableEq FixMsg] [DecidableEq MutMsg]
  [DecidableEq R]

/-! ### Exact `q = 0` Equality -/

omit [AddCommGroup R] [Fintype R] in
private theorem run_simulateState_prog_nil (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) :
    ∀ {α : Type}
      (p : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
      (seen : List (ChamInput FixMsg MutMsg R))
      (k : α × SigAccProgState FixMsg MutMsg R → ProbComp Bool) (k0 : α → ProbComp Bool),
      (∀ v s, s.prog = [] → k (v, s) = k0 v) →
      (((ProbOracleComp.simulateState (sigAccProgHandler a) p).run ⟨seen, []⟩).run
          fun q => pure (H q)) >>= k =
        (p.run fun q => pure (H q)) >>= k0 := by
  intro α p
  induction p using OracleComp.induction with
  | pure v =>
    intro seen k k0 hk
    simpa [simulateState_pure, StateT.run_pure, run_pure] using hk v ⟨seen, []⟩ rfl
  | query_bind q cont ih =>
    intro seen k k0 hk
    cases q with
    | inl d =>
      change (((ProbOracleComp.simulateState (sigAccProgHandler a)
        (ProbOracleComp.sample (ProbComp.unifFin d) >>= cont)).run ⟨seen, []⟩).run
          fun q => pure (H q)) >>= k =
        ((ProbOracleComp.sample (ProbComp.unifFin d) >>= cont).run fun q => pure (H q)) >>= k0
      rw [simulateState_bind, simulateState_sample, StateT.run_bind]
      simp only [StateT.run, StateT.lift, run_bind, run_sample, bind_assoc, pure_bind]
      exact congrArg _ (funext fun c => ih c seen k k0 hk)
    | inr q =>
      change (((ProbOracleComp.simulateState (sigAccProgHandler a)
        (ProbOracleComp.query q >>= cont)).run ⟨seen, []⟩).run
          fun q => pure (H q)) >>= k =
        ((ProbOracleComp.query q >>= cont).run fun q => pure (H q)) >>= k0
      rw [simulateState_bind, simulateState_query, StateT.run_bind]
      simp only [StateT.run, run_bind, run_query, bind_assoc, pure_bind]
      rcases q with ⟨a', q'⟩
      cases q' with
      | cham u =>
        unfold sigAccProgHandler
        by_cases ha : a' = a
        · simp only [ha, ↓reduceIte, lookupProg, run_bind, run_query, run_pure, pure_bind]
          exact ih (H (a, .cham u)) (if u ∈ seen then seen else u :: seen) k k0 hk
        · simp only [ha, ↓reduceIte, run_bind, run_query, run_pure, pure_bind]
          exact ih (H (a', .cham u)) seen k k0 hk
      | sig _ _ _ _ | com _ | tag _ _ _ =>
        simp only [sigAccProgHandler, run_bind, run_query, run_pure, pure_bind]
        exact ih (H (a', _)) seen k k0 hk

/-- At `q = 0`, `sigAccLoop` and `sigAccProgModeLoop .full` have identical acceptance probability
for every salt `a` and every oracle `H`. -/
public theorem prob_sigAcc_zero_eq_prog
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    Pr[(sigAccLoop fSig fSan pkSan a B 0 [] none).run fun q => pure (H q)] =
      Pr[(sigAccProgModeLoop .full (fun pk => fSig pk) (fun pk => fSan pk) pkSan a B 0 [] none
        ⟨[], []⟩).run fun q => pure (H q)] := by
  symm
  refine congrArg (fun p : ProbComp Bool => Pr[p]) ?_
  rw [sigAccProgModeLoop, sigAccLoop, run_bind, run_bind]
  refine run_simulateState_prog_nil a H (B ⟨pkSan, a, none⟩) [] _ _ fun resp pst' hpst' => ?_
  cases resp with
  | sanit _ _ _ _ _ => simp [run_pure]
  | frame pkSig m sig proof =>
    rcases pst' with ⟨seen', prog'⟩
    dsimp only at hpst'
    subst hpst'
    simp only [run_bind]
    refine run_simulateState_prog_nil a H _ seen' _ _ fun hv pst1 hpst1 => ?_
    rcases pst1 with ⟨seen1, prog1⟩
    dsimp only at hpst1
    subst hpst1
    exact run_simulateState_prog_nil a H _ seen1 _ _ fun _ _ _ => rfl

/-! ### Round Induction and Good-Salt `BF-ROM` Coupling -/

private noncomputable def sigAccSanitContR (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSan : SanPK) (a : Salt) (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (rem' : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
    (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) (mMut' : MutMsg) (st' : State) :
    R × Bool → (ChamInput FixMsg MutMsg R → R) → ProbComp Bool
  | (h, ver), g =>
    (if ver then do
      let t' ← ProbOracleComp.sample ($ᵗ R)
      let h' ← ProbOracleComp.query (a, SanitRoQuery.cham ⟨m.fixed, sig.tagCom, mMut', t'⟩)
      let r'' := (fSan pkSan).symm (h - h')
      sigAccLoop fSig fSan pkSan a B rem' (⟨m.fixed, mMut'⟩ :: sanLog)
        (some (st', some ⟨a, sig.tagCom, t', r'', sig.fdhPreimage⟩))
    else sigAccLoop fSig fSan pkSan a B rem' sanLog (some (st', none))).run
      fun q => pure (plantCham a H g q)

private noncomputable def sigAccSanitContP (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSan : SanPK) (a : Salt) (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (rem' : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
    (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) (mMut' : MutMsg) (st' : State) :
    (R × Bool) × SigAccProgState FixMsg MutMsg R → (ChamInput FixMsg MutMsg R → R) → ProbComp Bool
  | ((h, ver), pst), g =>
    (if ver then do
      let t' ← ProbOracleComp.sample ($ᵗ R)
      let r' ← ProbOracleComp.sample ($ᵗ R)
      let uOut : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, mMut', t'⟩
      if uOut ∈ pst.seen then return false
      else
        sigAccProgModeLoop .full (fun pk => fSig pk) (fun pk => fSan pk) pkSan a B rem'
          (⟨m.fixed, mMut'⟩ :: sanLog) (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩))
          ⟨uOut :: pst.seen, (uOut, h - fSan pkSan r') :: pst.prog⟩
    else sigAccProgModeLoop .full (fun pk => fSig pk) (fun pk => fSan pk) pkSan a B rem' sanLog
      (some (st', none)) pst).run fun q => pure (plantCham a H g q)

private noncomputable def sigAccStepCont (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSan : SanPK) (a : Salt) (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (rem : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
    (resp : MalSigQuery SigPK FixMsg MutMsg Nonce Salt R State)
    (g : ChamInput FixMsg MutMsg R → R) : ProbComp Bool :=
  (match resp with
  | .frame pkSig m sig proof => do
    let (h1, ver) ← saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk)
      pkSig pkSan a m sig
    let verdict ← saltedSanitJudgeGivenVerOracle (fun pk => fSan pk) pkSan a m sig h1 ver proof
    return decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer)
  | .sanit pkSig m sig mMut' st' => match rem with
    | 0 => return false
    | rem' + 1 => do
      let res ← saltedSanitSanitOracle fSig fSan pkSig pkSan a m sig mMut'
      let sanLog' := match res with | none => sanLog | some _ => ⟨m.fixed, mMut'⟩ :: sanLog
      sigAccLoop fSig fSan pkSan a B rem' sanLog' (some (st', res))).run
  fun q => pure (plantCham a H g q)

private noncomputable def sigAccProgStepCont (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R)
    (pkSan : SanPK) (a : Salt) (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (rem : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
    (x : MalSigQuery SigPK FixMsg MutMsg Nonce Salt R State × SigAccProgState FixMsg MutMsg R)
    (g : ChamInput FixMsg MutMsg R → R) : ProbComp Bool :=
  (match x.1 with
  | .frame pkSig m sig proof => do
    let ((h1, ver), pst1) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
      (saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk) pkSig pkSan a m sig)).run
      x.2
    let (verdict, _) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
      (saltedSanitJudgeGivenVerOracle (fun pk => fSan pk) pkSan a m sig h1 ver proof)).run pst1
    return decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer)
  | .sanit pkSig m sig mMut' st' => match rem with
    | 0 => return false
    | rem' + 1 => do
      let ((h, ver), pst'') ← (ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk) pkSig pkSan a m
          sig)).run x.2
      if ver then do
        let t' ← ProbOracleComp.sample ($ᵗ R)
        let r' ← ProbOracleComp.sample ($ᵗ R)
        let uOut : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, mMut', t'⟩
        if uOut ∈ pst''.seen then return false
        else
          sigAccProgModeLoop .full (fun pk => fSig pk) (fun pk => fSan pk) pkSan a B rem'
            (⟨m.fixed, mMut'⟩ :: sanLog)
            (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩))
            ⟨uOut :: pst''.seen, (uOut, h - fSan pkSan r') :: pst''.prog⟩
      else
        sigAccProgModeLoop .full (fun pk => fSig pk) (fun pk => fSan pk) pkSan a B rem'
          sanLog (some (st', none)) pst'').run fun q => pure (plantCham a H g q)

private theorem chamCyl_sigAcc_sanit_step [Fintype FixMsg] [Fintype MutMsg] {T M : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (rem' : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
    (pkSig : SigPK) (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) (mMut' : MutMsg)
    (st' : State) (pst' : SigAccProgState FixMsg MutMsg R) (g0' : ChamInput FixMsg MutMsg R → R)
    (hinv' : ProgInv pst' g0') (hlen' : pst'.seen.length + (rem' * (T + 3) + 3) ≤ M)
    (ih : ∀ (sanLog' : List (SanitMsg FixMsg MutMsg))
        (st1 : Option (State × Option (SanitSig Salt R)))
        (pst1 : SigAccProgState FixMsg MutMsg R) (g01 : ChamInput FixMsg MutMsg R → R),
        ProgInv pst1 g01 → pst1.seen.length + rem' * (T + 3) ≤ M →
        sliceCyl pst1.seen g01 (fun g => Pr[(sigAccLoop fSig fSan pkSan a B rem' sanLog' st1).run
          fun q => pure (plantCham a H g q)]) ≤
        sliceCyl pst1.seen g01 (fun g => Pr[(sigAccProgModeLoop .full (fun pk => fSig pk)
          (fun pk => fSan pk) pkSan a B rem' sanLog' st1 pst1).run
            fun q => pure (plantCham a H g q)]) +
          (((rem' * M : ℕ) : ℝ) / (Fintype.card R : ℝ)) * sliceCyl pst1.seen g01 (fun _ => 1)) :
    sliceCyl pst'.seen g0' (fun g =>
        Pr[sigAccStepCont fSig fSan pkSan a H B (rem' + 1) sanLog
          (.sanit pkSig m sig mMut' st') g]) ≤
      sliceCyl pst'.seen g0' (fun g =>
        Pr[sigAccProgStepCont fSig fSan pkSan a H B (rem' + 1) sanLog
          (.sanit pkSig m sig mMut' st', pst') g]) +
        ((((rem' + 1) * M : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
          sliceCyl pst'.seen g0' (fun _ => 1) := by
  have hunfSL (g : ChamInput FixMsg MutMsg R → R) :
      Pr[sigAccStepCont fSig fSan pkSan a H B (rem' + 1) sanLog (.sanit pkSig m sig mMut' st') g] =
        Pr[(ProbOracleComp.run (saltedSanitVerifyOracle (Nonce := Nonce) (fun pk => fSig pk)
          (fun pk => fSan pk) pkSig pkSan a m sig) fun q => pure (plantCham a H g q)) >>=
          fun hv => sigAccSanitContR fSig fSan pkSan a H B rem' sanLog m sig mMut' st' hv g] := by
    dsimp only [sigAccStepCont]
    rw [saltedSanitSanitOracle, bind_assoc, run_bind, ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (fun ν : PMF Bool => (ν true).toReal)
      (congrArg (PMF.bind _) (funext fun ⟨h, ver⟩ => congrArg ProbComp.eval ?_))
    cases ver <;> simp [sigAccSanitContR, run_bind, run_sample, run_query, bind_assoc]
  have hunfSR (g : ChamInput FixMsg MutMsg R → R) :
      Pr[sigAccProgStepCont fSig fSan pkSan a H B (rem' + 1) sanLog
          (.sanit pkSig m sig mMut' st', pst') g] =
        Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState (sigAccProgHandler a)
          (saltedSanitVerifyOracle (Nonce := Nonce) (fun pk => fSig pk) (fun pk => fSan pk)
            pkSig pkSan a m sig)).run pst') fun q => pure (plantCham a H g q)) >>=
          fun x => sigAccSanitContP fSig fSan pkSan a H B rem' sanLog m sig mMut' st' x g] := by
    dsimp only [sigAccProgStepCont]
    rw [run_bind]
    rfl
  simp_rw [hunfSL, hunfSR]
  refine chamCyl_simulateState_sub_le a H (isQueryBounded_saltedSanitVerifyOracle (Nonce := Nonce)
    (fun pk => fSig pk) (fun pk => fSan pk) pkSig pkSan a m sig)
    (sigAccSanitContR fSig fSan pkSan a H B rem' sanLog m sig mMut' st')
    (sigAccSanitContP fSig fSan pkSan a H B rem' sanLog m sig mMut' st')
    pst' g0' hinv' fun ⟨h, ver⟩ pst'' g0'' _ hl'' hinv'' => ?_
  dsimp only [sigAccSanitContR, sigAccSanitContP]
  by_cases hv : ver
  · simp only [hv, ↓reduceIte, run_bind, run_sample, run_query, pure_bind,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [sliceCyl_sum_mul, sliceCyl_sum_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' _ =>
      chamCyl_sanit_valid_step (M := M) fSig fSan pkSan a H B rem' sanLog m sig mMut' st' h
        pst'' g0'' hinv'' (fun sl st1 p1 g1 hi hl1 => ih sl st1 p1 g1 hi (by nlinarith)) t')
      (by positivity)).trans ?_
    rw [Finset.sum_add_distrib, mul_add, ← Finset.sum_mul, ← mul_assoc]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
      (sliceCyl_nonneg _ _ fun _ => zero_le_one))
    have hcard : ((Finset.univ.filter fun t' : R =>
        (⟨m.fixed, sig.tagCom, mMut', t'⟩ : ChamInput FixMsg MutMsg R) ∈ pst''.seen).card : ℝ) ≤
        (M : ℝ) := by
      exact_mod_cast ((Finset.card_le_card_of_injOn (t := pst''.seen.toFinset)
        (fun t' => ⟨m.fixed, sig.tagCom, mMut', t'⟩)
        (fun t' ht' => List.mem_toFinset.mpr (Finset.mem_filter.mp ht').2)
        (fun _ _ _ _ heq => congrArg ChamInput.tag heq)).trans (List.toFinset_card_le _)).trans
        (by nlinarith)
    refine (mul_le_mul_of_nonneg_left (sum_ite_one_else_le _ (by positivity) hcard)
      (by positivity)).trans_eq ?_
    have hRne : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    field_simp [hRne]
    ring
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact (ih sanLog (some (st', none)) pst'' g0'' hinv'' (by nlinarith)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_right M (Nat.le_succ rem'))) (Nat.cast_nonneg _))
        (sliceCyl_nonneg _ _ fun _ => zero_le_one)))

private theorem chamCyl_sigAcc_sub_prog_le [Fintype FixMsg] [Fintype MutMsg] {T M : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    {B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
      (st : Option (State × Option (SanitSig Salt R)))
      (pst : SigAccProgState FixMsg MutMsg R) (g0 : ChamInput FixMsg MutMsg R → R),
      ProgInv pst g0 → pst.seen.length + rem * (T + 3) ≤ M →
      sliceCyl pst.seen g0 (fun g => Pr[(sigAccLoop fSig fSan pkSan a B rem sanLog st).run
          fun q => pure (plantCham a H g q)]) ≤
        sliceCyl pst.seen g0 (fun g => Pr[(sigAccProgModeLoop .full (fun pk => fSig pk)
          (fun pk => fSan pk) pkSan a B rem sanLog st pst).run
            fun q => pure (plantCham a H g q)]) +
          (((rem * M : ℕ) : ℝ) / (Fintype.card R : ℝ)) * sliceCyl pst.seen g0 (fun _ => 1)
  | rem, sanLog, st, pst, g0, hinv, hlen => by
    have hunfL (g : ChamInput FixMsg MutMsg R → R) :
        Pr[(sigAccLoop fSig fSan pkSan a B rem sanLog st).run fun q => pure (plantCham a H g q)] =
          Pr[(ProbOracleComp.run (B ⟨pkSan, a, st⟩) fun q => pure (plantCham a H g q)) >>=
            fun v => sigAccStepCont fSig fSan pkSan a H B rem sanLog v g] := by
      rw [sigAccLoop, run_bind]
      rfl
    have hunfR (g : ChamInput FixMsg MutMsg R → R) :
        Pr[(sigAccProgModeLoop .full (fun pk => fSig pk) (fun pk => fSan pk) pkSan a B rem sanLog
            st pst).run fun q => pure (plantCham a H g q)] =
          Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState (sigAccProgHandler a)
            (B ⟨pkSan, a, st⟩)).run pst) fun q => pure (plantCham a H g q)) >>=
            fun x => sigAccProgStepCont fSig fSan pkSan a H B rem sanLog x g] := by
      rw [sigAccProgModeLoop, run_bind]
      rfl
    simp_rw [hunfL, hunfR]
    refine chamCyl_simulateState_sub_le a H (hB ⟨pkSan, a, st⟩)
      (sigAccStepCont fSig fSan pkSan a H B rem sanLog)
      (sigAccProgStepCont fSig fSan pkSan a H B rem sanLog) pst g0 hinv
      fun resp pst' g0' _ hl' hinv' => ?_
    cases resp with
    | frame pkSig m sig proof =>
      exact chamCyl_frame_step fSig fSan pkSan a H sanLog pkSig m sig proof pst' g0' hinv'
        (by positivity)
    | sanit pkSig m sig mMut' st' =>
      cases rem with
      | zero => simp [sigAccStepCont, sigAccProgStepCont, run_pure]
      | succ rem' =>
        exact chamCyl_sigAcc_sanit_step (T := T) (M := M) fSig fSan pkSan a H B rem' sanLog
          pkSig m sig mMut' st' pst' g0' hinv' (by nlinarith)
          (fun sl st1 p1 g1 hi hl1 =>
            chamCyl_sigAcc_sub_prog_le (M := M) fSig fSan pkSan a H hB rem' sl st1 p1 g1 hi hl1)

/-- On any good salt `a` outside `O.fixed.image Prod.fst`, the `BF-ROM` acceptance probability of
the real Signer-Accountability loop `sigAccLoop` exceeds the trapdoor-free programmed loop
`sigAccProgModeLoop .full` by at most `q * (q * (T + 3)) / |R|`. -/
public theorem bfrom_sigAcc_goodSalt_real_le_prog
    [Fintype SanPK] [DecidableEq SanPK] [Fintype Salt] [Fintype FixMsg] [Fintype MutMsg]
    [Fintype Nonce] [DecidableEq Nonce] {P q T : ℕ}
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK)
    (O : BitFixingOracle (Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R) R P)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (hB : ∀ c, (B c).IsQueryBounded T) {a : Salt} (ha : a ∉ O.fixed.image Prod.fst) :
    ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
        Pr[(sigAccLoop fSig fSan pkSan a B q [] none).run fun q => pure (H q)] ≤
      ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
        Pr[(sigAccProgModeLoop .full (fun pk => fSig pk) (fun pk => fSan pk) pkSan a B q [] none
          ⟨[], []⟩).run fun q => pure (H q)] +
        ((q * (q * (T + 3)) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hfree : ∀ u : ChamInput FixMsg MutMsg R,
      chamEmbed (SanPK := SanPK) (Nonce := Nonce) a u ∉ O.fixed := fun u hu =>
    ha (Finset.mem_image.mpr ⟨chamEmbed a u, hu, rfl⟩)
  have hres (prog : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
      Bool) :
      ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
          Pr[prog.run fun q => pure (H q)] =
        ∑ H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R, (O.toPMF H).toReal *
          sliceCyl [] (fun _ => (0 : R)) (fun g =>
            Pr[prog.run fun q => pure (plantCham a H g q)]) := by
    have hpmf := congrArg (fun ν : PMF Bool => (ν true).toReal)
      (O.toPMF_bind_bind_extend (chamEmbed_injective (SanPK := SanPK) (Nonce := Nonce) a) hfree
        fun H => ProbComp.eval (prog.run fun q => pure (H q)))
    simp only [Probability.PMF.bind_apply_toReal, extend_eq_plantCham] at hpmf
    simpa only [sliceCyl, List.not_mem_nil, false_implies, implies_true, ↓reduceIte] using hpmf.symm
  rw [hres, hres]
  have hpt (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) :
      sliceCyl [] (fun _ => (0 : R)) (fun g => Pr[(sigAccLoop fSig fSan pkSan a B q [] none).run
          fun q => pure (plantCham a H g q)]) ≤
        sliceCyl [] (fun _ => (0 : R)) (fun g => Pr[(sigAccProgModeLoop .full (fun pk => fSig pk)
          (fun pk => fSan pk) pkSan a B q [] none ⟨[], []⟩).run
            fun q => pure (plantCham a H g q)]) +
        ((q * (q * (T + 3)) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    have h1 := chamCyl_sigAcc_sub_prog_le (M := q * (T + 3)) fSig fSan pkSan a H hB q [] none
      ⟨[], []⟩ (fun _ => 0) (by simp [ProgInv, lookupProg]) (by simp)
    simpa only [sliceCyl_nil_one, mul_one] using h1
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hpt H)
    ENNReal.toReal_nonneg).trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

end ChamSlice

end Cslib.Crypto.AIROM.SaltedSanitizableSig
