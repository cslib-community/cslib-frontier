/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSanitizableSig.TargetGames
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Programmed Signer-Accountability Modes and Case-2b Salted-FDH Reduction

Internal proof scaffolding for `SignerAccountability.lean` (not re-exported by the umbrella
module). Defines `sigAccProgModeLoop`, proves the Case-2a / Case-2b event split
`prob_sigAccProg_full_le_split`, proves the query bound `isQueryBounded_sigAccProgToFdh`, and
reduces Case 2b (`.freshColl`) pointwise to 1-query `SaltedFDH` on `sigAccProgToFdh`.
-/

namespace Cslib.Crypto.AIROM.SaltedSanitizableSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped Probability

section ProgModes

variable {SigPK SanPK Salt FixMsg MutMsg Nonce R State : Type}
  [AddCommGroup R] [Fintype R] [DecidableEq Salt] [DecidableEq FixMsg] [DecidableEq MutMsg]
  [DecidableEq R]

/-- Mode selecting which framing outcome a programmed Signer-Accountability loop accepts. -/
public inductive SigAccMode where
  | full
  | progHit
  | freshColl
  deriving DecidableEq

/-- Unified trapdoor-free programmed Signer-Accountability loop parameterized by `SigAccMode`.
Uses `ProbOracleComp.simulateState (sigAccProgHandler a)` and only forward maps `fwdSig` and
`fwdSan`. -/
@[expose] public noncomputable def sigAccProgModeLoop (mode : SigAccMode)
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ℕ → List (SanitMsg FixMsg MutMsg) → Option (State × Option (SanitSig Salt R)) →
      SigAccProgState FixMsg MutMsg R →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) Bool
  | rem, sanLog, st, pst => do
    let (resp, pst') ← (ProbOracleComp.simulateState (sigAccProgHandler a)
      (B ⟨pkSan, a, st⟩)).run pst
    match resp with
    | .frame pkSig m sig proof =>
      let ((h1, ver), pst1) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run pst'
      let (verdict, _) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitJudgeGivenVerOracle fwdSan pkSan a m sig h1 ver proof)).run pst1
      match mode with
      | .full => return decide (m ∉ sanLog ∧ verdict = .sanitizer)
      | .progHit =>
        match proof with
        | none => return false
        | some p =>
          let u0 : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩
          return decide (m ∉ sanLog ∧ verdict = .sanitizer ∧ (lookupProg u0 pst'.prog).isSome)
      | .freshColl =>
        match proof with
        | none => return false
        | some p =>
          let u0 : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩
          return decide (m ∉ sanLog ∧ verdict = .sanitizer ∧ (lookupProg u0 pst'.prog).isNone)
    | .sanit pkSig m sig mMut' st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let ((h, ver), pst'') ← (ProbOracleComp.simulateState (sigAccProgHandler a)
          (saltedSanitVerifyOracle fwdSig fwdSan pkSig pkSan a m sig)).run pst'
        if ver then
          let t' ← ProbOracleComp.sample ($ᵗ R)
          let r' ← ProbOracleComp.sample ($ᵗ R)
          let uOut : ChamInput FixMsg MutMsg R := ⟨m.fixed, sig.tagCom, mMut', t'⟩
          if uOut ∈ pst''.seen then
            return false
          else
            let pst''' : SigAccProgState FixMsg MutMsg R :=
              ⟨uOut :: pst''.seen, (uOut, h - fwdSan pkSan r') :: pst''.prog⟩
            sigAccProgModeLoop mode fwdSig fwdSan pkSan a B rem' (⟨m.fixed, mMut'⟩ :: sanLog)
              (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩)) pst'''
        else
          sigAccProgModeLoop mode fwdSig fwdSan pkSan a B rem' sanLog (some (st', none)) pst''

private theorem eval_sigAccProg_full_le_split
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (rem : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
      (st : Option (State × Option (SanitSig Salt R))) (pst : SigAccProgState FixMsg MutMsg R),
      ProbComp.eval ((sigAccProgModeLoop .full fwdSig fwdSan pkSan a B rem sanLog st pst).run
          fun q => pure (H q)) true ≤
      ProbComp.eval ((sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B rem sanLog st pst).run
          fun q => pure (H q)) true +
      ProbComp.eval ((sigAccProgModeLoop .freshColl fwdSig fwdSan pkSan a B rem sanLog st pst).run
          fun q => pure (H q)) true
  | rem, sanLog, st, pst => by
    rw [sigAccProgModeLoop, sigAccProgModeLoop, sigAccProgModeLoop, run_bind, run_bind, run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply,
      PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun ⟨resp, pst'⟩ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | frame pkSig m sig proof =>
      simp only [run_bind, ProbComp.eval_bind, PMF.bind_apply, ← tsum_add]
      refine tsum_le_tsum fun ⟨⟨h1, ver⟩, pst1⟩ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      cases proof with
      | none =>
        simp [saltedSanitJudgeGivenVerOracle, simulateState_pure, StateT.run_pure, run_pure,
          ProbComp.eval_pure]
      | some p =>
        rw [← tsum_add]
        refine tsum_le_tsum fun ⟨verdict, _⟩ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        simp only [run_pure, ProbComp.eval_pure]
        cases hlu : lookupProg ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ pst'.prog <;>
          by_cases hw : m ∉ sanLog ∧ verdict = .sanitizer <;>
          simp [hw]
    | sanit pkSig m sig mMut' st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        simp only [run_bind, ProbComp.eval_bind, PMF.bind_apply, ← tsum_add]
        refine tsum_le_tsum fun ⟨⟨h, ver⟩, pst''⟩ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hver : ver
        · simp only [hver, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
            ProbComp.eval_uniform, PMF.bind_apply, ← tsum_add]
          refine tsum_le_tsum fun t' => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← tsum_add]
          refine tsum_le_tsum fun r' => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          by_cases hmem : (⟨m.fixed, sig.tagCom, mMut', t'⟩ : ChamInput FixMsg MutMsg R) ∈
              pst''.seen
          · simp [hmem, run_pure, ProbComp.eval_pure]
          · simp only [hmem, ↓reduceIte]
            exact eval_sigAccProg_full_le_split fwdSig fwdSan pkSan a H B rem'
              (⟨m.fixed, mMut'⟩ :: sanLog)
              (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩))
              ⟨⟨m.fixed, sig.tagCom, mMut', t'⟩ :: pst''.seen,
                (⟨m.fixed, sig.tagCom, mMut', t'⟩, h - fwdSan pkSan r') :: pst''.prog⟩
        · simp only [hver]
          exact eval_sigAccProg_full_le_split fwdSig fwdSan pkSan a H B rem' sanLog
            (some (st', none)) pst''

/-- Pointwise split of `sigAccProgModeLoop .full` into `.progHit` (Case 2a) + `.freshColl`
(Case 2b). -/
public theorem prob_sigAccProg_full_le_split
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State)
    (q : ℕ) :
    Pr[(sigAccProgModeLoop .full fwdSig fwdSan pkSan a B q [] none ⟨[], []⟩).run
        fun q => pure (H q)] ≤
      Pr[(sigAccProgModeLoop .progHit fwdSig fwdSan pkSan a B q [] none ⟨[], []⟩).run
          fun q => pure (H q)] +
      Pr[(sigAccProgModeLoop .freshColl fwdSig fwdSan pkSan a B q [] none ⟨[], []⟩).run
          fun q => pure (H q)] := by
  have h := eval_sigAccProg_full_le_split fwdSig fwdSan pkSan a H B q [] none ⟨[], []⟩
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) h
  rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hreal

/-! ### Query Bound for `sigAccProgToFdh` -/

omit [AddCommGroup R] [Fintype R] in
private theorem isQueryBounded_sigAccProgHandler (a : Salt)
    (q : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R)
    (st : SigAccProgState FixMsg MutMsg R) :
    (sigAccProgHandler a q st).IsQueryBounded 1 := by
  rcases q with ⟨a', q'⟩
  cases q' with
  | cham u =>
    unfold sigAccProgHandler
    by_cases ha : a' = a
    · simp only [ha, ↓reduceIte]
      cases lookupProg u st.prog with
      | some v => exact .pure (v, st) 1
      | none => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · simp only [ha, ↓reduceIte]
      exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
  | sig _ _ _ _ => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
  | com _ => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
  | tag _ _ _ => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem isQueryBounded_sigAccProgLoop {T : ℕ}
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R) (pkSan : SanPK) (a : Salt)
    {B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × Option (SanitSig Salt R)))
      (pst : SigAccProgState FixMsg MutMsg R),
      (sigAccProgLoop fwdSig fwdSan pkSan a B rem st pst).IsQueryBounded ((rem + 1) * T + 2 * rem)
  | 0, st, pst => by
    unfold sigAccProgLoop
    have hsim := (ProbOracleComp.simulateState_isQueryBounded (sigAccProgHandler a)
      (isQueryBounded_sigAccProgHandler a) (hB ⟨pkSan, a, st⟩) pst).mono (by omega : 1 * T ≤ T)
    refine (hsim.bind (m := 0) fun ⟨resp, _⟩ => ?_).mono (by omega)
    cases resp with
    | frame _ m sig proof =>
      cases proof with
      | none => exact .pure none 0
      | some p => dsimp only; split_ifs <;> exact .pure _ 0
    | sanit _ _ _ _ _ => exact .pure none 0
  | rem' + 1, st, pst => by
    unfold sigAccProgLoop
    have hsim := (ProbOracleComp.simulateState_isQueryBounded (sigAccProgHandler a)
      (isQueryBounded_sigAccProgHandler a) (hB ⟨pkSan, a, st⟩) pst).mono (by omega : 1 * T ≤ T)
    have heq : T + (2 + ((rem' + 1) * T + 2 * rem')) = (rem' + 2) * T + 2 * (rem' + 1) := by ring
    refine (hsim.bind fun ⟨resp, pst'⟩ => ?_).mono heq.le
    cases resp with
    | frame _ m sig proof =>
      cases proof with
      | none => exact .pure none _
      | some p => dsimp only; split_ifs <;> exact .pure _ _
    | sanit pkSig m sig mMut' st' =>
      have hver := (ProbOracleComp.simulateState_isQueryBounded (sigAccProgHandler a)
        (isQueryBounded_sigAccProgHandler a)
        (isQueryBounded_saltedSanitVerifyOracle (Nonce := Nonce) fwdSig fwdSan pkSig pkSan a m sig)
        pst').mono (by omega : 1 * 2 ≤ 2)
      refine hver.bind fun ⟨⟨h, ver⟩, pst''⟩ => ?_
      by_cases hv : ver
      · simp only [hv, ↓reduceIte]
        simpa using (IsQueryBounded.sample ($ᵗ R)).bind fun t' =>
          (IsQueryBounded.sample ($ᵗ R)).bind fun r' => by
            split_ifs
            · exact .pure none _
            · exact isQueryBounded_sigAccProgLoop fwdSig fwdSan pkSan a hB rem' _ _
      · simp only [hv]
        exact isQueryBounded_sigAccProgLoop fwdSig fwdSan pkSan a hB rem' _ _

/-- `sigAccProgToFdh` makes at most `(q + 1) * T + 2 * q` RO queries per round. -/
public theorem isQueryBounded_sigAccProgToFdh [Nonempty Nonce] {q T : ℕ}
    (fwdSig : SigPK → R → R) (fwdSan : SanPK → R → R)
    {B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State}
    (hB : ∀ c, (B c).IsQueryBounded T)
    (c : SaltedFdhChallenge SanPK Salt R (Option (SigAccProgResult FixMsg MutMsg R))) :
    (sigAccProgToFdh fwdSig fwdSan q B c).IsQueryBounded ((q + 1) * T + 2 * q) := by
  unfold sigAccProgToFdh
  cases c.reply with
  | none =>
    refine ((isQueryBounded_sigAccProgLoop fwdSig fwdSan c.pk c.salt hB q none ⟨[], []⟩).bind
      (m := 0) fun out => ?_).mono (by omega)
    cases out <;> exact .pure _ 0
  | some p =>
    rcases p with ⟨res, _⟩
    cases res <;> exact .pure _ _

/-! ### Case-2b Pointwise Reduction to 1-Query `SaltedFDH` -/

omit [AddCommGroup R] [Fintype R] in
/-- Support invariant: `simulateState (sigAccProgHandler a)` never modifies `pst.prog`. -/
public theorem run_simulateState_prog_const (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) :
    ∀ {α : Type}
      (p : ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
      (pst : SigAccProgState FixMsg MutMsg R) (out : α × SigAccProgState FixMsg MutMsg R),
      out ∈ (ProbComp.eval (((ProbOracleComp.simulateState (sigAccProgHandler a) p).run pst).run
        fun q => pure (H q))).support → out.2.prog = pst.prog := by
  intro α p
  induction p using OracleComp.induction with
  | pure v =>
    intro pst out hmem
    simp only [simulateState_pure, StateT.run_pure, run_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hmem
    rw [hmem]
  | query_bind q cont ih =>
    intro pst out hmem
    cases q with
    | inl d =>
      change out ∈ (ProbComp.eval (((ProbOracleComp.simulateState (sigAccProgHandler a)
        (ProbOracleComp.sample (ProbComp.unifFin d) >>= cont)).run pst).run
          fun q => pure (H q))).support at hmem
      rw [simulateState_bind, simulateState_sample, StateT.run_bind] at hmem
      simp only [StateT.run, StateT.lift, run_bind, run_sample, run_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hmem
      rcases hmem with ⟨⟨c, s⟩, ⟨c', _, hcs⟩, hc⟩
      rcases Prod.mk.inj hcs with ⟨rfl, rfl⟩
      exact ih c s out hc
    | inr q =>
      change out ∈ (ProbComp.eval (((ProbOracleComp.simulateState (sigAccProgHandler a)
        (ProbOracleComp.query q >>= cont)).run pst).run fun q => pure (H q))).support at hmem
      simp only [simulateState_bind, simulateState_query, StateT.run_bind, run_bind,
        ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨v, pst'⟩, hv, hc⟩
      have hp : pst'.prog = pst.prog := by
        rcases q with ⟨a', q'⟩
        cases q' with
        | cham u =>
          dsimp only [StateT.run, sigAccProgHandler] at hv
          by_cases ha : a' = a
          · simp only [ha, ↓reduceIte] at hv
            cases hlu : lookupProg u pst.prog with
            | some w =>
              simp only [hlu, run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hv
              simpa using congrArg SigAccProgState.prog hv.2
            | none =>
              simp only [hlu, run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hv
              simpa using congrArg SigAccProgState.prog hv.2
          · simp only [ha, ↓reduceIte, run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hv
            simpa using congrArg SigAccProgState.prog hv.2
        | sig _ _ _ _ | com _ | tag _ _ _ =>
          simp only [StateT.run, sigAccProgHandler, run_bind, run_query, run_pure, pure_bind,
            ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hv
          simpa using congrArg SigAccProgState.prog hv.2
      exact (ih v pst' out hc).trans hp

omit [AddCommGroup R] [Fintype R] in
/-- Expands `Pr[(simulateState (sigAccProgHandler a) (sample (unifFin d) >>= cont)).run pst >>= k]`
as the uniform average over `c : Fin (d + 1)`. -/
public theorem prob_run_simulateState_sample (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R) {α : Type} (d : ℕ)
    (cont : Fin (d + 1) →
      ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R) α)
    (pst : SigAccProgState FixMsg MutMsg R)
    (k : α × SigAccProgState FixMsg MutMsg R → ProbComp Bool) :
    Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState (sigAccProgHandler a)
        (ProbOracleComp.sample (ProbComp.unifFin d) >>= cont)).run pst) fun q => pure (H q)) >>=
        k] =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1),
        Pr[(ProbOracleComp.run ((ProbOracleComp.simulateState (sigAccProgHandler a)
          (cont c)).run pst) fun q => pure (H q)) >>= k] := by
  rw [simulateState_bind, simulateState_sample, StateT.run_bind]
  simp only [StateT.run, StateT.lift, run_bind, run_sample, bind_assoc, pure_bind,
    ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin, ← Finset.mul_sum]

omit [AddCommGroup R] [Fintype R] in
private theorem run_simulateState_cham_unprog (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (u : ChamInput FixMsg MutMsg R) (pst : SigAccProgState FixMsg MutMsg R)
    (hnone : lookupProg u pst.prog = none) :
    ((sigAccProgHandler a (a, .cham u)).run pst).run (fun q => pure (H q)) =
      pure (H (a, .cham u), ⟨if u ∈ pst.seen then pst.seen else u :: pst.seen, pst.prog⟩) := by
  simp [StateT.run, sigAccProgHandler, hnone, run_query]

omit [AddCommGroup R] [Fintype R] [DecidableEq Salt] in
private theorem lookupProg_isSome_mem_sanLog
    (sanLog : List (SanitMsg FixMsg MutMsg))
    (prog : List (ChamInput FixMsg MutMsg R × R))
    (hinv : ∀ u v, lookupProg u prog = some v → (⟨u.fixed, u.mutable⟩ : SanitMsg FixMsg MutMsg) ∈
      sanLog)
    (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R) (hm : m ∉ sanLog) :
    lookupProg (sigChamInput m sig) prog = none := by
  cases hlu : lookupProg (sigChamInput m sig) prog with
  | none => rfl
  | some v => exact absurd (hinv (sigChamInput m sig) v hlu) hm

omit [Fintype R] in
private theorem eval_freshColl_frame_le
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (sanLog : List (SanitMsg FixMsg MutMsg)) (pst' : SigAccProgState FixMsg MutMsg R)
    (hinv : ∀ u v, lookupProg u pst'.prog = some v →
      (⟨u.fixed, u.mutable⟩ : SanitMsg FixMsg MutMsg) ∈ sanLog)
    (pkSig : SigPK) (m : SanitMsg FixMsg MutMsg) (sig : SanitSig Salt R)
    (p : SanitProof MutMsg Nonce R) :
    ProbComp.eval (((do
      let ((h1, ver), pst1) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk) pkSig pkSan a m sig)).run
        pst'
      let (verdict, _) ← (ProbOracleComp.simulateState (sigAccProgHandler a)
        (saltedSanitJudgeGivenVerOracle (fun pk => fSan pk) pkSan a m sig h1 ver (some p))).run
        pst1
      return decide (m ∉ sanLog ∧ verdict = AccountabilityVerdict.sanitizer ∧
        (lookupProg ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ pst'.prog).isNone)).run
        fun q => pure (H q))) true ≤
      ((ProbComp.eval ((if
          (⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ : ChamInput FixMsg MutMsg R) ≠
            sigChamInput m sig ∧
          (lookupProg ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ pst'.prog).isNone ∧
          (lookupProg (sigChamInput m sig) pst'.prog).isNone then
          (pure (some (⟨⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩, sigChamInput m sig,
            p.origRand, sig.rand⟩ : SigAccProgResult FixMsg MutMsg R)) :
              ProbOracleComp (fun _ : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R => R)
                (Option (SigAccProgResult FixMsg MutMsg R)))
        else pure none).run fun q => pure (H q))).bind fun
          | none => PMF.pure false
          | some (res : SigAccProgResult FixMsg MutMsg R) => PMF.pure (decide (res.u0 ≠ res.u1 ∧
              H (a, .cham res.u0) + fSan pkSan res.r0 =
                H (a, .cham res.u1) + fSan pkSan res.r1))) true := by
  by_cases hm : m ∉ sanLog
  · have hu1 : lookupProg (sigChamInput m sig) pst'.prog = none :=
      lookupProg_isSome_mem_sanLog sanLog pst'.prog hinv m sig hm
    by_cases hu0 : lookupProg (⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ :
        ChamInput FixMsg MutMsg R) pst'.prog = none
    · have hq1 (h1 : R) (s : SigAccProgState FixMsg MutMsg R) :
          ((sigAccProgHandler a (a, SanitRoQuery.sig pkSan m.fixed sig.tagCom h1)).run s).run
            (fun q => pure (H q)) = pure (H (a, .sig pkSan m.fixed sig.tagCom h1), s) := by
        simp [StateT.run, sigAccProgHandler, run_query]
      have hq2 (s : SigAccProgState FixMsg MutMsg R) :
          ((sigAccProgHandler a (a, SanitRoQuery.com p.nonce)).run s).run (fun q => pure (H q)) =
          pure (H (a, .com p.nonce), s) := by simp [StateT.run, sigAccProgHandler, run_query]
      have hq3 (mm : MutMsg) (s : SigAccProgState FixMsg MutMsg R) :
          ((sigAccProgHandler a (a, SanitRoQuery.tag p.nonce m.fixed mm)).run s).run
            (fun q => pure (H q)) = pure (H (a, .tag p.nonce m.fixed mm), s) := by
        simp [StateT.run, sigAccProgHandler, run_query]
      simp only [saltedSanitVerifyOracle, saltedSanitJudgeGivenVerOracle, simulateState_bind,
        simulateState_query, simulateState_pure, StateT.run_bind, StateT.run_pure, run_bind,
        run_pure, pure_bind, run_simulateState_cham_unprog a H (sigChamInput m sig) pst' hu1, hq1]
      rw [run_simulateState_cham_unprog a H ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩
        ⟨if sigChamInput m sig ∈ pst'.seen then pst'.seen else sigChamInput m sig :: pst'.seen,
          pst'.prog⟩ hu0]
      simp only [pure_bind, hq2, hq3, hu0, hu1, Option.isNone_none, and_true]
      by_cases hcond : (sig.salt = a ∧ fSig pkSig sig.fdhPreimage =
            H (a, .sig pkSan m.fixed sig.tagCom
              (H (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand))) ∧
          (p.origMutable ≠ m.mutable ∨ p.origTag ≠ sig.tag) ∧
          H (a, .cham ⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩) + fSan pkSan p.origRand =
            H (a, .cham (sigChamInput m sig)) + fSan pkSan sig.rand ∧
          H (a, .com p.nonce) = sig.tagCom ∧
          H (a, .tag p.nonce m.fixed p.origMutable) = p.origTag ∧
          H (a, .tag p.nonce m.fixed m.mutable) ≠ sig.tag
      · have hune : (⟨m.fixed, sig.tagCom, p.origMutable, p.origTag⟩ : ChamInput FixMsg MutMsg R) ≠
            sigChamInput m sig := fun heq => hcond.right.left.elim
          (fun h => h (congrArg ChamInput.mutable heq)) (fun h => h (congrArg ChamInput.tag heq))
        simp [hcond, hm, hune, simulateState_pure, StateT.run_pure, run_pure, ProbComp.eval_pure]
      · simp [hcond, simulateState_pure, StateT.run_pure, run_pure, ProbComp.eval_pure]
    · simp [Option.isNone_eq_false_iff.mpr (Option.ne_none_iff_isSome.mp hu0),
        ProbComp.eval_bind, ProbComp.eval_pure]
  · simp [hm, ProbComp.eval_bind]

private theorem eval_freshColl_le_progLoop_good
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) :
    ∀ (rem : ℕ) (sanLog : List (SanitMsg FixMsg MutMsg))
      (st : Option (State × Option (SanitSig Salt R))) (pst : SigAccProgState FixMsg MutMsg R),
      (∀ u v, lookupProg u pst.prog = some v →
        (⟨u.fixed, u.mutable⟩ : SanitMsg FixMsg MutMsg) ∈ sanLog) →
      ProbComp.eval ((sigAccProgModeLoop .freshColl (fun pk => fSig pk) (fun pk => fSan pk)
          pkSan a B rem sanLog st pst).run fun q => pure (H q)) true ≤
      ((ProbComp.eval ((sigAccProgLoop (fun pk => fSig pk) (fun pk => fSan pk) pkSan a B rem st
          pst).run fun q => pure (H q))).bind fun
            | none => PMF.pure false
            | some res => PMF.pure (decide (res.u0 ≠ res.u1 ∧
                H (a, .cham res.u0) + fSan pkSan res.r0 =
                  H (a, .cham res.u1) + fSan pkSan res.r1))) true
  | rem, sanLog, st, pst, hinv => by
    rw [sigAccProgModeLoop, sigAccProgLoop, run_bind, run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind, PMF.bind_bind, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨resp, pst'⟩ => ?_
    by_cases hsupp : (resp, pst') ∈ (ProbComp.eval (((ProbOracleComp.simulateState
        (sigAccProgHandler a) (B ⟨pkSan, a, st⟩)).run pst).run fun q => pure (H q))).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hprogEq : pst'.prog = pst.prog := run_simulateState_prog_const a H _ pst _ hsupp
      cases resp with
      | frame pkSig m sig proof =>
        cases proof with
        | none => simp [saltedSanitJudgeGivenVerOracle, simulateState_pure, StateT.run_pure,
            run_pure, ProbComp.eval_pure]
        | some p =>
          exact eval_freshColl_frame_le fSig fSan pkSan a H sanLog pst'
            (hprogEq ▸ hinv) pkSig m sig p
      | sanit pkSig m sig mMut' st' =>
        cases rem with
        | zero => simp [run_pure, ProbComp.eval_pure]
        | succ rem' =>
          rw [run_bind, run_bind, ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_bind,
            PMF.bind_apply, PMF.bind_apply]
          refine tsum_le_tsum fun ⟨⟨h, ver⟩, pst''⟩ => ?_
          by_cases hsupp2 : ((h, ver), pst'') ∈ (ProbComp.eval (((ProbOracleComp.simulateState
              (sigAccProgHandler a) (saltedSanitVerifyOracle (fun pk => fSig pk) (fun pk => fSan pk)
                pkSig pkSan a m sig)).run pst').run fun q => pure (H q))).support
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            have hprogEq2 := run_simulateState_prog_const a H _ pst' _ hsupp2
            by_cases hv : ver
            · simp only [hv, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
                ProbComp.eval_uniform, PMF.bind_bind]
              rw [PMF.bind_apply, PMF.bind_apply]
              refine tsum_le_tsum fun t' => mul_le_mul_of_nonneg_left ?_ zero_le
              rw [PMF.bind_apply, PMF.bind_apply]
              refine tsum_le_tsum fun r' => mul_le_mul_of_nonneg_left ?_ zero_le
              by_cases hmem : (⟨m.fixed, sig.tagCom, mMut', t'⟩ : ChamInput FixMsg MutMsg R) ∈
                  pst''.seen
              · simp [hmem, run_pure, ProbComp.eval_pure]
              · simp only [hmem, ↓reduceIte]
                refine eval_freshColl_le_progLoop_good fSig fSan pkSan a H B rem'
                  (⟨m.fixed, mMut'⟩ :: sanLog)
                  (some (st', some ⟨a, sig.tagCom, t', r', sig.fdhPreimage⟩))
                  ⟨⟨m.fixed, sig.tagCom, mMut', t'⟩ :: pst''.seen,
                    (⟨m.fixed, sig.tagCom, mMut', t'⟩, h - fSan pkSan r') :: pst''.prog⟩
                  fun u v hlu => ?_
                by_cases hu : u = ⟨m.fixed, sig.tagCom, mMut', t'⟩
                · exact hu ▸ List.mem_cons_self
                · simp only [lookupProg, hu, ↓reduceIte] at hlu
                  exact List.mem_cons_of_mem _ (hinv u v (by rwa [← hprogEq, ← hprogEq2]))
            · simpa only [hv, Bool.false_eq_true, ↓reduceIte] using
                eval_freshColl_le_progLoop_good fSig fSan pkSan a H B rem' sanLog
                  (some (st', none)) pst'' (by rwa [hprogEq2, hprogEq])
          · simp [not_not.mp (mt (PMF.mem_support_iff _ _).mpr hsupp2)]
    · simp [not_not.mp (mt (PMF.mem_support_iff _ _).mpr hsupp)]

/-- Pointwise Case-2b reduction to 1-query `SaltedFDH` on `sigAccProgToFdh`. -/
public theorem prob_sigAccProgCase2b_le_fdh [Nonempty Nonce]
    [DecidableEq SanPK] [DecidableEq Nonce]
    (fSig : SigPK → R ≃ R) (fSan : SanPK → R ≃+ R) (pkSan : SanPK) (a : Salt)
    (H : Salt × SanitRoQuery SanPK FixMsg MutMsg Nonce R → R)
    (B : MalSigOnline SigPK SanPK Salt FixMsg MutMsg Nonce R State) (q : ℕ) :
    Pr[(sigAccProgModeLoop .freshColl (fun pk => fSig pk) (fun pk => fSan pk)
        pkSan a B q [] none ⟨[], []⟩).run fun q => pure (H q)] ≤
      Pr[(saltedFdhLoop (fun pk => (fSan pk).toEquiv) pkSan a
          (sigAccProgToFdh (fun pk => fSig pk) (fun pk => fSan pk) q B) 1 [] none).run
          fun q => pure (H q)] := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (eval_freshColl_le_progLoop_good fSig fSan pkSan a H B q [] none ⟨[], []⟩
    (by simp [lookupProg])).trans ?_
  rw [saltedFdhLoop, sigAccProgToFdh]
  dsimp only
  rw [bind_assoc, run_bind, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun out => mul_le_mul_of_nonneg_left ?_ zero_le
  cases out with
  | none => simp [PMF.pure_apply]
  | some res =>
    simp only [run_bind, run_query, pure_bind]
    rw [saltedFdhLoop, sigAccProgToFdh]
    simp only [run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure, List.mem_singleton,
      SanitRoQuery.cham.injEq, true_and, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      AddEquiv.coe_toEquiv_symm, map_sub, map_add, AddEquiv.apply_symm_apply]
    by_cases hgood : res.u0 ≠ res.u1 ∧
        H (a, .cham res.u0) + fSan pkSan res.r0 = H (a, .cham res.u1) + fSan pkSan res.r1
    · have hne : res.u1 ≠ res.u0 := hgood.1.symm
      have heq : H (a, .cham res.u0) + fSan pkSan res.r0 - fSan pkSan res.r1 =
          H (a, .cham res.u1) := by
        rw [hgood.2]
        abel
      rw [decide_eq_true hgood, decide_eq_true ⟨hne, heq⟩]
    · rw [decide_eq_false hgood]
      simp

end ProgModes

end Cslib.Crypto.AIROM.SaltedSanitizableSig
