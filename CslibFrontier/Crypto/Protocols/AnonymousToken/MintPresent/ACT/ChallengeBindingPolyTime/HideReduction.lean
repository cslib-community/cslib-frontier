/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingPolyTime.ZKHideHandlers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Commitment-Hiding Reduction Witness for ACT Challenge Binding

Defines the word-level adaptive multi-commitment hiding adversary (`actChalBindHideProgWord`) and
single-slot saved-coin hiding reduction (`actChalBindHideDistWord`), proves their uniform strict
oracle-PPT / PPT certificates, and establishes exact `PMF` law and dyadic-scaled hiding advantage
equalities against `actChalBindHideProg` and `actChalBindHideDist`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindHideProgWord`: word-level adaptive
  multi-commitment adversary realizing `actChalBindHideProg`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindHideDistWord`: saved-coin single-slot
  `Commitment.slotHidingReductionWord` wrapper realizing `actChalBindHideDist`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_actChalBindHideProgWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPT_actChalBindHideDistWord`: uniform strict-PPT
  certificates.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_multiCommitWordGame_actChalBindHideProgWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.advantage_multiCommitWordGame_eq_actChalBindHideDist`,
  `Cslib.Crypto.AnonymousToken.MintPresent.advantage_hidingGame_actChalBindHideDistWord_eq`:
  exact `PMF` law and dyadic-scaled hiding advantage equalities.
* `Cslib.Crypto.AnonymousToken.MintPresent.exists_actChalBindComBound`: existence of a unary
  polynomial-time `comBound`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing Turing.MultiTapeTM
open Cslib.ProbOracleComp (simulateState)
open scoped BigOperators NNReal ENNReal

section OracleHelpers

private lemma runWith_liftBind_inl {Query σ α : Type} {spec : Query → Type}
    (O : (q : Query) → StateT σ PMF (spec q)) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp spec α) (s : σ) :
    ProbOracleComp.runWith O (.liftBind (.inl m) cont) s =
      (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
        ProbOracleComp.runWith O (cont x) s := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret, PFunctor.FreeM.liftM,
    StateT.run_bind, StateT.run_lift, PMF.monad_bind_eq_bind, PMF.bind_bind,
    PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_unifFin]
  rfl

private lemma runWith_liftBind_inr {Query σ α : Type} {spec : Query → Type}
    (O : (q : Query) → StateT σ PMF (spec q)) (q : Query)
    (cont : spec q → ProbOracleComp spec α) (s : σ) :
    ProbOracleComp.runWith O (.liftBind (.inr q) cont) s =
      (O q s).bind fun r => ProbOracleComp.runWith O (cont r.1) r.2 := by
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  rfl

private lemma isCostBounded_sample_bind_of_support {Query α β : Type} {spec : Query → Type}
    {cost : Query → ℕ} {s : ProbComp α} {next : α → ProbOracleComp spec β} {n : ℕ}
    (hnext : ∀ a ∈ (ProbComp.eval s).support,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (next a) n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (ProbOracleComp.sample s >>= next) n := by
  induction s with
  | pure a =>
    change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (next a) n
    exact hnext a (by simp [ProbComp.eval])
  | liftBind m cont ih =>
    change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (PFunctor.FreeM.liftBind (Sum.inl m) (fun x => ProbOracleComp.sample (cont x) >>= next)) n
    refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le n, fun x => ?_⟩
    rw [Sum.elim_inl, Nat.sub_zero]
    exact ih x fun a ha => hnext a (by
      have heval : ProbComp.eval (PFunctor.FreeM.liftBind m cont) =
          (PMF.uniformOfFintype (Fin (m + 1))).bind fun y => ProbComp.eval (cont y) := rfl
      rw [heval, PMF.mem_support_bind_iff]
      exact ⟨x, by simp, ha⟩)

private lemma eval_run_eq_map_runWith {Query α : Type} {spec : Query → Type}
    (P : ProbOracleComp spec α) (O : (q : Query) → ProbComp (spec q)) :
    ProbComp.eval (ProbOracleComp.run P O) =
      (ProbOracleComp.runWith (fun q (_ : Unit) => (ProbComp.eval (O q)).map (·, ())) P ()).map
        Prod.fst := by
  induction P with
  | pure a =>
    simp [ProbOracleComp.run, OracleComp.interpret, ProbOracleComp.runWith_pure]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
        ProbComp.eval_bind, runWith_liftBind_inl, PMF.map_bind]
      exact congrArg _ (funext fun x => ih x)
    | inr qry =>
      simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
        ProbComp.eval_bind, runWith_liftBind_inr, PMF.bind_map, PMF.map_bind, Function.comp_def]
      exact congrArg _ (funext fun r => ih r)

end OracleHelpers

/-! ### 2. Commitment-hiding reductions (`actChalBindHideProgWord`, `actChalBindHideDistWord`) -/

section HidingReduction

/-- Word-level adaptive multi-commitment adversary realizing `actChalBindHideProg`: decodes
`(m, ck)` from `ckWord`, samples `(pk, sk) ← cfg.sig.keyGen m`, runs `A` against
`actChalBindHideHandlerWord`, and returns the `ACT-ChalBind` winning bit. -/
@[expose] def actChalBindHideProgWord (cfg : WordActConfig) (comBound : ℕ → ℕ → ℕ)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool)
    (A : WordActChalBindAdversary) : Commitment.WordMultiCommitAdversary :=
  fun _ ckWord => do
    let k := (Decoder.pair Decoder.unary Decoder.bits).decode ckWord
    let kp ← ProbOracleComp.sample (cfg.sig.keyGen k.1)
    let vk? : Option (List Bool) := match mode with | .pub => some kp.1 | .priv => none
    let (out, st) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx k.1 k.2 kp.1 kp.2))
        (A k.1 (encActKeyInput (k.2, kp.1, vk?)))).run ⟨[], [], [], [], []⟩
    return decide (out.req.debit ≤ cfg.maxCredit k.1) &&
      cfg.spendSys.verify k.1 k.2
        (encActSpendStmt ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩)
        out.req.proof &&
      decide (out.req.nf ∈ st.honestNullifiers ∧
        (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry wordActTypes) ∉
          st.logged)

/-- `actChalBindHideProgWord` is uniform strict oracle PPT whenever `comBound`, `dummyNfSec`, and
`dummyCtx` are polynomial-time and `A` is uniform strict oracle PPT. -/
theorem isOraclePPT_actChalBindHideProgWord (cfg : WordActConfig)
    {comBound : ℕ → ℕ → ℕ}
    (hcomBound : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsOraclePPT encBool (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) := by
  have hrun := isOraclePPTOn_runActChalBindHideWord cfg hcomBound mode hdNf hdCtx hA
  have hdecK : ComputableInPolyTime
      (fun p : ℕ × List Bool => (Decoder.pair Decoder.unary Decoder.bits).decode p.2)
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    realize_ppt
  have hkey : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun k : ℕ × List Bool =>
        (ProbOracleComp.sample (cfg.sig.keyGen k.1) :
          FunctionOracleComp Unit (List Bool × List Bool))) := by
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers) =>
        decide (q.2.1.req.debit ≤ cfg.maxCredit q.1.1.1) &&
          cfg.spendSys.verify q.1.1.1 q.1.1.2
            (encActSpendStmt
              ⟨q.1.2.1, q.2.1.ctxIss, q.2.1.chal, q.2.1.req.nf, q.2.1.req.debit,
                q.2.1.req.cNext⟩)
            q.2.1.req.proof &&
          decide (q.2.1.req.nf ∈ q.2.2.honestNullifiers ∧
            (⟨q.2.1.req.nf, q.2.1.ctxIss, q.2.1.chal, q.2.1.req.debit⟩ :
              ACT.ChalBindEntry wordActTypes) ∉ q.2.2.logged))
      (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
        (encProd encActChalBindOutput encActChalBindSimState)) encBool := by
    realize_ppt
  have hmapped := hrun.map_with
    (f := fun c (r : ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers) =>
      decide (r.1.req.debit ≤ cfg.maxCredit c.1.1) &&
        cfg.spendSys.verify c.1.1 c.1.2
          (encActSpendStmt
            ⟨c.2.1, r.1.ctxIss, r.1.chal, r.1.req.nf, r.1.req.debit, r.1.req.cNext⟩)
          r.1.req.proof &&
        decide (r.1.req.nf ∈ r.2.honestNullifiers ∧
          (⟨r.1.req.nf, r.1.ctxIss, r.1.chal, r.1.req.debit⟩ :
            ACT.ChalBindEntry wordActTypes) ∉ r.2.logged))
    hpost
  have hbound := IsOraclePPTOn.bind_with
    (second := fun (k : ℕ × List Bool) (kp : List Bool × List Bool) =>
      (fun r : ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers =>
        decide (r.1.req.debit ≤ cfg.maxCredit k.1) &&
          cfg.spendSys.verify k.1 k.2
            (encActSpendStmt
              ⟨kp.1, r.1.ctxIss, r.1.chal, r.1.req.nf, r.1.req.debit, r.1.req.cNext⟩)
            r.1.req.proof &&
          decide (r.1.req.nf ∈ r.2.honestNullifiers ∧
            (⟨r.1.req.nf, r.1.ctxIss, r.1.chal, r.1.req.debit⟩ :
              ACT.ChalBindEntry wordActTypes) ∉ r.2.logged)) <$>
        (let vk? : Option (List Bool) := match mode with | .pub => some kp.1 | .priv => none
         (OracleComp.interpret
           (OracleComp.sumHandler
             (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
             (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx k.1 k.2 kp.1 kp.2))
           (A k.1 (encActKeyInput (k.2, kp.1, vk?)))).run ⟨[], [], [], [], []⟩))
    hkey hmapped
  exact (hbound.preprocess hdecK).of_eq fun p => by
    simp only [actChalBindHideProgWord, bind_pure_comp]

/-- `actChalBindHideProgWord` makes at most `Q` external commitment-oracle queries whenever `A`
makes at most `Q` queries on all supported issuer key pairs. -/
theorem actChalBindHideProgWord_queryBound (cfg : WordActConfig) (comBound : ℕ → ℕ → ℕ)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool)
    (A : WordActChalBindAdversary) {n Q : ℕ} {ck : List Bool}
    (hQ : ∀ kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support,
      (A n (encActKeyInput (ck, kp.1,
        match mode with | .pub => some kp.1 | .priv => none))).IsQueryBounded Q) :
    (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A n
      (cfg.com.toCommitmentScheme.encodeKey (n, ck))).IsQueryBounded Q := by
  dsimp only [actChalBindHideProgWord, Unlinkability.WordOpeningCommitment.toCommitmentScheme]
  rw [(Decoder.pair Decoder.unary Decoder.bits).decode_enc]
  refine isCostBounded_sample_bind_of_support fun kp hkp => ?_
  have hh (req : Unit × List Bool) (st : ActChalBindSimState wordActCarriers) :
      (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck kp.1 kp.2 req
        st).IsQueryBounded 1 := by
    dsimp only [actChalBindHideHandlerWord]
    cases actChalBindQueryDecoder.decode req.2 with
    | issue _ _ _ =>
      dsimp only
      split_ifs
      · exact .pure _ 1
      · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 1
    | spend _ _ _ => dsimp only; split_ifs <;> exact .pure _ 1
    | refund rid _ =>
      dsimp only
      rcases st.pendingRef[rid]? with _ | _ | _
      · exact .pure _ 1
      · exact .pure _ 1
      · dsimp only; split_ifs
        · exact .pure _ 1
        · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 1
    | clientIssue c₀ ctxIss =>
      dsimp only
      by_cases hguard : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
          actValidInitCredit (cfg.toTyped n ck) c₀)) = true
      · rw [ite_eq_left hguard]; exact .pure _ 1
      · rw [ite_eq_right hguard]
        refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
          ProbOracleComp.isCostBounded_query_map_bind fun c =>
          ProbOracleComp.isCostBounded_sample_bind fun pf => ?_
        by_cases hv : (!cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf) = true
        · rw [ite_eq_left hv]; exact .pure _ 0
        · rw [ite_eq_right hv]
          refine ProbOracleComp.isCostBounded_sample_bind fun σ => ?_
          by_cases hsv : (!cfg.sig.verify kp.1
              (cfg.tag n ck c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ) = true
          · rw [ite_eq_left hsv]; exact .pure _ 0
          · rw [ite_eq_right hsv]; exact .pure _ 0
    | clientSpend tid _ _ =>
      dsimp only
      rcases st.tokens[tid]? with _ | _ | _
      · exact .pure _ 1
      · exact .pure _ 1
      · dsimp only; split_ifs
        · exact .pure _ 1
        · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
            ProbOracleComp.isCostBounded_query_map_bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
    | clientFinalize psid _ =>
      dsimp only
      rcases st.pendingSpends[psid]? with _ | _ | _
      · exact .pure _ 1
      · exact .pure _ 1
      · dsimp only; split_ifs <;> exact .pure _ 1
  have hQkp := hQ kp hkp
  cases mode
  · exact (ProbOracleComp.IsCostBounded.run_interpret
      (handler := actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck kp.1 kp.2)
      hh hQkp ⟨[], [], [], [], []⟩).bind_pure
  · exact (ProbOracleComp.IsCostBounded.run_interpret
      (handler := actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck kp.1 kp.2)
      hh hQkp ⟨[], [], [], [], []⟩).bind_pure

/-- Single-slot saved-coin word-level commitment-hiding reduction realizing `actChalBindHideDist`
by delegating to `Commitment.slotHidingReductionWord (wordActCommit cfg.com)`. -/
@[expose] noncomputable def actChalBindHideDistWord (cfg : WordActConfig) (Q : ℕ → ℕ)
    (k : ℕ) (Control : Type) (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    Encryption.WordAdversary :=
  Commitment.slotHidingReductionWord (wordActCommit cfg.com) Q k Control machine c d

/-- `actChalBindHideDistWord` is a uniform strict-PPT commitment-hiding adversary whenever `Q` is
unary polynomial-time. -/
theorem isPPT_actChalBindHideDistWord (cfg : WordActConfig)
    {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary)
    (k : ℕ) (Control : Type) [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    (actChalBindHideDistWord cfg Q k Control machine c d).IsPPT :=
  Commitment.isPPT_slotHidingReductionWord (isPPTOn_wordActCommit cfg.com) hQ k Control machine c d

/-- General slot-pause equivalence for any `Commitment.Scheme K Msg Com Opening`: pausing at
slot `slot` and challenging on bit `b` matches `runWith` against the
`(if b then slot + 1 else slot)` hybrid oracle. -/
private theorem eval_pauseAtSlot_eq_runWith_hybrid_gen {K Msg Com Opening : Type}
    (T : Commitment.Scheme K Msg Com Opening) (key : K) (defaultMsg : Msg)
    (prog : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (b : Bool) :
    ∀ (idx slot : ℕ), idx ≤ slot →
      ProbComp.eval (do
        let (p, cont) ← Commitment.pauseAtSlot T key defaultMsg prog (slot - idx)
        let c ← T.commitment key (p.select b)
        match cont with
        | .done res => pure res
        | .paused resume => resume c) =
      (ProbOracleComp.runWith
        (fun (p : MessagePair Msg) (i : ℕ) =>
          (ProbComp.eval (T.commitment key
            (if i < (if b then slot + 1 else slot) then p.msg₁ else p.msg₀))).map (·, i + 1))
        prog idx).map Prod.fst := by
  induction prog with
  | pure res =>
    intro idx slot _
    simp only [Commitment.pauseAtSlot, pmf_norm, PMF.bind_const]
    exact (PMF.pure_map Prod.fst (res, idx)).symm
  | liftBind q cont ih =>
    intro idx slot hle
    cases q with
    | inl m =>
      simp only [Commitment.pauseAtSlot, bind_assoc, ProbComp.eval_bind, runWith_liftBind_inl,
        PMF.map_bind]
      exact congrArg _ (funext fun x => by
        simpa only [ProbComp.eval_bind] using ih x idx slot hle)
    | inr p =>
      by_cases hlt : idx < slot
      · have hsub : slot - idx = (slot - (idx + 1)) + 1 := by omega
        have hcut : idx < (if b then slot + 1 else slot) := by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        simp only [hsub, Commitment.pauseAtSlot, bind_assoc, ProbComp.eval_bind,
          runWith_liftBind_inr, hcut, ↓reduceIte, PMF.bind_map, PMF.map_bind, Function.comp_def]
        exact congrArg _ (funext fun c => by
          simpa only [ProbComp.eval_bind] using ih c (idx + 1) slot (by omega))
      · have heq : idx = slot := by omega
        subst heq
        have hsel : (if idx < (if b then idx + 1 else idx) then p.msg₁ else p.msg₀) =
            p.select b := by cases b <;> simp
        simp only [Nat.sub_self, Commitment.pauseAtSlot, pure_bind, ProbComp.eval_bind,
          runWith_liftBind_inr, hsel, PMF.bind_map, PMF.map_bind, Function.comp_def]
        refine congrArg _ (funext fun c => ?_)
        have htail : ∀ (q' : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool)
            (j : ℕ), idx < j →
            ProbComp.eval (ProbOracleComp.run q' fun r => T.commitment key r.msg₀) =
              (ProbOracleComp.runWith
                (fun (r : MessagePair Msg) (i : ℕ) =>
                  (ProbComp.eval (T.commitment key
                    (if i < (if b then idx + 1 else idx) then r.msg₁ else r.msg₀))).map
                    (·, i + 1)) q' j).map Prod.fst := by
          intro q'
          induction q' with
          | pure r =>
            intro j _
            exact (PMF.pure_map Prod.fst (r, j)).symm
          | liftBind qq cc ihq =>
            intro j hj
            cases qq with
            | inl m =>
              simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
                ProbComp.eval_bind, runWith_liftBind_inl, PMF.map_bind]
              exact congrArg _ (funext fun x => ihq x j hj)
            | inr r =>
              have hnc : ¬ j < (if b then idx + 1 else idx) := by
                cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
              simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
                ProbComp.eval_bind, runWith_liftBind_inr, hnc, ↓reduceIte, PMF.bind_map,
                PMF.map_bind, Function.comp_def]
              exact congrArg _ (funext fun z => ihq z (j + 1) (by omega))
        exact htail (cont c) (idx + 1) (Nat.lt_succ_self idx)

/-- Stepwise `runWith` coupling between `actChalBindHideHandlerWord` (under the word-level
commitment oracle) and `actChalBindHideHandler` (under the typed `ActComMsg` commitment oracle)
for any deterministic-state commitment oracle whose reply length respects `comBound`. -/
private lemma runWith_actChalBindHideHandlerWord_eq {σ : Type} (cfg : WordActConfig)
    (comBound : ℕ → ℕ → ℕ) (dummyNfSec dummyCtx : ℕ → List Bool)
    (n : ℕ) (ck pk sk : List Bool)
    (Oword : MessagePair (List Bool) → StateT σ PMF (List Bool))
    (Otyped : MessagePair (ActComMsg (List Bool) (List Bool)) → StateT σ PMF (List Bool))
    (hOeq : ∀ (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (s : σ),
      Oword ⟨encActComMsg m₀, encActComMsg m₁⟩ s = Otyped ⟨m₀, m₁⟩ s)
    (hOlen : ∀ (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (s : σ),
      ∀ r ∈ (Otyped ⟨m₀, m₁⟩ s).support,
        r.1.length ≤ comBound n (ck.length + (encProd encBits encBits
          (encActComMsg m₀, encActComMsg m₁)).length)) :
    ∀ {α : Type} (comp : FunctionOracleComp Unit α)
      (st : ActChalBindSimState wordActCarriers) (s : σ),
      ProbOracleComp.runWith Oword
        (ProbOracleComp.simulate
          (fun req : Unit × List Bool =>
            ProbOracleComp.query ⟨undelimit req.2, dropDelimited req.2⟩)
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck pk sk))
            comp).run st)) s =
      ProbOracleComp.runWith Otyped
        ((simulateState
          (actChalBindHideHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
          (ProbOracleComp.simulate
            (fun req : Unit × List Bool =>
              let q := actChalBindQueryDecoder.decode req.2
              encodeActChalBindReply q <$> ProbOracleComp.query q)
            comp)).run st) s := by
  intro α comp
  induction comp with
  | pure a =>
    intro st s
    simp [simulateState, OracleComp.interpret, ProbOracleComp.simulate, ProbOracleComp.runWith]
  | liftBind q cont ih =>
    intro st s
    cases q with
    | inl m =>
      have hL :
          ProbOracleComp.runWith Oword
            (ProbOracleComp.simulate
              (fun req : Unit × List Bool =>
                ProbOracleComp.query ⟨undelimit req.2, dropDelimited req.2⟩)
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                  (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck pk sk))
                (.liftBind (.inl m) cont)).run st)) s =
          (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
            ProbOracleComp.runWith Oword
              (ProbOracleComp.simulate
                (fun req : Unit × List Bool =>
                  ProbOracleComp.query ⟨undelimit req.2, dropDelimited req.2⟩)
                ((OracleComp.interpret
                  (OracleComp.sumHandler
                    (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                    (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck pk sk))
                  (cont x)).run st)) s := by
        change ProbOracleComp.runWith Oword (ProbOracleComp.simulate _
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun x =>
            StateT.run (OracleComp.interpret _ (cont x)) st)) s = _
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          Function.comp_def]
      have hR :
          ProbOracleComp.runWith Otyped
            ((simulateState
              (actChalBindHideHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
              (ProbOracleComp.simulate
                (fun req : Unit × List Bool =>
                  let q := actChalBindQueryDecoder.decode req.2
                  encodeActChalBindReply q <$> ProbOracleComp.query q)
                (.liftBind (.inl m) cont))).run st) s =
          (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
            ProbOracleComp.runWith Otyped
              ((simulateState
                (actChalBindHideHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
                (ProbOracleComp.simulate
                  (fun req : Unit × List Bool =>
                    let q := actChalBindQueryDecoder.decode req.2
                    encodeActChalBindReply q <$> ProbOracleComp.query q)
                  (cont x))).run st) s := by
        change ProbOracleComp.runWith Otyped
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun x =>
            (simulateState _ (ProbOracleComp.simulate _ (cont x))).run st) s = _
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          Function.comp_def]
      rw [hL, hR]
      exact congrArg _ (funext fun x => ih x st s)
    | inr req =>
      have hL :
          ProbOracleComp.runWith Oword
            (ProbOracleComp.simulate
              (fun r : Unit × List Bool =>
                ProbOracleComp.query ⟨undelimit r.2, dropDelimited r.2⟩)
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                  (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck pk sk))
                (.liftBind (.inr req) cont)).run st)) s =
          (ProbOracleComp.runWith Oword
            (ProbOracleComp.simulate
              (fun r : Unit × List Bool =>
                ProbOracleComp.query ⟨undelimit r.2, dropDelimited r.2⟩)
              (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck pk sk req
                st)) s).bind
            fun res =>
              ProbOracleComp.runWith Oword
                (ProbOracleComp.simulate
                  (fun r : Unit × List Bool =>
                    ProbOracleComp.query ⟨undelimit r.2, dropDelimited r.2⟩)
                  ((OracleComp.interpret
                    (OracleComp.sumHandler
                      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                      (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck pk sk))
                    (cont res.1.1)).run res.1.2)) res.2 := by
        change ProbOracleComp.runWith Oword (ProbOracleComp.simulate _
          (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck pk sk req st >>=
            fun p =>
            StateT.run (OracleComp.interpret _ (cont p.1)) p.2)) s = _
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind]
      have hR :
          ProbOracleComp.runWith Otyped
            ((simulateState
              (actChalBindHideHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
              (ProbOracleComp.simulate
                (fun r : Unit × List Bool =>
                  let q := actChalBindQueryDecoder.decode r.2
                  encodeActChalBindReply q <$> ProbOracleComp.query q)
                (.liftBind (.inr req) cont))).run st) s =
          (ProbOracleComp.runWith Otyped
            (actChalBindHideHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
              (actChalBindQueryDecoder.decode req.2) st) s).bind fun res =>
            ProbOracleComp.runWith Otyped
              ((simulateState
                (actChalBindHideHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
                (ProbOracleComp.simulate
                  (fun r : Unit × List Bool =>
                    let q := actChalBindQueryDecoder.decode r.2
                    encodeActChalBindReply q <$> ProbOracleComp.query q)
                  (cont (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2)
                    res.1.1)))).run res.1.2) res.2 := by
        change ProbOracleComp.runWith Otyped
          ((actChalBindHideHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
              (actChalBindQueryDecoder.decode req.2) st) >>= fun p =>
            (simulateState _ (ProbOracleComp.simulate _
              (cont (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) p.1)))).run
              p.2) s = _
        simp only [ProbOracleComp.runWith_bind]
      have hstep :
          ProbOracleComp.runWith Oword
            (ProbOracleComp.simulate
              (fun r : Unit × List Bool =>
                ProbOracleComp.query ⟨undelimit r.2, dropDelimited r.2⟩)
              (actChalBindHideHandlerWord cfg comBound dummyNfSec dummyCtx n ck pk sk req st)) s =
          (ProbOracleComp.runWith Otyped
            (actChalBindHideHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
              (actChalBindQueryDecoder.decode req.2) st) s).map
            fun p => ((encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) p.1.1,
              p.1.2), p.2) := by
        dsimp only [actChalBindHideHandlerWord, actChalBindHideHandler]
        cases actChalBindQueryDecoder.decode req.2 with
        | issue ireq c₀ ctxIss =>
          simp only [encodeActChalBindReply]
          by_cases hc : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
              actValidInitCredit (cfg.toTyped n ck) c₀ &&
              cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, ireq.c⟩) ireq.proof)) = true
          · have hc' : (!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀ &&
                (cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀, ireq.c⟩ ireq.proof)) =
                true := hc
            rw [ite_eq_left hc, ite_eq_left hc']
            simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · have hc' : ¬(!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀ &&
                (cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀, ireq.c⟩ ireq.proof)) =
                true := hc
            rw [ite_eq_right hc, ite_eq_right hc']
            simp [ProbOracleComp.runWith_sample, WordActConfig.toTyped,
              WordSignatureScheme.toScheme, pmf_norm, Function.comp_def]
        | spend sreq ctxIss chal =>
          simp only [encodeActChalBindReply]
          by_cases hc : (decide (sreq.debit ≤ cfg.maxCredit n) &&
              cfg.spendSys.verify n ck
                (encActSpendStmt ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩)
                sreq.proof) = true
          · have hc' : (decide (sreq.debit ≤ (cfg.toTyped n ck).maxCredit) &&
                (cfg.toTyped n ck).spendSys.verify
                  ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩ sreq.proof) = true := hc
            rw [ite_eq_left hc, ite_eq_left hc']
            simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · have hc' : ¬(decide (sreq.debit ≤ (cfg.toTyped n ck).maxCredit) &&
                (cfg.toTyped n ck).spendSys.verify
                  ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩ sreq.proof) = true := hc
            rw [ite_eq_right hc, ite_eq_right hc']
            simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
        | refund rid amount =>
          simp only [encodeActChalBindReply]
          rcases st.pendingRef[rid]? with _ | _ | refSt <;> dsimp only
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · by_cases hc : (!decide (amount ≤ cfg.maxCredit n)) = true
            · have hc' : (!decide (amount ≤ (cfg.toTyped n ck).maxCredit)) = true := hc
              rw [ite_eq_left hc, ite_eq_left hc']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hc' : ¬(!decide (amount ≤ (cfg.toTyped n ck).maxCredit)) = true := hc
              rw [ite_eq_right hc, ite_eq_right hc']
              simp [ProbOracleComp.runWith_sample, WordActConfig.toTyped,
                WordSignatureScheme.toScheme, pmf_norm, Function.comp_def]
        | clientIssue c₀ ctxIss =>
          simp only [encodeActChalBindReply]
          by_cases hguard : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
              actValidInitCredit (cfg.toTyped n ck) c₀)) = true
          · have hguard' : (!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀)) = true := hguard
            rw [ite_eq_left hguard, ite_eq_left hguard']
            simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · have hguard' : ¬(!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀)) = true := hguard
            rw [ite_eq_right hguard, ite_eq_right hguard']
            simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
              ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
              undelimit_encProd_encBits, dropDelimited_encProd_encBits,
              Prod.map_fst, Prod.map_snd, PMF.bind_map, PMF.map_bind, Function.comp_def]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun nfSec _ => ?_
            rw [hOeq]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun cRes hcRes => ?_
            have htake : List.take (comBound n (ck.length + (encProd encBits encBits
                (encActComMsg ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩,
                 encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)).length)) cRes.1 = cRes.1 :=
              List.take_of_length_le (hOlen _ _ s cRes hcRes)
            rw [htake]
            refine congrArg _ (funext fun pf => ?_)
            by_cases hv : (!cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, cRes.1⟩) pf) =
                true
            · have hv' : (!(cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀, cRes.1⟩ pf) =
                  true := hv
              rw [ite_eq_left hv, ite_eq_left hv']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hv' : ¬(!(cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀, cRes.1⟩ pf) =
                  true := hv
              rw [ite_eq_right hv, ite_eq_right hv']
              simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                PMF.bind_map, PMF.map_bind, Function.comp_def]
              refine congrArg _ (funext fun σ => ?_)
              by_cases hsv : (!cfg.sig.verify pk (cfg.tag n ck cRes.1
                  (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ) = true
              · have hsv' : (!(cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag cRes.1
                      (actIssueAttr (cfg.toTyped n ck).proofFreeIssue c₀ ctxIss)) σ) = true := hsv
                rw [ite_eq_left hsv, ite_eq_left hsv']
                simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
              · have hsv' : ¬(!(cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag cRes.1
                      (actIssueAttr (cfg.toTyped n ck).proofFreeIssue c₀ ctxIss)) σ) = true := hsv
                rw [ite_eq_right hsv, ite_eq_right hsv']
                simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
                rfl
        | clientSpend tid chal debit =>
          simp only [encodeActChalBindReply]
          rcases st.tokens[tid]? with _ | _ | ht <;> dsimp only
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · by_cases hguard : (!decide (debit ≤ cfg.maxCredit n ∧ debit ≤ ht.t + ht.x ∧
                ht.t + ht.x - debit ≤ cfg.maxCredit n)) = true
            · have hguard' : (!decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧
                  debit ≤ ht.t + ht.x ∧
                  ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit)) = true := hguard
              rw [ite_eq_left hguard, ite_eq_left hguard']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hguard' : ¬(!decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧
                  debit ≤ ht.t + ht.x ∧
                  ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit)) = true := hguard
              rw [ite_eq_right hguard, ite_eq_right hguard']
              simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
                ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
                undelimit_encProd_encBits, dropDelimited_encProd_encBits,
                Prod.map_fst, Prod.map_snd, WordActConfig.toTyped, PMF.bind_map, PMF.map_bind,
                Function.comp_def]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun nfSecNext _ => ?_
              rw [hOeq]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun cRes hcRes => ?_
              have htake : List.take (comBound n (ck.length + (encProd encBits encBits
                  (encActComMsg ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩,
                   encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)).length)) cRes.1 = cRes.1 :=
                List.take_of_length_le (hOlen _ _ s cRes hcRes)
              rw [htake]
              simp [ProbOracleComp.runWith_pure, pmf_norm]
        | clientFinalize psid resp =>
          simp only [encodeActChalBindReply]
          rcases st.pendingSpends[psid]? with _ | _ | hpsVal
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · dsimp only
            by_cases hc : (decide (resp.refund ≤ cfg.maxCredit n) &&
                cfg.sig.verify pk
                  (cfg.tag n ck hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩) resp.sig) =
                true
            · have hc' : (decide (resp.refund ≤ (cfg.toTyped n ck).maxCredit) &&
                  (cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩)
                    resp.sig) = true := hc
              rw [ite_eq_left hc, ite_eq_left hc']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hc' : ¬(decide (resp.refund ≤ (cfg.toTyped n ck).maxCredit) &&
                  (cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩)
                    resp.sig) = true := hc
              rw [ite_eq_right hc, ite_eq_right hc']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
      rw [hL, hR, hstep, PMF.bind_map]
      exact congrArg _ (funext fun res => ih _ res.1.2 res.2)

/-- Program-level `runWith` equality between `(actChalBindHideProgWord ...).toTyped` and
`actChalBindHideProg` at key `(n, ck)` for any commitment oracle satisfying `hOeq` and `hOlen`. -/
private lemma runWith_actChalBindHideProgWord_eq {σ : Type} (cfg : WordActConfig)
    (comBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActChalBindAdversary)
    (n : ℕ) (ck : List Bool)
    (Oword : MessagePair (List Bool) → StateT σ PMF (List Bool))
    (Otyped : MessagePair (ActComMsg (List Bool) (List Bool)) → StateT σ PMF (List Bool))
    (hOeq : ∀ (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (s : σ),
      Oword ⟨encActComMsg m₀, encActComMsg m₁⟩ s = Otyped ⟨m₀, m₁⟩ s)
    (hOlen : ∀ (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (s : σ),
      ∀ r ∈ (Otyped ⟨m₀, m₁⟩ s).support,
        r.1.length ≤ comBound n (ck.length + (encProd encBits encBits
          (encActComMsg m₀, encActComMsg m₁)).length))
    (s : σ) :
    ProbOracleComp.runWith Oword
      ((actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A).toTyped
        cfg.com.toCommitmentScheme n (n, ck)) s =
    ProbOracleComp.runWith Otyped
      (actChalBindHideProg (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
        (A.toTyped n ck)) s := by
  simp only [Commitment.WordMultiCommitAdversary.toTyped, actChalBindHideProgWord,
    actChalBindHideProg, WordActChalBindAdversary.toTyped,
    Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    (Decoder.pair Decoder.unary Decoder.bits).decode_enc,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    WordActConfig.toTyped, WordSignatureScheme.toScheme, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun kp => ?_)
  have hrun := runWith_actChalBindHideHandlerWord_eq cfg comBound dummyNfSec dummyCtx n ck kp.1 kp.2
    Oword Otyped hOeq hOlen
    (A n (encActKeyInput (ck, kp.1, match mode with | .pub => some kp.1 | .priv => none)))
    ⟨[], [], [], [], []⟩ s
  rw [hrun]
  refine congrArg _ (funext fun p => congrArg PMF.pure (Prod.ext ?_ rfl))
  exact congrArg (_ && ·) (decide_eq_decide.mpr Iff.rfl)

/-- Exact `PMF` law equality between `Commitment.multiCommitWordGame` on `actChalBindHideProgWord`
and the `cfg.com.keyGen n`-averaged typed `Commitment.multiCommitExperiment` of
`actChalBindHideProg`, for both `b = false` and `b = true`. -/
theorem eval_multiCommitWordGame_actChalBindHideProgWord_eq (cfg : WordActConfig)
    (comBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActChalBindAdversary)
    (b : Bool) (n : ℕ)
    (hcomBound : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (cfg.com.eval n ck (encActComMsg (if b then m₁ else m₀)) r).length ≤
          comBound n (ck.length + (encProd encBits encBits
            (encActComMsg m₀, encActComMsg m₁)).length)) :
    ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
        (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
        (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) b n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (Commitment.multiCommitExperiment
          (cfg.toTyped n ck).mint.com.toCommitmentScheme
          (fun _ => actChalBindHideProg (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (A.toTyped n ck)) b) := by
  have hmc : ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
        (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
        (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) b n) =
      ProbComp.eval (Commitment.multiCommitExperiment
        (Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
          (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com) n)
        ((actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A).toTyped
          cfg.com.toCommitmentScheme n) b) := by
    cases b <;>
      simp only [Commitment.multiCommitWordGame, Commitment.multiCommitExperiment,
        Commitment.typedCommitmentScheme, Commitment.WordMultiCommitAdversary.toTyped,
        Commitment.Scheme.commitment, ProbOracleComp.run_simulate, ProbOracleComp.run_query,
        MessagePair.select_false, MessagePair.select_true, Bool.false_eq_true, ↓reduceIte]
  rw [hmc]
  simp only [Commitment.multiCommitExperiment, Commitment.typedCommitmentScheme,
    BlindCom.toCommitmentScheme, Commitment.Scheme.commitment, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.pure_bind,
    eval_run_eq_map_runWith, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
  refine congrArg (PMF.map Prod.fst) ?_
  refine runWith_actChalBindHideProgWord_eq cfg comBound mode dummyNfSec dummyCtx A n ck _ _
    (fun m₀ m₁ _ => ?_) (fun m₀ m₁ _ res hres => ?_) ()
  · dsimp only [wordActCommit, Unlinkability.WordOpeningCommitment.toCommitmentScheme,
      WordActConfig.toTyped, actBlindComOfWord, blindComOfWord]
    rw [(Decoder.pair Decoder.unary Decoder.bits).decode_enc]
    cases b <;> simp [pmf_norm, PMF.map_comp, Function.comp_def]
  · simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord, pmf_norm,
      PMF.mem_support_map_iff] at hres
    rcases hres with ⟨r, hr, rfl⟩
    cases b <;> simpa using hcomBound ck hck m₀ m₁ r hr

/-- Exact `PMF` law equality between the `cfg.com.keyGen n`-averaged typed `hidingExperiment` of
`actChalBindHideDist` and the typed `slotHidingReduction` of `actChalBindHideProgWord.toTyped`
for every positive query bound `q + 1`. -/
private theorem eval_hidingExperiment_actChalBindHideDist_eq_typed_slotHiding
    (cfg : WordActConfig) (comBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActChalBindAdversary)
    (n q : ℕ) (b : Bool)
    (hcomBound : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (sel : Bool) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (cfg.com.eval n ck (encActComMsg (if sel then m₁ else m₀)) r).length ≤
          comBound n (ck.length + (encProd encBits encBits
            (encActComMsg m₀, encActComMsg m₁)).length)) :
    (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
      ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
        (actChalBindHideDist (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (q + 1)
          (A.toTyped n ck)) b)) =
    ProbComp.eval ((Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
        (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com) n).hidingExperiment
      (Commitment.slotHidingReduction
        (Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
          (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com) n)
        [] (q + 1)
        ((actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A).toTyped
          cfg.com.toCommitmentScheme n)) b) := by
  let S := cfg.com.toCommitmentScheme
  let keyGen : ℕ → ProbComp (ℕ × List Bool) := fun m => (m, ·) <$> cfg.com.keyGen m
  let T := Commitment.typedCommitmentScheme S keyGen (wordActCommit cfg.com) n
  let P := actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A
  have hLHS :
      (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
        ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
          (actChalBindHideDist (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (q + 1)
            (A.toTyped n ck)) b)) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (PMF.uniformOfFintype (Fin (q + 1))).bind fun i =>
          (ProbOracleComp.runWith
            (fun (p : MessagePair (ActComMsg (List Bool) (List Bool))) (idx : ℕ) =>
              (ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.commitment ()
                (if idx < (if b then i.val + 1 else i.val) then p.msg₁ else p.msg₀))).map
                (·, idx + 1))
            (actChalBindHideProg (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
              (A.toTyped n ck)) 0).map Prod.fst := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
    simp only [Commitment.Scheme.hidingExperiment, lrExperiment, actChalBindHideDist,
      Commitment.slotHidingReduction_choose_succ, ↓reduceIte, pmf_norm, ProbComp.eval_unifFin]
    change (PMF.pure ()).bind (fun _ => _) = _
    rw [PMF.pure_bind]
    refine congrArg _ (funext fun i => ?_)
    have hp := eval_pauseAtSlot_eq_runWith_hybrid_gen
      (cfg.toTyped n ck).mint.com.toCommitmentScheme () ⟨dummyNfSec n, dummyCtx n, 0⟩
      (actChalBindHideProg (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (A.toTyped n ck))
      b 0 i.val (Nat.zero_le _)
    simp only [Nat.sub_zero, pmf_norm] at hp
    rw [← hp]
    refine congrArg _ (funext fun ⟨_, cont⟩ => congrArg _ (funext fun c => ?_))
    cases cont <;>
      simp [Commitment.slotHidingReduction_guess_done, Commitment.slotHidingReduction_guess_paused]
  have hRHS :
      ProbComp.eval (T.hidingExperiment (Commitment.slotHidingReduction T [] (q + 1)
        (P.toTyped S n)) b) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (PMF.uniformOfFintype (Fin (q + 1))).bind fun i =>
          (ProbOracleComp.runWith
            (fun (p : MessagePair (List Bool)) (idx : ℕ) =>
              (ProbComp.eval (T.commitment (n, ck)
                (if idx < (if b then i.val + 1 else i.val) then p.msg₁ else p.msg₀))).map
                (·, idx + 1))
            (P.toTyped S n (n, ck)) 0).map Prod.fst := by
    simp only [Commitment.Scheme.hidingExperiment, lrExperiment,
      Commitment.slotHidingReduction_choose_succ, ↓reduceIte, pmf_norm, ProbComp.eval_unifFin]
    have hkeyT : ProbComp.eval T.keyGen = (ProbComp.eval (cfg.com.keyGen n)).map (n, ·) := by
      simp [T, Commitment.typedCommitmentScheme, keyGen, ProbComp.eval_map]
    rw [hkeyT, PMF.bind_map]
    refine congrArg _ (funext fun ck => congrArg _ (funext fun i => ?_))
    have hp := eval_pauseAtSlot_eq_runWith_hybrid_gen T (n, ck) [] (P.toTyped S n (n, ck)) b
      0 i.val (Nat.zero_le _)
    simp only [Nat.sub_zero, pmf_norm] at hp
    rw [← hp]
    refine congrArg _ (funext fun ⟨_, cont⟩ => congrArg _ (funext fun c => ?_))
    cases cont <;>
      simp [Commitment.slotHidingReduction_guess_done, Commitment.slotHidingReduction_guess_paused]
  rw [hLHS, hRHS]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
  refine congrArg _ (funext fun i => congrArg (PMF.map Prod.fst) ?_)
  symm
  refine runWith_actChalBindHideProgWord_eq cfg comBound mode dummyNfSec dummyCtx A n ck _ _
    (fun m₀ m₁ idx => ?_) (fun m₀ m₁ idx res hres => ?_) 0
  · dsimp only [T, S, Commitment.typedCommitmentScheme, Commitment.Scheme.commitment, wordActCommit,
      Unlinkability.WordOpeningCommitment.toCommitmentScheme, BlindCom.toCommitmentScheme,
      WordActConfig.toTyped, actBlindComOfWord, blindComOfWord]
    rw [(Decoder.pair Decoder.unary Decoder.bits).decode_enc]
    by_cases hlt : idx < (if b then i.val + 1 else i.val) <;>
      simp [hlt, pmf_norm, PMF.map_comp, Function.comp_def]
  · simp only [BlindCom.toCommitmentScheme, Commitment.Scheme.commitment, WordActConfig.toTyped,
      actBlindComOfWord, blindComOfWord, pmf_norm, PMF.map_comp, Function.comp_def,
      PMF.mem_support_map_iff] at hres
    rcases hres with ⟨r, hr, rfl⟩
    by_cases hlt : idx < (if b then i.val + 1 else i.val)
    · simpa [hlt] using hcomBound ck hck m₀ m₁ true r hr
    · simpa [hlt] using hcomBound ck hck m₀ m₁ false r hr

/-- Exact dyadic-scaled hiding-advantage equality between `actChalBindHideDist` (averaged over
`ck ← cfg.com.keyGen n`) and `actChalBindHideDistWord` (against
`cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist`) whenever `(machine, c, d)` is a saved-coin
realization of `actChalBindHideProgWord`. -/
theorem advantage_hidingGame_actChalBindHideDistWord_eq (cfg : WordActConfig)
    (comBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (Q : ℕ → ℕ) (A : WordActChalBindAdversary)
    (k : ℕ) (Control : Type) (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (m : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A m ckWord) s =
        (BitString.uniformList (c * ((encProd encUnary encBits (m, ckWord)).length + 1) ^ d)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
              (encProd encUnary encBits (m, ckWord))) s)
    (n : ℕ)
    (hcomBound : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (sel : Bool) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (cfg.com.eval n ck (encActComMsg (if sel then m₁ else m₀)) r).length ≤
          comBound n (ck.length + (encProd encBits encBits
            (encActComMsg m₀, encActComMsg m₁)).length)) :
    ((Q n : ℕ) : ℝ) *
        (Game.advantage
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
              (actChalBindHideDist (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (Q n)
                (A.toTyped n ck)) false))
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
              (actChalBindHideDist (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (Q n)
                (A.toTyped n ck)) true)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (actChalBindHideDistWord cfg Q k Control machine c d) false n)
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (actChalBindHideDistWord cfg Q k Control machine c d) true n) : ℝ) := by
  have hslot := Commitment.advantage_hidingGame_slotHidingReductionWord_eq
    cfg.com.toCommitmentScheme (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
    (eval_wordActCommit_eq cfg.com) (fun _ _ => trivial) [] Q
    (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A)
    k Control machine c d hreal n
  have hkd : (fun m => ProbComp.eval ((m, ·) <$> cfg.com.keyGen m)) = cfg.com.keyDist := by
    funext m; simp [Unlinkability.WordOpeningCommitment.keyDist, ProbComp.eval_map]
  rw [hkd] at hslot
  cases hQ : Q n with
  | zero =>
    rw [hQ] at hslot
    simpa only [Nat.cast_zero, zero_mul, actChalBindHideDistWord] using hslot
  | succ q =>
    rw [hQ] at hslot
    have hf := eval_hidingExperiment_actChalBindHideDist_eq_typed_slotHiding cfg comBound mode
      dummyNfSec dummyCtx A n q false hcomBound
    have ht := eval_hidingExperiment_actChalBindHideDist_eq_typed_slotHiding cfg comBound mode
      dummyNfSec dummyCtx A n q true hcomBound
    rw [hf, ht]
    exact hslot

/-- Existence of a unary polynomial-time `comBound` covering all commitment outputs of `cfg.com`
on encoded `ActComMsg` pairs. -/
theorem exists_actChalBindComBound (cfg : WordActConfig) :
    ∃ comBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      ∀ n ck (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (sel : Bool) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (cfg.com.eval n ck (encActComMsg (if sel then m₁ else m₀)) r).length ≤
          comBound n (ck.length + (encProd encBits encBits
            (encActComMsg m₀, encActComMsg m₁)).length) := by
  obtain ⟨rc, rd, hrc⟩ := cfg.com.openSample_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hrc
  obtain ⟨ec, ed, hec⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  simp only [Unlinkability.encSecWordTriple, encUnary_apply, List.length_replicate, encBits_apply,
    length_encProd] at hec
  let comBound (n w : ℕ) : ℕ := ec * (4 * n + 4 * w + 4 * (rc * (n + 1) ^ rd) + 16) ^ ed
  refine ⟨comBound, by dsimp only [comBound]; fun_prop, fun n ck m₀ m₁ sel r hr => ?_⟩
  have hrL : r.length ≤ rc * (n + 1) ^ rd := hrc n r hr
  have hmL : (encActComMsg (if sel then m₁ else m₀)).length ≤
      (encProd encBits encBits (encActComMsg m₀, encActComMsg m₁)).length := by
    cases sel <;> (simp only [Bool.false_eq_true, ↓reduceIte]; enc_len)
  exact (hec (n, ck, encActComMsg (if sel then m₁ else m₀), r)).trans
    (Nat.mul_le_mul_left ec (Nat.pow_le_pow_left (by dsimp only; omega) ed))


/-- Exact adaptive multi-commitment hiding identity expressing the word-level
`Commitment.multiCommitWordGame` advantage of `actChalBindHideProgWord` as `Q` times the
`cfg.com.keyGen n`-averaged single-slot hiding advantage of `actChalBindHideDist`. -/
theorem advantage_multiCommitWordGame_eq_actChalBindHideDist (cfg : WordActConfig)
    (comBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActChalBindAdversary)
    (n Q : ℕ)
    (hQ : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support,
        (A n (encActKeyInput (ck, kp.1,
          match mode with | .pub => some kp.1 | .priv => none))).IsQueryBounded Q)
    (hcomBound : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (sel : Bool) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (cfg.com.eval n ck (encActComMsg (if sel then m₁ else m₀)) r).length ≤
          comBound n (ck.length + (encProd encBits encBits
            (encActComMsg m₀, encActComMsg m₁)).length)) :
    (Game.advantage
        (ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
          (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
          (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) false n))
        (ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
          (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
          (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) true n)) : ℝ) =
      ((Q : ℕ) : ℝ) *
        (Game.advantage
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
              (actChalBindHideDist (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) Q
                (A.toTyped n ck)) false))
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
              (actChalBindHideDist (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) Q
                (A.toTyped n ck)) true)) : ℝ) := by
  let S := cfg.com.toCommitmentScheme
  let keyGen : ℕ → ProbComp (ℕ × List Bool) := fun m => (m, ·) <$> cfg.com.keyGen m
  let T := Commitment.typedCommitmentScheme S keyGen (wordActCommit cfg.com) n
  let P := actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A
  have hgame (b : Bool) :
      ProbComp.eval (Commitment.multiCommitWordGame S keyGen (wordActCommit cfg.com) P b n) =
        ProbComp.eval (Commitment.multiCommitExperiment T (P.toTyped S n) b) := by
    cases b <;>
      simp only [Commitment.multiCommitWordGame, Commitment.multiCommitExperiment, T,
        Commitment.typedCommitmentScheme, Commitment.WordMultiCommitAdversary.toTyped,
        Commitment.Scheme.commitment, ProbOracleComp.run_simulate, ProbOracleComp.run_query,
        MessagePair.select_false, MessagePair.select_true, Bool.false_eq_true, ↓reduceIte]
  have hQt : ∀ key ∈ T.keyGen.eval.support, (P.toTyped S n key).IsQueryBounded Q := by
    intro key hkey
    simp only [T, Commitment.typedCommitmentScheme, keyGen, ProbComp.eval_map,
      PMF.mem_support_map_iff] at hkey
    rcases hkey with ⟨ck, hck, rfl⟩
    exact ProbOracleComp.IsQueryBounded.simulate
      (fun req : Unit × List Bool =>
        ProbOracleComp.IsQueryBounded.query
          (spec := fun _ : MessagePair (List Bool) => List Bool)
          ⟨undelimit req.2, dropDelimited req.2⟩)
      (actChalBindHideProgWord_queryBound cfg comBound mode dummyNfSec dummyCtx A (hQ ck hck))
  have hbase :
      (Experiment.advantage
        (Commitment.multiCommitExperiment T (P.toTyped S n) false)
        (Commitment.multiCommitExperiment T (P.toTyped S n) true) : ℝ) =
      ((Q : ℕ) : ℝ) *
        (Experiment.advantage
          (T.hidingExperiment (Commitment.slotHidingReduction T [] Q (P.toTyped S n)) false)
          (T.hidingExperiment (Commitment.slotHidingReduction T [] Q (P.toTyped S n)) true) :
            ℝ) := by
    exact_mod_cast Commitment.adaptiveMultiCommit_hiding_eq T [] (P.toTyped S n) hQt
  rw [hgame false, hgame true]
  change (Experiment.advantage
      (Commitment.multiCommitExperiment T (P.toTyped S n) false)
      (Commitment.multiCommitExperiment T (P.toTyped S n) true) : ℝ) = _
  rw [hbase]
  cases Q with
  | zero => simp
  | succ q =>
    have hf := eval_hidingExperiment_actChalBindHideDist_eq_typed_slotHiding cfg comBound mode
      dummyNfSec dummyCtx A n q false hcomBound
    have ht := eval_hidingExperiment_actChalBindHideDist_eq_typed_slotHiding cfg comBound mode
      dummyNfSec dummyCtx A n q true hcomBound
    rw [Experiment.advantage, ← hf, ← ht]

end HidingReduction

end Cslib.Crypto.AnonymousToken.MintPresent
