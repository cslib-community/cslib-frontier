/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ConservationPolyTime.Transcript
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-Time Reduction Witnesses for Commit-and-Prove ACT Credit Conservation

Provides uniform strict-PPT and strict oracle-PPT word-level realizations, exact `PMF` law
equalities, concrete word-level bounds, and asymptotic credit-conservation theorems certifying all
five reductions in `CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/ACT/Conservation.lean`
over `WordActConfig`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/ACT/PolyTimeEncoding.lean`):

1. `actConsSigForgerWord` (`actConsSigForger`): uniform strict oracle-PPT EUF-CMA forger against
   `cfg.sig.eufCmaGame`.
2. `actConsTagColliderWord` (`actConsTagCollider`): uniform strict-PPT tag-collision finder against
   `collisionGameFor cfg.com.keyDist` (for both 4-argument `actTagFullHash` in proof-free mode and
   2-argument `actTagComDeltaHash` in proof-bearing mode).
3. `actConsComBinderWord` (`actConsComBinder`): uniform strict-PPT commitment-binding adversary
   against `cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist`.
4. `actConsSpendExtractAdvWord` (`actConsSpendExtractAdv`): uniform strict-PPT spend extraction
   adversary against `multiExtractFailWordGame`.
5. `actConsIssueExtractAdvWord` (`actConsIssueExtractAdv`): uniform strict-PPT issuance extraction
   adversary against `multiExtractFailWordGame` (proof-bearing mode).

Shared transcript encodings, invariant-free transcript-growth bounds, and stateful word handlers
live in
`CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ConservationPolyTime.Transcript`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.findActConsSigForgery`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsSigForgerWord`: word-level EUF-CMA forger.
* `Cslib.Crypto.AnonymousToken.MintPresent.findActConsTagCollision`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsTagColliderWord`: word-level tag-collision finder.
* `Cslib.Crypto.AnonymousToken.MintPresent.findActConsComCollision`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsComBinderWord`: word-level commitment binder.
* `Cslib.Crypto.AnonymousToken.MintPresent.actConsSpendExtractAdvWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsIssueExtractAdvWord`: word-level multi-proof
  extraction adversaries.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_actConsSigForgerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_actConsTagColliderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_actConsComBinderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPT_actConsSpendExtractAdvWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPT_actConsIssueExtractAdvWord`: uniform strict-PPT
  and strict oracle-PPT efficiency certificates.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_eufCmaGame_actConsSigForgerWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_collisionGame_actConsTagColliderWord_full_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_collisionGame_actConsTagColliderWord_comDelta_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_bindingGame_actConsComBinderWord_eq`,
  `eval_multiExtractFailWordGame_actConsSpendExtractAdvWord_eq`,
  `eval_multiExtractFailWordGame_actConsIssueExtractAdvWord_eq`:
  exact `PMF` law equalities against the typed ACT conservation reductions averaged over
  `ck ← cfg.com.keyGen n`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actConsWordGame_succProbability_le`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsWordGame_proofBearing_succProbability_le`:
  concrete word-level conservation bounds in proof-free and proof-bearing modes.
* `Cslib.Crypto.AnonymousToken.MintPresent.negligible_actConsWordGame_of_assumptions`,
  `Cslib.Crypto.AnonymousToken.MintPresent.negligible_actConsWordGame_proofBearing_of_assumptions`:
  asymptotic `ACT-CONS` credit conservation in proof-free and proof-bearing modes.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`, `#proof-status`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], split-refund ACT credit conservation.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Crypto.Signature Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Reduction 1: EUF-CMA signature forger (`actConsSigForgerWord`) -/

section SigForger

/-- Post-processing scan extracting the first valid fresh `(target, sig)` forgery from a transcript,
matching `actConsSigForger`. -/
@[expose] def findActConsSigForgery (cfg : WordActConfig) (n : ℕ) (ck : List Bool)
    (spendExtract : WordActSpendExtractor) (tr : ActConsTranscript wordActCarriers) :
    List Bool × List Bool :=
  let signedTargets :=
    (tr.signedPairs cfg.proofFreeIssue).map fun p => cfg.tag n ck p.c p.attr
  let found? := tr.spends.findSome? fun rec =>
    match spendExtract.extract n ck rec.stmt rec.proof with
    | none => none
    | some w =>
      let tgt := cfg.tag n ck w.c ⟨w.isInit, w.x, rec.stmt.ctxIss⟩
      if checkActSpendRel (C := wordActCarriers) (cfg.maxCredit n) cfg.proofFreeIssue
            (cfg.deriveNf n) (actBlindComOfWord cfg.com n ck)
            (cfg.tag n ck) (cfg.sig.toScheme n) rec.stmt w &&
          decide (tgt ∉ signedTargets) then
        some (tgt, w.s)
      else none
  found?.getD ([], [])

private theorem computableInPolyTime_findActConsSigForgery (cfg : WordActConfig)
    (spendExtract : WordActSpendExtractor) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × ActConsTranscript wordActCarriers =>
        findActConsSigForgery cfg p.1 p.2.1 spendExtract p.2.2)
      (encProd encUnary (encProd encBits encActConsTranscript)) (encProd encBits encBits) := by
  let encP := encProd encUnary (encProd encBits encActConsTranscript)
  have hpar : ComputableInPolyTime
      (fun p : ℕ × List Bool × ActConsTranscript wordActCarriers => (p.1, p.2.1))
      encP (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hsp : ComputableInPolyTime
      (fun p : ℕ × List Bool × ActConsTranscript wordActCarriers =>
        (p.2.2.signedPairs cfg.proofFreeIssue).map fun q => cfg.tag p.1 p.2.1 q.c q.attr)
      encP (encList encBits) :=
    ComputableInPolyTime.mapWith
      (encP := encProd encUnary encBits) (encA := encActTagPair) (encB := encBits)
      (f := fun a : (ℕ × List Bool) × ActTagPair (List Bool) (List Bool) =>
        cfg.tag a.1.1 a.1.2 a.2.c a.2.attr)
      (by realize_ppt) hpar
      ((computableInPolyTime_signedPairs cfg.proofFreeIssue).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hfind : ComputableInPolyTime
      (fun p : ℕ × List Bool × ActConsTranscript wordActCarriers =>
        p.2.2.spends.findSome? fun rec =>
          match spendExtract.extract p.1 p.2.1 rec.stmt rec.proof with
          | none => none
          | some w =>
            let tgt := cfg.tag p.1 p.2.1 w.c ⟨w.isInit, w.x, rec.stmt.ctxIss⟩
            if checkActSpendRel (C := wordActCarriers) (cfg.maxCredit p.1) cfg.proofFreeIssue
                  (cfg.deriveNf p.1) (actBlindComOfWord cfg.com p.1 p.2.1)
                  (cfg.tag p.1 p.2.1) (cfg.sig.toScheme p.1) rec.stmt w &&
                decide (tgt ∉ (p.2.2.signedPairs cfg.proofFreeIssue).map fun q =>
                  cfg.tag p.1 p.2.1 q.c q.attr) then
              some (tgt, w.s)
            else none)
      encP (encSilentOption (encProd encBits encBits)) := by
    refine computableInPolyTime_findSome?WithInput (by fun_prop) ?_
    let encQ := encProd encP encActSpendRecord
    have hmem : ComputableInPolyTime
        (fun qw : ((ℕ × List Bool × ActConsTranscript wordActCarriers) ×
            ActSpendRecord wordActCarriers) ×
            ActSpendWit (List Bool) (List Bool) (List Bool) (List Bool) =>
          decide (cfg.tag qw.1.1.1 qw.1.1.2.1 qw.2.c ⟨qw.2.isInit, qw.2.x, qw.1.2.stmt.ctxIss⟩ ∈
            (qw.1.1.2.2.signedPairs cfg.proofFreeIssue).map fun q =>
              cfg.tag qw.1.1.1 qw.1.1.2.1 q.c q.attr))
        (encProd encQ encActSpendWit) encBool :=
      ComputableInPolyTime.decide_mem (hsp.comp (by fun_prop)) (by realize_ppt)
    have hnotMem : ComputableInPolyTime
        (fun qw : ((ℕ × List Bool × ActConsTranscript wordActCarriers) ×
            ActSpendRecord wordActCarriers) ×
            ActSpendWit (List Bool) (List Bool) (List Bool) (List Bool) =>
          decide (cfg.tag qw.1.1.1 qw.1.1.2.1 qw.2.c ⟨qw.2.isInit, qw.2.x, qw.1.2.stmt.ctxIss⟩ ∉
            (qw.1.1.2.2.signedPairs cfg.proofFreeIssue).map fun q =>
              cfg.tag qw.1.1.1 qw.1.1.2.1 q.c q.attr))
        (encProd encQ encActSpendWit) encBool :=
      (ComputableInPolyTime.bool_not.comp hmem).of_enc_eq fun qw => by
        by_cases h :
            cfg.tag qw.1.1.1 qw.1.1.2.1 qw.2.c ⟨qw.2.isInit, qw.2.x, qw.1.2.stmt.ctxIss⟩ ∈
              (qw.1.1.2.2.signedPairs cfg.proofFreeIssue).map fun q =>
                cfg.tag qw.1.1.1 qw.1.1.2.1 q.c q.attr
        · simp only [Function.comp_apply, decide_eq_true h, decide_eq_false (not_not.mpr h),
            Bool.not_true]
        · simp only [Function.comp_apply, decide_eq_false h, decide_eq_true h, Bool.not_false]
    realize_ppt
  exact ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const ([], []))

/-- Word-level EUF-CMA forger realizing `actConsSigForger` against `cfg.sig.eufCmaGame`: samples
`ck ← cfg.com.keyGen n`, runs `A` via `actConsSignHandlerWord`, and outputs
`findActConsSigForgery`. -/
@[expose] def actConsSigForgerWord (cfg : WordActConfig) (sigBound : ℕ → ℕ → ℕ)
    (mode : ACT.VerifiabilityMode) (spendExtract : WordActSpendExtractor)
    (A : WordActConsAdversary) : Forger :=
  fun n pk => do
    let ck ← ProbOracleComp.sample (cfg.com.keyGen n)
    let vk? : Option (List Bool) := match mode with | .pub => some pk | .priv => none
    let (_, tr) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (actConsSignHandlerWord cfg sigBound n ck pk))
      (A n (encActKeyInput (ck, pk, vk?)))).run ⟨[], [], [], []⟩
    return findActConsSigForgery cfg n ck spendExtract tr

/-- `actConsSigForgerWord` is uniform strict oracle PPT whenever `sigBound` is unary
polynomial-time and `A` is uniform strict oracle PPT. -/
theorem isOraclePPT_actConsSigForgerWord (cfg : WordActConfig)
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (mode : ACT.VerifiabilityMode) (spendExtract : WordActSpendExtractor)
    {A : WordActConsAdversary} (hA : IsOraclePPT encUnit A) :
    IsOraclePPT (encProd encBits encBits)
      (actConsSigForgerWord cfg sigBound mode spendExtract A) := by
  obtain ⟨dc, dd, hdec⟩ := actConsQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  simp only [encBits_apply] at hdec
  let encCaller : ((ℕ × List Bool) × List Bool) ↪ List Bool :=
    encProd (encProd encUnary encBits) encBits
  let growth (c : (ℕ × List Bool) × List Bool) (w : List Bool) : ℕ :=
    let B := (encProd encCaller encBits (c, w)).length
    16 * B + 32 * (dc * (B + 1) ^ dd) + 100
  have hrun := hA.run_interpret_preprocess_open_of_bounded_growth
    (input := encCaller) (operationEncoding := encUnit)
    (stateEncoding := encActConsTranscript)
    (handler := fun c req tr => actConsSignHandlerWord cfg sigBound c.1.1 c.2 c.1.2 req tr)
    (prepare := fun c =>
      let vk? : Option (List Bool) := match mode with | .pub => some c.1.2 | .priv => none
      (c.1.1, encActKeyInput (c.2, c.1.2, vk?)))
    (initial := fun _ => (⟨[], [], [], []⟩ : ActConsTranscript wordActCarriers))
    (growth := growth)
    (by
      cases mode <;> (dsimp only [encCaller]; realize_ppt))
    (isOraclePPTOn_actConsSignHandlerWord cfg hsigBound)
    (ComputableInPolyTime.const _)
    (fun _ _ => True) (fun _ => trivial)
    (by dsimp only [growth]; growth_poly)
    (fun c req tr _ res hres => by
      refine ⟨trivial, ?_⟩
      let B := (encProd encCaller encBits (c, req.2)).length
      have hB : req.2.length ≤ B ∧ c.1.2.length ≤ B := by
        dsimp only [B, encCaller]
        constructor <;> enc_len
      have hD : (encActConsQuery (actConsQueryDecoder.decode req.2)).length ≤
          dc * (B + 1) ^ dd :=
        (hdec req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
      have htr := actConsTranscript_growth_of_query c.1.2 (actConsQueryDecoder.decode req.2)
        tr res.2 (dc * (B + 1) ^ dd) hD ?_
      · dsimp only [growth, B] at htr ⊢
        omega
      · dsimp only [actConsSignHandlerWord] at hres
        cases hq : actConsQueryDecoder.decode req.2 with
        | issue ireq c₀ ctxIss =>
          simp only [hq] at hres
          split_ifs at hres
          · supp_cases hres [OracleComp.support]; exact Or.inl rfl
          · supp_cases hres [OracleComp.support] with ⟨_, _, rfl⟩
            exact Or.inr (Or.inl ⟨ireq, c₀, ctxIss, rfl, rfl⟩)
        | spend sreq ctxIss chal =>
          simp only [hq] at hres
          split_ifs at hres
          · supp_cases hres [OracleComp.support]; exact Or.inl rfl
          · supp_cases hres [OracleComp.support]; exact Or.inl rfl
          · supp_cases hres [OracleComp.support]
            exact Or.inr (Or.inr (Or.inl ⟨sreq, ctxIss, chal, rfl, rfl⟩))
        | refund rid amount =>
          simp only [hq] at hres
          cases hget : tr.pendingRef[rid]? with
          | none =>
            simp only [hget] at hres; supp_cases hres [OracleComp.support]; exact Or.inl rfl
          | some slot =>
            cases slot with
            | none =>
              simp only [hget] at hres; supp_cases hres [OracleComp.support]; exact Or.inl rfl
            | some entry =>
              rcases entry with ⟨ctxIss, refSt⟩
              simp only [hget] at hres
              split_ifs at hres
              · supp_cases hres [OracleComp.support]
                exact Or.inr (Or.inr (Or.inr ⟨rid, amount, ctxIss, refSt, rfl, hget, Or.inl rfl⟩))
              · supp_cases hres [OracleComp.support] with ⟨_, _, rfl⟩
                exact Or.inr (Or.inr (Or.inr ⟨rid, amount, ctxIss, refSt, rfl, hget, Or.inr rfl⟩)))
  have _ := cfg.com.keyGen_ppt
  have _ := computableInPolyTime_findActConsSigForgery cfg spendExtract
  cases mode <;> realize_ppt [actConsSigForgerWord]

private theorem runWith_actConsSignHandlerWord_eq (cfg : WordActConfig)
    {sigBound : ℕ → ℕ → ℕ} {n : ℕ} (ck pk sk : List Bool)
    (hsig : ∀ msg sig, sig ∈ (ProbComp.eval (cfg.sig.sign sk msg)).support →
      sig.length ≤ sigBound n msg.length)
    (prog : FunctionOracleComp Unit Unit) :
    (ProbOracleComp.runWith
      (fun (req : Unit × List Bool)
           (st : ActConsTranscript wordActCarriers × List (List Bool × List Bool)) =>
        (ProbOracleComp.runWith
          (fun tgt (log : List (List Bool × List Bool)) =>
            (ProbComp.eval (cfg.sig.sign sk tgt)).bind fun σ =>
              PMF.pure (σ, log ++ [(tgt, σ)]))
          (actConsSignHandler (cfg.toTyped n ck) pk (actConsQueryDecoder.decode req.2) st.1)
          st.2).map fun ⟨⟨r, tr'⟩, log'⟩ =>
            (encodeActConsReply (actConsQueryDecoder.decode req.2) r, tr', log'))
      prog (⟨[], [], [], []⟩, [])).map
        (fun ⟨u, tr, log⟩ => (u, tr, (log.map Prod.fst).reverse)) =
    ProbOracleComp.runWith
      (fun (req : Unit × List Bool)
           (st : ActConsTranscript wordActCarriers × List (List Bool)) =>
        (ProbOracleComp.runWith
          (fun r qd => ProbComp.eval (cfg.sig.signingOracle sk r qd))
          (actConsSignHandlerWord cfg sigBound n ck pk req st.1) st.2).map
            fun ⟨⟨r, tr'⟩, qd'⟩ => (r, tr', qd'))
      prog (⟨[], [], [], []⟩, []) := by
  refine ProbOracleComp.runWith_map_state _ _
    (fun st : ActConsTranscript wordActCarriers × List (List Bool × List Bool) =>
      (st.1, (st.2.map Prod.fst).reverse))
    (fun req ⟨tr, log⟩ => ?_) prog (⟨[], [], [], []⟩, [])
  dsimp only [actConsSignHandlerWord, actConsSignHandler]
  cases hq : actConsQueryDecoder.decode req.2 with
  | issue ireq c₀ ctxIss =>
    dsimp only
    split_ifs <;> first
      | (simp only [WordActConfig.toTyped] at *; contradiction)
      | (simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActConsReply]; done)
      | (simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
            WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
            SignatureScheme.signingOracleOn, ↓reduceIte, pmf_norm, PMF.map_bind, PMF.pure_map,
            Prod.map_apply, id_eq, encodeActConsReply, WordActConfig.toTyped,
            List.map_append, List.map_cons, List.map_nil, List.reverse_append,
            List.reverse_singleton, List.singleton_append]
         refine Probability.PMF.bind_congr_on_support _ _ _ fun σ hσ => ?_
         simp only [List.take_of_length_le (hsig _ σ hσ)])
  | spend sreq ctxIss chal =>
    dsimp only
    split_ifs <;> first
      | (simp only [WordActConfig.toTyped, decide_eq_true_eq] at *; contradiction)
      | simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActConsReply]
  | refund rid amount =>
    dsimp only
    rcases tr.pendingRef[rid]? with _ | _ | ⟨ctxIss, refSt⟩
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActConsReply]
    · simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActConsReply]
    · dsimp only
      split_ifs <;> first
        | (simp only [WordActConfig.toTyped] at *; contradiction)
        | (simp only [ProbOracleComp.runWith_pure, PMF.pure_map, encodeActConsReply]; done)
        | (simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
              WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
              SignatureScheme.signingOracleOn, ↓reduceIte, pmf_norm, PMF.map_bind, PMF.pure_map,
              Prod.map_apply, id_eq, encodeActConsReply, WordActConfig.toTyped,
              List.map_append, List.map_cons, List.map_nil, List.reverse_append,
              List.reverse_singleton, List.singleton_append]
           refine Probability.PMF.bind_congr_on_support _ _ _ fun σ hσ => ?_
           simp only [List.take_of_length_le (hsig _ σ hσ)])

private theorem actConsSigForger_eq_find (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (spendExtract : WordActSpendExtractor) (A : WordActConsAdversary) (n : ℕ) (ck pk : List Bool) :
    actConsSigForger (cfg.toTyped n ck) mode (spendExtract.extract n ck) (A.toTyped n ck) pk =
      (do
        let vk? : Option (List Bool) := match mode with | .pub => some pk | .priv => none
        let (_, tr) ← (ProbOracleComp.simulateState (actConsSignHandler (cfg.toTyped n ck) pk)
          (A.toTyped n ck pk vk?)).run ⟨[], [], [], []⟩
        return findActConsSigForgery cfg n ck spendExtract tr) := by
  dsimp only [actConsSigForger]
  congr 1; funext ⟨_, tr⟩
  dsimp only [findActConsSigForgery]
  congr 1; congr 1
  refine congrFun (congrArg List.findSome? ?_) tr.spends
  funext rec
  cases spendExtract.extract n ck rec.stmt rec.proof with
  | none => rfl
  | some w =>
    dsimp only
    split_ifs <;> first
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at *
         simp only [WordActConfig.toTyped] at *
         contradiction)
      | rfl

/-- Exact `PMF` law equality between `cfg.sig.eufCmaGame` on `actConsSigForgerWord` and the
`cfg.com.keyGen n`-averaged typed `eufCmaExperiment` of `actConsSigForger`, whenever `sigBound`
bounds supported signature lengths of `cfg.sig`. -/
theorem eval_eufCmaGame_actConsSigForgerWord_eq (cfg : WordActConfig)
    (sigBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode)
    (spendExtract : WordActSpendExtractor) (A : WordActConsAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    ProbComp.eval (cfg.sig.eufCmaGame
        (actConsSigForgerWord cfg sigBound mode spendExtract A) n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval ((cfg.toTyped n ck).mint.sig.eufCmaExperiment
          (actConsSigForger (cfg.toTyped n ck) mode (spendExtract.extract n ck)
            (A.toTyped n ck))) := by
  simp only [WordSignatureScheme.eufCmaGame, actConsSigForgerWord,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  have hsig : (cfg.toTyped n ck).mint.sig = cfg.sig.toScheme n := rfl
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, hsig,
    WordSignatureScheme.toScheme_keyGen, WordSignatureScheme.toScheme_sign,
    WordSignatureScheme.toScheme_verify,
    show ∀ sk : List Bool, Signer.ofSign cfg.sig.sign sk = fun _ msg => some (cfg.sig.sign sk msg)
      from fun _ => rfl,
    ProbOracleComp.runLogWith_some, ProbOracleComp.runLog, actConsSigForger_eq_find,
    WordActConsAdversary.toTyped, ProbOracleComp.runState_bind, ProbOracleComp.runState_pure,
    ProbOracleComp.runState_simulateState, StateT.run_bind, StateT.run_pure,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_simulate, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only [StateT.run]
  have hsim := runWith_actConsSignHandlerWord_eq cfg ck pk sk (hsigBound (pk, sk) hkeys)
    (A n (encActKeyInput (ck, pk, match mode with | .pub => some pk | .priv => none)))
  rw [← hsim]
  have hstep :
      (fun (req : Unit × List Bool) =>
        ProbOracleComp.runWith
          (fun q st' =>
            (ProbOracleComp.runWith
              (fun tgt l => (ProbComp.eval (cfg.sig.sign sk tgt)).map fun r =>
                (r, l ++ [(tgt, r)]))
              (actConsSignHandler (cfg.toTyped n ck) pk q st'.1) st'.2).map
                fun x => (x.1.1, x.1.2, x.2))
          (encodeActConsReply (actConsQueryDecoder.decode req.2) <$>
            ProbOracleComp.query (actConsQueryDecoder.decode req.2))) =
      (fun (req : Unit × List Bool)
           (st : ActConsTranscript wordActCarriers × List (List Bool × List Bool)) =>
        (ProbOracleComp.runWith
          (fun tgt l => (ProbComp.eval (cfg.sig.sign sk tgt)).bind fun r =>
            PMF.pure (r, l ++ [(tgt, r)]))
          (actConsSignHandler (cfg.toTyped n ck) pk (actConsQueryDecoder.decode req.2) st.1)
          st.2).map fun ⟨⟨r, tr'⟩, log'⟩ =>
            (encodeActConsReply (actConsQueryDecoder.decode req.2) r, tr', log')) := by
    funext req st
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, Function.comp_def,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
  rw [hstep, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, tr, log⟩ _ => ?_
  dsimp only [Function.comp_apply]
  set out := findActConsSigForgery cfg n ck spendExtract tr
  simp only [freshMessage, List.contains_eq_mem, List.mem_reverse]
  cases cfg.sig.verify pk out.1 out.2 <;> by_cases hm : out.1 ∈ log.map Prod.fst <;> simp [hm]

end SigForger

/-! ### 2. Reduction 2: Tag-collision finder (`actConsTagColliderWord`) -/

section TagCollider

/-- Post-processing scan extracting the first colliding `(p₁, p₂)` tag pair from a transcript,
matching `actConsTagCollider`. -/
@[expose] def findActConsTagCollision (cfg : WordActConfig) (n : ℕ) (ck : List Bool)
    (distinct : ActTagPair (List Bool) (List Bool) → ActTagPair (List Bool) (List Bool) → Bool)
    (spendExtract : WordActSpendExtractor) (tr : ActConsTranscript wordActCarriers) :
    Option (ActTagPair (List Bool) (List Bool) × ActTagPair (List Bool) (List Bool)) :=
  let signed := tr.signedPairs cfg.proofFreeIssue
  let spentPairs := tr.spends.filterMap fun rec =>
    match spendExtract.extract n ck rec.stmt rec.proof with
    | some w =>
      if checkActSpendRel (C := wordActCarriers) (cfg.maxCredit n) cfg.proofFreeIssue
          (cfg.deriveNf n) (actBlindComOfWord cfg.com n ck)
          (cfg.tag n ck) (cfg.sig.toScheme n) rec.stmt w then
        some (⟨w.c, ⟨w.isInit, w.x, rec.stmt.ctxIss⟩⟩ : ActTagPair (List Bool) (List Bool))
      else none
    | none => none
  spentPairs.findSome? fun p₂ =>
    (signed.find? fun p₁ =>
      distinct p₁ p₂ && decide (cfg.tag n ck p₁.c p₁.attr = cfg.tag n ck p₂.c p₂.attr)).map
      fun p₁ => (p₁, p₂)

private theorem computableInPolyTime_findActConsTagCollision (cfg : WordActConfig)
    {distinct : ActTagPair (List Bool) (List Bool) → ActTagPair (List Bool) (List Bool) → Bool}
    (hdist : ComputableInPolyTime (fun p : ActTagPair (List Bool) (List Bool) ×
        ActTagPair (List Bool) (List Bool) => distinct p.1 p.2)
      (encProd encActTagPair encActTagPair) encBool)
    (spendExtract : WordActSpendExtractor) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × ActConsTranscript wordActCarriers =>
        findActConsTagCollision cfg p.1 p.2.1 distinct spendExtract p.2.2)
      (encProd encUnary (encProd encBits encActConsTranscript))
      (encSilentOption (encProd encActTagPair encActTagPair)) := by
  let encP := encProd encUnary (encProd encBits encActConsTranscript)
  have hsigned : ComputableInPolyTime
      (fun p : ℕ × List Bool × ActConsTranscript wordActCarriers =>
        p.2.2.signedPairs cfg.proofFreeIssue)
      encP (encList encActTagPair) :=
    (computableInPolyTime_signedPairs cfg.proofFreeIssue).comp (by fun_prop)
  have hspent : ComputableInPolyTime
      (fun p : ℕ × List Bool × ActConsTranscript wordActCarriers =>
        p.2.2.spends.filterMap fun rec =>
          match spendExtract.extract p.1 p.2.1 rec.stmt rec.proof with
          | some w =>
            if checkActSpendRel (C := wordActCarriers) (cfg.maxCredit p.1) cfg.proofFreeIssue
                (cfg.deriveNf p.1) (actBlindComOfWord cfg.com p.1 p.2.1)
                (cfg.tag p.1 p.2.1) (cfg.sig.toScheme p.1) rec.stmt w then
              some (⟨w.c, ⟨w.isInit, w.x, rec.stmt.ctxIss⟩⟩ : ActTagPair (List Bool) (List Bool))
            else none
          | none => none)
      encP (encList encActTagPair) :=
    computableInPolyTime_filterMapWithInput (by fun_prop) (by realize_ppt)
  have hinner : ComputableInPolyTime
      (fun q : (ℕ × List Bool × ActConsTranscript wordActCarriers) ×
          ActTagPair (List Bool) (List Bool) =>
        ((q.1.2.2.signedPairs cfg.proofFreeIssue).find? fun p₁ =>
          distinct p₁ q.2 &&
            decide (cfg.tag q.1.1 q.1.2.1 p₁.c p₁.attr =
              cfg.tag q.1.1 q.1.2.1 q.2.c q.2.attr)).map fun p₁ => (p₁, q.2))
      (encProd encP encActTagPair)
      (encSilentOption (encProd encActTagPair encActTagPair)) := by
    have hfind : ComputableInPolyTime
        (fun q : (ℕ × List Bool × ActConsTranscript wordActCarriers) ×
            ActTagPair (List Bool) (List Bool) =>
          (q.1.2.2.signedPairs cfg.proofFreeIssue).find? fun p₁ =>
            distinct p₁ q.2 &&
              decide (cfg.tag q.1.1 q.1.2.1 p₁.c p₁.attr =
                cfg.tag q.1.1 q.1.2.1 q.2.c q.2.attr))
        (encProd encP encActTagPair) (encSilentOption encActTagPair) :=
      ComputableInPolyTime.findWithInput (hsigned.comp (by fun_prop)) (by
        have hpair : ComputableInPolyTime
            (fun r : ((ℕ × List Bool × ActConsTranscript wordActCarriers) ×
                ActTagPair (List Bool) (List Bool)) ×
                ActTagPair (List Bool) (List Bool) => (r.2, r.1.2))
            (encProd (encProd encP encActTagPair) encActTagPair)
            (encProd encActTagPair encActTagPair) :=
          (ComputableInPolyTime.snd _ _).prod
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        have _ : ComputableInPolyTime
            (fun r : ((ℕ × List Bool × ActConsTranscript wordActCarriers) ×
                ActTagPair (List Bool) (List Bool)) ×
                ActTagPair (List Bool) (List Bool) =>
              distinct r.2 r.1.2)
            (encProd (encProd encP encActTagPair) encActTagPair) encBool :=
          hdist.comp hpair
        realize_ppt)
    exact ComputableInPolyTime.optionMapWithInput hfind (by fun_prop)
  exact computableInPolyTime_findSome?WithInput hspent hinner

/-- Word-level tag-collision finder realizing `actConsTagCollider` against `collisionGameFor`:
runs `runActConsTranscriptWord` at `d.2` (`ck`), searches for a tag collision under `distinct`,
and projects any witness `(p₁, p₂)` through `proj` (returning `([], [])` on `none`). -/
@[expose] def actConsTagColliderWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (distinct : ActTagPair (List Bool) (List Bool) → ActTagPair (List Bool) (List Bool) → Bool)
    (proj : ActTagPair (List Bool) (List Bool) → List Bool)
    (spendExtract : WordActSpendExtractor)
    (A : WordActConsAdversary) : CollisionFinderFor (ℕ × List Bool) :=
  fun n d => do
    let (_, tr) ← runActConsTranscriptWord cfg mode A n d.2
    match findActConsTagCollision cfg n d.2 distinct spendExtract tr with
    | none => return ([], [])
    | some (p₁, p₂) => return (proj p₁, proj p₂)

/-- `actConsTagColliderWord` is uniformly strict PPT whenever `distinct` and `proj` are
polynomial-time and `A` is uniform strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_actConsTagColliderWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {distinct : ActTagPair (List Bool) (List Bool) → ActTagPair (List Bool) (List Bool) → Bool}
    (hdist : ComputableInPolyTime (fun p : ActTagPair (List Bool) (List Bool) ×
        ActTagPair (List Bool) (List Bool) => distinct p.1 p.2)
      (encProd encActTagPair encActTagPair) encBool)
    {proj : ActTagPair (List Bool) (List Bool) → List Bool}
    (hproj : ComputableInPolyTime proj encActTagPair encBits)
    (spendExtract : WordActSpendExtractor)
    {A : WordActConsAdversary} (hA : IsOraclePPT encUnit A) :
    IsPPTOn (encProd encUnary (encProd encUnary encBits)) (encProd encBits encBits)
      (fun p => actConsTagColliderWord cfg mode distinct proj spendExtract A p.1 p.2) := by
  have _ := isPPTOn_runActConsTranscriptWord cfg mode hA
  have _ := computableInPolyTime_findActConsTagCollision cfg hdist spendExtract
  realize_ppt [actConsTagColliderWord]

private theorem actConsTagCollider_eq_find (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (distinct : ActTagPair (List Bool) (List Bool) → ActTagPair (List Bool) (List Bool) → Bool)
    (spendExtract : WordActSpendExtractor) (A : WordActConsAdversary) (n : ℕ) (ck : List Bool) :
    actConsTagCollider (cfg.toTyped n ck) mode distinct (spendExtract.extract n ck)
        (A.toTyped n ck) =
      (do
        let (_, tr) ← runActConsTranscript (cfg.toTyped n ck) mode (A.toTyped n ck)
        return findActConsTagCollision cfg n ck distinct spendExtract tr) := by
  dsimp only [actConsTagCollider]
  congr 1; funext ⟨_, tr⟩
  dsimp only [findActConsTagCollision]
  congr 1
  refine congrArg (List.findSome? _) ?_
  refine congrFun (congrArg List.filterMap ?_) tr.spends
  funext rec
  cases spendExtract.extract n ck rec.stmt rec.proof <;> rfl

/-- Exact `PMF` law equality between `collisionGameFor cfg.com.keyDist (actTagFullHash cfg)
(actTagFullValid cfg)` on `actConsTagColliderWord` and the `cfg.com.keyGen n`-averaged typed
`actTagCollisionExperiment` of `actConsTagCollider` under 4-argument `actTagDistinctFull`. -/
theorem eval_collisionGame_actConsTagColliderWord_full_eq (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (spendExtract : WordActSpendExtractor)
    (A : WordActConsAdversary) (n : ℕ) :
    collisionGameFor cfg.com.keyDist (actTagFullHash cfg) (actTagFullValid cfg)
        (actConsTagColliderWord cfg mode (actTagDistinctFull (C := wordActCarriers))
          encActTagPair spendExtract A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (actTagCollisionExperiment (C := wordActCarriers)
          (cfg.maxCredit n) (cfg.tag n ck) actTagDistinctFull
          (actConsTagCollider (cfg.toTyped n ck) mode actTagDistinctFull
            (spendExtract.extract n ck) (A.toTyped n ck))) := by
  simp only [collisionGameFor, Game.withSetup, Unlinkability.WordOpeningCommitment.keyDist,
    collisionExperiment, actConsTagColliderWord, actTagCollisionExperiment,
    actConsTagCollider_eq_find, eval_runActConsTranscriptWord_eq, PMF.bind_map, Function.comp_def,
    pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, tr⟩ _ => ?_
  dsimp only
  cases findActConsTagCollision cfg n ck
      (actTagDistinctFull (C := wordActCarriers)) spendExtract tr with
  | none =>
    simp only [isCollisionFor_self, pmf_norm]
  | some pp =>
    rcases pp with ⟨p₁, p₂⟩
    have hne : (encActTagPair p₁ != encActTagPair p₂) =
        actTagDistinctFull (C := wordActCarriers) p₁ p₂ := by
      apply Bool.eq_iff_iff.mpr
      simp only [actTagDistinctFull, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact not_congr encActTagPair.injective.eq_iff
    simp only [isCollisionFor, actTagFullValid, actTagFullHash,
      actTagPairDecoder.decode_enc, beq_self_eq_true, Bool.true_and, hne, pmf_norm]
    congr 1
    by_cases h1 : p₁.attr.delta ≤ cfg.maxCredit n <;>
      by_cases h2 : p₂.attr.delta ≤ cfg.maxCredit n <;>
      by_cases hd : actTagDistinctFull (C := wordActCarriers) p₁ p₂ <;>
      simp [h1, h2, hd]

/-- Exact `PMF` law equality between `collisionGameFor cfg.com.keyDist (actTagComDeltaHash cfg)
(actTagComDeltaValid cfg)` on `actConsTagColliderWord` and the `cfg.com.keyGen n`-averaged typed
`actTagCollisionExperiment` of `actConsTagCollider` under 2-argument `actTagDistinctComDelta`,
whenever `cfg.tag` depends only on `(c, attr.delta)`. -/
theorem eval_collisionGame_actConsTagColliderWord_comDelta_eq (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (spendExtract : WordActSpendExtractor)
    (A : WordActConsAdversary) (n : ℕ)
    (htag2 : ∀ ck c attr, cfg.tag n ck c attr = cfg.tag n ck c ⟨false, attr.delta, []⟩) :
    collisionGameFor cfg.com.keyDist (actTagComDeltaHash cfg) (actTagComDeltaValid cfg)
        (actConsTagColliderWord cfg mode (actTagDistinctComDelta (C := wordActCarriers))
          actTagPairToComDeltaWord spendExtract A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (actTagCollisionExperiment (C := wordActCarriers)
          (cfg.maxCredit n) (cfg.tag n ck) actTagDistinctComDelta
          (actConsTagCollider (cfg.toTyped n ck) mode actTagDistinctComDelta
            (spendExtract.extract n ck) (A.toTyped n ck))) := by
  simp only [collisionGameFor, Game.withSetup, Unlinkability.WordOpeningCommitment.keyDist,
    collisionExperiment, actConsTagColliderWord, actTagCollisionExperiment,
    actConsTagCollider_eq_find, eval_runActConsTranscriptWord_eq, PMF.bind_map, Function.comp_def,
    pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, tr⟩ _ => ?_
  dsimp only
  cases findActConsTagCollision cfg n ck
      (actTagDistinctComDelta (C := wordActCarriers)) spendExtract tr with
  | none =>
    simp only [isCollisionFor_self, pmf_norm]
  | some pp =>
    rcases pp with ⟨p₁, p₂⟩
    have hne : (actTagPairToComDeltaWord p₁ != actTagPairToComDeltaWord p₂) =
        actTagDistinctComDelta (C := wordActCarriers) p₁ p₂ := by
      apply Bool.eq_iff_iff.mpr
      simp only [actTagPairToComDeltaWord, actTagDistinctComDelta, bne_iff_ne, ne_eq,
        decide_eq_true_eq, encActTagComDelta.injective.eq_iff, Prod.mk.injEq, not_and_or]
    simp only [isCollisionFor, hne, pmf_norm]
    simp only [actTagComDeltaValid, actTagComDeltaHash,
      actTagPairToComDeltaWord, actTagComDeltaDecoder.decode_enc,
      beq_self_eq_true, Bool.true_and, ← htag2 ck p₁.c p₁.attr, ← htag2 ck p₂.c p₂.attr]
    congr 1
    by_cases h1 : p₁.attr.delta ≤ cfg.maxCredit n <;>
      by_cases h2 : p₂.attr.delta ≤ cfg.maxCredit n <;>
      by_cases hd : actTagDistinctComDelta (C := wordActCarriers) p₁ p₂ <;>
      simp [h1, h2, hd]

end TagCollider

/-! ### 3. Reduction 3: Commitment-binding adversary (`actConsComBinderWord`) -/

section ComBinder

/-- Collect all valid extracted spend openings and (when `issExtract? = some ie`) issuance openings
from a transcript and search for a binding collision, matching `actConsComBinder`. -/
@[expose] def findActConsComCollision (cfg : WordActConfig) (n : ℕ) (ck : List Bool)
    (issExtract? : Option WordActIssueExtractor)
    (spendExtract : WordActSpendExtractor)
    (tr : ActConsTranscript wordActCarriers) :
    Option (Commitment.BindingCollision
      (ActComMsg (List Bool) (List Bool)) (List Bool) (List Bool)) :=
  let spendOpens : List (OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool)) :=
    tr.spends.flatMap fun rec =>
      match spendExtract.extract n ck rec.stmt rec.proof with
      | some w =>
        if checkActSpendRel (C := wordActCarriers) (cfg.maxCredit n) cfg.proofFreeIssue
            (cfg.deriveNf n) (actBlindComOfWord cfg.com n ck)
            (cfg.tag n ck) (cfg.sig.toScheme n) rec.stmt w then
          [⟨⟨w.nfSec, rec.stmt.ctxIss, w.t⟩, w.r⟩,
           ⟨⟨w.nfSecNext, rec.stmt.ctxIss, w.tNext⟩, w.rNext⟩]
        else []
      | none => []
  let issOpens : List (OpenedMsg (ActComMsg (List Bool) (List Bool)) (List Bool)) :=
    match issExtract? with
    | none => []
    | some ie => tr.issues.filterMap fun rec =>
        (ie.extract n ck ⟨rec.ctxIss, rec.amount, rec.c⟩ rec.proof).map fun iw =>
          ⟨⟨iw.nfSec, rec.ctxIss, rec.amount⟩, iw.r⟩
  findBindingCollision (actBlindComOfWord cfg.com n ck).eval (issOpens ++ spendOpens)

private theorem computableInPolyTime_findActConsComCollision (cfg : WordActConfig)
    (issExtract? : Option WordActIssueExtractor)
    (spendExtract : WordActSpendExtractor) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × ActConsTranscript wordActCarriers =>
        findActConsComCollision cfg p.1 p.2.1 issExtract? spendExtract p.2.2)
      (encProd encUnary (encProd encBits encActConsTranscript))
      (encSilentOption encActBindingCollision) := by
  let encP := encProd encUnary (encProd encBits encActConsTranscript)
  have hspend : ComputableInPolyTime
      (fun p : ℕ × List Bool × ActConsTranscript wordActCarriers =>
        p.2.2.spends.flatMap fun rec =>
          match spendExtract.extract p.1 p.2.1 rec.stmt rec.proof with
          | some w =>
            if checkActSpendRel (C := wordActCarriers) (cfg.maxCredit p.1) cfg.proofFreeIssue
                (cfg.deriveNf p.1) (actBlindComOfWord cfg.com p.1 p.2.1)
                (cfg.tag p.1 p.2.1) (cfg.sig.toScheme p.1) rec.stmt w then
              [⟨⟨w.nfSec, rec.stmt.ctxIss, w.t⟩, w.r⟩,
               ⟨⟨w.nfSecNext, rec.stmt.ctxIss, w.tNext⟩, w.rNext⟩]
            else []
          | none => [])
      encP (encList encActOpenedMsg) :=
    ComputableInPolyTime.flatMapWithInput (by fun_prop) (by realize_ppt)
  have hiss : ComputableInPolyTime
      (fun p : ℕ × List Bool × ActConsTranscript wordActCarriers =>
        match issExtract? with
        | none => []
        | some ie => p.2.2.issues.filterMap fun rec =>
            (ie.extract p.1 p.2.1 ⟨rec.ctxIss, rec.amount, rec.c⟩ rec.proof).map fun iw =>
              ⟨⟨iw.nfSec, rec.ctxIss, rec.amount⟩, iw.r⟩)
      encP (encList encActOpenedMsg) := by
    cases issExtract? with
    | none => exact ComputableInPolyTime.const []
    | some ie =>
      exact computableInPolyTime_filterMapWithInput (by fun_prop) (by realize_ppt)
  have hcol := computableInPolyTime_findActBindingCollision cfg.com
  exact hcol.comp ((ComputableInPolyTime.fst _ _).prod
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
      (ComputableInPolyTime.listAppend' hiss hspend)))

/-- Word-level commitment-binding adversary realizing `actConsComBinder` against
`cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist`. Extracts `ck` via `dropDelimited`,
executes `runActConsTranscriptWord`, searches extracted openings via `findActConsComCollision`,
and returns encoded `(c, (encActComMsg m₀, r₀), (encActComMsg m₁, r₁))`. -/
@[expose] def actConsComBinderWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyCtx : ℕ → List Bool)
    (issExtract? : Option WordActIssueExtractor)
    (spendExtract : WordActSpendExtractor)
    (A : WordActConsAdversary) (n : ℕ) (ckWord : List Bool) :
    ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) := do
  let ck := dropDelimited ckWord
  let (_, tr) ← runActConsTranscriptWord cfg mode A n ck
  match findActConsComCollision cfg n ck issExtract? spendExtract tr with
  | some col =>
    return (col.commitment, (encActComMsg col.msg₀, col.opening₀),
      (encActComMsg col.msg₁, col.opening₁))
  | none =>
    let nf₀ ← cfg.nfSecretGen n
    let r₀ ← cfg.com.openSample n
    let m₀ := encActComMsg ⟨nf₀, dummyCtx n, 0⟩
    return (cfg.com.eval n ck m₀ r₀, (m₀, r₀), (m₀, r₀))

/-- `actConsComBinderWord` is uniformly strict PPT (matching `CommitmentScheme.Binding`) whenever
`dummyCtx` is unary polynomial-time and `A` is uniform strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_actConsComBinderWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {dummyCtx : ℕ → List Bool} (hdummy : ComputableInPolyTime dummyCtx encUnary encBits)
    (issExtract? : Option WordActIssueExtractor)
    (spendExtract : WordActSpendExtractor)
    {A : WordActConsAdversary} (hA : IsOraclePPT encUnit A) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input =>
        actConsComBinderWord cfg mode dummyCtx issExtract? spendExtract A input.1 input.2) := by
  have _ := isPPTOn_runActConsTranscriptWord cfg mode hA
  have _ := computableInPolyTime_findActConsComCollision cfg issExtract? spendExtract
  have _ := cfg.nfSecretGen_ppt
  have _ := cfg.com.openSample_ppt
  realize_ppt [actConsComBinderWord]

private theorem actConsComBinder_eq_find (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyCtx : ℕ → List Bool) (issExtract? : Option WordActIssueExtractor)
    (spendExtract : WordActSpendExtractor) (A : WordActConsAdversary) (n : ℕ) (ck : List Bool) :
    actConsComBinder (cfg.toTyped n ck) mode (dummyCtx n)
        (issExtract?.map fun ie => ie.extract n ck) (spendExtract.extract n ck)
        (A.toTyped n ck) () =
      (do
        let (_, tr) ← runActConsTranscript (cfg.toTyped n ck) mode (A.toTyped n ck)
        match findActConsComCollision cfg n ck issExtract? spendExtract tr with
        | some col => return col
        | none => do
          let nf₀ ← cfg.nfSecretGen n
          let r₀ ← cfg.com.openSample n
          let m₀ : ActComMsg (List Bool) (List Bool) := ⟨nf₀, dummyCtx n, 0⟩
          let c₀ := (actBlindComOfWord cfg.com n ck).eval m₀ r₀
          return ⟨c₀, m₀, r₀, m₀, r₀⟩) := by
  dsimp only [actConsComBinder]
  congr 1; funext ⟨_, tr⟩
  dsimp only
  generalize hcolL : findBindingCollision (cfg.toTyped n ck).mint.com.eval _ = resL
  have hcolEq : resL = findActConsComCollision cfg n ck issExtract? spendExtract tr := by
    rw [← hcolL]
    dsimp only [findActConsComCollision]
    congr 1
    refine congrArg₂ List.append ?_ ?_
    · cases issExtract? <;> rfl
    · refine congrFun (congrArg List.flatMap ?_) tr.spends
      funext rec
      cases spendExtract.extract n ck rec.stmt rec.proof <;> rfl
  rw [hcolEq]
  cases findActConsComCollision cfg n ck issExtract? spendExtract tr <;> rfl

/-- Exact `PMF` law equality between `cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist` on
`actConsComBinderWord` and the `cfg.com.keyGen n`-averaged typed `bindingExperiment` of
`actConsComBinder` (covering both proof-free `issExtract? = none` and proof-bearing
`issExtract? = some ie`). -/
theorem eval_bindingGame_actConsComBinderWord_eq (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (dummyCtx : ℕ → List Bool)
    (issExtract? : Option WordActIssueExtractor)
    (spendExtract : WordActSpendExtractor)
    (A : WordActConsAdversary) (n : ℕ) :
    cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
        (actConsComBinderWord cfg mode dummyCtx issExtract? spendExtract A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.bindingExperiment
          (actConsComBinder (cfg.toTyped n ck) mode (dummyCtx n)
            (issExtract?.map fun ie => ie.extract n ck) (spendExtract.extract n ck)
            (A.toTyped n ck))) := by
  simp only [CommitmentScheme.bindingGame, CommitmentScheme.isBindingCollision,
    Unlinkability.WordOpeningCommitment.keyDist,
    Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    actConsComBinderWord, Commitment.Scheme.bindingExperiment, Commitment.Scheme.isBindingCollision,
    BlindCom.toCommitmentScheme, eval_runActConsTranscriptWord_eq,
    dropDelimited_encProd_encBits, PMF.bind_map, Function.comp_def, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  rw [actConsComBinder_eq_find]
  simp only [pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, tr⟩ _ => ?_
  dsimp only
  cases findActConsComCollision cfg n ck issExtract? spendExtract tr with
  | some col =>
    simp only [pmf_norm]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, encActComMsg.injective.eq_iff]
    simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord]
  | none =>
    simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord, ne_eq,
      not_true_eq_false, decide_false, Bool.false_and, pmf_norm, PMF.bind_const]

end ComBinder

/-! ### 4. Reductions 4 & 5: Spend and issuance extraction adversaries -/

section ExtractionAdversaries

/-- Word-level spend extraction adversary realizing `actConsSpendExtractAdv`: runs
`runActConsTranscriptWord` and returns all accepted `(stmt, proof)` spend pairs. -/
@[expose] def actConsSpendExtractAdvWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (A : WordActConsAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (List (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
      List Bool)) := do
  let (_, tr) ← runActConsTranscriptWord cfg mode A n ck
  return tr.spends.map fun r => (r.stmt, r.proof)

/-- Framed encoding of a list of accepted `(ActSpendStmt, proof)` spend records. -/
abbrev encActSpendProofList :
    List (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
      List Bool) ↪ List Bool :=
  encList (encProd encActSpendStmt encBits)

/-- `actConsSpendExtractAdvWord` is uniformly strict PPT whenever `A` is uniform strict oracle PPT.
-/
@[program_certificate]
theorem isPPT_actConsSpendExtractAdvWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {A : WordActConsAdversary} (hA : IsOraclePPT encUnit A) :
    IsPPT encActSpendProofList (actConsSpendExtractAdvWord cfg mode A) := by
  have _ := isPPTOn_runActConsTranscriptWord cfg mode hA
  have _ : ComputableInPolyTime
      (fun p : List Bool × ActConsTranscript wordActCarriers =>
        p.2.spends.map fun r => (r.stmt, r.proof))
      (encProd encBits encActConsTranscript) (encList (encProd encActSpendStmt encBits)) :=
    ComputableInPolyTime.mapWith (encP := encBool) (encA := encActSpendRecord)
      (encB := encProd encActSpendStmt encBits)
      (f := fun p : Bool × ActSpendRecord wordActCarriers => (p.2.stmt, p.2.proof))
      (by realize_ppt) (ComputableInPolyTime.const true) (by fun_prop)
  realize_ppt [actConsSpendExtractAdvWord]

/-- Exact `PMF` law equality between `multiExtractFailWordGame` on `actConsSpendExtractAdvWord` and
the `cfg.com.keyGen n`-averaged typed `multiExtractFailExperiment` of `actConsSpendExtractAdv`. -/
theorem eval_multiExtractFailWordGame_actConsSpendExtractAdvWord_eq (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (spendExtract : WordActSpendExtractor)
    (A : WordActConsAdversary) (n : ℕ) :
    multiExtractFailWordGame cfg.com.keyGen (fun n ck => (cfg.toTyped n ck).spendSys)
        spendExtract.extract (actConsSpendExtractAdvWord cfg mode A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (multiExtractFailExperiment (cfg.toTyped n ck).spendSys
          (spendExtract.extract n ck)
          (actConsSpendExtractAdv (cfg.toTyped n ck) mode (A.toTyped n ck))) := by
  simp only [multiExtractFailWordGame, multiExtractFailExperiment, actConsSpendExtractAdvWord,
    actConsSpendExtractAdv, eval_runActConsTranscriptWord_eq, pmf_norm]

/-- Word-level issuance extraction adversary realizing `actConsIssueExtractAdv`: runs
`runActConsTranscriptWord` and returns all accepted `(issueStmt, issueProof)` pairs. -/
@[expose] def actConsIssueExtractAdvWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (A : WordActConsAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (List (ActIssueStmt (List Bool) (List Bool) × List Bool)) := do
  let (_, tr) ← runActConsTranscriptWord cfg mode A n ck
  return tr.issues.map fun r => (⟨r.ctxIss, r.amount, r.c⟩, r.proof)

/-- `actConsIssueExtractAdvWord` is uniformly strict PPT whenever `A` is uniform strict oracle PPT.
-/
@[program_certificate]
theorem isPPT_actConsIssueExtractAdvWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {A : WordActConsAdversary} (hA : IsOraclePPT encUnit A) :
    IsPPT (encList (encProd encActIssueStmt encBits)) (actConsIssueExtractAdvWord cfg mode A) := by
  have _ := isPPTOn_runActConsTranscriptWord cfg mode hA
  have _ : ComputableInPolyTime
      (fun p : List Bool × ActConsTranscript wordActCarriers =>
        p.2.issues.map fun r => ((⟨r.ctxIss, r.amount, r.c⟩ :
          ActIssueStmt (List Bool) (List Bool)), r.proof))
      (encProd encBits encActConsTranscript) (encList (encProd encActIssueStmt encBits)) :=
    ComputableInPolyTime.mapWith (encP := encBool) (encA := encActIssueRecord)
      (encB := encProd encActIssueStmt encBits)
      (f := fun p : Bool × ActIssueRecord wordActCarriers =>
        (⟨p.2.ctxIss, p.2.amount, p.2.c⟩, p.2.proof))
      (by realize_ppt) (ComputableInPolyTime.const true) (by fun_prop)
  realize_ppt [actConsIssueExtractAdvWord]

/-- Exact `PMF` law equality between `multiExtractFailWordGame` on `actConsIssueExtractAdvWord` and
the `cfg.com.keyGen n`-averaged typed `multiExtractFailExperiment` of `actConsIssueExtractAdv`. -/
theorem eval_multiExtractFailWordGame_actConsIssueExtractAdvWord_eq (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (issExtract : WordActIssueExtractor)
    (A : WordActConsAdversary) (n : ℕ) :
    multiExtractFailWordGame cfg.com.keyGen (fun n ck => (cfg.toTyped n ck).mint.issueProof)
        issExtract.extract (actConsIssueExtractAdvWord cfg mode A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (multiExtractFailExperiment (cfg.toTyped n ck).mint.issueProof
          (issExtract.extract n ck)
          (actConsIssueExtractAdv (cfg.toTyped n ck) mode (A.toTyped n ck))) := by
  simp only [multiExtractFailWordGame, multiExtractFailExperiment, actConsIssueExtractAdvWord,
    actConsIssueExtractAdv, eval_runActConsTranscriptWord_eq, pmf_norm]

end ExtractionAdversaries

/-! ### 5. Concrete word-level bounds and asymptotic credit-conservation headlines -/

section Headlines

private lemma succProb_bind_le_add4 {α : Type} (μ : PMF α)
    (g g₁ g₂ g₃ g₄ : α → Game)
    (h : ∀ a ∈ μ.support,
      Game.succProbability (g a) ≤
        Game.succProbability (g₁ a) + Game.succProbability (g₂ a) +
        Game.succProbability (g₃ a) + Game.succProbability (g₄ a)) :
    Game.succProbability (μ.bind g) ≤
      Game.succProbability (μ.bind g₁) + Game.succProbability (μ.bind g₂) +
      Game.succProbability (μ.bind g₃) + Game.succProbability (μ.bind g₄) := by
  have htsum : (μ.bind g) true ≤
      (μ.bind g₁) true + (μ.bind g₂) true + (μ.bind g₃) true + (μ.bind g₄) true := by
    simp only [PMF.bind_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine Summable.tsum_le_tsum (fun a => ?_) CompleteLattice.summable CompleteLattice.summable
    by_cases ha : μ a = 0
    · simp [ha]
    · have hle := ENNReal.coe_le_coe.mpr (h a ha)
      simp only [Game.succProbability, ENNReal.coe_add,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hle
      simpa only [mul_add] using mul_le_mul_right hle (μ a)
  have hfin : (μ.bind g₁) true + (μ.bind g₂) true + (μ.bind g₃) true + (μ.bind g₄) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩, PMF.apply_ne_top _ _⟩, PMF.apply_ne_top _ _⟩
  simpa only [Game.succProbability,
    ENNReal.toNNReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩, PMF.apply_ne_top _ _⟩)
      (PMF.apply_ne_top _ _),
    ENNReal.toNNReal_add (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      (PMF.apply_ne_top _ _),
    ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] using
    ENNReal.toNNReal_mono hfin htsum

private lemma succProb_bind_le_add5 {α : Type} (μ : PMF α)
    (g g₁ g₂ g₃ g₄ g₅ : α → Game)
    (h : ∀ a ∈ μ.support,
      Game.succProbability (g a) ≤
        Game.succProbability (g₁ a) + Game.succProbability (g₂ a) +
        Game.succProbability (g₃ a) + Game.succProbability (g₄ a) +
        Game.succProbability (g₅ a)) :
    Game.succProbability (μ.bind g) ≤
      Game.succProbability (μ.bind g₁) + Game.succProbability (μ.bind g₂) +
      Game.succProbability (μ.bind g₃) + Game.succProbability (μ.bind g₄) +
      Game.succProbability (μ.bind g₅) := by
  have htsum : (μ.bind g) true ≤
      (μ.bind g₁) true + (μ.bind g₂) true + (μ.bind g₃) true +
      (μ.bind g₄) true + (μ.bind g₅) true := by
    simp only [PMF.bind_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine Summable.tsum_le_tsum (fun a => ?_) CompleteLattice.summable CompleteLattice.summable
    by_cases ha : μ a = 0
    · simp [ha]
    · have hle := ENNReal.coe_le_coe.mpr (h a ha)
      simp only [Game.succProbability, ENNReal.coe_add,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hle
      simpa only [mul_add] using mul_le_mul_right hle (μ a)
  have hfin12 : (μ.bind g₁) true + (μ.bind g₂) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩
  have hfin123 : (μ.bind g₁) true + (μ.bind g₂) true + (μ.bind g₃) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin12, PMF.apply_ne_top _ _⟩
  have hfin1234 :
      (μ.bind g₁) true + (μ.bind g₂) true + (μ.bind g₃) true + (μ.bind g₄) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin123, PMF.apply_ne_top _ _⟩
  have hfin :
      (μ.bind g₁) true + (μ.bind g₂) true + (μ.bind g₃) true +
        (μ.bind g₄) true + (μ.bind g₅) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin1234, PMF.apply_ne_top _ _⟩
  simpa only [Game.succProbability,
    ENNReal.toNNReal_add hfin1234 (PMF.apply_ne_top _ _),
    ENNReal.toNNReal_add hfin123 (PMF.apply_ne_top _ _),
    ENNReal.toNNReal_add hfin12 (PMF.apply_ne_top _ _),
    ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] using
    ENNReal.toNNReal_mono hfin htsum

/-- Concrete word-level `ACT-CONS` credit-conservation bound in proof-free tagged issuance mode
(`cfg.proofFreeIssue = true`), bounding `actConsWordGame` by the four word-level reduction games. -/
theorem actConsWordGame_succProbability_le (cfg : WordActConfig) (hPF : cfg.proofFreeIssue = true)
    (sigBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode) (dummyCtx : ℕ → List Bool)
    (spendExtract : WordActSpendExtractor) (A : WordActConsAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    Game.succProbability (ProbComp.eval (actConsWordGame cfg mode A n)) ≤
      Game.succProbability
        (ProbComp.eval (cfg.sig.eufCmaGame
          (actConsSigForgerWord cfg sigBound mode spendExtract A) n)) +
      Game.succProbability
        (collisionGameFor cfg.com.keyDist (actTagFullHash cfg) (actTagFullValid cfg)
          (actConsTagColliderWord cfg mode (actTagDistinctFull (C := wordActCarriers))
            encActTagPair spendExtract A) n) +
      Game.succProbability
        (cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
          (actConsComBinderWord cfg mode dummyCtx none spendExtract A) n) +
      Game.succProbability
        (multiExtractFailWordGame cfg.com.keyGen (fun m ck => (cfg.toTyped m ck).spendSys)
          spendExtract.extract (actConsSpendExtractAdvWord cfg mode A) n) := by
  rw [actConsWordGame, ProbComp.eval_bind,
    eval_eufCmaGame_actConsSigForgerWord_eq cfg sigBound mode spendExtract A n hsigBound,
    eval_collisionGame_actConsTagColliderWord_full_eq cfg mode spendExtract A n,
    eval_bindingGame_actConsComBinderWord_eq cfg mode dummyCtx none spendExtract A n,
    eval_multiExtractFailWordGame_actConsSpendExtractAdvWord_eq cfg mode spendExtract A n]
  exact succProb_bind_le_add4 (ProbComp.eval (cfg.com.keyGen n)) _ _ _ _ _ fun ck _ =>
    commitProveACT_consExperiment_succProbability_le (cfg.toTyped n ck) hPF mode (dummyCtx n)
      (spendExtract.extract n ck) (A.toTyped n ck)

/-- Asymptotic word-level `ACT-CONS` credit conservation in proof-free tagged issuance mode
(`cfg.proofFreeIssue = true`) from `cfg.sig.EUFCMA`, 4-argument tag collision resistance
(`CollisionResistantForOn`), commitment binding (`CommitmentScheme.Binding`), and multi-proof
straight-line spend extraction soundness. -/
theorem negligible_actConsWordGame_of_assumptions (cfg : WordActConfig)
    (hPF : cfg.proofFreeIssue = true) (mode : ACT.VerifiabilityMode)
    (hEUF : cfg.sig.EUFCMA)
    (hTagCR : CollisionResistantForOn (encProd encUnary encBits) cfg.com.keyDist
      (actTagFullHash cfg) (actTagFullValid cfg))
    (hBind : cfg.com.toCommitmentScheme.Binding cfg.com.keyDist)
    (spendExtract : WordActSpendExtractor)
    (hSpendExt : Game.Indistinguishable
      (fun B n => multiExtractFailWordGame cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract B n)
      (fun _ _ => PMF.pure false)
      (IsPPT encActSpendProofList))
    {dummyCtx : ℕ → List Bool} (hdummy : ComputableInPolyTime dummyCtx encUnary encBits)
    (A : WordActConsAdversary) (hA : IsOraclePPT encUnit A) :
    Negligible fun n => Game.succProbability (ProbComp.eval (actConsWordGame cfg mode A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := cfg.sig.toSignatureScheme.exists_sign_length_bound
  have hSig := hEUF.negligible
    (actConsSigForgerWord cfg sigBound mode spendExtract A)
    (isOraclePPT_actConsSigForgerWord cfg hsigPoly mode spendExtract hA)
  have hTag := hTagCR.negligible
    (actConsTagColliderWord cfg mode (actTagDistinctFull (C := wordActCarriers))
      encActTagPair spendExtract A)
    (isPPTOn_actConsTagColliderWord cfg mode computableInPolyTime_actTagDistinctFull
      (ComputableInPolyTime.of_eq (f := encActTagPair) (encIn := encActTagPair)
        (encOut := encBits) fun _ => rfl)
      spendExtract hA)
  have hCom := hBind
    (actConsComBinderWord cfg mode dummyCtx none spendExtract A)
    (isPPTOn_actConsComBinderWord cfg mode hdummy none spendExtract hA)
  have hSp := Game.Indistinguishable.negligible_succProbability hSpendExt
    (actConsSpendExtractAdvWord cfg mode A)
    (isPPT_actConsSpendExtractAdvWord cfg mode hA)
  have hle : ∀ n,
      (Game.succProbability (ProbComp.eval (actConsWordGame cfg mode A n)) : ℝ) ≤
        (Game.succProbability (ProbComp.eval (cfg.sig.eufCmaGame
          (actConsSigForgerWord cfg sigBound mode spendExtract A) n)) : ℝ) +
        (Game.succProbability (collisionGameFor cfg.com.keyDist
          (actTagFullHash cfg) (actTagFullValid cfg)
          (actConsTagColliderWord cfg mode (actTagDistinctFull (C := wordActCarriers))
            encActTagPair spendExtract A) n) : ℝ) +
        (Game.succProbability (cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
          (actConsComBinderWord cfg mode dummyCtx none spendExtract A) n) : ℝ) +
        (Game.succProbability (multiExtractFailWordGame cfg.com.keyGen
          (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract
          (actConsSpendExtractAdvWord cfg mode A) n) : ℝ) := fun n => by
    exact_mod_cast actConsWordGame_succProbability_le cfg hPF sigBound mode dummyCtx
      spendExtract A n (hsigLen n)
  negligible using hle

/-- Concrete word-level `ACT-CONS` credit-conservation bound in proof-bearing issuance mode
(`cfg.proofFreeIssue = false`), bounding `actConsWordGame` by all five word-level reduction games
when `cfg.tag` depends only on `(c, attr.delta)`. -/
theorem actConsWordGame_proofBearing_succProbability_le (cfg : WordActConfig)
    (hPB : cfg.proofFreeIssue = false)
    (sigBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode) (dummyCtx : ℕ → List Bool)
    (issExtract : WordActIssueExtractor) (spendExtract : WordActSpendExtractor)
    (A : WordActConsAdversary) (n : ℕ)
    (htag2 : ∀ ck c attr, cfg.tag n ck c attr = cfg.tag n ck c ⟨false, attr.delta, []⟩)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    Game.succProbability (ProbComp.eval (actConsWordGame cfg mode A n)) ≤
      Game.succProbability
        (ProbComp.eval (cfg.sig.eufCmaGame
          (actConsSigForgerWord cfg sigBound mode spendExtract A) n)) +
      Game.succProbability
        (collisionGameFor cfg.com.keyDist (actTagComDeltaHash cfg) (actTagComDeltaValid cfg)
          (actConsTagColliderWord cfg mode (actTagDistinctComDelta (C := wordActCarriers))
            actTagPairToComDeltaWord spendExtract A) n) +
      Game.succProbability
        (cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
          (actConsComBinderWord cfg mode dummyCtx (some issExtract) spendExtract A) n) +
      Game.succProbability
        (multiExtractFailWordGame cfg.com.keyGen (fun m ck => (cfg.toTyped m ck).mint.issueProof)
          issExtract.extract (actConsIssueExtractAdvWord cfg mode A) n) +
      Game.succProbability
        (multiExtractFailWordGame cfg.com.keyGen (fun m ck => (cfg.toTyped m ck).spendSys)
          spendExtract.extract (actConsSpendExtractAdvWord cfg mode A) n) := by
  rw [actConsWordGame, ProbComp.eval_bind,
    eval_eufCmaGame_actConsSigForgerWord_eq cfg sigBound mode spendExtract A n hsigBound,
    eval_collisionGame_actConsTagColliderWord_comDelta_eq cfg mode spendExtract A n htag2,
    eval_bindingGame_actConsComBinderWord_eq cfg mode dummyCtx (some issExtract) spendExtract A n,
    eval_multiExtractFailWordGame_actConsIssueExtractAdvWord_eq cfg mode issExtract A n,
    eval_multiExtractFailWordGame_actConsSpendExtractAdvWord_eq cfg mode spendExtract A n]
  exact succProb_bind_le_add5 (ProbComp.eval (cfg.com.keyGen n)) _ _ _ _ _ _ fun ck _ =>
    commitProveACT_consExperiment_proofBearing_succProbability_le (cfg.toTyped n ck) hPB mode
      (dummyCtx n) (issExtract.extract n ck) (spendExtract.extract n ck) (A.toTyped n ck)

/-- Asymptotic word-level `ACT-CONS` credit conservation in proof-bearing issuance mode
(`cfg.proofFreeIssue = false`) from `cfg.sig.EUFCMA`, 2-argument `(c, delta)` tag collision
resistance (`CollisionResistantForOn`), commitment binding (`CommitmentScheme.Binding`), and
multi-proof straight-line issuance and spend extraction soundness. -/
theorem negligible_actConsWordGame_proofBearing_of_assumptions (cfg : WordActConfig)
    (hPB : cfg.proofFreeIssue = false) (mode : ACT.VerifiabilityMode)
    (htag2 : ∀ n ck c attr, cfg.tag n ck c attr = cfg.tag n ck c ⟨false, attr.delta, []⟩)
    (hEUF : cfg.sig.EUFCMA)
    (hTagCR : CollisionResistantForOn (encProd encUnary encBits) cfg.com.keyDist
      (actTagComDeltaHash cfg) (actTagComDeltaValid cfg))
    (hBind : cfg.com.toCommitmentScheme.Binding cfg.com.keyDist)
    (issExtract : WordActIssueExtractor) (spendExtract : WordActSpendExtractor)
    (hIssExt : Game.Indistinguishable
      (fun B n => multiExtractFailWordGame cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).mint.issueProof) issExtract.extract B n)
      (fun _ _ => PMF.pure false)
      (IsPPT (encList (encProd encActIssueStmt encBits))))
    (hSpendExt : Game.Indistinguishable
      (fun B n => multiExtractFailWordGame cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract B n)
      (fun _ _ => PMF.pure false)
      (IsPPT encActSpendProofList))
    {dummyCtx : ℕ → List Bool} (hdummy : ComputableInPolyTime dummyCtx encUnary encBits)
    (A : WordActConsAdversary) (hA : IsOraclePPT encUnit A) :
    Negligible fun n => Game.succProbability (ProbComp.eval (actConsWordGame cfg mode A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := cfg.sig.toSignatureScheme.exists_sign_length_bound
  have hSig := hEUF.negligible
    (actConsSigForgerWord cfg sigBound mode spendExtract A)
    (isOraclePPT_actConsSigForgerWord cfg hsigPoly mode spendExtract hA)
  have hTag := hTagCR.negligible
    (actConsTagColliderWord cfg mode (actTagDistinctComDelta (C := wordActCarriers))
      actTagPairToComDeltaWord spendExtract A)
    (isPPTOn_actConsTagColliderWord cfg mode computableInPolyTime_actTagDistinctComDelta
      computableInPolyTime_actTagPairToComDeltaWord spendExtract hA)
  have hCom := hBind
    (actConsComBinderWord cfg mode dummyCtx (some issExtract) spendExtract A)
    (isPPTOn_actConsComBinderWord cfg mode hdummy (some issExtract) spendExtract hA)
  have hIss := Game.Indistinguishable.negligible_succProbability hIssExt
    (actConsIssueExtractAdvWord cfg mode A)
    (isPPT_actConsIssueExtractAdvWord cfg mode hA)
  have hSp := Game.Indistinguishable.negligible_succProbability hSpendExt
    (actConsSpendExtractAdvWord cfg mode A)
    (isPPT_actConsSpendExtractAdvWord cfg mode hA)
  have hle : ∀ n,
      (Game.succProbability (ProbComp.eval (actConsWordGame cfg mode A n)) : ℝ) ≤
        (Game.succProbability (ProbComp.eval (cfg.sig.eufCmaGame
          (actConsSigForgerWord cfg sigBound mode spendExtract A) n)) : ℝ) +
        (Game.succProbability (collisionGameFor cfg.com.keyDist
          (actTagComDeltaHash cfg) (actTagComDeltaValid cfg)
          (actConsTagColliderWord cfg mode (actTagDistinctComDelta (C := wordActCarriers))
            actTagPairToComDeltaWord spendExtract A) n) : ℝ) +
        (Game.succProbability (cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
          (actConsComBinderWord cfg mode dummyCtx (some issExtract) spendExtract A) n) : ℝ) +
        (Game.succProbability (multiExtractFailWordGame cfg.com.keyGen
          (fun m ck => (cfg.toTyped m ck).mint.issueProof) issExtract.extract
          (actConsIssueExtractAdvWord cfg mode A) n) : ℝ) +
        (Game.succProbability (multiExtractFailWordGame cfg.com.keyGen
          (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract
          (actConsSpendExtractAdvWord cfg mode A) n) : ℝ) := fun n => by
    exact_mod_cast actConsWordGame_proofBearing_succProbability_le cfg hPB sigBound mode dummyCtx
      issExtract spendExtract A n (htag2 n) (hsigLen n)
  negligible using hle

end Headlines

end Cslib.Crypto.AnonymousToken.MintPresent
