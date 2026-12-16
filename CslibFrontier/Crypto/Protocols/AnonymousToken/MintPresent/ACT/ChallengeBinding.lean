/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Inversion
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBinding.Hops
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Spend Challenge Binding and Raw-Nullifier Separation for Generic Commit-and-Prove ACT

Establishes the first two parts of the spend challenge-binding dichotomy for
`Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT` against the unmodified
`Cslib.Crypto.AnonymousToken.ACT.chalBindExperiment` (in both `.pub` and `.priv` verifiability
modes and in both proof-free and proof-bearing issuance modes):

* **Unconditional probability-1 separation for right-invertible `deriveNf`:** whenever
  `cfg.deriveNf` admits a right inverse `inv` (in particular `deriveNf = id` for raw client-chosen
  nullifiers), the explicit 3-query adversary `colludingReissueChalBindAdv` wins unmodified
  `ACT.chalBindExperiment` with probability `1`.
* **Positive reduction for one-way `deriveNf`:** for any `Q`-query adversary `A`, winning
  unmodified `ACT.chalBindExperiment` reduces concretely to multi-instance secret-opening
  zero-knowledge (`secretOpeningZKAdvantage`), `Q`-slot adaptive commitment hiding
  (`Commitment.slotHidingReduction`), fresh-statement simulation-extractability failure
  (`simExtractFailExperiment`), and `Q` times one-way inversion of `cfg.deriveNf`
  (`Cslib.Crypto.inversionExperiment`).

## Scope

All security bounds in this module are **original concrete, finite-query reduction lemmas**
(`Adv(A) ≤ ∑ Adv(B_A)`) over `ProbComp` and `ProbOracleComp` with explicit reduction programs and
explicit `IsQueryBounded` query bounds. They are **not** asymptotic PPT security theorems (no
Turing-machine runtime certificates; tracked under `#7068`). The challenge-binding reduction is
parameterized by a caller-supplied straight-line spend extractor `spendExtract`, retaining the
simulation-extractability failure probability explicitly on the right-hand side with an
extractor-independent Sim-Ext adversary (`actChalBindSimExtAdv`). Shared hybrid state, handlers,
and two-hop ZK/hiding couplings are defined in `MintPresent.ACT.ChallengeBinding.Hops` and
re-exported here.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.colludingReissueChalBindAdv`: explicit 3-query
  colluding-reissue adversary breaking unmodified `ACT.chalBindExperiment` whenever `deriveNf`
  admits a right inverse.
* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindInverter`: explicit one-wayness inverter for
  `Cslib.Crypto.inversionExperiment cfg.nfSecretGen cfg.deriveNf`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.colludingReissueChalBindAdv_queryBound`:
  `colludingReissueChalBindAdv` makes at most `3` oracle queries.
* `Cslib.Crypto.AnonymousToken.MintPresent.succProbability_colludingReissueChalBindAdv_eq_one`:
  unconditional probability-1 break of unmodified `ACT.chalBindExperiment` for any right-invertible
  `deriveNf`.
* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT_chalBindExperiment_succProbability_le`:
  concrete finite-query challenge-binding reduction for one-way `deriveNf`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], generic commit-and-prove ACT challenge binding.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.ProbOracleComp (simulateState)
open scoped ENNReal NNReal

section ChalBind

variable {C : ActCarriers}

/-! ### Explicit 3-query colluding-reissue separation for right-invertible `deriveNf` -/

/-- **(b) Explicit 3-query colluding-reissue adversary** breaking unmodified
`ACT.chalBindExperiment` whenever `cfg.deriveNf` admits a right inverse `inv` (in particular,
`inv = id` for raw client-chosen nullifiers). Works in both `.pub` and `.priv` modes and in both
proof-free and proof-bearing issuance modes. -/
@[expose] def colludingReissueChalBindAdv
    [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (inv : C.Nullifier → C.NfSecret)
    (ctx : C.Context) (chal₁ chal₂ : C.Challenge) :
    ACT.ChalBindAdversary (actTypes C) := fun pk _ => do
  let fallback :
      ProbOracleComp (ACT.chalBindReply (actTypes C)) (ACT.ChalBindOutput (actTypes C)) :=
    ProbOracleComp.sample do
      let nfS ← cfg.nfSecretGen
      let r ← cfg.mint.com.openSample
      let c := cfg.mint.com.eval ⟨nfS, ctx, 0⟩ r
      let nf := cfg.deriveNf nfS
      let pf ← cfg.spendSys.simProve ⟨pk, ctx, chal₂, nf, 0, c⟩
      return ⟨⟨nf, 0, c, pf⟩, ctx, chal₂⟩
  -- Query 1: honest client issues a 1-credit token under `ctx`.
  let some ci ← ProbOracleComp.query (ACT.ChalBindQuery.clientIssue 1 ctx) | fallback
  -- Query 2: honest client spends 1 credit under `chal₁`, revealing `sreq₀.nf`.
  let some (_, sreq₀) ← ProbOracleComp.query (ACT.ChalBindQuery.clientSpend ci.tid chal₁ 1)
    | fallback
  -- Locally craft a colluding commitment reusing `inv sreq₀.nf` and obtain an issuer signature.
  let nfSecAdv := inv sreq₀.nf
  let rAdv ← ProbOracleComp.sample cfg.mint.com.openSample
  let tInit := if cfg.proofFreeIssue then 0 else 1
  let cAdv := cfg.mint.com.eval ⟨nfSecAdv, ctx, tInit⟩ rAdv
  let pfIss ← ProbOracleComp.sample (cfg.mint.issueProof.prove ⟨ctx, 1, cAdv⟩ ⟨nfSecAdv, rAdv⟩)
  -- Query 3: colluding `.issue` query certifying `cAdv` with 1 credit.
  let some respAdv ← ProbOracleComp.query
      (ACT.ChalBindQuery.issue (T := actTypes C) ⟨cAdv, pfIss⟩ 1 ctx) | fallback
  let some tokAdv :=
    (commitProveACT cfg).finalizeIssue ⟨nfSecAdv, rAdv, ctx, cAdv⟩ pk 1 ctx respAdv | fallback
  -- Locally spend the colluding token under `chal₂ ≠ chal₁`, reusing `sreq₀.nf`!
  let some (_, sreqAdv) ← ProbOracleComp.sample
      ((commitProveACT cfg).spendReq tokAdv pk ctx chal₂ 1) | fallback
  return ⟨sreqAdv, ctx, chal₂⟩

private lemma sample_qb {Query α : Type} {spec : Query → Type} (p : ProbComp α) (n : ℕ) :
    (ProbOracleComp.sample (spec := spec) p).IsQueryBounded n :=
  (ProbOracleComp.IsQueryBounded.sample p).mono (Nat.zero_le n)

/-- `colludingReissueChalBindAdv` makes at most `3` oracle queries. -/
theorem colludingReissueChalBindAdv_queryBound
    [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (inv : C.Nullifier → C.NfSecret)
    (ctx : C.Context) (chal₁ chal₂ : C.Challenge) (pk : C.PK) (vk? : Option C.PK) :
    (colludingReissueChalBindAdv cfg inv ctx chal₁ chal₂ pk vk?).IsQueryBounded 3 := by
  dsimp only [colludingReissueChalBindAdv]
  refine ProbOracleComp.isCostBounded_query_bind fun r1 => ?_
  cases r1 with
  | none => exact sample_qb _ 2
  | some _ =>
    refine ProbOracleComp.isCostBounded_query_bind fun r2 => ?_
    cases r2 with
    | none => exact sample_qb _ 1
    | some _ =>
      refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind fun r3 => ?_
      cases r3 with
      | none => exact sample_qb _ 0
      | some respAdv =>
        dsimp only
        cases (commitProveACT cfg).finalizeIssue _ pk 1 ctx respAdv with
        | none => exact sample_qb _ 0
        | some _ =>
          dsimp only
          refine ProbOracleComp.isCostBounded_sample_bind fun r4 => ?_
          cases r4 with
          | none => exact sample_qb _ 0
          | some _ => exact .pure _ 0

private lemma actValidInitCredit_one (cfg : ActConfig C) (hMax : 1 ≤ cfg.maxCredit) :
    actValidInitCredit cfg 1 = true := by
  simp only [actValidInitCredit, Nat.zero_lt_one, hMax, decide_true, Bool.or_true, Bool.and_true]

private lemma actIssueRel_one (cfg : ActConfig C) (hMax : 1 ≤ cfg.maxCredit)
    (ctx : C.Context) (nfSec : C.NfSecret) (r : C.Opening) :
    cfg.mint.issueProof.rel
      ⟨ctx, 1, cfg.mint.com.eval ⟨nfSec, ctx, if cfg.proofFreeIssue then 0 else 1⟩ r⟩
      ⟨nfSec, r⟩ := by
  rw [cfg.issueRel_iff]
  cases cfg.proofFreeIssue
  · exact ⟨hMax, rfl⟩
  · trivial

private lemma colluding_q1_support [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (hMax : 1 ≤ cfg.maxCredit) (hSig : cfg.mint.sig.Correct)
    (hIss : cfg.mint.issueProof.Complete) (ctx : C.Context) {kp : C.PK × C.SK}
    (hkp : kp ∈ cfg.mint.sig.keyGen.eval.support)
    {r1 : Option (ACT.ClientIssueReply (actTypes C))} {st1 : ACT.ChalBindState (actTypes C)}
    (hq1 : (r1, st1) ∈ (ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg)
      ⟨kp.1, kp.1, kp.2⟩ (.clientIssue 1 ctx)).run ⟨[], [], [], [], []⟩)).support) :
    ∃ (ci : ACT.ClientIssueReply (actTypes C)) (tok₀ : ActToken C.NfSecret C.Com C.Opening C.Sig),
      r1 = some ci ∧ ci.tid = 0 ∧
      st1 = ⟨[], [some ⟨ctx, tok₀⟩], [], [], []⟩ ∧
      (commitProveACT cfg).ReachableToken ⟨kp.1, kp.1, kp.2⟩ ctx 1 tok₀ := by
  have hkey : (⟨kp.1, kp.1, kp.2⟩ : ACT.KeyTriple C.PK C.PK C.SK) ∈
      (ProbComp.eval (commitProveACT cfg).keyGen).support := by
    simp only [commitProveACT, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨kp, hkp, rfl⟩
  have hIC := commitProveACT_issueCorrect cfg hSig hIss
  have hmax : (commitProveACT cfg).maxCredit = cfg.maxCredit := rfl
  simp only [ACT.chalBindOracle, hmax, Nat.zero_lt_one, hMax, and_self, decide_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
    bind_assoc, pure_bind] at hq1
  supp_cases hq1 with ⟨ireq?, hireq, hq1⟩
  obtain ⟨pend, req, rfl⟩ := hIC.issueReq_isSome Nat.zero_lt_one hMax hireq
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] at hq1
  supp_cases hq1 with ⟨iresp?, hiresp, hq1⟩
  obtain ⟨resp, rfl⟩ := hIC.issueResp_isSome hkey Nat.zero_lt_one hMax hireq hiresp
  obtain ⟨tok₀, hfin₀, _⟩ := hIC.finalizeIssue_eq hkey Nat.zero_lt_one hMax hireq hiresp
  simp only [hfin₀, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind,
    List.length_nil, List.nil_append, ProbComp.eval_pure, PMF.mem_support_pure_iff,
    Prod.mk.injEq] at hq1
  obtain ⟨rfl, rfl⟩ := hq1
  exact ⟨⟨0, req, resp⟩, tok₀, rfl, rfl, rfl,
    .of_issue hkey Nat.zero_lt_one hMax hireq hiresp hfin₀⟩

private lemma colluding_q2_support [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (hSpend : cfg.spendSys.Complete) (ctx : C.Context) (chal₁ : C.Challenge)
    {kp : C.PK × C.SK} {tok₀ : ActToken C.NfSecret C.Com C.Opening C.Sig}
    (hreach : (commitProveACT cfg).ReachableToken ⟨kp.1, kp.1, kp.2⟩ ctx 1 tok₀)
    {r2 : Option (ℕ × ActSpendRequest C.Nullifier C.Com C.SpendProof)}
    {st2 : ACT.ChalBindState (actTypes C)}
    (hq2 : (r2, st2) ∈ (ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg)
      ⟨kp.1, kp.1, kp.2⟩ (.clientSpend 0 chal₁ 1)).run
        ⟨[], [some ⟨ctx, tok₀⟩], [], [], []⟩)).support) :
    ∃ sreq₀, r2 = some (0, sreq₀) ∧
      st2.honestNullifiers = [sreq₀.nf] ∧ st2.logged = [⟨sreq₀.nf, ctx, chal₁, 1⟩] := by
  have hSC := commitProveACT_spendCorrect cfg hSpend
  simp only [ACT.chalBindOracle, StateT.run_bind, StateT.run_get, StateT.run_lift, bind_assoc,
    pure_bind, List.getElem?_cons_zero] at hq2
  supp_cases hq2 with ⟨sreq?, hsreq, hq2⟩
  obtain ⟨psp₀, sreq₀, rfl⟩ := hSC.spendReq_isSome hreach Nat.zero_lt_one le_rfl hsreq
  obtain ⟨vs₀, hver₀, hsp₀⟩ := hSC.verifySpend_eq hreach Nat.zero_lt_one le_rfl hsreq
  have hnf₀ : vs₀.nf = sreq₀.nf := by
    dsimp only [commitProveACT] at hver₀
    split at hver₀ <;> cases hver₀
    rfl
  simp only [hver₀, hnf₀, hsp₀, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
    List.length_nil, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq2
  obtain ⟨rfl, rfl⟩ := hq2
  exact ⟨sreq₀, rfl, rfl, rfl⟩

private lemma colluding_q3_accept [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (inv : C.Nullifier → C.NfSecret)
    (hInv : Function.RightInverse inv cfg.deriveNf) (hMax : 1 ≤ cfg.maxCredit)
    (hSig : cfg.mint.sig.Correct) (hIss : cfg.mint.issueProof.Complete)
    (hSpend : cfg.spendSys.Complete) (ctx : C.Context) {chal₁ chal₂ : C.Challenge}
    (hne : chal₁ ≠ chal₂) {kp : C.PK × C.SK} (hkp : kp ∈ cfg.mint.sig.keyGen.eval.support)
    (nf₀ : C.Nullifier) (st₂ : ACT.ChalBindState (actTypes C))
    (hnf : st₂.honestNullifiers = [nf₀]) (hlog : st₂.logged = [⟨nf₀, ctx, chal₁, 1⟩])
    (fb : ProbOracleComp (ACT.chalBindReply (actTypes C)) (ACT.ChalBindOutput (actTypes C)))
    {out : ACT.ChalBindOutput (actTypes C)} {st₃ : ACT.ChalBindState (actTypes C)}
    (hmem : (out, st₃) ∈ (ProbComp.eval (((do
      let nfSecAdv := inv nf₀
      let rAdv ← ProbOracleComp.sample cfg.mint.com.openSample
      let tInit := if cfg.proofFreeIssue then 0 else 1
      let cAdv := cfg.mint.com.eval ⟨nfSecAdv, ctx, tInit⟩ rAdv
      let pfIss ← ProbOracleComp.sample (cfg.mint.issueProof.prove ⟨ctx, 1, cAdv⟩ ⟨nfSecAdv, rAdv⟩)
      let some respAdv ← ProbOracleComp.query (spec := ACT.chalBindReply (actTypes C))
          (ACT.ChalBindQuery.issue (T := actTypes C) ⟨cAdv, pfIss⟩ 1 ctx) | fb
      let some tokAdv :=
        (commitProveACT cfg).finalizeIssue ⟨nfSecAdv, rAdv, ctx, cAdv⟩ kp.1 1 ctx respAdv | fb
      let some (_, sreqAdv) ← ProbOracleComp.sample
          ((commitProveACT cfg).spendReq tokAdv kp.1 ctx chal₂ 1) | fb
      return (⟨sreqAdv, ctx, chal₂⟩ : ACT.ChalBindOutput (actTypes C))).runState
      (ACT.chalBindOracle (commitProveACT cfg) ⟨kp.1, kp.1, kp.2⟩)).run st₂)).support) :
    ACT.chalBindAccept (commitProveACT cfg) kp.1 st₃ out = true := by
  have hval := actValidInitCredit_one cfg hMax
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, bind_assoc,
    pure_bind] at hmem
  supp_cases hmem with ⟨rAdv, _, pfIss, hpfIss, ⟨resp?, st2'⟩, hq3, hrest⟩
  set tInit : ℕ := if cfg.proofFreeIssue then 0 else 1
  set cAdv : C.Com := cfg.mint.com.eval ⟨inv nf₀, ctx, tInit⟩ rAdv
  have hIssVer : cfg.mint.issueProof.verify ⟨ctx, 1, cAdv⟩ pfIss = true :=
    hIss _ _ (actIssueRel_one cfg hMax ctx (inv nf₀) rAdv) pfIss hpfIss
  simp only [ACT.chalBindOracle, Nat.zero_lt_one, hMax, and_self, decide_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, commitProveACT, hval, hIssVer,
    StateT.run_lift, bind_assoc, pure_bind] at hq3
  supp_cases hq3 with ⟨σ, hσ, rfl, rfl⟩
  have hsig : cfg.mint.sig.verify kp.1
      (cfg.mint.tag cAdv (actIssueAttr cfg.proofFreeIssue 1 ctx)) σ = true := hSig kp hkp _ σ hσ
  have hfin : (commitProveACT cfg).finalizeIssue ⟨inv nf₀, rAdv, ctx, cAdv⟩ kp.1 1 ctx ⟨1, σ⟩ =
      some ⟨inv nf₀, tInit, rAdv, if cfg.proofFreeIssue then 1 else 0, cfg.proofFreeIssue,
        cAdv, σ⟩ := by
    simp only [commitProveACT, hval, hsig, and_self, decide_true, Bool.and_true, ↓reduceIte, tInit]
  dsimp only at hrest
  rw [hfin] at hrest
  dsimp only at hrest
  set xInit : ℕ := if cfg.proofFreeIssue then 1 else 0
  have hguard : (decide (tInit ≤ cfg.maxCredit ∧ xInit ≤ cfg.maxCredit ∧ 1 ≤ cfg.maxCredit ∧
        1 ≤ tInit + xInit ∧ tInit + xInit - 1 ≤ cfg.maxCredit) &&
      (if cfg.proofFreeIssue then !cfg.proofFreeIssue || decide (tInit = 0)
        else !cfg.proofFreeIssue) &&
      decide (cfg.mint.com.eval ⟨inv nf₀, ctx, tInit⟩ rAdv = cAdv) &&
      cfg.mint.sig.verify kp.1 (cfg.mint.tag cAdv ⟨cfg.proofFreeIssue, xInit, ctx⟩) σ) = true := by
    cases hpf : cfg.proofFreeIssue <;>
      simp only [cAdv, tInit, xInit, hpf, actIssueAttr, Bool.false_eq_true, ↓reduceIte, zero_add,
        add_zero, Nat.zero_le, hMax, le_refl, Nat.sub_self, and_self, decide_true, Bool.not_false,
        Bool.not_true, Bool.false_or, Bool.and_true] at hsig ⊢ <;> exact hsig
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] at hrest
  supp_cases hrest with ⟨sreq?, hsreq, hrest⟩
  supp_cases hsreq [commitProveACT, hguard, Bool.not_true, Bool.false_eq_true]
    with ⟨nfNext, _, rNext, _, pfAdv, hpfAdv, rfl⟩
  supp_cases hrest [ProbOracleComp.runState_pure, StateT.run_pure]
  have hrel : cfg.spendSys.rel
      ⟨kp.1, ctx, chal₂, cfg.deriveNf (inv nf₀), 1,
        cfg.mint.com.eval ⟨nfNext, ctx, tInit + xInit - 1⟩ rNext⟩
      ⟨inv nf₀, tInit, rAdv, xInit, cfg.proofFreeIssue, cAdv, σ,
        nfNext, tInit + xInit - 1, rNext⟩ := by
    rw [cfg.spendRel_iff]
    cases hpf : cfg.proofFreeIssue <;>
      simp only [hpf, actIssueAttr, Bool.false_eq_true, ↓reduceIte] at hsig
    · refine ⟨?_, ?_, ?_, hMax, ?_, ?_, rfl, rfl, ?_, rfl⟩ <;>
        simp only [tInit, xInit, hpf, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.zero_le,
          Nat.sub_self, hMax, hsig]
    · refine ⟨?_, ?_, ?_, hMax, ?_, fun _ => ?_, rfl, rfl, ?_, rfl⟩ <;>
        simp only [tInit, xInit, hpf, ↓reduceIte, zero_add, Nat.zero_le, Nat.sub_self, hMax, hsig]
  have hverAdv := hSpend _ _ hrel pfAdv hpfAdv
  rw [hInv nf₀] at hverAdv
  simp only [ACT.chalBindAccept, commitProveACT, hMax, decide_true, hInv nf₀, hverAdv,
    Bool.and_true, ↓reduceIte, hnf, hlog, List.mem_singleton, true_and, ACT.ChalBindEntry.mk.injEq,
    decide_eq_true_eq, not_and]
  exact fun h => (hne h.symm).elim

/-- **Unconditional probability-1 separation for raw/invertible `deriveNf`:** whenever `deriveNf`
has a right inverse `inv` (for example `deriveNf = id`, `inv = id`),
`colludingReissueChalBindAdv` wins unmodified `ACT.chalBindExperiment` with probability `1` in both
`.pub` and `.priv` modes. -/
theorem succProbability_colludingReissueChalBindAdv_eq_one
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (inv : C.Nullifier → C.NfSecret) (hInv : Function.RightInverse inv cfg.deriveNf)
    (hMax : 1 ≤ cfg.maxCredit) (hSig : cfg.mint.sig.Correct)
    (hIss : cfg.mint.issueProof.Complete) (hSpend : cfg.spendSys.Complete)
    (ctx : C.Context) {chal₁ chal₂ : C.Challenge} (hne : chal₁ ≠ chal₂) :
    Experiment.succProbability
      (ACT.chalBindExperiment (commitProveACT cfg) mode
        (colludingReissueChalBindAdv cfg inv ctx chal₁ chal₂)) = 1 := by
  have heval : ProbComp.eval (ACT.chalBindExperiment (commitProveACT cfg) mode
      (colludingReissueChalBindAdv cfg inv ctx chal₁ chal₂)) = PMF.pure true := by
    simp only [ACT.chalBindExperiment,
      show (commitProveACT cfg).keyGen = (fun kp => ⟨kp.1, kp.1, kp.2⟩) <$> cfg.mint.sig.keyGen
        from rfl,
      pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun kp hkp =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, st⟩ hmem => ?_
    dsimp only [colludingReissueChalBindAdv] at hmem
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind] at hmem
    supp_cases hmem with ⟨⟨r1, st1⟩, hq1, hmem⟩
    obtain ⟨ci, tok₀, rfl, htid, rfl, hreach⟩ :=
      colluding_q1_support cfg hMax hSig hIss ctx hkp hq1
    dsimp only at hmem
    rw [htid] at hmem
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind] at hmem
    supp_cases hmem with ⟨⟨r2, st2⟩, hq2, hmem⟩
    obtain ⟨sreq₀, rfl, hnf, hlog⟩ := colluding_q2_support cfg hSpend ctx chal₁ hreach hq2
    dsimp only at hmem
    let fb : ProbOracleComp (ACT.chalBindReply (actTypes C)) (ACT.ChalBindOutput (actTypes C)) :=
      ProbOracleComp.sample do
        let nfS ← cfg.nfSecretGen
        let r ← cfg.mint.com.openSample
        let c := cfg.mint.com.eval ⟨nfS, ctx, 0⟩ r
        let nf := cfg.deriveNf nfS
        let pf ← cfg.spendSys.simProve ⟨kp.1, ctx, chal₂, nf, 0, c⟩
        return ⟨⟨nf, 0, c, pf⟩, ctx, chal₂⟩
    exact congrArg PMF.pure (colluding_q3_accept cfg inv hInv hMax hSig hIss hSpend ctx hne hkp
      sreq₀.nf st2 hnf hlog fb hmem)
  simp only [Experiment.succProbability, Game.succProbability, heval, PMF.pure_apply_self,
    ENNReal.toNNReal_one]


/-- Explicit one-wayness inverter for
`Cslib.Crypto.inversionExperiment cfg.nfSecretGen cfg.deriveNf`: guesses a uniform honest-spend
index `j* < Q`, plants the challenge nullifier `nfStar` at the `j*`-th `clientSpend` in `G₂` (with
simulated proofs and dummy commitments), extracts the witness from `A`'s output, and returns
`wit.nfSec`. -/
@[expose] def actChalBindInverter
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (Q : ℕ)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) (nfStar : C.Nullifier) :
    ProbComp C.NfSecret :=
  match Q with
  | 0 => pure dummyNfSec
  | q + 1 => do
    let jStar ← ProbComp.unifFin q
    let (pk, sk) ← cfg.mint.sig.keyGen
    let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
    let dummyMsg : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
    let oracle : (qry : ACT.ChalBindQuery (actTypes C)) →
        StateT (ActChalBindSimState C) ProbComp (ACT.chalBindReply (actTypes C) qry) :=
      fun qry st => match qry with
      | .clientSpend tid chal debit =>
        match st.tokens[tid]? with
        | some (some ht) =>
          if !decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
              ht.t + ht.x - debit ≤ cfg.maxCredit) then pure (none, st)
          else do
            let nf ← if st.honestNullifiers.length = jStar.val then pure nfStar
                     else cfg.deriveNf <$> cfg.nfSecretGen
            let rNext ← cfg.mint.com.openSample
            let tNext := ht.t + ht.x - debit
            let cNext := cfg.mint.com.eval dummyMsg rNext
            let pf ← cfg.spendSys.simProve ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
            let psid := st.pendingSpends.length
            return (some (psid, ⟨nf, debit, cNext, pf⟩),
              { st with
                tokens := st.tokens.set tid none
                pendingSpends := st.pendingSpends ++
                  [some ⟨0, ht.ctxIss, dummyNfSec, tNext, cNext⟩]
                honestNullifiers := nf :: st.honestNullifiers
                logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged })
        | _ => pure (none, st)
      | other =>
        ((actChalBindSimExtHandler cfg dummyMsg pk sk other).run st).run cfg.spendSys.simProve
    let (out, _) ← ((A pk vk?).runState oracle).run ⟨[], [], [], [], []⟩
    let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
      ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
    match spendExtract stmt out.req.proof with
    | some w => return w.nfSec
    | none => return dummyNfSec

/-! ### Sim-Ext and one-way `deriveNf` inversion bounds on `G₂'` -/

private def actSimExtLogO (cfg : ActConfig C) :
    ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      StateT (List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))
        ProbComp C.SpendProof :=
  fun q log => (fun pf => (pf, log ++ [(q, pf)])) <$> cfg.spendSys.simProve q

private noncomputable def actSimExtJointOracle (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) :
    PMF (ACT.chalBindReply (actTypes C) q ×
      (ActChalBindSimState C ×
        List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))) :=
  (ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q st.1).runState
    (actSimExtLogO cfg)).run st.2)).map
    fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')

private lemma actSimExtJoint_pure (cfg : ActConfig C) {α : Type}
    (x : α × ActChalBindSimState C)
    (l : List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) :
    (ProbComp.eval (((pure x : ProbOracleComp _ _).runState
        (actSimExtLogO cfg)).run l)).map
        (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t')) = PMF.pure (x.1, x.2, l) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]

private lemma actSimExtJoint_sample (cfg : ActConfig C) {α β : Type}
    (p : ProbComp β) (f : β → α × ActChalBindSimState C)
    (l : List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) :
    (ProbComp.eval (((ProbOracleComp.sample p >>= fun b =>
          (pure (f b) : ProbOracleComp _ _)).runState
        (actSimExtLogO cfg)).run l)).map
        (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t')) =
      p.eval.map fun b => ((f b).1, (f b).2, l) := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure, PMF.map,
    pmf_norm]

private lemma actSimExtJointOracle_proj (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context)
    (pk : C.PK) (sk : C.SK) (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) :
    (actSimExtJointOracle cfg dm pk sk q st).map (fun ⟨a, s, _⟩ => (a, s)) =
      ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run st.1).run
        cfg.spendSys.simProve) := by
  dsimp only [actSimExtJointOracle]
  rw [PMF.map_comp,
    show ((fun x : ACT.chalBindReply (actTypes C) q × ActChalBindSimState C ×
        List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof) =>
        (x.1, x.2.1)) ∘ fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) = Prod.fst from rfl,
    ProbOracleComp.eval_runState, ProbOracleComp.eval_run, ← OracleComp.evalWith_eq_interpret]
  have h := ProbOracleComp.runWith_map_fst_of_invariant
    (fun q' l => (actSimExtLogO cfg q' l).eval)
    (fun q' (_ : Unit) => (cfg.spendSys.simProve q').eval.map (·, ()))
    (fun _ => ()) (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun q' _ _ => by simp only [actSimExtLogO, ProbComp.eval_map, PMF.map_comp, Function.comp_def])
    (actChalBindSimExtHandler cfg dm pk sk q st.1) st.2 trivial
  rw [h, ProbOracleComp.runWith_memoryless, PMF.map_comp,
    show (Prod.fst ∘ fun a => (a, ())) = id from rfl, PMF.map_id]
  rfl

private lemma actSimExtJoint_log_inv_clientIssue (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK) (c₀ : ℕ) (ctxIss : C.Context)
    (s : ActChalBindSimState C)
    (l : List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))
    (hinv : ∀ x ∈ l.map Prod.fst,
      (⟨x.nf, x.ctxIss, x.chal, x.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ s.logged)
    (a : ACT.chalBindReply (actTypes C) (.clientIssue c₀ ctxIss))
    (st' : ActChalBindSimState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))
    (hstep : (a, st') ∈
      (actSimExtJointOracle cfg dm pk sk (.clientIssue c₀ ctxIss) (s, l)).support) :
    ∀ x ∈ st'.2.map Prod.fst,
      (⟨x.nf, x.ctxIss, x.chal, x.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ st'.1.logged := by
  dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
  split at hstep
  · supp_cases hstep [actSimExtJoint_pure]
    exact hinv
  · supp_cases hstep with ⟨⟨⟨a', s₁⟩, l₁⟩, hstep, rfl, rfl⟩
    supp_cases hstep [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      StateT.run_bind, StateT.run_lift, pmf_norm] with ⟨r, _, pf, _, hstep⟩
    cases hv : cfg.mint.issueProof.verify ⟨ctxIss, c₀, cfg.mint.com.eval dm r⟩ pf
    · simp only [hv, Bool.not_false, ↓reduceIte] at hstep
      supp_cases hstep [ProbOracleComp.runState_pure, StateT.run_pure]
      exact hinv
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      supp_cases hstep [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        StateT.run_bind, StateT.run_lift, pmf_norm] with ⟨σ, _, hstep⟩
      cases hs : cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval dm r)
          (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
        simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep <;>
        supp_cases hstep [ProbOracleComp.runState_pure, StateT.run_pure] <;> exact hinv

private lemma actSimExtJoint_log_inv (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context)
    (pk : C.PK) (sk : C.SK) (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))
    (hinv : ∀ s ∈ st.2.map Prod.fst,
      (⟨s.nf, s.ctxIss, s.chal, s.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ st.1.logged)
    (a : ACT.chalBindReply (actTypes C) q)
    (st' : ActChalBindSimState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))
    (hstep : (a, st') ∈ (actSimExtJointOracle cfg dm pk sk q st).support) :
    ∀ s ∈ st'.2.map Prod.fst,
      (⟨s.nf, s.ctxIss, s.chal, s.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ st'.1.logged := by
  rcases st with ⟨s, l⟩
  cases q with
  | clientIssue c₀ ctxIss =>
    exact actSimExtJoint_log_inv_clientIssue cfg dm pk sk c₀ ctxIss s l hinv a st' hstep
  | issue _ _ _ =>
    dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
    split at hstep
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · supp_cases hstep [actSimExtJoint_sample]
      exact hinv
  | spend _ _ _ =>
    dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
    split at hstep <;> supp_cases hstep [actSimExtJoint_pure] <;> exact hinv
  | refund rid _ =>
    dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
    rcases hget : s.pendingRef[rid]? with _ | _ | _ <;> simp only [hget] at hstep
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · split at hstep
      · supp_cases hstep [actSimExtJoint_pure]
        exact hinv
      · supp_cases hstep [actSimExtJoint_sample]
        exact hinv
  | clientSpend tid chal debit =>
    dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
    rcases hget : s.tokens[tid]? with _ | _ | ht <;> simp only [hget] at hstep
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · split at hstep
      · supp_cases hstep [actSimExtJoint_pure]
        exact hinv
      · supp_cases hstep with ⟨⟨⟨a', s₁⟩, l₁⟩, hstep, rfl, rfl⟩
        supp_cases hstep [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
          StateT.run_lift, StateT.run_pure, pmf_norm] with ⟨_, _, _, _, w, hw, ⟨_, rfl⟩, rfl⟩
        supp_cases hw [actSimExtLogO, StateT.run] with ⟨_, _, rfl⟩
        intro s' hs'
        simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hs'
        rcases hs' with h1 | rfl
        · exact List.mem_cons_of_mem _ (hinv s' h1)
        · exact List.mem_cons_self
  | clientFinalize psid _ =>
    dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
    rcases hget : s.pendingSpends[psid]? with _ | _ | _ <;> simp only [hget] at hstep
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · split at hstep <;> supp_cases hstep [actSimExtJoint_pure] <;> exact hinv

private lemma actSimExt_honestNullifiers_unchanged (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (hne : ∀ tid chal debit, q ≠ .clientSpend tid chal debit)
    (s : ActChalBindSimState C) (ans : ACT.chalBindReply (actTypes C) q)
    (s' : ActChalBindSimState C)
    (hstep : (ans, s') ∈ (ProbComp.eval
      (((actChalBindSimExtHandler cfg dm pk sk q).run s).run cfg.spendSys.simProve)).support) :
    s'.honestNullifiers = s.honestNullifiers := by
  cases q with
  | clientSpend tid chal debit => exact (hne tid chal debit rfl).elim
  | issue _ _ _ =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep
    · supp_cases hstep [ProbOracleComp.run_pure]
      rfl
    · supp_cases hstep [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure]
      rfl
  | spend _ _ _ =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep <;> supp_cases hstep [ProbOracleComp.run_pure] <;> rfl
  | refund _ _ =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep
    · split at hstep
      · supp_cases hstep [ProbOracleComp.run_pure]
        rfl
      · supp_cases hstep [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbOracleComp.run_pure]
        rfl
    · supp_cases hstep [ProbOracleComp.run_pure]
      rfl
  | clientIssue c₀ ctxIss =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep
    · supp_cases hstep [ProbOracleComp.run_pure]
      rfl
    · supp_cases hstep [ProbOracleComp.run_bind, ProbOracleComp.run_sample] with
        ⟨r, _, pf, _, hstep⟩
      cases hv : cfg.mint.issueProof.verify ⟨ctxIss, c₀, cfg.mint.com.eval dm r⟩ pf
      · simp only [hv, Bool.not_false, ↓reduceIte] at hstep
        supp_cases hstep [ProbOracleComp.run_pure]
        rfl
      · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        supp_cases hstep [ProbOracleComp.run_bind, ProbOracleComp.run_sample] with ⟨σ, _, hstep⟩
        cases hs : cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval dm r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
          simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep <;>
          supp_cases hstep [ProbOracleComp.run_pure] <;> rfl
  | clientFinalize _ _ =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep
    · split at hstep <;> supp_cases hstep [ProbOracleComp.run_pure] <;> rfl
    · supp_cases hstep [ProbOracleComp.run_pure]
      rfl

private lemma actSimExt_honestNullifiers_step (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (s : ActChalBindSimState C)
    (ans : ACT.chalBindReply (actTypes C) q) (s' : ActChalBindSimState C)
    (hstep : (ans, s') ∈ (ProbComp.eval
      (((actChalBindSimExtHandler cfg dm pk sk q).run s).run cfg.spendSys.simProve)).support) :
    s'.honestNullifiers.length ≤ s.honestNullifiers.length + 1 := by
  cases q with
  | clientSpend _ _ _ =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep
    · split at hstep
      · supp_cases hstep [ProbOracleComp.run_pure]; omega
      · supp_cases hstep [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbOracleComp.run_query, ProbOracleComp.run_pure]
        simp only [List.length_cons, le_refl]
    · supp_cases hstep [ProbOracleComp.run_pure]; omega
  | issue _ _ _ | spend _ _ _ | refund _ _ | clientIssue _ _ | clientFinalize _ _ =>
    rw [actSimExt_honestNullifiers_unchanged cfg dm pk sk _
      (fun _ _ _ h => by cases h) s ans s' hstep]
    omega

private lemma actSimExt_honestNullifiers_len_le (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    {Q : ℕ}
    {prog : ProbOracleComp (ACT.chalBindReply (actTypes C)) (ACT.ChalBindOutput (actTypes C))}
    (hQ : prog.IsQueryBounded Q) {out : ACT.ChalBindOutput (actTypes C)}
    {st : ActChalBindSimState C}
    (hmem : (out, st) ∈ (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run s).run
        cfg.spendSys.simProve)) prog ⟨[], [], [], [], []⟩).support) :
    st.honestNullifiers.length ≤ Q := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  have h := hQ.run_interpret_invariant
    (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run s).run
      cfg.spendSys.simProve))
    (fun rem s => s.honestNullifiers.length + rem ≤ Q)
    (fun _ _ hr => by omega)
    (fun rem q s hrem ans s' hstep => by
      have hlen := actSimExt_honestNullifiers_step cfg dm pk sk q s ans s' hstep
      omega)
    (by simp only [List.length_nil, zero_add, le_refl]) out st hmem
  omega

private def actChalBindInvOracle (cfg : ActConfig C) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context) (pk : C.PK) (sk : C.SK) (jVal : ℕ) (nfStar : C.Nullifier)
    (qry : ACT.ChalBindQuery (actTypes C)) :
    StateT (ActChalBindSimState C) ProbComp (ACT.chalBindReply (actTypes C) qry) := fun st =>
  match qry with
  | .clientSpend tid chal debit =>
    match st.tokens[tid]? with
    | some (some ht) =>
      if !decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit) then pure (none, st)
      else do
        let nf ← if st.honestNullifiers.length = jVal then pure nfStar
                 else cfg.deriveNf <$> cfg.nfSecretGen
        let rNext ← cfg.mint.com.openSample
        let tNext := ht.t + ht.x - debit
        let cNext := cfg.mint.com.eval ⟨dummyNfSec, dummyCtx, 0⟩ rNext
        let pf ← cfg.spendSys.simProve ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
        let psid := st.pendingSpends.length
        return (some (psid, ⟨nf, debit, cNext, pf⟩),
          { st with
            tokens := st.tokens.set tid none
            pendingSpends := st.pendingSpends ++ [some ⟨0, ht.ctxIss, dummyNfSec, tNext, cNext⟩]
            honestNullifiers := nf :: st.honestNullifiers
            logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged })
    | _ => pure (none, st)
  | other =>
    ((actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ pk sk other).run st).run
      cfg.spendSys.simProve

private lemma actChalBind_presample_step (cfg : ActConfig C)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (pk : C.PK) (sk : C.SK)
    (jVal : ℕ) (q : ACT.ChalBindQuery (actTypes C)) (st : ActChalBindSimState C) :
    let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
    let dNf : PMF C.Nullifier := (cfg.deriveNf <$> cfg.nfSecretGen).eval
    let read : ActChalBindSimState C → Option C.Nullifier :=
      fun s => s.honestNullifiers.reverse[jVal]?
    (ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run st).run
          cfg.spendSys.simProve)).bind
        (fun x => (ProbOracleComp.presampleRelate dNf read x.2).map (x.1, ·)) =
      (ProbOracleComp.presampleRelate dNf read st).bind fun p =>
        (ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx pk sk jVal p.2 q p.1)).map
          fun x => (x.1, (x.2, p.2)) := by
  intro dm dNf read
  cases q with
  | clientSpend tid chal debit =>
    rcases hget : st.tokens[tid]? with _ | _ | ht
    · simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure,
        ProbComp.eval_pure]
      exact ProbOracleComp.presample_pure_step rfl fun _ => by
        simp only [actChalBindInvOracle, hget, ProbComp.eval_pure, PMF.pure_map]
    · simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure,
        ProbComp.eval_pure]
      exact ProbOracleComp.presample_pure_step rfl fun _ => by
        simp only [actChalBindInvOracle, hget, ProbComp.eval_pure, PMF.pure_map]
    · cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit)
      · simp only [actChalBindSimExtHandler, hget, hg, Bool.not_false, ↓reduceIte, StateT.run,
          ProbOracleComp.run_pure, ProbComp.eval_pure]
        exact ProbOracleComp.presample_pure_step rfl fun _ => by
          simp only [actChalBindInvOracle, hget, hg, Bool.not_false, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_map]
      · by_cases hlen : st.honestNullifiers.length = jVal
        · have hnone : read st = none := by
            simp only [read, List.getElem?_eq_none_iff, List.length_reverse, hlen, le_refl]
          have hidx : st.honestNullifiers.reverse.length ≤ jVal := by
            rw [List.length_reverse]; exact le_of_eq hlen
          simp only [actChalBindSimExtHandler, hget, hg, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbOracleComp.presampleRelate,
            hnone, actChalBindInvOracle, hlen, dNf, dm, ProbComp.eval_map, PMF.map, pmf_norm]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => ?_)))
          simp only [read, List.reverse_cons, List.getElem?_append_right hidx,
            List.length_reverse, hlen, Nat.sub_self, List.getElem?_cons_zero, PMF.pure_bind]
        · refine ProbOracleComp.presample_indep_step _ (fun _ _ hm => ?_) (fun _ => ?_)
          · supp_cases hm [actChalBindSimExtHandler, hget, hg, Bool.not_true, Bool.false_eq_true,
              StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
              ProbOracleComp.run_query, ProbOracleComp.run_pure] with
              ⟨nfSec, _, _, _, _, _, rfl, rfl⟩
            simp only [read, List.reverse_cons]
            rcases lt_or_gt_of_ne hlen with hlt | hgt
            · have h1 : (st.honestNullifiers.reverse ++ [cfg.deriveNf nfSec]).length ≤ jVal := by
                simp only [List.length_append, List.length_reverse, List.length_singleton]; omega
              have h2 : st.honestNullifiers.reverse.length ≤ jVal := by
                simp only [List.length_reverse]; omega
              rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
            · rw [List.getElem?_append_left (by simp only [List.length_reverse]; exact hgt)]
          · simp only [actChalBindInvOracle, actChalBindSimExtHandler, hget, hg, hlen,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run, ProbOracleComp.run_bind,
              ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbOracleComp.run_pure,
              dm, ProbComp.eval_map, PMF.map, pmf_norm]
  | issue _ _ _ | spend _ _ _ | refund _ _ | clientIssue _ _ | clientFinalize _ _ =>
    refine ProbOracleComp.presample_indep_step _ (fun a s' hm => ?_) (fun _ => rfl)
    have hnf := actSimExt_honestNullifiers_unchanged cfg dm pk sk _
      (fun _ _ _ h => by cases h) st a s' hm
    simp only [read, hnf]

private lemma actChalBind_presample_slot (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) (kp : C.PK × C.SK) (jVal : ℕ) :
    let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
    let vk? : Option C.PK := match mode with | .pub => some kp.1 | .priv => none
    let evalOut (out : ACT.ChalBindOutput (actTypes C)) : C.Nullifier :=
      cfg.deriveNf (match spendExtract
          ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
          out.req.proof with
        | some w => w.nfSec | none => dummyNfSec)
    (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run s).run
          cfg.spendSys.simProve)) (A kp.1 vk?) ⟨[], [], [], [], []⟩).bind
      (fun ⟨out, st⟩ =>
        (ProbOracleComp.presampleRelate (cfg.deriveNf <$> cfg.nfSecretGen).eval
          (fun s => s.honestNullifiers.reverse[jVal]?) st).map fun p => (evalOut out, p.2)) =
      cfg.nfSecretGen.eval.bind fun nfSecStar =>
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx kp.1 kp.2
            jVal (cfg.deriveNf nfSecStar) q s)) (A kp.1 vk?) ⟨[], [], [], [], []⟩).map
          fun ⟨out, _⟩ => (evalOut out, cfg.deriveNf nfSecStar) := by
  intro dm vk? evalOut
  have hsim := ProbOracleComp.runWith_simulation
    (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run s).run
      cfg.spendSys.simProve))
    (fun q p => (ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx kp.1 kp.2 jVal
      p.2 q p.1)).map fun x => (x.1, (x.2, p.2)))
    (ProbOracleComp.presampleRelate (cfg.deriveNf <$> cfg.nfSecretGen).eval
      fun s => s.honestNullifiers.reverse[jVal]?)
    (actChalBind_presample_step cfg dummyNfSec dummyCtx kp.1 kp.2 jVal)
    (A kp.1 vk?) ⟨[], [], [], [], []⟩
  have hinit : ProbOracleComp.presampleRelate (cfg.deriveNf <$> cfg.nfSecretGen).eval
      (fun s : ActChalBindSimState C => s.honestNullifiers.reverse[jVal]?)
      ⟨[], [], [], [], []⟩ =
      (cfg.deriveNf <$> cfg.nfSecretGen).eval.map (⟨[], [], [], [], []⟩, ·) := by
    simp only [ProbOracleComp.presampleRelate, List.reverse_nil, List.getElem?_nil]
  rw [hinit, PMF.bind_map] at hsim
  have hmap := congrArg (PMF.map fun x => (evalOut x.1, x.2.2)) hsim
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, ProbComp.eval_map, PMF.bind_map] at hmap
  rw [ProbComp.eval_map, hmap]
  refine congrArg _ (funext fun nfSecStar => ?_)
  rw [← ProbOracleComp.runWith_map_state
    (fun q s => ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx kp.1 kp.2 jVal
      (cfg.deriveNf nfSecStar) q s))
    (fun q p => (ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx kp.1 kp.2 jVal
      p.2 q p.1)).map fun x => (x.1, (x.2, p.2)))
    (·, cfg.deriveNf nfSecStar) (fun _ _ => rfl)]
  simp only [PMF.map_comp, Function.comp_def]

private noncomputable def actChalBindSimRun (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (A : ACT.ChalBindAdversary (actTypes C)) :
    PMF ((C.PK × C.SK) × (ACT.ChalBindOutput (actTypes C) × ActChalBindSimState C)) :=
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  cfg.mint.sig.keyGen.eval.bind fun kp =>
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run s).run
        cfg.spendSys.simProve))
      (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
      ⟨[], [], [], [], []⟩).map (kp, ·)

private lemma succProb_simExt_fail_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    Game.succProbability ((actChalBindSimRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
            ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
          decide (out.req.debit ≤ cfg.maxCredit) && cfg.spendSys.verify stmt out.req.proof &&
            decide (out.req.nf ∈ st.honestNullifiers ∧
              (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
                st.logged) &&
            match spendExtract stmt out.req.proof with
            | none => true
            | some w => !@decide (cfg.spendSys.rel stmt w) (Classical.propDecidable _)) ≤
      Experiment.succProbability (simExtractFailExperiment cfg.spendSys spendExtract
        (actChalBindSimExtAdv cfg mode dummyNfSec dummyCtx A)) := by
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  refine Game.succProbability_mono ?_
  simp only [simExtractFailExperiment, actChalBindSimExtAdv, actChalBindSimRun,
    ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    StateT.run_bind, StateT.run_lift, ProbOracleComp.runState_simulateState,
    ProbOracleComp.eval_runState, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
  have hproj := ProbOracleComp.runWith_map_state (actSimExtJointOracle cfg dm kp.1 kp.2)
    (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run s).run
      cfg.spendSys.simProve))
    Prod.fst (actSimExtJointOracle_proj cfg dm kp.1 kp.2)
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    (⟨[], [], [], [], []⟩, [])
  have hrunEq : (fun q (st : ActChalBindSimState C ×
        List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) =>
      PMF.map (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t'))
        (ProbOracleComp.runWith
          (fun q' l => PMF.map (fun r => (r, l ++ [(q', r)])) (cfg.spendSys.simProve q').eval)
          ((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run st.1) st.2)) =
      actSimExtJointOracle cfg dm kp.1 kp.2 := by
    funext q st
    simp only [actSimExtJointOracle, actSimExtLogO, ProbOracleComp.eval_runState, ProbComp.eval_map]
    rfl
  rw [hrunEq, ← hproj]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st, log⟩ hmem => ?_
  have hlogInv := ProbOracleComp.runWith_invariant (actSimExtJointOracle cfg dm kp.1 kp.2)
    (fun p => ∀ s ∈ p.2.map Prod.fst,
      (⟨s.nf, s.ctxIss, s.chal, s.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ p.1.logged)
    (actSimExtJoint_log_inv cfg dm kp.1 kp.2) _ _
    (by simp only [List.map_nil, List.not_mem_nil, false_implies, implies_true]) out (st, log) hmem
  cases h1 : decide (out.req.debit ≤ cfg.maxCredit)
  · simp only [Bool.false_and, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  · cases h2 : decide (out.req.nf ∈ st.honestNullifiers ∧
        (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
          st.logged)
    · simp only [Bool.and_false, Bool.false_and, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        zero_le]
    · have hfresh : (⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ :
          ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com) ∉ log.map Prod.fst :=
        fun hm => (of_decide_eq_true h2).2 (hlogInv _ hm)
      simp only [Bool.true_and, Bool.and_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        pmf_norm, hfresh, not_false_eq_true, decide_true]
      cases spendExtract
          ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ out.req.proof with
      | none => exact le_refl _
      | some w =>
        by_cases hrel : cfg.spendSys.rel
            ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ w <;>
          simp only [hrel, decide_true, decide_false, le_refl]


private lemma actChalBindInverter_eval_eq [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context) (q : ℕ)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    (inversionExperiment cfg.nfSecretGen cfg.deriveNf
        (actChalBindInverter cfg mode dummyNfSec dummyCtx (q + 1) spendExtract A)).eval =
      (PMF.uniformOfFintype (Fin (q + 1))).bind fun j =>
        cfg.mint.sig.keyGen.eval.bind fun kp => cfg.nfSecretGen.eval.bind fun nfSecStar =>
          (ProbOracleComp.runWith
            (fun qry s => ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx kp.1 kp.2
              j.val (cfg.deriveNf nfSecStar) qry s))
            (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
            ⟨[], [], [], [], []⟩).map fun x => (cfg.deriveNf (match spendExtract
              ⟨kp.1, x.1.ctxIss, x.1.chal, x.1.req.nf, x.1.req.debit, x.1.req.cNext⟩ x.1.req.proof
              with | some w => w.nfSec | none => dummyNfSec) == cfg.deriveNf nfSecStar) := by
  simp only [inversionExperiment, actChalBindInverter, ProbOracleComp.eval_runState,
    ProbComp.eval_unifFin, PMF.map, pmf_norm]
  pmf_swap with j kp nfSecStar
  refine congrArg₂ PMF.bind (congrArg (fun O => ProbOracleComp.runWith O (A kp.1 _)
      (⟨[], [], [], [], []⟩ : ActChalBindSimState C)) (funext fun qry => funext fun _ => by
    cases qry <;> rfl)) (funext fun ⟨out, _⟩ => by
      cases spendExtract ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit,
        out.req.cNext⟩ out.req.proof <;> simp only [pmf_norm])

private lemma succProb_simExt_inv_le [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q) :
    Game.succProbability ((actChalBindSimRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          decide (out.req.nf ∈ st.honestNullifiers) &&
            match spendExtract ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
                out.req.proof with
            | none => false | some w => decide (cfg.deriveNf w.nfSec = out.req.nf)) ≤
      (Q : ℝ≥0) * Experiment.succProbability
        (inversionExperiment cfg.nfSecretGen cfg.deriveNf
          (actChalBindInverter cfg mode dummyNfSec dummyCtx Q spendExtract A)) := by
  let invPred :
      (C.PK × C.SK) × (ACT.ChalBindOutput (actTypes C) × ActChalBindSimState C) → Bool :=
    fun ⟨⟨pk, _⟩, out, st⟩ => decide (out.req.nf ∈ st.honestNullifiers) &&
      match spendExtract ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
          out.req.proof with
      | none => false | some w => decide (cfg.deriveNf w.nfSec = out.req.nf)
  change Game.succProbability ((actChalBindSimRun cfg mode dummyNfSec dummyCtx A).map invPred) ≤ _
  have hlenOf : ∀ {kp out st}, (kp, out, st) ∈
      (actChalBindSimRun cfg mode dummyNfSec dummyCtx A).support →
      st.honestNullifiers.length ≤ Q := fun hm => by
    supp_cases hm [actChalBindSimRun] with ⟨_, _, _, hrun, rfl, rfl⟩
    exact actSimExt_honestNullifiers_len_le cfg ⟨dummyNfSec, dummyCtx, 0⟩ _ _ (hQ _ _) hrun
  cases Q with
  | zero =>
    suffices ((actChalBindSimRun cfg mode dummyNfSec dummyCtx A).map invPred) true = 0 by
      simp only [Game.succProbability, this, ENNReal.toNNReal_zero, zero_le]
    rw [Probability.PMF.map_apply_true]
    refine tsum_eq_zero_iff.mpr fun ⟨kp, out, st⟩ => ?_
    by_cases hm : (kp, out, st) ∈ (actChalBindSimRun cfg mode dummyNfSec dummyCtx A).support
    · have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlenOf hm))
      simp only [invPred, he, List.not_mem_nil, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hm, zero_mul]
  | succ q =>
    refine succProb_le_card_mul_unif _ invPred
      (fun j ⟨kp, out, st⟩ =>
        invPred (kp, out, st) && decide (st.honestNullifiers.reverse[j.val]? = some out.req.nf))
      _ _ ?_ ?_ (actChalBindInverter_eval_eq cfg mode dummyNfSec dummyCtx q spendExtract A)
    · rintro ⟨kp, out, st⟩ hm hinv
      simp only [invPred, Bool.and_eq_true, decide_eq_true_eq] at hinv
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (List.mem_reverse.mpr hinv.1)
      exact ⟨⟨idx, Nat.lt_of_lt_of_le (List.length_reverse ▸ hidx) (hlenOf hm)⟩, Finset.mem_univ _,
        by simp only [invPred, hinv.1, hinv.2, decide_true, Bool.and_true,
          List.getElem?_eq_getElem hidx, heq]⟩
    · intro j
      simp only [actChalBindSimRun, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
      have hpre := congrArg (PMF.map fun p => p.1 == p.2)
        (actChalBind_presample_slot cfg mode dummyNfSec dummyCtx spendExtract A kp j.val)
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hpre
      rw [← hpre]
      simp only [PMF.map, Function.comp_def]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st⟩ _ => ?_
      by_cases ha : (invPred (kp, out, st) &&
          decide (st.honestNullifiers.reverse[j.val]? = some out.req.nf)) = true
      · simp only [invPred, Bool.and_eq_true, decide_eq_true_eq] at ha
        cases hext : spendExtract ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit,
            out.req.cNext⟩ out.req.proof with
        | none =>
          simp only [hext, Bool.false_eq_true, and_false] at ha
          exact False.elim ha.1
        | some w =>
          simp only [hext, decide_eq_true_eq] at ha
          simp only [invPred, ha.1.1, ha.1.2, ha.2, hext, decide_true, Bool.and_true,
            ProbOracleComp.presampleRelate, PMF.pure_bind, beq_self_eq_true, le_refl]
      · simp only [Bool.eq_false_iff.mpr ha, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          zero_le]

/-- **(a) Strong `ACT.chalBindExperiment` concrete reduction lemma (for one-way `deriveNf`):**
intermediate extractor-parameterized bound (not an asymptotic PPT theorem; `#7068`) on unmodified
`ACT.chalBindExperiment`, reusing `Cslib.Crypto.inversionExperiment`. Requires `spendSys.Complete`
so every honest `clientSpend` in `G₀` is logged before hopping to simulated proofs (`G₀ = G₀'`). -/
theorem commitProveACT_chalBindExperiment_succProbability_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (hSpend : cfg.spendSys.Complete)
    (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q) :
    Experiment.succProbability (ACT.chalBindExperiment (commitProveACT cfg) mode A) ≤
      secretOpeningZKAdvantage cfg.mint.com (actCombinedSys cfg) actMkWit
        (actChalBindZKDist cfg mode A) +
      (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actChalBindHideDist cfg mode dummyNfSec dummyCtx Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (actChalBindHideDist cfg mode dummyNfSec dummyCtx Q A) true) +
      Experiment.succProbability
        (simExtractFailExperiment cfg.spendSys spendExtract
          (actChalBindSimExtAdv cfg mode dummyNfSec dummyCtx A)) +
      (Q : ℝ≥0) * Experiment.succProbability
        (inversionExperiment cfg.nfSecretGen cfg.deriveNf
          (actChalBindInverter cfg mode dummyNfSec dummyCtx Q spendExtract A)) := by
  have h1 := commitProveACT_chalBindExperiment_le_zk_add_hide_add_sim cfg hSpend mode dummyNfSec
    dummyCtx A hQ
  have hG2Eq : Experiment.succProbability (do
      let (pk, sk) ← cfg.mint.sig.keyGen
      let vk? : Option C.PK :=
        match (generalizing := false) mode with | .pub => some pk | .priv => none
      let (out, st) ←
        ((simulateState (actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ pk sk)
          (A pk vk?)).run ⟨[], [], [], [], []⟩).run cfg.spendSys.simProve
      return decide (out.req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
          out.req.proof &&
        decide (out.req.nf ∈ st.honestNullifiers ∧
          (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
            st.logged)) =
      Game.succProbability ((actChalBindSimRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          decide (out.req.debit ≤ cfg.maxCredit) &&
            cfg.spendSys.verify ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
              out.req.proof &&
            decide (out.req.nf ∈ st.honestNullifiers ∧
              (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
                st.logged)) := by
    rw [Experiment.succProbability]
    congr 1
    simp only [actChalBindSimRun, ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState,
      PMF.map, pmf_norm]
  refine h1.trans ?_
  rw [add_assoc (secretOpeningZKAdvantage _ _ _ _ + _)]
  refine add_le_add le_rfl (hG2Eq.le.trans ((Game.succProbability_bind_pure_le_add
      (actChalBindSimRun cfg mode dummyNfSec dummyCtx A) fun ⟨⟨pk, _⟩, out, st⟩ _ hwin => ?_).trans
    (add_le_add (succProb_simExt_fail_le cfg mode dummyNfSec dummyCtx spendExtract A)
      (succProb_simExt_inv_le cfg mode dummyNfSec dummyCtx spendExtract A hQ))))
  let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
    ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
  cases hext : spendExtract stmt out.req.proof with
  | none => exact Or.inl (by simp only [hwin, hext, stmt, Bool.and_true])
  | some w =>
    by_cases hrel : cfg.spendSys.rel stmt w
    · refine Or.inr ?_
      have hnfEq : cfg.deriveNf w.nfSec = out.req.nf := ((cfg.spendRel_iff _ _).mp hrel).nf_eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      simp only [stmt, hext, hwin.2.1, hnfEq, decide_true, Bool.and_true]
    · exact Or.inl (by simp only [hwin, hext, stmt, hrel, decide_false, Bool.not_false,
        Bool.and_true])

end ChalBind

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let C : ActCarriers :=
      { PK := Unit, SK := Unit, Context := Unit, Challenge := Bool, NfSecret := ℕ,
        Nullifier := ℕ, Com := ActComMsg ℕ Unit, Opening := Unit,
        Target := ActTagPair (ActComMsg ℕ Unit) Unit, Sig := Unit,
        IssueProof := Unit, SpendProof := ActSpendWit ℕ Unit (ActComMsg ℕ Unit) Unit }
    let cfg : ActConfig C :=
      { maxCredit := 10, proofFreeIssue := true, nfSecretGen := pure 7, deriveNf := id,
        mint :=
          { com := ⟨pure (), fun m _ => m⟩
            tag := fun c attr => ⟨c, attr⟩
            sig := ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
            issueProof :=
              { rel := ActIssueRel (C := C) 10 true ⟨pure (), fun m _ => m⟩
                prove := fun _ _ => pure (), verify := fun _ _ => true,
                simProve := fun _ => pure () } }
        spendSys :=
          { rel := ActSpendRel (C := C) 10 true id ⟨pure (), fun m _ => m⟩
              (fun c attr => ⟨c, attr⟩) ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
            prove := fun _ wit => pure wit
            verify := checkActSpendRel (C := C) 10 true id ⟨pure (), fun m _ => m⟩
              (fun c attr => ⟨c, attr⟩) ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
            simProve := fun _ => pure ⟨0, 0, (), 0, false, ⟨0, (), 0⟩, (), 0, 0, ()⟩ }
        issueRel_iff := fun _ _ => Iff.rfl, spendRel_iff := fun _ _ => Iff.rfl }
    let A0 : ACT.ChalBindAdversary (actTypes C) := fun _ _ =>
      pure ⟨⟨0, 0, ⟨0, (), 0⟩, ⟨0, 0, (), 0, false, ⟨0, (), 0⟩, (), 0, 0, ()⟩⟩, (), false⟩
    (colludingReissueChalBindAdv cfg id () false true () (some ())).IsQueryBounded 3 ∧
    Experiment.succProbability
      (ACT.chalBindExperiment (commitProveACT cfg) .pub
        (colludingReissueChalBindAdv cfg id () false true)) = 1 ∧
    Experiment.succProbability
      (ACT.chalBindExperiment (commitProveACT cfg) .priv
        (colludingReissueChalBindAdv cfg id () false true)) = 1 ∧
    Experiment.succProbability (ACT.chalBindExperiment (commitProveACT cfg) .pub A0) < 1 := by
  intro C cfg A0
  have hSpend : cfg.spendSys.Complete := by
    intro s w hrel p hp
    supp_cases hp [cfg]
    exact (checkActSpendRel_eq_true_iff (C := C) ..).mpr hrel
  have hA0 : Experiment.succProbability (ACT.chalBindExperiment (commitProveACT cfg) .pub A0) = 0 :=
    NNReal.eq (by
      simp only [Experiment.succProbability, Game.succProbability, ACT.chalBindExperiment,
        commitProveACT, cfg, A0, ProbOracleComp.runState_pure, StateT.run_pure, ACT.chalBindAccept,
        pmf_norm]
      split <;> simp only [List.not_mem_nil, false_and, decide_false, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, NNReal.coe_zero])
  exact ⟨colludingReissueChalBindAdv_queryBound cfg id () false true () (some ()),
    succProbability_colludingReissueChalBindAdv_eq_one cfg .pub id (fun _ => rfl) (by decide)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) hSpend () Bool.false_ne_true,
    succProbability_colludingReissueChalBindAdv_eq_one cfg .priv id (fun _ => rfl) (by decide)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) hSpend () Bool.false_ne_true,
    hA0.symm ▸ (by norm_num : (0 : ℝ≥0) < 1)⟩

end Cslib.Crypto.AnonymousToken.MintPresent
