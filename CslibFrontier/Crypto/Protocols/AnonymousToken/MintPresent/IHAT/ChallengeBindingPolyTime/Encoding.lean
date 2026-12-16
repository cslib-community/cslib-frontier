/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBinding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.PolyTimeEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level Encodings, Fixed-Width Adapters, and Query Budgets for `IHAT-ChalBind`

Provides the shared word-level encodings, carrier coercions, fixed-nullifier-width adapters,
acceptance predicate, and automatic query-budget extraction used across all five strict-PPT
`IHAT-ChalBind` reductions.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.liftFixedRedeemStmt`,
  `Cslib.Crypto.AnonymousToken.MintPresent.liftRedeemParams`,
  `Cslib.Crypto.AnonymousToken.MintPresent.unliftRedeemParams`,
  `Cslib.Crypto.AnonymousToken.MintPresent.liftClientIssueReply`,
  `Cslib.Crypto.AnonymousToken.MintPresent.liftSimToken`,
  `Cslib.Crypto.AnonymousToken.MintPresent.liftSimState`: structural coercions between
  fixed-width nullifier carriers `wordIhatCarriersOf (BitString w)` and `wordIhatCarriers`.
* `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatChalBindAdversary.toFixedNfTyped`,
  `Cslib.Crypto.AnonymousToken.MintPresent.WordIhatExtractors.toFixedNfRedExtract`: fixed-width
  nullifier typed adapters targeting `cfg.toFixedNfTyped nfLen n ck`.
* `Cslib.Crypto.AnonymousToken.MintPresent.encIhatChalBindSimState`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindSimAcceptWord`: word-level state encoding
  and polynomial-time acceptance predicate matching `ihatChalBindSimAccept`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isCostBounded_sample_bind_support`: support-scoped
  cost-bound preservation for sequencing after `ProbComp` sampling.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatRedeemRel_toFixedNfTyped_iff`,
  `Cslib.Crypto.AnonymousToken.MintPresent.redeemSys_complete_toFixedNfTyped_of_toTyped`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_chalBindExperiment_toTyped_eq_toFixedNfTyped`:
  exact relation, completeness, and `PMF` law equivalence between `cfg.toTyped` and
  `cfg.toFixedNfTyped`.
* `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_ihatChalBindSimAcceptWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatChalBindSimAcceptWord_eq_fixed`: polynomial-time
  certificate and exact agreement of `ihatChalBindSimAcceptWord` with `ihatChalBindSimAccept`.
* `Cslib.Crypto.AnonymousToken.MintPresent.exists_ihatChalBind_queryBound`: derives a unary
  polynomial-time query bound `Q` valid on all supported `(ck, keys)` from
  `IsOraclePPT encIhatChalBindOutput A`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Support-scoped cost-bound helper and carrier coercions -/

/-- Sequencing after a private `ProbComp` sample preserves any external cost budget whenever the
continuation satisfies the budget on all supported sample outcomes. -/
theorem isCostBounded_sample_bind_support {Query α β : Type} {spec : Query → Type}
    {cost : Query → ℕ} {s : ProbComp α} {next : α → ProbOracleComp spec β} {n : ℕ}
    (hnext : ∀ a ∈ (ProbComp.eval s).support,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (next a) n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (ProbOracleComp.sample s >>= next) n := by
  induction s with
  | pure a => exact hnext a (by simp [ProbComp.eval_pure])
  | liftBind k cont ih =>
    have hstep : ProbOracleComp.sample (PFunctor.FreeM.liftBind k cont) >>= next =
        OracleComp.query (Sum.inl k) >>= fun r => ProbOracleComp.sample (cont r) >>= next := by
      change (OracleComp.query (Sum.inl k) >>= fun r => ProbOracleComp.sample (cont r)) >>= next = _
      exact bind_assoc _ _ _
    rw [hstep]
    simpa only [Sum.elim_inl, Nat.add_zero] using
      OracleComp.IsCostBounded.liftBind (Sum.inl k)
        (fun r => ProbOracleComp.sample (cont r) >>= next) n fun r =>
        ih r fun a ha => hnext a (by
          change a ∈ ((PMF.uniformOfFintype (Fin (k + 1))).bind fun r =>
            ProbComp.eval (cont r)).support
          rw [PMF.mem_support_bind_iff]
          exact ⟨r, by simp, ha⟩)

/-- Coerce `IHAT.RedeemParams` from `wordIhatCarriersOf (BitString w)` to `wordIhatTypes`. -/
@[expose] def liftRedeemParams {w : ℕ}
    (p : IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString w)))) :
    IHAT.RedeemParams wordIhatTypes :=
  ⟨p.anchors, p.ctxIss, p.ctxRed, p.chal, p.maxShows⟩

/-- Coerce `IHAT.RedeemParams` from `wordIhatTypes` to `wordIhatCarriersOf (BitString w)`. -/
@[expose] def unliftRedeemParams {w : ℕ} (p : IHAT.RedeemParams wordIhatTypes) :
    IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString w))) :=
  ⟨p.anchors, p.ctxIss, p.ctxRed, p.chal, p.maxShows⟩

/-- Coerce `IHAT.ClientIssueReply` from `wordIhatCarriersOf (BitString w)` to `wordIhatTypes`. -/
@[expose] def liftClientIssueReply {w : ℕ}
    (r : IHAT.ClientIssueReply (ihatTypes (wordIhatCarriersOf (BitString w)))) :
    IHAT.ClientIssueReply wordIhatTypes :=
  ⟨r.tid, r.req, r.resp⟩

/-- Coerce `IHAT.HonestToken` from `wordIhatCarriersOf (BitString w)` to `wordIhatTypes`. -/
@[expose] def liftHonestToken {w : ℕ}
    (ht : IHAT.HonestToken (ihatTypes (wordIhatCarriersOf (BitString w)))) :
    IHAT.HonestToken wordIhatTypes :=
  ⟨ht.pk, ht.ctxIss, ht.token⟩

/-- Coerce `IhatSimToken` from `wordIhatCarriersOf (BitString w)` to `wordIhatCarriers`. -/
@[expose] def liftSimToken {w : ℕ}
    (ht : IhatSimToken (wordIhatCarriersOf (BitString w))) :
    IhatSimToken wordIhatCarriers :=
  ⟨ht.cid, ht.pk, ht.ctxIss, ht.nfKey, ht.c, ht.sig⟩

/-- Lift a fixed-width `BitString w` redemption statement to a word-level `List Bool` statement. -/
@[expose] def liftFixedRedeemStmt {w : ℕ}
    (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString w)) :
    IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨stmt.anchors, stmt.ctxIss, stmt.ctxRed, stmt.chal, stmt.maxShows, List.ofFn stmt.nf⟩

/-- `liftFixedRedeemStmt` is injective. -/
theorem liftFixedRedeemStmt_injective {w : ℕ} :
    Function.Injective (@liftFixedRedeemStmt w) := by
  intro s₁ s₂ h
  cases s₁; cases s₂
  simp only [liftFixedRedeemStmt, IhatRedeemStmt.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, hnf⟩
  cases List.ofFn_injective hnf
  rfl

/-- `liftRedeemParams` and `unliftRedeemParams` cancel on `wordIhatTypes`. -/
@[simp, scoped grind =]
theorem liftRedeemParams_unlift {w : ℕ} (p : IHAT.RedeemParams wordIhatTypes) :
    liftRedeemParams (unliftRedeemParams (w := w) p) = p := rfl

/-- `unliftRedeemParams` and `liftRedeemParams` cancel on fixed-width nullifier types. -/
@[simp, scoped grind =]
theorem unliftRedeemParams_lift {w : ℕ}
    (p : IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString w)))) :
    unliftRedeemParams (liftRedeemParams p) = p := rfl

/-! ### 2. Fixed-nullifier-width adapters -/

/-- Fixed-nullifier-width adapter for `WordIhatExtractors.redExtract`. -/
@[expose] def WordIhatExtractors.toFixedNfRedExtract (ext : WordIhatExtractors) (nfLen : ℕ → ℕ)
    (n : ℕ) (ck : List Bool)
    (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)))
    (pf : List Bool) : Option (IhatRedeemWit (List Bool) (List Bool) (List Bool)) :=
  ext.redExtract n ck (liftFixedRedeemStmt stmt) pf

/-- Fixed-nullifier-width adapter for `WordIhatChalBindAdversary` targeting
`cfg.toFixedNfTyped nfLen n ck`. Out-of-range anchor queries return `none` locally, and an output
whose nullifier does not have length `nfLen n` is mapped to a canonical rejecting dummy output
(`anchors = []`, `maxShows = 0`). -/
@[expose] def WordIhatChalBindAdversary.toFixedNfTyped (A : WordIhatChalBindAdversary)
    (nfLen : ℕ → ℕ) (n : ℕ) (ck : List Bool) (N : ℕ) :
    IHAT.ChalBindAdversary (ihatTypes (wordIhatCarriersOf (BitString (nfLen n)))) N :=
  fun pks => do
    let out ← ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        match wordIhatChalBindQueryDecoder.decode req.2 with
        | .issue anchor ireq ctxIss =>
          if h : anchor < N then
            encSilentOption encBits <$>
              ProbOracleComp.query (IHAT.ChalBindQuery.issue ⟨anchor, h⟩ ireq ctxIss)
          else pure (encSilentOption encBits none)
        | .clientIssue anchor ctxIss =>
          if h : anchor < N then
            (fun r? => encSilentOption encIhatClientIssueReply (r?.map liftClientIssueReply)) <$>
              ProbOracleComp.query (IHAT.ChalBindQuery.clientIssue ⟨anchor, h⟩ ctxIss)
          else pure (encSilentOption encIhatClientIssueReply none)
        | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
          (fun r? => encSilentOption encIhatRedeemRequest
              (r?.map fun rr => ⟨List.ofFn rr.nf, rr.proof⟩)) <$>
            ProbOracleComp.query
              (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows))
      (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
    if out.req.nf.length = nfLen n then
      return ⟨unliftRedeemParams out.params,
        ⟨BitString.ofList (nfLen n) out.req.nf, out.req.proof⟩⟩
    else
      return ⟨⟨[], [], [], [], 0⟩, ⟨BitString.ofList (nfLen n) [], []⟩⟩

/-- `WordIhatChalBindAdversary.toFixedNfTyped` preserves any query budget of `A`. -/
theorem WordIhatChalBindAdversary.toFixedNfTyped_isQueryBounded
    (A : WordIhatChalBindAdversary) (nfLen : ℕ → ℕ) (n : ℕ) (ck : List Bool) {N Q : ℕ}
    (pks : Fin N → List Bool)
    (hQ : (A n (encProd encBits (encList encBits) (ck, List.ofFn pks))).IsQueryBounded Q) :
    (A.toFixedNfTyped nfLen n ck N pks).IsQueryBounded Q := by
  dsimp only [WordIhatChalBindAdversary.toFixedNfTyped]
  refine (ProbOracleComp.IsQueryBounded.simulate (fun req => ?_) hQ).bind_zero_right fun out => by
    split_ifs <;> exact .pure _ 0
  cases wordIhatChalBindQueryDecoder.decode req.2 with
  | issue anchor ireq ctxIss =>
    dsimp only
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    · exact .pure _ 1
  | clientIssue anchor ctxIss =>
    dsimp only
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    · exact .pure _ 1
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- `toFixedNfTyped` and `toTyped` define equivalent redemption relations whenever `cfg.deriveNf`
produces `nfLen n`-bit nullifiers on capped `showIndex` inputs. -/
theorem ihatRedeemRel_toFixedNfTyped_iff (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (n : ℕ)
    (ck : List Bool)
    (hderiveLen : ∀ k ctxRed showIndex, belowCap (cfg.maxShowsCap n) showIndex →
      (cfg.deriveNf n k ctxRed showIndex).length = nfLen n)
    (stmt : IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)))
    (wit : IhatRedeemWit (List Bool) (List Bool) (List Bool)) :
    (cfg.toFixedNfTyped nfLen n ck).redeemSys.rel stmt wit ↔
      (cfg.toTyped n ck).redeemSys.rel (liftFixedRedeemStmt stmt) wit := by
  rw [(cfg.toFixedNfTyped nfLen n ck).redeemRel_iff, (cfg.toTyped n ck).redeemRel_iff]
  constructor
  · rintro ⟨hval, hms, hma, hi, hshow, hnf, hsig⟩
    dsimp only [WordIhatConfig.toFixedNfTyped] at hms hma hnf hsig
    have hbelow : belowCap (cfg.maxShowsCap n) wit.showIndex := by
      cases hcap : cfg.maxShowsCap n with
      | none => trivial
      | some m =>
        exact Nat.lt_of_lt_of_le hshow
          (of_decide_eq_true (by simpa only [hcap, withinCap] using hms))
    have hlen := hderiveLen wit.nfKey stmt.ctxRed wit.showIndex hbelow
    have hnf' : cfg.deriveNf n wit.nfKey stmt.ctxRed wit.showIndex = List.ofFn stmt.nf := by
      have h := congrArg List.ofFn hnf
      simpa only [BitString.ofFn_ofList hlen] using h
    exact ⟨hval, hms, hma, hi, hshow, hnf', hsig⟩
  · rintro ⟨hval, hms, hma, hi, hshow, hnf, hsig⟩
    dsimp only [WordIhatConfig.toTyped, liftFixedRedeemStmt] at hval hms hma hi hshow hnf hsig
    have hnf' : BitString.ofList (nfLen n) (cfg.deriveNf n wit.nfKey stmt.ctxRed wit.showIndex) =
        stmt.nf := by
      rw [hnf, BitString.ofList_ofFn]
    exact ⟨hval, hms, hma, hi, hshow, hnf', hsig⟩

/-- Completeness of `(cfg.toTyped n ck).redeemSys` transfers to
`(cfg.toFixedNfTyped nfLen n ck).redeemSys` whenever `cfg.deriveNf` produces `nfLen n`-bit
nullifiers on capped `showIndex` inputs. -/
theorem redeemSys_complete_toFixedNfTyped_of_toTyped (cfg : WordIhatConfig) (nfLen : ℕ → ℕ)
    (n : ℕ) (ck : List Bool)
    (hderiveLen : ∀ k ctxRed showIndex, belowCap (cfg.maxShowsCap n) showIndex →
      (cfg.deriveNf n k ctxRed showIndex).length = nfLen n)
    (hRed : (cfg.toTyped n ck).redeemSys.Complete) :
    (cfg.toFixedNfTyped nfLen n ck).redeemSys.Complete := fun stmt wit hrel pf hpf =>
  hRed (liftFixedRedeemStmt stmt) wit
    ((ihatRedeemRel_toFixedNfTyped_iff cfg nfLen n ck hderiveLen stmt wit).mp hrel) pf hpf

/-! ### 3. Exact `PMF` law equivalence between `toTyped` and `toFixedNfTyped` -/

private def liftChalBindState {w : ℕ}
    (st : IHAT.ChalBindState (ihatTypes (wordIhatCarriersOf (BitString w)))) :
    IHAT.ChalBindState wordIhatTypes where
  tokens := st.tokens.map liftHonestToken
  honestNullifiers := st.honestNullifiers.map List.ofFn
  logged := st.logged.map fun e => ⟨List.ofFn e.nf, liftRedeemParams e.params⟩

private lemma stateT_bind_apply' {σ : Type} {m : Type → Type} [Monad m] {α β : Type}
    (x : StateT σ m α) (f : α → StateT σ m β) (s : σ) :
    ((x >>= f : StateT σ m β).run s) = (x.run s) >>= fun p => (f p.1).run p.2 := rfl

private lemma stateT_lift_apply' {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : m α) (s : σ) :
    ((StateT.lift x : StateT σ m α).run s) = x >>= fun a => pure (a, s) := rfl

private lemma stateT_pure_apply' {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (a : α) (s : σ) :
    ((pure a : StateT σ m α).run s) = pure (a, s) := rfl

private lemma stateT_get_apply' {σ : Type} {m : Type → Type} [Monad m] (s : σ) :
    ((get : StateT σ m σ).run s) = pure (s, s) := rfl

private lemma stateT_set_apply' {σ : Type} {m : Type → Type} [Monad m] (s' s : σ) :
    ((set s' : StateT σ m PUnit).run s) = pure (PUnit.unit, s') := rfl

/-- Exact `PMF` law equivalence equating `IHAT.chalBindExperiment` at `cfg.toTyped` (with
`A.toTyped`) and at `cfg.toFixedNfTyped` (with `A.toFixedNfTyped`), whenever every honest
`cfg.deriveNf` evaluation on supported keys and capped show indices has length `nfLen n`. -/
theorem eval_chalBindExperiment_toTyped_eq_toFixedNfTyped (cfg : WordIhatConfig) (nfLen : ℕ → ℕ)
    (N : ℕ) (A : WordIhatChalBindAdversary) (n : ℕ) (ck : List Bool)
    (hderiveLen : ∀ k ∈ (ProbComp.eval (cfg.nfKeyGen n)).support, ∀ ctxRed showIndex,
      belowCap (cfg.maxShowsCap n) showIndex →
        (cfg.deriveNf n k ctxRed showIndex).length = nfLen n) :
    ProbComp.eval (IHAT.chalBindExperiment (commitProveIHAT (cfg.toTyped n ck)) N
        (A.toTyped n ck N)) =
      ProbComp.eval (IHAT.chalBindExperiment (commitProveIHAT (cfg.toFixedNfTyped nfLen n ck)) N
        (A.toFixedNfTyped nfLen n ck N)) := by
  simp only [IHAT.chalBindExperiment, WordIhatChalBindAdversary.toTyped,
    WordIhatChalBindAdversary.toFixedNfTyped,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_simulate,
    pmf_norm]
  have hkg : ProbComp.eval (OracleComp.replicateFin N (commitProveIHAT (cfg.toTyped n ck)).keyGen) =
      ProbComp.eval
        (OracleComp.replicateFin N (commitProveIHAT (cfg.toFixedNfTyped nfLen n ck)).keyGen) :=
    rfl
  rw [hkg]
  refine congrArg _ (funext fun keys => ?_)
  let pks : Fin N → List Bool := fun k => (keys k).pk
  let cfgW := cfg.toTyped n ck
  let cfgF := cfg.toFixedNfTyped nfLen n ck
  let oF (req : Unit × List Bool)
      (st : IHAT.ChalBindState (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) :=
    ProbOracleComp.runWith (fun q s => ProbComp.eval ((IHAT.chalBindOracle (commitProveIHAT cfgF)
      keys q).run s))
      (match wordIhatChalBindQueryDecoder.decode req.2 with
      | .issue anchor ireq ctxIss =>
        if h : anchor < N then
          encSilentOption encBits <$>
            ProbOracleComp.query (IHAT.ChalBindQuery.issue ⟨anchor, h⟩ ireq ctxIss)
        else pure (encSilentOption encBits none)
      | .clientIssue anchor ctxIss =>
        if h : anchor < N then
          (fun r? => encSilentOption encIhatClientIssueReply (r?.map liftClientIssueReply)) <$>
            ProbOracleComp.query (IHAT.ChalBindQuery.clientIssue ⟨anchor, h⟩ ctxIss)
        else pure (encSilentOption encIhatClientIssueReply none)
      | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
        (fun r? => encSilentOption encIhatRedeemRequest
            (r?.map fun rr => ⟨List.ofFn rr.nf, rr.proof⟩)) <$>
          ProbOracleComp.query
            (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows)) st
  let oW (req : Unit × List Bool) (st : IHAT.ChalBindState wordIhatTypes) :=
    ProbOracleComp.runWith (fun q s => ProbComp.eval ((IHAT.chalBindOracle (commitProveIHAT cfgW)
      keys q).run s))
      (match wordIhatChalBindQueryDecoder.decode req.2 with
      | .issue anchor ireq ctxIss =>
        if h : anchor < N then
          encSilentOption encBits <$>
            ProbOracleComp.query (IHAT.ChalBindQuery.issue ⟨anchor, h⟩ ireq ctxIss)
        else pure (encSilentOption encBits none)
      | .clientIssue anchor ctxIss =>
        if h : anchor < N then
          encSilentOption encIhatClientIssueReply <$>
            ProbOracleComp.query (IHAT.ChalBindQuery.clientIssue ⟨anchor, h⟩ ctxIss)
        else pure (encSilentOption encIhatClientIssueReply none)
      | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
        encSilentOption encIhatRedeemRequest <$>
          ProbOracleComp.query
            (IHAT.ChalBindQuery.clientRedeem tid anchors ctxRed chal showIndex maxShows)) st
  let inv (st : IHAT.ChalBindState (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) : Prop :=
    ∀ ht ∈ st.tokens, ht.token.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support
  have hinv_pres : ∀ req st, inv st → ∀ a st', (a, st') ∈ (oF req st).support → inv st' := by
    intro req st hst a st' hmem
    cases hq : wordIhatChalBindQueryDecoder.decode req.2 with
    | issue anchor ireq ctxIss =>
      simp only [oF, hq] at hmem
      split_ifs at hmem with hlt
      · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          IHAT.chalBindOracle, stateT_lift_apply', pmf_norm, Prod.map_apply, id_eq] at hmem
        supp_cases hmem
        exact hst
      · simp only [ProbOracleComp.runWith_pure] at hmem
        supp_cases hmem
        exact hst
    | clientIssue anchor ctxIss =>
      simp only [oF, hq] at hmem
      split_ifs at hmem with hlt
      · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          IHAT.chalBindOracle, commitProveIHAT, cfgF, WordIhatConfig.toFixedNfTyped,
          stateT_bind_apply', stateT_lift_apply', pmf_norm, PMF.mem_support_bind_iff] at hmem
        obtain ⟨nfKey, hnfKey, r, _, pf, _, resp?, hresp, hfin⟩ := hmem
        cases resp? with
        | none =>
          simp only [stateT_pure_apply', pmf_norm, Prod.map_apply, id_eq] at hfin
          supp_cases hfin; exact hst
        | some resp =>
          dsimp only at hfin
          split_ifs at hfin
          · simp only [stateT_bind_apply', stateT_get_apply', stateT_set_apply',
              stateT_pure_apply', pmf_norm, Prod.map_apply, id_eq] at hfin
            supp_cases hfin
            intro ht hht
            rcases List.mem_append.mp hht with h1 | h2
            · exact hst ht h1
            · obtain rfl := List.mem_singleton.mp h2
              exact hnfKey
          · simp only [stateT_pure_apply', pmf_norm, Prod.map_apply, id_eq] at hfin
            supp_cases hfin; exact hst
      · simp only [ProbOracleComp.runWith_pure] at hmem
        supp_cases hmem
        exact hst
    | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
      simp only [oF, hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        IHAT.chalBindOracle, PMF.mem_support_map_iff] at hmem
      obtain ⟨⟨_, _⟩, hmem', _, rfl⟩ := hmem
      split_ifs at hmem'
      · simp only [stateT_pure_apply', ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem'
        rcases hmem' with ⟨_, rfl⟩; exact hst
      · simp only [stateT_bind_apply', stateT_get_apply', pmf_norm] at hmem'
        cases htok : st.tokens[tid]? with
        | none =>
          simp only [htok, stateT_pure_apply', ProbComp.eval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨_, rfl⟩; exact hst
        | some ht =>
          simp only [htok, stateT_bind_apply', stateT_lift_apply', pmf_norm,
            PMF.mem_support_bind_iff] at hmem'
          obtain ⟨rreq?, _, hpost⟩ := hmem'
          cases rreq? with
          | none =>
            simp only [stateT_pure_apply', ProbComp.eval_pure, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at hpost
            rcases hpost with ⟨_, rfl⟩; exact hst
          | some rreq =>
            dsimp only at hpost
            cases hv : (commitProveIHAT cfgF).verifyRedeem
                ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ rreq with
            | none =>
              simp only [hv, stateT_pure_apply', ProbComp.eval_pure, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hpost
              rcases hpost with ⟨_, rfl⟩; exact hst
            | some nf =>
              simp only [hv, stateT_bind_apply', stateT_set_apply', stateT_pure_apply', pmf_norm,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hpost
              rcases hpost with ⟨_, rfl⟩; exact hst
  have hstep : ∀ req st, inv st →
      (oF req st).map (fun (a, s') => (a, liftChalBindState s')) =
        oW req (liftChalBindState st) := by
    intro req st hst
    cases hq : wordIhatChalBindQueryDecoder.decode req.2 with
    | issue anchor ireq ctxIss =>
      simp only [oF, oW, hq]
      split_ifs with hlt
      · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          IHAT.chalBindOracle, commitProveIHAT, cfgF, cfgW, WordIhatConfig.toFixedNfTyped,
          WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
          stateT_lift_apply', pmf_norm, Prod.map_apply, id_eq]
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    | clientIssue anchor ctxIss =>
      simp only [oF, oW, hq]
      split_ifs with hlt
      · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          IHAT.chalBindOracle, commitProveIHAT, cfgF, cfgW, WordIhatConfig.toFixedNfTyped,
          WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
          WordSignatureScheme.toScheme, stateT_bind_apply', stateT_lift_apply', pmf_norm]
        refine congrArg _ (funext fun nfKey => congrArg _ (funext fun r =>
          congrArg _ (funext fun pf => ?_)))
        cases cfg.issueSys.verify n ck (encIhatIssueStmt ⟨ctxIss, _⟩) pf
        · simp only [Bool.not_false, ↓reduceIte, stateT_pure_apply', pmf_norm, Prod.map_apply,
            id_eq, Option.map_none]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
          refine congrArg _ (funext fun σ => ?_)
          cases cfg.sig.verify (keys ⟨anchor, hlt⟩).pk _ σ
          · simp only [Bool.false_eq_true, ↓reduceIte, stateT_pure_apply', pmf_norm,
              Prod.map_apply, id_eq, Option.map_none]
          · simp only [↓reduceIte, stateT_bind_apply', stateT_get_apply', stateT_set_apply',
              stateT_pure_apply', pmf_norm, Prod.map_apply, id_eq, liftChalBindState,
              liftClientIssueReply, liftHonestToken, List.length_map, List.map_append,
              List.map_singleton, Option.map_some]
      · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
      simp only [oF, oW, hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        IHAT.chalBindOracle, liftChalBindState, pmf_norm]
      cases hval : IHAT.validAnchorSet anchors with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, stateT_pure_apply', pmf_norm, Prod.map_apply,
          id_eq, Option.map_none]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, stateT_bind_apply',
          stateT_get_apply', pmf_norm, List.getElem?_map]
        cases htok : st.tokens[tid]? with
        | none =>
          simp only [Option.map_none, stateT_pure_apply', pmf_norm, Prod.map_apply, id_eq]
        | some ht =>
          have hnfKey : ht.token.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support :=
            hst ht (List.mem_of_getElem? htok)
          simp only [Option.map_some, liftHonestToken, commitProveIHAT, cfgF, cfgW,
            WordIhatConfig.toFixedNfTyped, WordIhatConfig.toTyped, IhatConfig.withinCaps]
          cases hguard : (withinCap (cfg.maxShowsCap n) maxShows &&
              withinCap (cfg.maxAnchorsCap n) anchors.length && decide (showIndex < maxShows)) with
          | false =>
            simp only [hval, Bool.true_and, hguard, Bool.not_false, ↓reduceIte, stateT_bind_apply',
              stateT_lift_apply', stateT_pure_apply', pmf_norm, Prod.map_apply, id_eq,
              Option.map_none]
          | true =>
            simp only [hval, Bool.true_and, hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
            have hbelow : belowCap (cfg.maxShowsCap n) showIndex := by
              cases hcap : cfg.maxShowsCap n with
              | none => trivial
              | some m =>
                exact Nat.lt_of_lt_of_le hguard.2
                  (of_decide_eq_true (by simpa only [hcap, withinCap] using hguard.1.1))
            have hlen := hderiveLen ht.token.nfKey hnfKey ctxRed showIndex hbelow
            have hof : List.ofFn (BitString.ofList (nfLen n)
                (cfg.deriveNf n ht.token.nfKey ctxRed showIndex)) =
                cfg.deriveNf n ht.token.nfKey ctxRed showIndex := BitString.ofFn_ofList hlen
            cases List.findLastMatchIdx? _ anchors with
            | none =>
              simp only [stateT_bind_apply', stateT_lift_apply', stateT_pure_apply', pmf_norm,
                Prod.map_apply, id_eq, Option.map_none]
            | some idx =>
              simp only [WordPresentationSystem.toPresentationSystem, IhatRedeemStmt.ofParams,
                hof, stateT_bind_apply', stateT_lift_apply', pmf_norm]
              refine congrArg _ (funext fun pf => ?_)
              cases hchk : (decide (1 ≤ maxShows) &&
                  cfg.redeemSys.verify n ck (encIhatRedeemStmt
                    ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows,
                      cfg.deriveNf n ht.token.nfKey ctxRed showIndex⟩) pf) with
              | false =>
                simp only [hguard.1.1, hguard.1.2, Bool.true_and, hchk, Bool.false_eq_true,
                  ↓reduceIte, stateT_pure_apply', pmf_norm, Prod.map_apply, id_eq, Option.map_some,
                  hof]
              | true =>
                simp only [hguard.1.1, hguard.1.2, Bool.true_and, hchk, ↓reduceIte,
                  stateT_bind_apply', stateT_set_apply', stateT_pure_apply', pmf_norm,
                  Prod.map_apply, id_eq, Option.map_some, hof, liftRedeemParams, List.map_cons]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant oF oW liftChalBindState inv
    hinv_pres hstep (A n (encProd encBits (encList encBits) (ck, List.ofFn pks)))
    ⟨[], [], []⟩ (fun _ h => nomatch h)
  change (ProbOracleComp.runWith oW _ _).bind _ = (ProbOracleComp.runWith oF _ _).bind _
  rw [show (⟨[], [], []⟩ : IHAT.ChalBindState wordIhatTypes) =
      liftChalBindState ⟨[], [], []⟩ from rfl, ← hsim, PMF.bind_map]
  refine congrArg _ (funext fun ⟨out, st⟩ => ?_)
  dsimp only [Function.comp_apply]
  by_cases hlen : out.req.nf.length = nfLen n
  · have hof : List.ofFn (BitString.ofList (nfLen n) out.req.nf) = out.req.nf :=
      BitString.ofFn_ofList hlen
    have hmem : (out.req.nf ∈ (liftChalBindState st).honestNullifiers) ↔
        (BitString.ofList (nfLen n) out.req.nf ∈ st.honestNullifiers) := by
      simp only [liftChalBindState, List.mem_map]
      exact ⟨fun ⟨x, hx, hxeq⟩ => List.ofFn_injective (hxeq.trans hof.symm) ▸ hx,
        fun hx => ⟨_, hx, hof⟩⟩
    have hany : ((liftChalBindState st).logged.any fun e =>
          decide (e.nf = out.req.nf ∧ e.params.anchors.Perm out.params.anchors ∧
            e.params.ctxIss = out.params.ctxIss ∧ e.params.ctxRed = out.params.ctxRed ∧
            e.params.chal = out.params.chal ∧ e.params.maxShows = out.params.maxShows)) =
        (st.logged.any fun e =>
          decide (e.nf = BitString.ofList (nfLen n) out.req.nf ∧
            e.params.anchors.Perm (unliftRedeemParams (w := nfLen n) out.params).anchors ∧
            e.params.ctxIss = (unliftRedeemParams (w := nfLen n) out.params).ctxIss ∧
            e.params.ctxRed = (unliftRedeemParams (w := nfLen n) out.params).ctxRed ∧
            e.params.chal = (unliftRedeemParams (w := nfLen n) out.params).chal ∧
            e.params.maxShows = (unliftRedeemParams (w := nfLen n) out.params).maxShows)) := by
      dsimp only [liftChalBindState]
      rw [List.any_map]
      congr 1; funext e
      simp only [Function.comp_apply, liftRedeemParams, unliftRedeemParams]
      have hnf : (List.ofFn e.nf = out.req.nf) ↔ (e.nf = BitString.ofList (nfLen n) out.req.nf) :=
        ⟨fun h => List.ofFn_injective (h.trans hof.symm), fun h => h ▸ hof⟩
      exact decide_eq_decide.mpr (by rw [hnf])
    simp only [hlen, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
    refine congrArg PMF.pure ?_
    unfold IHAT.chalBindAccept
    dsimp only [commitProveIHAT]
    have h1 : (IHAT.validAnchorSet out.params.anchors &&
        IHAT.allHonestAnchors (fun k => (keys k).pk) out.params.anchors &&
        decide (1 ≤ out.params.maxShows)) =
      (IHAT.validAnchorSet (unliftRedeemParams (w := nfLen n) out.params).anchors &&
        IHAT.allHonestAnchors (fun k => (keys k).pk)
          (unliftRedeemParams (w := nfLen n) out.params).anchors &&
        decide (1 ≤ (unliftRedeemParams (w := nfLen n) out.params).maxShows)) := rfl
    have h2 : (IHAT.validAnchorSet out.params.anchors &&
        (cfg.toTyped n ck).withinCaps out.params &&
        decide (1 ≤ out.params.maxShows) &&
        (cfg.toTyped n ck).redeemSys.verify (IhatRedeemStmt.ofParams out.params out.req.nf)
          out.req.proof) =
      (IHAT.validAnchorSet (unliftRedeemParams (w := nfLen n) out.params).anchors &&
        (cfg.toFixedNfTyped nfLen n ck).withinCaps
          (unliftRedeemParams (w := nfLen n) out.params) &&
        decide (1 ≤ (unliftRedeemParams (w := nfLen n) out.params).maxShows) &&
        (cfg.toFixedNfTyped nfLen n ck).redeemSys.verify
          (IhatRedeemStmt.ofParams (unliftRedeemParams (w := nfLen n) out.params)
            (BitString.ofList (nfLen n) out.req.nf)) out.req.proof) := by
      simp only [WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped,
        WordPresentationSystem.toPresentationSystem, IhatConfig.withinCaps,
        IhatRedeemStmt.ofParams, unliftRedeemParams, hof]
      rfl
    rw [h1, h2]
    split_ifs
    · rfl
    · dsimp only
      exact Bool.eq_iff_iff.mpr (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hmem, hany])
    · rfl
  · have hnotmem : out.req.nf ∉ (liftChalBindState st).honestNullifiers := fun hm => by
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
      exact hlen (hx ▸ List.length_ofFn)
    simp only [hlen, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
    refine congrArg PMF.pure ?_
    unfold IHAT.chalBindAccept
    dsimp only [commitProveIHAT]
    have hnil : IHAT.validAnchorSet ([] : List (List Bool)) = false := by
      simp [IHAT.validAnchorSet]
    rw [hnil, Bool.false_and, Bool.false_and, Bool.not_false]
    simp only [↓reduceIte]
    split_ifs
    · rfl
    · dsimp only
      exact Bool.eq_false_iff.mpr fun h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hnotmem h.1
    · rfl

/-! ### 4. Word-level acceptance check and state encoding -/

/-- Framed encoding of `IhatChalBindSimState wordIhatCarriers`. -/
enc_structure encIhatChalBindSimState : IhatChalBindSimState wordIhatCarriers where
  tokens : (encList encIhatSimToken),
  honestNullifiers : (encList encBits),
  logged : (encList encIhatChalBindEntry)

attribute [fun_prop] encIhatChalBindSimState_tokens_polyTime
  encIhatChalBindSimState_honestNullifiers_polyTime encIhatChalBindSimState_logged_polyTime
  encIhatChalBindSimState_mk_polyTime

/-- Word-level `IHAT-ChalBind` winning predicate operating on `pks : List (List Bool)`, matching
`ihatChalBindSimAccept` on `List.ofFn pks`. -/
@[expose] def ihatChalBindSimAcceptWord (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool)
    (pks : List (List Bool)) (st : IhatChalBindSimState wordIhatCarriers)
    (out : IHAT.ChalBindOutput wordIhatTypes) : Bool :=
  IHAT.validAnchorSet out.params.anchors &&
  (out.params.anchors.all fun pk => pks.any fun pk' => decide (pk' = pk)) &&
  withinCap (cfg.maxShowsCap n) out.params.maxShows &&
  withinCap (cfg.maxAnchorsCap n) out.params.anchors.length &&
  decide (1 ≤ out.params.maxShows) &&
  cfg.redeemSys.verify n ck
    (encIhatRedeemStmt (IhatRedeemStmt.ofParams out.params out.req.nf)) out.req.proof &&
  decide (out.req.nf ∈ st.honestNullifiers) &&
  !(st.logged.any fun e =>
    decide (e.nf = out.req.nf) && decide (e.params.anchors.Perm out.params.anchors) &&
      decide (e.params.ctxIss = out.params.ctxIss) &&
      decide (e.params.ctxRed = out.params.ctxRed) &&
      decide (e.params.chal = out.params.chal) &&
      decide (e.params.maxShows = out.params.maxShows))

/-- `ihatChalBindSimAcceptWord` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ihatChalBindSimAcceptWord (cfg : WordIhatConfig)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {ck : γ → List Bool} {pks : γ → List (List Bool)}
    {st : γ → IhatChalBindSimState wordIhatCarriers}
    {out : γ → IHAT.ChalBindOutput wordIhatTypes}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hpks : ComputableInPolyTime pks encIn (encList encBits))
    (hst : ComputableInPolyTime st encIn encIhatChalBindSimState)
    (hout : ComputableInPolyTime out encIn encIhatChalBindOutput) :
    ComputableInPolyTime
      (fun x => ihatChalBindSimAcceptWord cfg (n x) (ck x) (pks x) (st x) (out x))
      encIn encBool := by
  have hallHonest : ComputableInPolyTime
      (fun x => (out x).params.anchors.all fun pk => (pks x).any fun pk' => decide (pk' = pk))
      encIn encBool := by
    refine ComputableInPolyTime.allWith (encA := encBits)
      (test := fun q : γ × List Bool => (pks q.1).any fun pk' => decide (pk' = q.2)) ?_
      ComputableInPolyTime.id'
      (encIhatRedeemParams_anchors_polyTime (encIhatChalBindOutput_params_polyTime hout))
    refine ComputableInPolyTime.anyWith (encA := encBits)
      (test := fun q : (γ × List Bool) × List Bool => decide (q.2 = q.1.2)) ?_
      ComputableInPolyTime.id' (hpks.comp (ComputableInPolyTime.fst _ _))
    realize_ppt
  have hanyLog : ComputableInPolyTime
      (fun x => (st x).logged.any fun e =>
        decide (e.nf = (out x).req.nf) &&
          decide (e.params.anchors.Perm (out x).params.anchors) &&
          decide (e.params.ctxIss = (out x).params.ctxIss) &&
          decide (e.params.ctxRed = (out x).params.ctxRed) &&
          decide (e.params.chal = (out x).params.chal) &&
          decide (e.params.maxShows = (out x).params.maxShows))
      encIn encBool := by
    refine ComputableInPolyTime.anyWith (encA := encIhatChalBindEntry)
      (test := fun q : γ × IHAT.ChalBindEntry wordIhatTypes =>
        decide (q.2.nf = (out q.1).req.nf) &&
          decide (q.2.params.anchors.Perm (out q.1).params.anchors) &&
          decide (q.2.params.ctxIss = (out q.1).params.ctxIss) &&
          decide (q.2.params.ctxRed = (out q.1).params.ctxRed) &&
          decide (q.2.params.chal = (out q.1).params.chal) &&
          decide (q.2.params.maxShows = (out q.1).params.maxShows)) ?_
      ComputableInPolyTime.id' (encIhatChalBindSimState_logged_polyTime hst)
    realize_ppt
  realize_ppt [ihatChalBindSimAcceptWord]

/-- Lift a fixed-width `IhatChalBindSimState` to a word-level `IhatChalBindSimState`. -/
@[expose] def liftSimState {w : ℕ}
    (st : IhatChalBindSimState (wordIhatCarriersOf (BitString w))) :
    IhatChalBindSimState wordIhatCarriers where
  tokens := st.tokens.map liftSimToken
  honestNullifiers := st.honestNullifiers.map List.ofFn
  logged := st.logged.map fun e => ⟨List.ofFn e.nf, liftRedeemParams e.params⟩

/-- `ihatChalBindSimAcceptWord` agrees identically with `ihatChalBindSimAccept` on
`cfg.toFixedNfTyped nfLen n ck` whenever `out.req.nf.length = nfLen n`, and evaluates to `false`
on both sides when `out.req.nf.length ≠ nfLen n`. -/
theorem ihatChalBindSimAcceptWord_eq_fixed (cfg : WordIhatConfig) (nfLen : ℕ → ℕ)
    (n : ℕ) (ck : List Bool) {N : ℕ} (pks : Fin N → List Bool)
    (st : IhatChalBindSimState (wordIhatCarriersOf (BitString (nfLen n))))
    (out : IHAT.ChalBindOutput wordIhatTypes) :
    ihatChalBindSimAcceptWord cfg n ck (List.ofFn pks) (liftSimState st) out =
      ihatChalBindSimAccept (cfg.toFixedNfTyped nfLen n ck) pks st
        (if out.req.nf.length = nfLen n then
          ⟨unliftRedeemParams out.params,
            ⟨BitString.ofList (nfLen n) out.req.nf, out.req.proof⟩⟩
        else
          ⟨⟨[], [], [], [], 0⟩, ⟨BitString.ofList (nfLen n) [], []⟩⟩) := by
  have hallHon :
      (out.params.anchors.all fun pk => (List.ofFn pks).any fun pk' => decide (pk' = pk)) =
        IHAT.allHonestAnchors pks out.params.anchors := by
    unfold IHAT.allHonestAnchors
    congr 1; funext pk
    rw [List.ofFn_eq_map, List.any_map]
    rfl
  by_cases hlen : out.req.nf.length = nfLen n
  · have hof : List.ofFn (BitString.ofList (nfLen n) out.req.nf) = out.req.nf :=
      BitString.ofFn_ofList hlen
    have hmem : decide (out.req.nf ∈ (liftSimState st).honestNullifiers) =
        decide (BitString.ofList (nfLen n) out.req.nf ∈ st.honestNullifiers) := by
      refine decide_eq_decide.mpr ?_
      simp only [liftSimState, List.mem_map]
      exact ⟨fun ⟨x, hx, hxeq⟩ => List.ofFn_injective (hxeq.trans hof.symm) ▸ hx,
        fun hx => ⟨_, hx, hof⟩⟩
    have hany : ((liftSimState st).logged.any fun e =>
          decide (e.nf = out.req.nf) && decide (e.params.anchors.Perm out.params.anchors) &&
            decide (e.params.ctxIss = out.params.ctxIss) &&
            decide (e.params.ctxRed = out.params.ctxRed) &&
            decide (e.params.chal = out.params.chal) &&
            decide (e.params.maxShows = out.params.maxShows)) =
        (st.logged.any fun e =>
          decide (e.nf = BitString.ofList (nfLen n) out.req.nf ∧
            e.params.anchors.Perm (unliftRedeemParams (w := nfLen n) out.params).anchors ∧
            e.params.ctxIss = (unliftRedeemParams (w := nfLen n) out.params).ctxIss ∧
            e.params.ctxRed = (unliftRedeemParams (w := nfLen n) out.params).ctxRed ∧
            e.params.chal = (unliftRedeemParams (w := nfLen n) out.params).chal ∧
            e.params.maxShows = (unliftRedeemParams (w := nfLen n) out.params).maxShows)) := by
      dsimp only [liftSimState]
      rw [List.any_map]
      congr 1; funext e
      simp only [Function.comp_apply, liftRedeemParams, unliftRedeemParams, ← Bool.decide_and]
      have hnf : (List.ofFn e.nf = out.req.nf) ↔ (e.nf = BitString.ofList (nfLen n) out.req.nf) :=
        ⟨fun h => List.ofFn_injective (h.trans hof.symm), fun h => h ▸ hof⟩
      exact decide_eq_decide.mpr (by simp only [hnf, and_assoc])
    simp only [ihatChalBindSimAcceptWord, ihatChalBindSimAccept, hlen, ↓reduceIte, hallHon,
      WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem,
      IhatConfig.withinCaps, IhatRedeemStmt.ofParams]
    rw [hmem, hany]
    simp only [unliftRedeemParams, hof, Bool.and_assoc]
    rfl
  · have hnotmem : out.req.nf ∉ st.honestNullifiers.map List.ofFn := by
      intro hm
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
      exact hlen (hx ▸ List.length_ofFn)
    simp only [ihatChalBindSimAcceptWord, ihatChalBindSimAccept, hlen, ↓reduceIte,
      IHAT.validAnchorSet, List.isEmpty_nil, Bool.not_true, Bool.false_and, liftSimState,
      hnotmem, decide_false, Bool.and_false]

/-! ### 5. Automatic polynomial-time query-budget extraction -/

private lemma length_encList_bits_le_of_all_le {xs : List (List Bool)} {B : ℕ}
    (h : ∀ x ∈ xs, x.length ≤ B) :
    (encList encBits xs).length ≤ xs.length * (2 * B + 1) := by
  induction xs with
  | nil => simp [encList]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have htl := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    have hcons : (encList encBits (x :: xs)).length =
        2 * x.length + 1 + (encList encBits xs).length := by
      simp [encList, length_delimit]
    rw [hcons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Derive a unary polynomial-time query bound `Q : ℕ → ℕ` from
`IsOraclePPT encIhatChalBindOutput A` and unary polynomial-time `numKeys` covering every supported
`(ck, keys)` pair at security parameter `n`. -/
theorem exists_ihatChalBind_queryBound (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    {A : WordIhatChalBindAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatChalBindOutput A) :
    ∃ Q : ℕ → ℕ,
      ComputableInPolyTime Q encUnary encUnary ∧
      ∀ n, ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
        ∀ keys : List (List Bool × List Bool),
          keys ∈ (ProbComp.eval (OracleComp.replicate (numKeys n) (cfg.sig.keyGen n))).support →
            (A n (encProd encBits (encList encBits) (ck, keys.map Prod.fst))).IsQueryBounded
              (Q n) := by
  obtain ⟨cA, dA, hqb⟩ := hA.on.query_bounds
  obtain ⟨cCk, dCk, hckLen⟩ := cfg.com.keyGen_ppt.length_le
  obtain ⟨cPk, dPk, hpkLen⟩ := cfg.sig.keyGen_ppt.length_le
  let ckCap (n : ℕ) : ℕ := cCk * (n + 1) ^ dCk
  let pkCap (n : ℕ) : ℕ := cPk * (n + 1) ^ dPk
  let auxCap (n : ℕ) : ℕ := 2 * ckCap n + 1 + numKeys n * (2 * pkCap n + 1)
  let Q (n : ℕ) : ℕ := cA * (2 * n + 1 + auxCap n + 1) ^ dA
  have hQpoly : ComputableInPolyTime Q encUnary encUnary := by
    dsimp only [Q, auxCap, ckCap, pkCap]
    realize_ppt
  refine ⟨Q, hQpoly, fun n ck hck keys hkeys => ?_⟩
  have hck' : ck.length ≤ ckCap n := by
    have h := hckLen n ck hck
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using h
  have hlenKeys : keys.length = numKeys n ∧
      ∀ kp ∈ keys, kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support := by
    have hmem := hkeys
    rw [← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
    obtain ⟨f, hf, rfl⟩ := hmem
    refine ⟨List.length_ofFn, fun kp hkp => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hkp
    exact (ProbComp.mem_support_replicateFin_iff _ _ _).mp hf i
  have hpkAll : ∀ pk ∈ keys.map Prod.fst, pk.length ≤ pkCap n := by
    intro pk hpk
    obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hpk
    have h := hpkLen n kp (hlenKeys.2 kp hkp)
    simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply] at h
    have : kp.1.length ≤ 2 * kp.1.length + 1 + kp.2.length := by omega
    exact this.trans h
  have hlistLen : (encList encBits (keys.map Prod.fst)).length ≤
      numKeys n * (2 * pkCap n + 1) := by
    have h := length_encList_bits_le_of_all_le hpkAll
    simpa only [List.length_map, hlenKeys.1] using h
  have hauxLen :
      (encProd encBits (encList encBits) (ck, keys.map Prod.fst)).length ≤ auxCap n := by
    simp only [length_encProd, encBits_apply, auxCap]
    omega
  have hbound := (hqb (n, encProd encBits (encList encBits) (ck, keys.map Prod.fst))).1
  refine hbound.mono ?_
  dsimp only [Q]
  refine Nat.mul_le_mul_left cA (Nat.pow_le_pow_left ?_ dA)
  rw [length_encProd, encUnary_apply, List.length_replicate]
  simp only [encBits_apply]
  omega

/-! ### 5. Shared encoding-length and `simulateState` helpers -/

/-- Binary natural-number encoding `encNat m` has bit-length at most `m + 1`. -/
theorem length_encNat_le_self_add_one (m : ℕ) : (encNat m).length ≤ m + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))

/-- Both components of `keys.getD i ([], [])` are length-bounded by the framed encoding of
`keys`. -/
theorem length_encList_getD_pair_le {keys : List (List Bool × List Bool)} (i : ℕ) :
    (keys.getD i ([], [])).1.length ≤ (encList (encProd encBits encBits) keys).length ∧
    (keys.getD i ([], [])).2.length ≤ (encList (encProd encBits encBits) keys).length := by
  induction keys generalizing i with
  | nil => simp [List.getD]
  | cons kp ks ih =>
    have hcons : (encList (encProd encBits encBits) (kp :: ks)).length =
        2 * (encProd encBits encBits kp).length + 1 +
          (encList (encProd encBits encBits) ks).length := by
      simp only [length_encList, List.map_cons, List.sum_cons]
    cases i with
    | zero =>
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hpair : (encProd encBits encBits kp).length = 2 * kp.1.length + 1 + kp.2.length := by
        simp only [length_encProd, encBits_apply]
      omega
    | succ i =>
      have ⟨h1, h2⟩ := ih i
      simp only [List.getD, List.getElem?_cons_succ] at h1 h2 ⊢
      omega

/-- Any element `x ∈ xs` has encoding length at most the framed list encoding length of `xs`. -/
theorem length_encList_mem_le {α : Type} {enc : α ↪ List Bool} {xs : List α} {x : α}
    (hx : x ∈ xs) : (enc x).length ≤ (encList enc xs).length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    have hcons : (encList enc (y :: ys)).length =
        2 * (enc y).length + 1 + (encList enc ys).length := by
      simp only [length_encList, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Appending one simulated token to `IhatChalBindSimState.tokens` increases its framed encoding
length by `4 * (encIhatSimToken tok).length + 2`. -/
theorem length_encIhatChalBindSimState_append_token
    (sim : IhatChalBindSimState wordIhatCarriers) (tok : IhatSimToken wordIhatCarriers) :
    (encIhatChalBindSimState { sim with tokens := sim.tokens ++ [tok] }).length =
      (encIhatChalBindSimState sim).length + 4 * (encIhatSimToken tok).length + 2 := by
  have happ : (encList encIhatSimToken (sim.tokens ++ [tok])).length =
      (encList encIhatSimToken sim.tokens).length + (2 * (encIhatSimToken tok).length + 1) := by
    simp only [length_encList, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
  simp only [encIhatChalBindSimState_apply, length_encProd, happ]
  omega

/-- Prepending one redeem nullifier and entry to `IhatChalBindSimState` increases its framed
encoding length linearly in `nf` and `⟨nf, params⟩`. -/
theorem length_encIhatChalBindSimState_cons_redeem
    (sim : IhatChalBindSimState wordIhatCarriers) (nf : List Bool)
    (params : IHAT.RedeemParams wordIhatTypes) :
    (encIhatChalBindSimState { sim with
        honestNullifiers := nf :: sim.honestNullifiers
        logged := ⟨nf, params⟩ :: sim.logged }).length =
      (encIhatChalBindSimState sim).length +
        4 * nf.length + 2 +
        (2 * (encIhatChalBindEntry ⟨nf, params⟩).length + 1) := by
  have h1 : (encList encBits (nf :: sim.honestNullifiers)).length =
      2 * nf.length + 1 + (encList encBits sim.honestNullifiers).length := by
    simp only [length_encList, List.map_cons, List.sum_cons, encBits_apply]
  have h2 : (encList encIhatChalBindEntry (⟨nf, params⟩ :: sim.logged)).length =
      2 * (encIhatChalBindEntry ⟨nf, params⟩).length + 1 +
        (encList encIhatChalBindEntry sim.logged).length := by
    simp only [length_encList, List.map_cons, List.sum_cons]
  simp only [encIhatChalBindSimState_apply, length_encProd, h1, h2]
  omega

/-- Running `ProbOracleComp.simulateState` under `ProbOracleComp.runWith` folds the inner stateful
handler into the outer oracle over the product state `Hidden × External`. -/
theorem runWith_simulateState {Query Query' Hidden External α : Type}
    {spec : Query → Type} {spec' : Query' → Type}
    (inner : (q : Query) → StateT Hidden (ProbOracleComp spec') (spec q))
    (oracle : (q : Query') → StateT External PMF (spec' q))
    (program : ProbOracleComp spec α) (hidden : Hidden) (external : External) :
    ProbOracleComp.runWith oracle ((ProbOracleComp.simulateState inner program).run hidden)
        external =
      (ProbOracleComp.runWith (fun q state =>
          (ProbOracleComp.runWith oracle ((inner q).run state.1) state.2).map
            (fun ⟨⟨a, b⟩, c⟩ => (a, b, c))) program (hidden, external)).map
        (fun ⟨a, b, c⟩ => ((a, b), c)) :=
  ProbOracleComp.runWith_run_interpret inner oracle program hidden external

/-- Evaluating a stateless `ProbOracleComp.run` equals the first marginal of
`ProbOracleComp.runWith` against the corresponding memoryless `Unit`-state oracle. -/
theorem eval_run_eq_runWith_unit {Query α : Type} {spec : Query → Type}
    (O : (q : Query) → ProbComp (spec q)) (prog : ProbOracleComp spec α) :
    ProbComp.eval (prog.run O) =
      (ProbOracleComp.runWith (fun q () => (ProbComp.eval (O q)).map (·, ())) prog ()).map
        Prod.fst := by
  rw [ProbOracleComp.eval_run, ProbOracleComp.runWith_memoryless, PMF.map_comp,
    OracleComp.evalWith_eq_interpret]
  exact (PMF.map_id _).symm

/-- Last Anchor index in `anchors` whose signature verification accepts `(tgt, sig)`. -/
@[expose] def findLastSigIdx (cfg : WordIhatConfig) (tgt sig : List Bool)
    (anchors : List (List Bool)) : Option ℕ :=
  List.findLastMatchIdx? (fun pk => cfg.sig.verify pk tgt sig) anchors

/-- `findLastSigIdx` is computable in plain polynomial time (returning a binary-encoded optional
index matching `IhatRedeemAux.anchorIdx`). -/
@[fun_prop]
theorem computableInPolyTime_findLastSigIdx (cfg : WordIhatConfig) :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × List (List Bool) =>
      findLastSigIdx cfg p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) (encList encBits)) (encSilentOption encNat) := by
  have hun : ComputableInPolyTime (fun p : (List Bool × List Bool) × List (List Bool) =>
      findLastSigIdx cfg p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) (encList encBits)) (encSilentOption encUnary) :=
    computableInPolyTime_findLastMatchIdxWithInput (ComputableInPolyTime.snd _ _) (by
      have _ := cfg.sig.verify_polyTime
      realize_ppt)
  have hbin : ComputableInPolyTime (fun p : (List Bool × List Bool) × List (List Bool) =>
      (findLastSigIdx cfg p.1.1 p.1.2 p.2).elim none fun i => some i)
      (encProd (encProd encBits encBits) (encList encBits)) (encSilentOption encNat) :=
    ComputableInPolyTime.optionElimWithInput hun (ComputableInPolyTime.const none)
      ((ComputableInPolyTime.optionSome encNat).comp
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  exact hbin.of_enc_eq fun p => by cases findLastSigIdx cfg p.1.1 p.1.2 p.2 <;> rfl

/-- `ihatChalBindSimAcceptWord` on `List.ofFn pks` agrees identically with `ihatChalBindSimAccept`
at `cfg.toTyped n ck`. -/
theorem ihatChalBindSimAcceptWord_eq_toTyped (cfg : WordIhatConfig) (n : ℕ) (ck : List Bool)
    {N : ℕ} (pks : Fin N → List Bool)
    (st : IhatChalBindSimState wordIhatCarriers) (out : IHAT.ChalBindOutput wordIhatTypes) :
    ihatChalBindSimAcceptWord cfg n ck (List.ofFn pks) st out =
      ihatChalBindSimAccept (cfg.toTyped n ck) pks st out := by
  have hall : (out.params.anchors.all fun pk =>
      (List.ofFn pks).any fun pk' => decide (pk' = pk)) =
      IHAT.allHonestAnchors pks out.params.anchors := by
    unfold IHAT.allHonestAnchors
    congr 1; funext pk; rw [List.ofFn_eq_map, List.any_map]; rfl
  have hany : (st.logged.any fun e =>
        decide (e.nf = out.req.nf) && decide (e.params.anchors.Perm out.params.anchors) &&
          decide (e.params.ctxIss = out.params.ctxIss) &&
          decide (e.params.ctxRed = out.params.ctxRed) &&
          decide (e.params.chal = out.params.chal) &&
          decide (e.params.maxShows = out.params.maxShows)) =
      (st.logged.any fun e =>
        decide (e.nf = out.req.nf ∧ e.params.anchors.Perm out.params.anchors ∧
          e.params.ctxIss = out.params.ctxIss ∧ e.params.ctxRed = out.params.ctxRed ∧
          e.params.chal = out.params.chal ∧ e.params.maxShows = out.params.maxShows)) := by
    congr 1; funext e
    simp only [← Bool.decide_and]
    exact decide_eq_decide.mpr (by simp only [and_assoc])
  unfold ihatChalBindSimAcceptWord ihatChalBindSimAccept
  dsimp only [WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
    IhatConfig.withinCaps, IhatRedeemStmt.ofParams]
  rw [hall, hany]
  exact Bool.eq_iff_iff.mpr (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc])

end Cslib.Crypto.AnonymousToken.MintPresent
