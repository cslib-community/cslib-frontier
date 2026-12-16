/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.ChallengeBinding.Hops
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Redemption Challenge Binding (`IHAT-ChalBind`) for Commit-and-Prove IHAT

Concrete finite-query reduction of `IHAT.chalBindExperiment (commitProveIHAT cfg) N A` (including
colluding-client `.issue` queries and `List.Perm` Anchor-Set comparison) through a five-step game
sequence:

1. **Secret-opening zero-knowledge (`G₀ → G₁`):** proved in
   `CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/ChallengeBinding/Hops.lean`,
   replacing honest issuance and redemption proofs with simulated proofs via
   `secretOpeningZKAdvantage` on `ihatCombinedSys cfg` (using `cfg.redeemSys.Complete`).
2. **Adaptive multi-commitment hiding (`G₁ → G₂`):** switches each honest token commitment from its
   real `(nfKey, ctxIss)` payload to `dummyMsg` via `Commitment.adaptiveMultiCommit_hiding_eq`
   with exact factor `Q`.
3. **Multi-key lazy PRF (`G₂ → G₃`):** replaces per-token nullifier derivation `cfg.deriveEval`
   with independent lazy uniform random functions via `PRF.multiKeyPrf_advantage_eq` with exact
   factor `Q`.
4. **Fresh-statement simulation-extractability (`G₃` split):** every winning output in `G₃` has a
   statement strictly absent from the `simProve` query log
   (`ihatRedeemStmt_fresh_of_not_perm_match`), so either `redExtract` fails in
   `simExtractFailExperiment` or it extracts a valid `IhatRedeemRel` witness matching one of the at
   most `Q` freshly sampled nullifiers in `rfCache`.
5. **Uniform-target preimage guessing (`G₃` extraction → `deriveTargetPreimageExperiment`):**
   guessing the cache-miss index `j* < Q` and planting the uniform target `nfStar` reduces valid
   extraction to `deriveTargetPreimageExperiment` with factor `Q`.

Reduction definitions, query-budget and query-predicate certificates, and the `G₀`/`G₁` ZK hops
are re-exported from
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/ChallengeBinding/Hops.lean`.

## Scope

All security statements here are **original concrete, finite, query-bounded reduction lemmas** over
`ProbComp` and `ProbOracleComp`, parameterized by an explicit straight-line extractor `redExtract`
with an extractor-independent simulation-extractability adversary `ihatChalBindSimExtAdv` on the
right-hand side. No asymptotic PPT runtime certificates are claimed (tracked under `#7068`).

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT_chalBindExperiment_succProbability_le`:
  concrete five-term challenge-binding reduction lemma for `commitProveIHAT`.

## References

* [*VOLE-IHAT*][VOLEIHAT2026], Security / Redemption Challenge Binding (`IHAT-ChalBind`).
* [*vole-mole*][VoleMole2026], Concrete bounded-wire IHAT challenge-binding parameters.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.ProbOracleComp (simulateState)
open Cslib.Crypto.Commitment (MultiCommitCont slotHidingReduction)
open Cslib.Crypto.PRF (MultiKeyPrfQuery multiKeyPrfReduction prfAdvantage)
open scoped ENNReal NNReal

section ChalBind

variable {C : IhatCarriers} [DecidableEq C.PK]

/-! ### Shared simulation helpers for `IHAT-ChalBind` game hops -/

omit [DecidableEq C.PK] in
private lemma mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β}
    {l : List (α × β)} (h : l.lookup k = some v) : (k, v) ∈ l := by
  rw [List.lookup_eq_map_find?, Option.map_eq_some_iff] at h
  obtain ⟨⟨k', v'⟩, hfind, rfl⟩ := h
  have hk := List.find?_some hfind
  exact beq_iff_eq.mp hk ▸ List.mem_of_find?_eq_some hfind

private lemma pmf_bind_eq_map_of_map {α β γ : Type} {μ : PMF α} {ν : PMF β}
    {F : α → PMF γ} {f : α → β} {G : β → γ}
    (hF : ∀ a, F a = PMF.pure (G (f a))) (hμ : μ.map f = ν) :
    μ.bind F = ν.map G := by
  rw [← hμ, PMF.map_comp, PMF.map]
  exact congrArg (PMF.bind μ) (funext hF)

private lemma runWith_simulation_of_qb_inv {Query α σ₁ σ₂ : Type} {spec : Query → Type}
    (o₁ : (q : Query) → StateT σ₁ PMF (spec q))
    (o₂ : (q : Query) → StateT σ₂ PMF (spec q))
    (relate : σ₁ → PMF σ₂) (inv : ℕ → σ₁ → Prop)
    (hstep : ∀ rem q s, inv (rem + 1) s →
      (o₁ q s).bind (fun (a, s') => (relate s').map (a, ·)) = (relate s).bind (o₂ q) ∧
      ∀ a s', (a, s') ∈ (o₁ q s).support → inv rem s')
    {program : ProbOracleComp spec α} {rem : ℕ} (hq : program.IsQueryBounded rem)
    {s : σ₁} (hs : inv rem s) :
    (ProbOracleComp.runWith o₁ program s).bind (fun (a, s') => (relate s').map (a, ·)) =
      (relate s).bind (ProbOracleComp.runWith o₂ program) := by
  induction hq generalizing s with
  | pure a rem =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    rfl
  | liftBind q cont rem _ ih =>
    cases q with
    | inl n =>
      simp only [Sum.elim_inl, Nat.add_zero] at hs
      change (ProbOracleComp.runWith o₁ (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont)
        s).bind _ = (relate s).bind fun t => ProbOracleComp.runWith o₂
          (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) t
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm,
        Function.comp_def]
      rw [show (fun x => (ProbOracleComp.runWith o₁ (cont x) s).bind fun (a, s') =>
          (relate s').map (a, ·)) = fun x => (relate s).bind (ProbOracleComp.runWith o₂ (cont x))
        from funext fun x => ih x hs]
      exact PMF.bind_comm _ _ _
    | inr q =>
      simp only [Sum.elim_inr] at hs
      change (ProbOracleComp.runWith o₁ (ProbOracleComp.query q >>= cont) s).bind _ =
        (relate s).bind (ProbOracleComp.runWith o₂ (ProbOracleComp.query q >>= cont))
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
      have hcomm := (hstep rem q s hs).1
      have hpres := (hstep rem q s hs).2
      calc (o₁ q s).bind (fun x => (ProbOracleComp.runWith o₁ (cont x.1) x.2).bind
            (fun (a, s') => (relate s').map (a, ·)))
          = (o₁ q s).bind (fun x => (relate x.2).bind (ProbOracleComp.runWith o₂ (cont x.1))) :=
            Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ hm => ih a (hpres a s' hm)
        _ = ((o₁ q s).bind (fun (a, s') => (relate s').map (a, ·))).bind
              (fun y => ProbOracleComp.runWith o₂ (cont y.1) y.2) := by
            simp only [pmf_norm]
        _ = (relate s).bind (fun t => (o₂ q t).bind
              (fun y => ProbOracleComp.runWith o₂ (cont y.1) y.2)) := by
            rw [hcomm, PMF.bind_bind]


/-! ### Unified dummy-commitment PMF step for `G₂'`, `G₃`, `G₃_fun`, `G₃_flat`, and `G₃_logged` -/

private noncomputable def dummySimStep {Extra : Type} (cfg : IhatConfig C) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (doDerive : ℕ → IhatDeriveArg C.Context → Extra → PMF (C.Nullifier × Extra))
    (doLog : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier → C.RedeemProof → Extra → Extra)
    (q : IHAT.ChalBindQuery (ihatTypes C) N) (s : IhatChalBindSimState C × Extra) :
    PMF (IHAT.chalBindReply (ihatTypes C) q × (IhatChalBindSimState C × Extra)) :=
  match q with
  | .issue anchor req ctxIss =>
    if !cfg.mint.issueProof.verify ⟨ctxIss, req.c⟩ req.proof then PMF.pure (none, s)
    else (cfg.mint.sig.sign (keys anchor).2 (cfg.mint.tag req.c ctxIss)).eval.map fun σ =>
      (some σ, s)
  | .clientIssue anchor ctxIss =>
    let kp := keys anchor
    cfg.mint.com.openSample.eval.bind fun r =>
      let c := cfg.mint.com.eval dummyMsg r
      (cfg.mint.issueProof.simProve ⟨ctxIss, c⟩).eval.bind fun pf =>
        if !cfg.mint.issueProof.verify ⟨ctxIss, c⟩ pf then PMF.pure (none, s)
        else (cfg.mint.sig.sign kp.2 (cfg.mint.tag c ctxIss)).eval.bind fun σ =>
          if !cfg.mint.sig.verify kp.1 (cfg.mint.tag c ctxIss) σ then PMF.pure (none, s)
          else
            let tid := s.1.tokens.length
            PMF.pure (some ⟨tid, ⟨c, pf⟩, σ⟩,
              { s.1 with tokens := s.1.tokens ++ [⟨0, kp.1, ctxIss, dummyMsg.nfKey, c, σ⟩] }, s.2)
  | .clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    match s.1.tokens[tid]? with
    | none => PMF.pure (none, s)
    | some ht =>
      let params : IHAT.RedeemParams (ihatTypes C) := ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
      if !(IHAT.validAnchorSet anchors && cfg.withinCaps params &&
          decide (showIndex < maxShows)) then PMF.pure (none, s)
      else
        let tgt := cfg.mint.tag ht.c ht.ctxIss
        match List.findLastMatchIdx? (fun pk => cfg.mint.sig.verify pk tgt ht.sig) anchors with
        | none => PMF.pure (none, s)
        | some _ =>
          (doDerive tid ⟨ctxRed, showIndex⟩ s.2).bind fun (nf, e') =>
            let stmt := IhatRedeemStmt.ofParams params nf
            (cfg.redeemSys.simProve stmt).eval.map fun pf =>
              (some ⟨nf, pf⟩,
                { s.1 with
                  honestNullifiers := nf :: s.1.honestNullifiers
                  logged := ⟨nf, params⟩ :: s.1.logged }, doLog stmt pf e')

private lemma dummySimStep_mem_support {Extra : Type} (cfg : IhatConfig C) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (doDerive : ℕ → IhatDeriveArg C.Context → Extra → PMF (C.Nullifier × Extra))
    (doLog : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier → C.RedeemProof → Extra → Extra)
    (q : IHAT.ChalBindQuery (ihatTypes C) N) (st : IhatChalBindSimState C) (e : Extra)
    {a : IHAT.chalBindReply (ihatTypes C) q} {st' : IhatChalBindSimState C} {e' : Extra}
    (hm : (a, st', e') ∈ (dummySimStep cfg keys dummyMsg doDerive doLog q (st, e)).support) :
    (st' = st ∧ e' = e) ∨
    (∃ tok : IhatSimToken C, st' = { st with tokens := st.tokens ++ [tok] } ∧ e' = e) ∨
    (∃ tid anchors ctxRed chal showIndex maxShows ht nf pf e₁,
      q = .clientRedeem tid anchors ctxRed chal showIndex maxShows ∧
      st.tokens[tid]? = some ht ∧
      (nf, e₁) ∈ (doDerive tid ⟨ctxRed, showIndex⟩ e).support ∧
      st' = { st with
        honestNullifiers := nf :: st.honestNullifiers
        logged := ⟨nf, ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩⟩ :: st.logged } ∧
      e' = doLog (IhatRedeemStmt.ofParams ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ nf)
        pf e₁) := by
  cases q with
  | issue anchor req ctxIss =>
    dsimp only [dummySimStep] at hm
    split_ifs at hm
    · supp_cases hm
      exact Or.inl ⟨rfl, rfl⟩
    · supp_cases hm
      exact Or.inl ⟨rfl, rfl⟩
  | clientIssue anchor ctxIss =>
    dsimp only [dummySimStep] at hm
    simp only [PMF.mem_support_bind_iff] at hm
    obtain ⟨r, _, pf, _, hp1⟩ := hm
    split_ifs at hp1
    · supp_cases hp1
      exact Or.inl ⟨rfl, rfl⟩
    · simp only [PMF.mem_support_bind_iff] at hp1
      obtain ⟨σ, _, hp2⟩ := hp1
      split_ifs at hp2
      · supp_cases hp2
        exact Or.inl ⟨rfl, rfl⟩
      · supp_cases hp2
        exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [dummySimStep] at hm
    cases htok : st.tokens[tid]? with
    | none =>
      simp only [htok] at hm
      supp_cases hm
      exact Or.inl ⟨rfl, rfl⟩
    | some ht =>
      simp only [htok] at hm
      split_ifs at hm
      · supp_cases hm
        exact Or.inl ⟨rfl, rfl⟩
      · cases hidx : List.findLastMatchIdx?
            (fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig) anchors with
        | none =>
          simp only [hidx] at hm
          supp_cases hm
          exact Or.inl ⟨rfl, rfl⟩
        | some _ =>
          simp only [hidx, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
          obtain ⟨⟨nf, e₁⟩, hder, pf, _, heq⟩ := hm
          cases heq
          exact Or.inr (Or.inr ⟨tid, anchors, ctxRed, chal, showIndex, maxShows, ht, nf, pf, e₁,
            rfl, htok, hder, rfl, rfl⟩)

private lemma dummySimStep_tokens_length_le {Extra : Type} (cfg : IhatConfig C) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (doDerive : ℕ → IhatDeriveArg C.Context → Extra → PMF (C.Nullifier × Extra))
    (doLog : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier → C.RedeemProof → Extra → Extra)
    (q : IHAT.ChalBindQuery (ihatTypes C) N) (s : IhatChalBindSimState C × Extra)
    {a : IHAT.chalBindReply (ihatTypes C) q} {s' : IhatChalBindSimState C × Extra}
    (hm : (a, s') ∈ (dummySimStep cfg keys dummyMsg doDerive doLog q s).support) :
    s'.1.tokens.length ≤ s.1.tokens.length + 1 := by
  rcases s with ⟨st, e⟩
  rcases s' with ⟨st', e'⟩
  rcases dummySimStep_mem_support cfg keys dummyMsg doDerive doLog q st e hm with
    ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
  · exact Nat.le_succ _
  · simp only [List.length_append, List.length_singleton, le_refl]
  · exact Nat.le_succ _

private lemma dummySimStep_map_extra {Extra₁ Extra₂ : Type} (cfg : IhatConfig C) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (doDerive₁ : ℕ → IhatDeriveArg C.Context → Extra₁ → PMF (C.Nullifier × Extra₁))
    (doLog₁ : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier → C.RedeemProof →
      Extra₁ → Extra₁)
    (doDerive₂ : ℕ → IhatDeriveArg C.Context → Extra₂ → PMF (C.Nullifier × Extra₂))
    (doLog₂ : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier → C.RedeemProof →
      Extra₂ → Extra₂)
    (f : Extra₁ → Extra₂) (q : IHAT.ChalBindQuery (ihatTypes C) N)
    (s : IhatChalBindSimState C × Extra₁)
    (hder : ∀ tid arg, tid < s.1.tokens.length →
      (doDerive₁ tid arg s.2).map (fun (nf, e') => (nf, f e')) = doDerive₂ tid arg (f s.2))
    (hlog : ∀ stmt pf e, f (doLog₁ stmt pf e) = doLog₂ stmt pf (f e)) :
    (dummySimStep cfg keys dummyMsg doDerive₁ doLog₁ q s).map (fun (a, st', e') => (a, st', f e')) =
      dummySimStep cfg keys dummyMsg doDerive₂ doLog₂ q (s.1, f s.2) := by
  cases q with
  | issue anchor req ctxIss =>
    dsimp only [dummySimStep]
    cases cfg.mint.issueProof.verify ⟨ctxIss, req.c⟩ req.proof <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  | clientIssue anchor ctxIss =>
    simp only [dummySimStep, pmf_norm]
    refine congrArg _ (funext fun r => congrArg _ (funext fun pf => ?_))
    cases cfg.mint.issueProof.verify ⟨ctxIss, cfg.mint.com.eval dummyMsg r⟩ pf <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    refine congrArg _ (funext fun σ => ?_)
    cases cfg.mint.sig.verify (keys anchor).1 _ σ <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [dummySimStep]
    cases htok : s.1.tokens[tid]? with
    | none => simp only [pmf_norm]
    | some ht =>
      dsimp only
      split_ifs
      · simp only [pmf_norm]
      · cases List.findLastMatchIdx? _ anchors with
        | none => simp only [pmf_norm]
        | some _ =>
          rw [← hder tid ⟨ctxRed, showIndex⟩ (List.getElem?_eq_some_iff.mp htok).1]
          simp only [pmf_norm, hlog]

private lemma eval_ihatChalBindSimStep_eq_dummySimStep {m : Type → Type} [Monad m] {Extra : Type}
    (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context)
    (evalM : ∀ {α : Type}, m α → Extra → PMF (α × Extra))
    (liftSample : ∀ {α : Type}, ProbComp α → m α)
    (doCommit : IhatComMsg C.NfKey C.Context → m (ℕ × C.Com))
    (doIssueProve : ℕ → IhatIssueStmt C.Context C.Com → m (Option C.IssueProof))
    (doDerive : ℕ → C.NfKey → IhatDeriveArg C.Context → m C.Nullifier)
    (doRedeemProve : ℕ → IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      IhatRedeemAux C → m (Option C.RedeemProof))
    (doDerive' : ℕ → IhatDeriveArg C.Context → Extra → PMF (C.Nullifier × Extra))
    (doLog' : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier → C.RedeemProof →
      Extra → Extra)
    (hpure : ∀ {α : Type} (a : α) e, evalM (pure a) e = PMF.pure (a, e))
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) e,
      evalM (x >>= f) e = (evalM x e).bind fun p => evalM (f p.1) p.2)
    (hsample : ∀ {α : Type} (p : ProbComp α) e, evalM (liftSample p) e = p.eval.map (·, e))
    (hcom : ∀ msg e, evalM (doCommit msg) e =
      cfg.mint.com.openSample.eval.map fun r => ((0, cfg.mint.com.eval dummyMsg r), e))
    (hiss : ∀ cid stmt e, evalM (doIssueProve cid stmt) e =
      (cfg.mint.issueProof.simProve stmt).eval.map fun pf => (some pf, e))
    (hder : ∀ tid k arg e, evalM (doDerive tid k arg) e = doDerive' tid arg e)
    (hred : ∀ cid stmt aux e, evalM (doRedeemProve cid stmt aux) e =
      (cfg.redeemSys.simProve stmt).eval.map fun pf => (some pf, doLog' stmt pf e))
    (q : IHAT.ChalBindQuery (ihatTypes C) N) (s : IhatChalBindSimState C × Extra) :
    (evalM (ihatChalBindSimStep cfg keys liftSample (pure dummyMsg.nfKey)
        doCommit doIssueProve doDerive doRedeemProve q s.1) s.2).map
        (fun ((r, st'), e') => (r, st', e')) =
      dummySimStep cfg keys dummyMsg doDerive' doLog' q s := by
  cases q with
  | issue anchor req ctxIss =>
    dsimp only [ihatChalBindSimStep, dummySimStep]
    cases cfg.mint.issueProof.verify ⟨ctxIss, req.c⟩ req.proof <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hpure, hbind, hsample, pmf_norm, PMF.map]
  | clientIssue anchor ctxIss =>
    simp only [ihatChalBindSimStep, dummySimStep, hbind, hpure, hcom, hiss, pmf_norm]
    refine congrArg _ (funext fun r => congrArg _ (funext fun pf => ?_))
    cases cfg.mint.issueProof.verify ⟨ctxIss, cfg.mint.com.eval dummyMsg r⟩ pf <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hbind, hpure, hsample, pmf_norm]
    refine congrArg _ (funext fun σ => ?_)
    cases cfg.mint.sig.verify (keys anchor).1 _ σ <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpure, pmf_norm]
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [ihatChalBindSimStep, dummySimStep]
    cases s.1.tokens[tid]? with
    | none => simp only [hpure, pmf_norm]
    | some ht =>
      dsimp only
      cases hguard : (IHAT.validAnchorSet anchors &&
          cfg.withinCaps ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
          decide (showIndex < maxShows)) with
      | false => simp only [Bool.not_false, ↓reduceIte, hpure, pmf_norm]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases List.findLastMatchIdx?
            (fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig) anchors with
        | none => simp only [hpure, pmf_norm]
        | some _ => simp only [hbind, hder, hred, hpure, pmf_norm, PMF.map]

private lemma prfSimStep_eq_dummySimStep {Extra : Type} (cfg : IhatConfig C) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (O : MultiKeyPrfQuery (IhatDeriveArg C.Context) → StateT Extra ProbComp C.Nullifier)
    (q : IHAT.ChalBindQuery (ihatTypes C) N) (s : IhatChalBindSimState C × Extra) :
    ProbComp.eval ((fun ⟨⟨r, s'⟩, p'⟩ => (r, s', p')) <$>
      ((ihatChalBindSimStep
        (m := ProbOracleComp (fun _ : MultiKeyPrfQuery (IhatDeriveArg C.Context) => C.Nullifier))
        cfg keys ProbOracleComp.sample (pure dummyMsg.nfKey)
        (fun _ => (fun r => (0, cfg.mint.com.eval dummyMsg r)) <$>
          ProbOracleComp.sample cfg.mint.com.openSample)
        (fun _ s => some <$> ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
        (fun tid _ arg => if tid < Q then ProbOracleComp.query ⟨tid, arg⟩
          else pure (cfg.deriveEval dummyMsg.nfKey arg))
        (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s)) q s.1).runState
          O s.2)) =
      dummySimStep cfg keys dummyMsg
        (fun tid arg e => if tid < Q then (O ⟨tid, arg⟩ e).eval
          else PMF.pure (cfg.deriveEval dummyMsg.nfKey arg, e))
        (fun _ _ e => e) q s := by
  rw [ProbComp.eval_map]
  refine eval_ihatChalBindSimStep_eq_dummySimStep cfg keys dummyMsg
    (fun c e => ((ProbOracleComp.runState c O).run e).eval) _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ q s
  · exact fun a e => by simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]
  · exact fun x f e => by simp only [ProbOracleComp.runState_bind, StateT.run_bind, pmf_norm]
  · exact fun p e => by
      simp only [ProbOracleComp.runState_sample, StateT.run_lift, pmf_norm, PMF.map]
  · exact fun _ e => by
      simp only [ProbOracleComp.runState_map, ProbOracleComp.runState_sample, StateT.run_map,
        StateT.run_lift, pmf_norm, PMF.map]
  · exact fun _ _ e => by
      simp only [ProbOracleComp.runState_map, ProbOracleComp.runState_sample, StateT.run_map,
        StateT.run_lift, pmf_norm, PMF.map]
  · exact fun tid _ arg e => by
      by_cases hlt : tid < Q
      · simp only [hlt, ↓reduceIte, ProbOracleComp.runState_query]
        rfl
      · simp only [hlt, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]
  · exact fun _ _ _ e => by
      simp only [ProbOracleComp.runState_map, ProbOracleComp.runState_sample, StateT.run_map,
        StateT.run_lift, pmf_norm, PMF.map]

/-! ### Hop `G₂ = G₂'` (eager `nfKeyGen` vs. lazy `evalRealSlot`) -/

private noncomputable def fillKeysAux (cfg : IhatConfig C) :
    ℕ → List (IhatSimToken C) → List (ℕ × C.NfKey) → PMF (List (IhatSimToken C))
  | _, [], _ => PMF.pure []
  | off, ht :: rest, ks =>
    (match ks.lookup off with | some k => PMF.pure k | none => cfg.nfKeyGen.eval).bind fun k =>
      (fillKeysAux cfg (off + 1) rest ks).map fun rest' => { ht with nfKey := k } :: rest'

private lemma fillKeysAux_congr_ge (cfg : IhatConfig C) :
    ∀ (toks : List (IhatSimToken C)) (off : ℕ) {ks₁ ks₂ : List (ℕ × C.NfKey)},
      (∀ i ≥ off, ks₁.lookup i = ks₂.lookup i) →
      fillKeysAux cfg off toks ks₁ = fillKeysAux cfg off toks ks₂
  | [], _, _, _, _ => rfl
  | ht :: rest, off, ks₁, ks₂, h => by
    simp only [fillKeysAux, h off (le_refl _)]
    refine congrArg _ (funext fun _ => congrArg (PMF.map _)
      (fillKeysAux_congr_ge cfg rest (off + 1) fun i hi => h i (Nat.le_of_succ_le hi)))

private lemma fillKeysAux_append (cfg : IhatConfig C) :
    ∀ (toks : List (IhatSimToken C)) (off : ℕ) (htNew : IhatSimToken C) (ks : List (ℕ × C.NfKey)),
      ks.lookup (off + toks.length) = none →
      fillKeysAux cfg off (toks ++ [htNew]) ks =
        (fillKeysAux cfg off toks ks).bind fun toks' =>
          cfg.nfKeyGen.eval.map fun k => toks' ++ [{ htNew with nfKey := k }]
  | [], off, htNew, ks, hnone => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at hnone ⊢
    simp only [fillKeysAux, hnone, List.nil_append, pmf_norm, PMF.map]
  | ht :: rest, off, htNew, ks, hnone => by
    simp only [List.length_cons, Nat.add_succ, ← Nat.succ_add] at hnone
    simp only [List.cons_append, fillKeysAux, fillKeysAux_append cfg rest (off + 1) htNew ks hnone,
      pmf_norm]

private lemma fillKeysAux_mem_support (cfg : IhatConfig C) :
    ∀ (toks : List (IhatSimToken C)) (off : ℕ) (ks : List (ℕ × C.NfKey))
      {toks' : List (IhatSimToken C)}, toks' ∈ (fillKeysAux cfg off toks ks).support →
      toks'.length = toks.length ∧
      ∀ (j : ℕ) (ht : IhatSimToken C), toks[j]? = some ht →
        ∃ k, toks'[j]? = some { ht with nfKey := k } ∧
          (∀ k₀, ks.lookup (off + j) = some k₀ → k = k₀)
  | [], _, _, _, hm => by
    simp only [fillKeysAux, PMF.mem_support_pure_iff] at hm
    subst hm
    exact ⟨rfl, fun _ _ h => nomatch h⟩
  | ht :: rest, off, ks, toks', hm => by
    supp_cases hm [fillKeysAux] with ⟨k, hk, rest', hrest, rfl⟩
    obtain ⟨hlen, hget⟩ := fillKeysAux_mem_support cfg rest (off + 1) ks hrest
    refine ⟨congrArg Nat.succ hlen, fun j ht' hj => ?_⟩
    cases j with
    | zero =>
      cases Option.some.inj hj
      refine ⟨k, rfl, fun k₀ hlook => ?_⟩
      simp only [Nat.add_zero] at hlook
      simp only [hlook, PMF.mem_support_pure_iff] at hk
      exact hk
    | succ j =>
      obtain ⟨k', hk', hlook'⟩ := hget j ht' hj
      exact ⟨k', hk', fun k₀ hl => hlook' k₀ (by simpa only [Nat.succ_add, Nat.add_succ] using hl)⟩

private lemma fillKeysAux_split_none (cfg : IhatConfig C) :
    ∀ (toks : List (IhatSimToken C)) (off tid : ℕ) (ks : List (ℕ × C.NfKey)),
      off ≤ tid → tid < off + toks.length → ks.lookup tid = none →
      fillKeysAux cfg off toks ks =
        cfg.nfKeyGen.eval.bind fun k => fillKeysAux cfg off toks ((tid, k) :: ks)
  | [], off, tid, _, _, hlt, _ => by
      simp only [List.length_nil, Nat.add_zero] at hlt
      omega
  | ht :: rest, off, tid, ks, hle, hlt, hnone => by
    by_cases heq : off = tid
    · subst heq
      simp only [fillKeysAux, hnone, List.lookup_cons_eq_ite, ↓reduceIte, pmf_norm]
      refine congrArg _ (funext fun k => congrArg (PMF.map _)
        (fillKeysAux_congr_ge cfg rest (off + 1) fun i hi => by
          rw [List.lookup_cons_eq_ite, ite_eq_right (by omega)]))
    · have hlt' : tid < (off + 1) + rest.length := by
        simp only [List.length_cons] at hlt
        omega
      simp only [fillKeysAux, List.lookup_cons_eq_ite, heq, ↓reduceIte]
      rw [fillKeysAux_split_none cfg rest (off + 1) tid ks (by omega) hlt' hnone]
      simp only [PMF.map_bind]
      exact PMF.bind_comm _ _ _

private noncomputable def g2RealPrfStep (cfg : IhatConfig C) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (dummyMsg : IhatComMsg C.NfKey C.Context) (Q : ℕ)
    (q : IHAT.ChalBindQuery (ihatTypes C) N)
    (s : IhatChalBindSimState C ×
      PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier) :
    PMF (IHAT.chalBindReply (ihatTypes C) q × (IhatChalBindSimState C ×
      PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier)) :=
  dummySimStep cfg keys dummyMsg
    (fun t arg p => if t < Q then (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval t arg p).eval
      else PMF.pure (cfg.deriveEval dummyMsg.nfKey arg, p))
    (fun _ _ p => p) q s

private noncomputable def g2HideStep (cfg : IhatConfig C) {N : ℕ}
    (keys : Fin N → C.PK × C.SK) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (q : IHAT.ChalBindQuery (ihatTypes C) N) (st : IhatChalBindSimState C) :
    PMF (IHAT.chalBindReply (ihatTypes C) q × IhatChalBindSimState C) :=
  ProbComp.eval ((ihatChalBindSimStep
    (m := ProbOracleComp (fun _ : MessagePair (IhatComMsg C.NfKey C.Context) => C.Com))
    cfg keys ProbOracleComp.sample (ProbOracleComp.sample cfg.nfKeyGen)
    (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg⟩)
    (fun _ s => some <$> ProbOracleComp.sample (cfg.mint.issueProof.simProve s))
    (fun _ k arg => pure (cfg.deriveEval k arg))
    (fun _ s _ => some <$> ProbOracleComp.sample (cfg.redeemSys.simProve s)) q st).run
      fun p => (fun r => cfg.mint.com.eval p.msg₁ r) <$> cfg.mint.com.openSample)

private lemma g2_clientRedeem_comm
    (cfg : IhatConfig C) {N Q : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (tid : ℕ) (anchors : List C.PK)
    (ctxRed : C.Context) (chal : C.Challenge) (showIndex maxShows : ℕ)
    (st : IhatChalBindSimState C)
    (pst : PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier)
    (hlen : st.tokens.length ≤ Q) :
    (g2RealPrfStep cfg keys dummyMsg Q (.clientRedeem tid anchors ctxRed chal showIndex maxShows)
        (st, pst)).bind
        (fun (a, s') => ((fillKeysAux cfg 0 s'.1.tokens s'.2.keys).map fun toks =>
          { s'.1 with tokens := toks }).map (a, ·)) =
      ((fillKeysAux cfg 0 st.tokens pst.keys).map fun toks => { st with tokens := toks }).bind
        (g2HideStep cfg keys dummyMsg
          (.clientRedeem tid anchors ctxRed chal showIndex maxShows)) := by
  cases htok : st.tokens[tid]? with
  | none =>
    simp only [g2RealPrfStep, g2HideStep, dummySimStep, ihatChalBindSimStep, htok, pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun toks' ht' => ?_
    have hnone' : toks'[tid]? = none := List.getElem?_eq_none
      ((fillKeysAux_mem_support cfg st.tokens 0 pst.keys ht').1 ▸ List.getElem?_eq_none_iff.mp htok)
    simp only [hnone', ProbOracleComp.run_pure, pmf_norm]
  | some ht =>
    have htidLt : tid < st.tokens.length := (List.getElem?_eq_some_iff.mp htok).1
    have htidQ : tid < Q := Nat.lt_of_lt_of_le htidLt hlen
    simp only [g2RealPrfStep, g2HideStep, dummySimStep, ihatChalBindSimStep, htok, htidQ,
      ↓reduceIte, pmf_norm]
    split_ifs with hguard
    · simp only [pmf_norm, PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun toks' ht' => ?_
      obtain ⟨_, hget', _⟩ := (fillKeysAux_mem_support cfg st.tokens 0 pst.keys ht').2 tid ht htok
      simp only [hget', hguard, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm]
    · cases hidx : List.findLastMatchIdx?
          (fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig) anchors with
      | none =>
        simp only [pmf_norm, PMF.map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun toks' ht' => ?_
        obtain ⟨_, hget', _⟩ := (fillKeysAux_mem_support cfg st.tokens 0 pst.keys ht').2 tid ht htok
        simp only [hget', hguard, Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.run_pure,
          pmf_norm]
      | some idx =>
        cases hlook : pst.keys.lookup tid with
        | some k =>
          simp only [PRF.evalRealSlot, hlook, pmf_norm, PMF.map]
          rw [PMF.bind_comm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun toks' ht' => ?_
          obtain ⟨k', hget', hkeq⟩ :=
            (fillKeysAux_mem_support cfg st.tokens 0 pst.keys ht').2 tid ht htok
          have rfl_k : k' = k := hkeq k (by simpa only [Nat.zero_add] using hlook)
          subst rfl_k
          simp only [hget', hguard, Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.run_bind,
            ProbOracleComp.run_pure, ProbOracleComp.run_map, ProbOracleComp.run_sample, pmf_norm]
        | none =>
          simp only [PRF.evalRealSlot, hlook, pmf_norm, PMF.map]
          rw [fillKeysAux_split_none cfg st.tokens 0 tid pst.keys (Nat.zero_le _) (by omega) hlook,
            PMF.bind_bind]
          pmf_swap with k
          rw [PMF.bind_comm]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun toks' ht' => ?_
          obtain ⟨k', hget', hkeq⟩ :=
            (fillKeysAux_mem_support cfg st.tokens 0 ((tid, k) :: pst.keys) ht').2 tid ht htok
          have rfl_k : k' = k := hkeq k (by simp only [Nat.zero_add, List.lookup_cons_eq_ite,
            ↓reduceIte])
          subst rfl_k
          simp only [hget', hguard, Bool.false_eq_true, ↓reduceIte, hidx, ProbOracleComp.run_bind,
            ProbOracleComp.run_pure, ProbOracleComp.run_map, ProbOracleComp.run_sample, pmf_norm]

private lemma g2_clientIssue_comm
    (cfg : IhatConfig C) {N Q : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (anchor : Fin N) (ctxIss : C.Context)
    (st : IhatChalBindSimState C)
    (pst : PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier)
    (hkeys : ∀ p ∈ pst.keys, p.1 < st.tokens.length) :
    (g2RealPrfStep cfg keys dummyMsg Q (.clientIssue anchor ctxIss) (st, pst)).bind
        (fun (a, s') => ((fillKeysAux cfg 0 s'.1.tokens s'.2.keys).map fun toks =>
          { s'.1 with tokens := toks }).map (a, ·)) =
      ((fillKeysAux cfg 0 st.tokens pst.keys).map fun toks => { st with tokens := toks }).bind
        (g2HideStep cfg keys dummyMsg (.clientIssue anchor ctxIss)) := by
  have hnone : pst.keys.lookup (0 + st.tokens.length) = none := by
    cases hlk : pst.keys.lookup (0 + st.tokens.length) with
    | none => rfl
    | some v =>
      have hlt := hkeys _ (mem_of_lookup_eq_some hlk)
      omega
  simp only [g2RealPrfStep, g2HideStep, dummySimStep, ihatChalBindSimStep, ProbOracleComp.run_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_sample, ProbOracleComp.run_query, pmf_norm]
  pmf_swap with r pf
  cases cfg.mint.issueProof.verify ⟨ctxIss, cfg.mint.com.eval dummyMsg r⟩ pf with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm, PMF.bind_const,
      PMF.map]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, pmf_norm]
    pmf_swap with σ
    cases cfg.mint.sig.verify (keys anchor).1 _ σ with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm, PMF.bind_const,
        PMF.map]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
        fillKeysAux_append cfg st.tokens 0 _ pst.keys hnone, pmf_norm, PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun toks' ht' => ?_
      rw [(fillKeysAux_mem_support cfg st.tokens 0 pst.keys ht').1]

private lemma g2_step_preserves_inv (cfg : IhatConfig C) {N Q rem : ℕ}
    (keys : Fin N → C.PK × C.SK) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (q : IHAT.ChalBindQuery (ihatTypes C) N) (st : IhatChalBindSimState C)
    (pst : PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier)
    (hlen : st.tokens.length + (rem + 1) ≤ Q)
    (hkeys : ∀ p ∈ pst.keys, p.1 < st.tokens.length)
    {a : IHAT.chalBindReply (ihatTypes C) q} {st' : IhatChalBindSimState C}
    {pst' : PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier}
    (hm : (a, st', pst') ∈ (dummySimStep cfg keys dummyMsg
      (fun t arg p => if t < Q then (PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval t arg p).eval
        else PMF.pure (cfg.deriveEval dummyMsg.nfKey arg, p))
      (fun _ _ p => p) q (st, pst)).support) :
    st'.tokens.length + rem ≤ Q ∧ ∀ p ∈ pst'.keys, p.1 < st'.tokens.length := by
  rcases dummySimStep_mem_support cfg keys dummyMsg _ _ q st pst hm with
    ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨tid, _, _, _, _, _, ht, _, _, _, _, htok, hder, rfl, rfl⟩
  · exact ⟨by omega, hkeys⟩
  · refine ⟨?_, fun p hp => ?_⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · simp only [List.length_append, List.length_singleton]
      exact Nat.lt_succ_of_lt (hkeys p hp)
  · refine ⟨?_, ?_⟩
    · dsimp only
      omega
    have htidLt : tid < st.tokens.length := (List.getElem?_eq_some_iff.mp htok).1
    have htidQ : tid < Q := by omega
    simp only [htidQ, ↓reduceIte, PRF.evalRealSlot] at hder
    cases hlook : pst.keys.lookup tid with
    | some _ =>
      simp only [hlook] at hder
      supp_cases hder
      exact hkeys
    | none =>
      simp only [hlook] at hder
      supp_cases hder
      exact fun p hp => (List.mem_cons.mp hp).elim
        (fun h => h ▸ htidLt) (hkeys p)

private lemma eval_multiCommitTrue_eq_multiKeyPrfReal
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [DecidableEq C.Com] [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) {Q : ℕ}
    (hQ : ∀ pks, (A pks).IsQueryBounded Q) :
    (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => ihatChalBindHideProg cfg N dummyMsg A) true).eval =
      (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
        (ihatChalBindPrfProg cfg N dummyMsg Q A) false).eval := by
  simp only [Commitment.multiCommitExperiment, BlindCom.toCommitmentScheme,
    Commitment.Scheme.commitment, ihatChalBindHideProg, PRF.multiKeyPrfExperiment,
    ihatChalBindPrfProg, Bool.false_eq_true, ↓reduceIte, MessagePair.select_true,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbOracleComp.run_simulateState, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, ProbOracleComp.runState_simulateState, StateT.run_bind,
    StateT.run_lift, StateT.run_pure, Functor.map_map, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  simp only [StateT.run]
  let pks : Fin N → C.PK := fun k => (keys k).1
  rw [show _ = g2RealPrfStep cfg keys dummyMsg Q from
    funext fun q => funext fun s => prfSimStep_eq_dummySimStep cfg keys dummyMsg Q
      (fun pq pst => PRF.evalRealSlot cfg.nfKeyGen cfg.deriveEval pq.slot pq.input pst) q s]
  let rel (s : IhatChalBindSimState C ×
      PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier) :=
    (fillKeysAux cfg 0 s.1.tokens s.2.keys).map fun toks => { s.1 with tokens := toks }
  have hsim := runWith_simulation_of_qb_inv (g2RealPrfStep cfg keys dummyMsg Q)
    (g2HideStep cfg keys dummyMsg) rel
    (fun rem s => s.1.tokens.length + rem ≤ Q ∧ ∀ p ∈ s.2.keys, p.1 < s.1.tokens.length)
    (fun rem q ⟨st, pst⟩ ⟨hlen, hkeys⟩ =>
      ⟨by
        cases q with
        | issue anchor req ctxIss =>
          simp only [g2RealPrfStep, g2HideStep, rel, dummySimStep, ihatChalBindSimStep, pmf_norm]
          cases cfg.mint.issueProof.verify ⟨ctxIss, req.c⟩ req.proof with
          | false =>
            simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm, PMF.map]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
              ProbOracleComp.run_sample, ProbOracleComp.run_pure, pmf_norm]
            exact PMF.bind_comm _ _ _
        | clientIssue anchor ctxIss =>
          exact g2_clientIssue_comm cfg keys dummyMsg anchor ctxIss st pst hkeys
        | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
          exact g2_clientRedeem_comm cfg keys dummyMsg tid anchors ctxRed chal showIndex maxShows
            st pst (Nat.le_trans (Nat.le_add_right _ _) hlen),
       fun _ ⟨st', pst'⟩ hm => g2_step_preserves_inv cfg keys dummyMsg q st pst hlen hkeys hm⟩)
    (s := (⟨[], [], []⟩, ⟨[], []⟩))
    (hQ pks) ⟨by simp only [List.length_nil, Nat.zero_add, le_refl],
      fun _ h => False.elim (List.not_mem_nil h)⟩
  have hacc := congrArg (·.map fun p => ihatChalBindSimAccept cfg pks p.2 p.1) hsim
  have hindep : ∀ (toks : List (IhatSimToken C)) (st : IhatChalBindSimState C) out,
      ihatChalBindSimAccept cfg pks ⟨toks, st.honestNullifiers, st.logged⟩ out =
        ihatChalBindSimAccept cfg pks st out := fun _ _ _ => rfl
  simp only [rel, fillKeysAux, pmf_norm, Function.comp_def, hindep, PMF.bind_const, PMF.map] at hacc
  exact hacc.symm

/-! ### Hop `G₃ = G₃_flat` (per-slot lazy RF caches → flat `rfCache`) -/

private noncomputable def g3FlatDerive [DecidableEq C.Context] [Fintype C.Nullifier]
    [Nonempty C.Nullifier] (jStar : ℕ) (dTarget : PMF C.Nullifier)
    (tid : ℕ) (arg : IhatDeriveArg C.Context)
    (cache : List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) :
    PMF (C.Nullifier × List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) :=
  match cache.lookup ⟨tid, arg⟩ with
  | some nf => PMF.pure (nf, cache)
  | none =>
    (if cache.length = jStar then dTarget else PMF.uniformOfFintype C.Nullifier).map fun nf =>
      (nf, (⟨tid, arg⟩, nf) :: cache)

private noncomputable def g3FunDerive [DecidableEq C.Context] [Fintype C.Nullifier]
    [Nonempty C.Nullifier] (tid : ℕ) (arg : IhatDeriveArg C.Context)
    (cf : MultiKeyPrfQuery (IhatDeriveArg C.Context) → Option C.Nullifier) :
    PMF (C.Nullifier × (MultiKeyPrfQuery (IhatDeriveArg C.Context) → Option C.Nullifier)) :=
  match cf ⟨tid, arg⟩ with
  | some nf => PMF.pure (nf, cf)
  | none => (PMF.uniformOfFintype C.Nullifier).map fun nf =>
      (nf, Function.update cf ⟨tid, arg⟩ (some nf))

omit [DecidableEq C.PK] in
private lemma slotCaches_update_eq [DecidableEq C.Context]
    (caches : List (ℕ × List (IhatDeriveArg C.Context × C.Nullifier)))
    (tid : ℕ) (arg : IhatDeriveArg C.Context) (nf : C.Nullifier) :
    (fun q : MultiKeyPrfQuery (IhatDeriveArg C.Context) =>
      ((((tid, (arg, nf) :: (caches.lookup tid).getD []) ::
          caches.filter fun p => p.1 != tid).lookup q.slot).getD []).lookup q.input) =
      Function.update
        (fun q => ((caches.lookup q.slot).getD []).lookup q.input) ⟨tid, arg⟩ (some nf) := by
  funext ⟨slot, x⟩
  by_cases hs : slot = tid
  · subst hs
    simp only [List.lookup_cons_eq_ite, ↓reduceIte, Option.getD_some, Function.update_apply,
      MultiKeyPrfQuery.mk.injEq, true_and]
  · have hfilt : (caches.filter fun p => p.1 != tid).lookup slot = caches.lookup slot := by
      simp only [List.lookup_eq_map_find?, List.find?_filter]
      congr 2 with p
      cases hp : (slot == p.1) with
      | false => simp only [Bool.false_eq_true, and_false, decide_false]
      | true =>
        have hne : p.1 ≠ tid := fun h => hs ((beq_iff_eq.mp hp).trans h)
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, and_self, decide_true]
    simp only [List.lookup_cons_eq_ite, hs, ↓reduceIte, hfilt, Function.update_apply,
      MultiKeyPrfQuery.mk.injEq, false_and]

private lemma eval_g3Flat_eq_g3Fun [DecidableEq C.Context] [Fintype C.Nullifier]
    [Nonempty C.Nullifier] (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (jStar : ℕ)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    (ProbOracleComp.runWith
        (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar (PMF.uniformOfFintype C.Nullifier))
          (fun _ _ e => e))
        (A fun k => (keys k).1) (⟨[], [], []⟩, [])).map
        (fun (out, st, cache) => (out, st, fun q => cache.lookup q)) =
      ProbOracleComp.runWith
        (dummySimStep cfg keys dummyMsg g3FunDerive (fun _ _ e => e))
        (A fun k => (keys k).1) (⟨[], [], []⟩, fun _ => none) := by
  let oFlat := dummySimStep cfg keys dummyMsg
    (g3FlatDerive jStar (PMF.uniformOfFintype C.Nullifier)) (fun _ _ e => e)
  let oFun := dummySimStep cfg keys dummyMsg g3FunDerive (fun _ _ e => e)
  have hstep : ∀ q (s : IhatChalBindSimState C ×
        List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)),
      (oFlat q s).map (fun (a, st', c') => (a, st', fun q => c'.lookup q)) =
        oFun q (s.1, fun q => s.2.lookup q) := fun q ⟨st, cache⟩ =>
    dummySimStep_map_extra cfg keys dummyMsg
      (g3FlatDerive jStar (PMF.uniformOfFintype C.Nullifier)) (fun _ _ e => e)
      g3FunDerive (fun _ _ e => e) (fun l q => l.lookup q) q (st, cache) (fun tid arg _ => by
        dsimp only [g3FlatDerive, g3FunDerive]
        cases cache.lookup ⟨tid, arg⟩ with
        | some _ => simp only [pmf_norm]
        | none =>
          simp only [ite_self, pmf_norm]
          refine congrArg (PMF.map · _) (funext fun nf => congrArg (nf, ·) ?_)
          funext q
          simp only [List.lookup_cons_eq_ite, Function.update_apply])
      (fun _ _ _ => rfl)
  have hmap := ProbOracleComp.runWith_map_state oFlat oFun
    (fun (st, cache) => (st, fun q => cache.lookup q)) hstep
    (A fun k => (keys k).1) (⟨[], [], []⟩, [])
  dsimp only at hmap
  rw [show (fun q =>
        ([] : List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)).lookup q) =
      fun _ => none from funext fun _ => rfl] at hmap
  exact hmap

private lemma eval_multiKeyPrfIdeal_eq_g3Flat
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context) (jStar : ℕ)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) {Q : ℕ}
    (hQ : ∀ pks, (A pks).IsQueryBounded Q) :
    (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
        (ihatChalBindPrfProg cfg N dummyMsg Q A) true).eval =
      (ProbComp.eval (OracleComp.replicateFin N cfg.mint.sig.keyGen)).bind fun keys =>
        (ProbOracleComp.runWith
            (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar (PMF.uniformOfFintype C.Nullifier))
              (fun _ _ e => e))
            (A fun k => (keys k).1) (⟨[], [], []⟩, [])).map fun ⟨out, base, _⟩ =>
          ihatChalBindSimAccept cfg (fun k => (keys k).1) base out := by
  simp only [PRF.multiKeyPrfExperiment, ihatChalBindPrfProg, ↓reduceIte,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    ProbOracleComp.runState_simulateState, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  rw [ProbOracleComp.eval_runState]
  simp only [StateT.run]
  let pks : Fin N → C.PK := fun k => (keys k).1
  let oPrf := dummySimStep
    (Extra := PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier)
    cfg keys dummyMsg
    (fun t arg p => if t < Q then (PRF.evalIdealSlot t arg p).eval
      else PMF.pure (cfg.deriveEval dummyMsg.nfKey arg, p))
    (fun _ _ p => p)
  rw [show _ = oPrf from
    funext fun q => funext fun s => prfSimStep_eq_dummySimStep cfg keys dummyMsg Q
      (fun pq pst => PRF.evalIdealSlot pq.slot pq.input pst) q s]
  let toFun (p : PRF.MultiKeyPrfState C.NfKey (IhatDeriveArg C.Context) C.Nullifier) :
      MultiKeyPrfQuery (IhatDeriveArg C.Context) → Option C.Nullifier :=
    fun q => ((p.caches.lookup q.slot).getD []).lookup q.input
  have hsim := runWith_simulation_of_qb_inv oPrf
    (dummySimStep cfg keys dummyMsg g3FunDerive (fun _ _ e => e))
    (fun (st, p) => PMF.pure (st, toFun p)) (fun rem s => s.1.tokens.length + rem ≤ Q)
    (fun rem q ⟨st, pst⟩ hlen =>
      ⟨by
        simp only [PMF.pure_bind, PMF.pure_map]
        exact dummySimStep_map_extra cfg keys dummyMsg _ _ _ _ toFun q (st, pst)
          (fun tid arg hlt => by
            have htidQ : tid < Q := by omega
            simp only [htidQ, ↓reduceIte, PRF.evalIdealSlot, g3FunDerive, toFun]
            cases ((pst.caches.lookup tid).getD []).lookup arg with
            | some _ => simp only [pmf_norm]
            | none =>
              simp only [pmf_norm, ProbComp.eval_uniform]
              exact congrArg (PMF.map · _) (funext fun nf =>
                congrArg (nf, ·) (slotCaches_update_eq pst.caches tid arg nf)))
          (fun _ _ _ => rfl),
       fun _ _ hm => by
        have hle := dummySimStep_tokens_length_le cfg keys dummyMsg _ _ q (st, pst) hm
        omega⟩)
    (s := (⟨[], [], []⟩, ⟨[], []⟩))
    (hQ pks) (by simp only [List.length_nil, Nat.zero_add, le_refl])
  simp only [toFun, List.lookup_nil, Option.getD_none, pmf_norm] at hsim
  rw [← eval_g3Flat_eq_g3Fun cfg keys dummyMsg jStar A] at hsim
  have hacc := congrArg (·.map fun (out, st, _) => ihatChalBindSimAccept cfg pks st out) hsim
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.pure_map] using hacc

/-! ### Hop 4 (`G₃` split into Sim-Ext failure + cache-hit extraction) -/

private abbrev G3LogExtra (C : IhatCarriers) :=
  List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier) ×
    List (IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier × C.RedeemProof)

private noncomputable def g3LoggedStep [DecidableEq C.Context] [Fintype C.Nullifier]
    [Nonempty C.Nullifier] (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context) :
    (q : IHAT.ChalBindQuery (ihatTypes C) N) →
      StateT (IhatChalBindSimState C × G3LogExtra C) PMF (IHAT.chalBindReply (ihatTypes C) q) :=
  dummySimStep cfg keys dummyMsg
    (fun tid arg ⟨cache, log⟩ =>
      (g3FlatDerive 0 (PMF.uniformOfFintype C.Nullifier) tid arg cache).map fun (nf, c') =>
        (nf, c', log))
    (fun stmt pf ⟨cache, log⟩ => (cache, log ++ [(stmt, pf)]))

private lemma g3LoggedStep_proj [DecidableEq C.Context] [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (jStar : ℕ)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    (ProbOracleComp.runWith (g3LoggedStep cfg keys dummyMsg) (A fun k => (keys k).1)
        (⟨[], [], []⟩, [], [])).map (fun (out, base, cache, _) => (out, base, cache)) =
      ProbOracleComp.runWith
        (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar (PMF.uniformOfFintype C.Nullifier))
          (fun _ _ e => e))
        (A fun k => (keys k).1) (⟨[], [], []⟩, []) :=
  ProbOracleComp.runWith_map_state (g3LoggedStep cfg keys dummyMsg) _
    (fun (base, cache, _) => (base, cache))
    (fun q ⟨base, cache, log⟩ => dummySimStep_map_extra cfg keys dummyMsg _ _ _ _ Prod.fst
      q (base, cache, log) (fun tid arg _ => by
        dsimp only [g3FlatDerive]
        cases cache.lookup ⟨tid, arg⟩ <;> simp only [ite_self, pmf_norm])
      (fun _ _ _ => rfl))
    (A fun k => (keys k).1) (⟨[], [], []⟩, [], [])

omit [DecidableEq C.PK] in
private lemma mem_map_snd_of_lookup {α β : Type} [BEq α] {k : α} {v : β}
    {l : List (α × β)} (h : l.lookup k = some v) : v ∈ l.map Prod.snd := by
  rw [List.lookup_eq_map_find?, Option.map_eq_some_iff] at h
  obtain ⟨p, hfind, rfl⟩ := h
  exact List.mem_map_of_mem (List.mem_of_find?_eq_some hfind)

private lemma g3LoggedStep_invariant [DecidableEq C.Context] [Fintype C.Nullifier]
    [Nonempty C.Nullifier] (cfg : IhatConfig C) {N Q : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (A : IHAT.ChalBindAdversary (ihatTypes C) N)
    (hQ : (A fun k => (keys k).1).IsQueryBounded Q)
    {out : IHAT.ChalBindOutput (ihatTypes C)} {base : IhatChalBindSimState C}
    {cache : List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)}
    {log : List (IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier × C.RedeemProof)}
    (hm : (out, base, cache, log) ∈ (ProbOracleComp.runWith (g3LoggedStep cfg keys dummyMsg)
      (A fun k => (keys k).1) (⟨[], [], []⟩, [], [])).support) :
    log.map Prod.fst = (base.logged.map fun e => IhatRedeemStmt.ofParams e.params e.nf).reverse ∧
    (∀ nf ∈ base.honestNullifiers, nf ∈ cache.map Prod.snd) ∧
    cache.length ≤ Q := by
  let inv (rem : ℕ) (s : IhatChalBindSimState C × G3LogExtra C) : Prop :=
    let ⟨base, cache, log⟩ := s
    log.map Prod.fst = (base.logged.map fun e => IhatRedeemStmt.ofParams e.params e.nf).reverse ∧
    (∀ nf ∈ base.honestNullifiers, nf ∈ cache.map Prod.snd) ∧
    cache.length + rem ≤ Q
  have hfin := ProbOracleComp.IsQueryBounded.run_interpret_invariant
    (g3LoggedStep cfg keys dummyMsg) inv (fun _ ⟨_, _, _⟩ ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩)
    (fun rem q ⟨base, cache, log⟩ ⟨hlog, hnf, hlen⟩ _ ⟨base', cache', log'⟩ h => by
      rcases dummySimStep_mem_support cfg keys dummyMsg _ _ q base (cache, log) h with
        ⟨rfl, he⟩ | ⟨_, rfl, he⟩ |
          ⟨tid, _, ctxRed, _, showIndex, _, _, _, _, ⟨c₁, l₁⟩, _, _, hder, rfl, he⟩
      · cases he
        exact ⟨hlog, hnf, by omega⟩
      · cases he
        exact ⟨hlog, hnf, by omega⟩
      · cases he
        dsimp only [g3FlatDerive] at hder
        cases hlook : cache.lookup ⟨tid, ⟨ctxRed, showIndex⟩⟩ with
        | some nf =>
          simp only [hlook] at hder
          supp_cases hder
          refine ⟨by simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_cons,
            hlog], fun x hx => ?_, by omega⟩
          exact (List.mem_cons.mp hx).elim
            (fun h => h ▸ mem_map_snd_of_lookup hlook) (hnf x)
        | none =>
          simp only [hlook, ite_self] at hder
          supp_cases hder
          refine ⟨by simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_cons,
            hlog], fun x hx => ?_, ?_⟩
          · exact (List.mem_cons.mp hx).elim (fun h => h ▸ List.mem_cons_self)
              (fun hx => List.mem_cons_of_mem _ (hnf x hx))
          · simp only [List.length_cons]
            omega)
    hQ ⟨rfl, (fun _ h => False.elim (List.not_mem_nil h)),
      by simp only [List.length_nil, Nat.zero_add, le_refl]⟩
    out (base, cache, log) (ProbOracleComp.runWith_eq_run_interpret _ _ _ ▸ hm)
  obtain ⟨h1, h2, h3⟩ := hfin
  exact ⟨h1, h2, by omega⟩

private noncomputable def evSimExtFail
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    (cfg : IhatConfig C) {N : ℕ} (pks : Fin N → C.PK)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Sig))
    (res : IHAT.ChalBindOutput (ihatTypes C) × IhatChalBindSimState C × G3LogExtra C) : Bool :=
  open Classical in
  let ⟨out, base, _, log⟩ := res
  if ihatChalBindSimAccept cfg pks base out then
    let stmt := IhatRedeemStmt.ofParams out.params out.req.nf
    decide (stmt ∉ log.map Prod.fst) && cfg.redeemSys.verify stmt out.req.proof &&
      match redExtract stmt out.req.proof with
      | none => true
      | some w => !decide (cfg.redeemSys.rel stmt w)
  else false

private lemma eval_simExtractFail_eq_logged
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Sig))
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    (simExtractFailExperiment cfg.redeemSys redExtract
        (ihatChalBindSimExtAdv cfg N dummyMsg A)).eval =
      (ProbComp.eval (OracleComp.replicateFin N cfg.mint.sig.keyGen)).bind fun keys =>
        (ProbOracleComp.runWith (g3LoggedStep cfg keys dummyMsg) (A fun k => (keys k).1)
          (⟨[], [], []⟩, [], [])).map
            (evSimExtFail cfg (fun k => (keys k).1) redExtract) := by
  simp only [simExtractFailExperiment, ihatChalBindSimExtAdv, ProbOracleComp.runLog,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_simulateState, StateT.run_bind, StateT.run_lift,
    ProbOracleComp.eval_runState, pmf_norm]
  refine congrArg _ (funext fun keys => ?_)
  let toFlat : IhatChalBindG3State C × _ → IhatChalBindSimState C × G3LogExtra C :=
    fun s => (s.1.base, s.1.rfCache, s.2)
  refine pmf_bind_eq_map_of_map (f := fun x => (x.1, toFlat x.2)) (fun ⟨out, st, log⟩ => ?_) ?_
  · dsimp only [evSimExtFail, toFlat]
    cases ihatChalBindSimAccept cfg (fun k => (keys k).1) st.base out <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
    congr 1
    cases redExtract (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof <;> rfl
  · refine ProbOracleComp.runWith_map_state _ (g3LoggedStep cfg keys dummyMsg) toFlat
      (fun q ⟨st, log⟩ => ?_) _ _
    let oLog := fun stmt l =>
      (cfg.redeemSys.simProve stmt).eval.map fun pf => (pf, l ++ [(stmt, pf)])
    let evalM {α : Type}
        (x : StateT (List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier))
          (ProbOracleComp
            (fun _ : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier => C.RedeemProof)) α)
        (e : G3LogExtra C) : PMF (α × G3LogExtra C) :=
      (ProbOracleComp.runWith oLog (x.run e.1) e.2).map fun ((a, c'), l') => (a, c', l')
    simp only [toFlat, g3LoggedStep, StateT.run, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure, pmf_norm]
    have hcomp (p : PMF (((IHAT.chalBindReply (ihatTypes C) q × IhatChalBindSimState C) ×
        List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) ×
        List (IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier × C.RedeemProof))) :
        (p.bind fun ⟨⟨⟨r, b⟩, c⟩, l⟩ => PMF.pure (r, b, c, l)) =
          (p.map fun ⟨⟨a, c⟩, l⟩ => (a, c, l)).map fun ⟨⟨r, b⟩, e⟩ => (r, b, e) := by
      simp only [pmf_norm, PMF.map]
    rw [hcomp]
    refine eval_ihatChalBindSimStep_eq_dummySimStep cfg keys dummyMsg evalM _ _ _ _ _ _ _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ q (st.base, st.rfCache, log)
    · exact fun a ⟨c, l⟩ => by
        simp only [evalM, StateT.run_pure, ProbOracleComp.runWith_pure, pmf_norm]
    · exact fun x f ⟨c, l⟩ => by
        simp only [evalM, StateT.run_bind, ProbOracleComp.runWith_bind, pmf_norm]
    · exact fun p ⟨c, l⟩ => by
        simp only [evalM, StateT.run_lift, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm, PMF.map]
    · exact fun _ ⟨c, l⟩ => by
        simp only [evalM, StateT.run_lift, map_eq_pure_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm, PMF.map]
    · exact fun _ _ ⟨c, l⟩ => by
        simp only [evalM, StateT.run_lift, map_eq_pure_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm, PMF.map]
    · exact fun tid _ arg ⟨c, l⟩ => by
        dsimp only [evalM, StateT.run, g3FlatDerive]
        cases c.lookup ⟨tid, arg⟩ <;>
          simp only [ite_self, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm, PMF.map, ProbComp.eval_uniform]
    · exact fun _ _ _ ⟨c, l⟩ => by
        simp only [evalM, oLog, StateT.run_lift, map_eq_pure_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, pmf_norm, PMF.map]

/-! ### Hop 5 (cache-hit extraction → `deriveTargetPreimageExperiment`) -/

private def evHitAt [DecidableEq C.Nullifier] (cfg : IhatConfig C)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Sig))
    (j : ℕ)
    (res : IHAT.ChalBindOutput (ihatTypes C) × IhatChalBindSimState C ×
      List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) : Bool :=
  let ⟨out, _, cache⟩ := res
  match cache.reverse[j]?,
      redExtract (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof with
  | some (_, nfJ), some w =>
    decide (belowCap cfg.maxShowsCap w.showIndex) &&
      decide (cfg.deriveNf w.nfKey out.params.ctxRed w.showIndex = nfJ)
  | _, _ => false

private def readCache (jStar : ℕ)
    (s : IhatChalBindSimState C ×
      List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) : Option C.Nullifier :=
  (s.2.reverse[jStar]?).map Prod.snd

omit [DecidableEq C.PK] in
private lemma readCache_cons_ne {jStar : ℕ}
    {cache : List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)}
    (hne : cache.length ≠ jStar) (e : MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)
    (b₁ b₂ : IhatChalBindSimState C) :
    readCache jStar (b₁, e :: cache) = readCache jStar (b₂, cache) := by
  dsimp only [readCache]
  rw [List.reverse_cons]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : jStar ≥ cache.reverse.length := by
      simp only [List.length_reverse]
      omega
    have h2 : jStar ≥ (cache.reverse ++ [e]).length := by
      simp only [List.length_append, List.length_reverse, List.length_singleton]
      omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  · rw [List.getElem?_append_left (List.length_reverse.symm ▸ hgt)]

omit [DecidableEq C.PK] in
private lemma readCache_eq_none_of_length {jStar : ℕ}
    {cache : List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)}
    (hlen : cache.length = jStar) (b : IhatChalBindSimState C) :
    readCache jStar (b, cache) = none := by
  have hrev : cache.reverse.length = jStar := by rw [List.length_reverse, hlen]
  simp only [readCache, List.getElem?_eq_none (le_of_eq hrev), Option.map_none]

omit [DecidableEq C.PK] in
private lemma readCache_cons_eq_some {jStar : ℕ}
    {cache : List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)}
    (hlen : cache.length = jStar) (k : MultiKeyPrfQuery (IhatDeriveArg C.Context))
    (nf : C.Nullifier) (b : IhatChalBindSimState C) :
    readCache jStar (b, (k, nf) :: cache) = some nf := by
  have hrev : cache.reverse.length = jStar := by rw [List.length_reverse, hlen]
  simp only [readCache, List.reverse_cons, List.getElem?_append_right (le_of_eq hrev), hrev,
    Nat.sub_self, List.getElem?_cons_zero, Option.map_some]

private lemma g3Step_presample [DecidableEq C.Context] [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (jStar : ℕ)
    (q : IHAT.ChalBindQuery (ihatTypes C) N)
    (s : IhatChalBindSimState C ×
      List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) :
    (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar (PMF.uniformOfFintype C.Nullifier))
        (fun _ _ e => e) q s).bind
        (fun p => (ProbOracleComp.presampleRelate (PMF.uniformOfFintype C.Nullifier)
          (readCache jStar) p.2).map (p.1, ·)) =
      (ProbOracleComp.presampleRelate (PMF.uniformOfFintype C.Nullifier)
        (readCache jStar) s).bind fun p =>
          (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar (PMF.pure p.2))
            (fun _ _ e => e) q p.1).map fun x => (x.1, (x.2, p.2)) := by
  rcases s with ⟨base, cache⟩
  cases q with
  | issue _ _ _ | clientIssue _ _ =>
    refine ProbOracleComp.presample_indep_step _ (fun _ ⟨_, c'⟩ hm => ?_) fun _ => rfl
    rcases dummySimStep_mem_support cfg keys dummyMsg _ _ _ base cache hm with
      ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hq, _⟩
    · rfl
    · rfl
    · cases hq
  | clientRedeem tid anchors ctxRed chal showIndex maxShows =>
    dsimp only [dummySimStep, g3FlatDerive]
    cases htok : base.tokens[tid]? with
    | none => exact ProbOracleComp.presample_pure_step rfl fun _ => by simp only [htok, pmf_norm]
    | some ht =>
      dsimp only
      cases hguard : (IHAT.validAnchorSet anchors &&
          cfg.withinCaps ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩ &&
          decide (showIndex < maxShows)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ProbOracleComp.presample_pure_step rfl fun _ => by
          simp only [htok, hguard, Bool.not_false, ↓reduceIte, pmf_norm]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hidx : List.findLastMatchIdx?
            (fun pk => cfg.mint.sig.verify pk (cfg.mint.tag ht.c ht.ctxIss) ht.sig) anchors with
        | none =>
          exact ProbOracleComp.presample_pure_step rfl fun _ => by
            simp only [htok, hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx, pmf_norm]
        | some _ =>
          dsimp only
          cases hlook : cache.lookup ⟨tid, ⟨ctxRed, showIndex⟩⟩ with
          | some _ =>
            refine ProbOracleComp.presample_indep_step _ (fun _ _ hm => ?_) fun _ => by
              simp only [htok, hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx, hlook,
                pmf_norm]
            supp_cases hm
            rfl
          | none =>
            by_cases hlen : cache.length = jStar
            · simp only [htok, hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx, hlook,
                hlen, ProbOracleComp.presampleRelate, readCache_eq_none_of_length hlen, pmf_norm]
              exact congrArg _ (funext fun nf => by
                simp only [readCache_cons_eq_some hlen, pmf_norm, PMF.map])
            · simp only [hlen, ↓reduceIte]
              refine ProbOracleComp.presample_indep_step _ (fun _ _ hm => ?_) fun _ => by
                simp only [htok, hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx, hlook,
                  hlen, pmf_norm]
              supp_cases hm
              exact readCache_cons_ne hlen _ _ base

private lemma hitAt_le_preimage_fixed [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) {N : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context) (jStar : ℕ)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Sig))
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    ((ProbOracleComp.runWith
        (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar (PMF.uniformOfFintype C.Nullifier))
          (fun _ _ e => e))
        (A fun k => (keys k).1) (⟨[], [], []⟩, [])).map
        (evHitAt cfg redExtract jStar)) true ≤
      ((PMF.uniformOfFintype C.Nullifier).bind fun nfStar =>
        (ProbOracleComp.runWith
          (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar (PMF.pure nfStar)) (fun _ _ e => e))
          (A fun k => (keys k).1) (⟨[], [], []⟩, [])).map fun (out, _) =>
            match redExtract (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof with
            | none => false
            | some w => decide (belowCap cfg.maxShowsCap w.showIndex) &&
                decide (cfg.deriveNf w.nfKey out.params.ctxRed w.showIndex = nfStar)) true := by
  let dU := PMF.uniformOfFintype C.Nullifier
  let s₀ : IhatChalBindSimState C ×
      List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier) := (⟨[], [], []⟩, [])
  let o' (q : IHAT.ChalBindQuery (ihatTypes C) N)
      (p : (IhatChalBindSimState C ×
        List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) × C.Nullifier) :=
    (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar (PMF.pure p.2)) (fun _ _ e => e) q p.1).map
      fun x => (x.1, (x.2, p.2))
  have hsim := ProbOracleComp.runWith_simulation
    (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar dU) (fun _ _ e => e)) o'
    (ProbOracleComp.presampleRelate dU (readCache jStar))
    (g3Step_presample cfg keys dummyMsg jStar) (A fun k => (keys k).1) s₀
  have hRHS (nfStar : C.Nullifier) :
      ProbOracleComp.runWith o' (A fun k => (keys k).1) (s₀, nfStar) =
        (ProbOracleComp.runWith
          (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar (PMF.pure nfStar)) (fun _ _ e => e))
          (A fun k => (keys k).1) s₀).map fun (a, st) => (a, (st, nfStar)) :=
    (ProbOracleComp.runWith_map_state _ o' (fun s => (s, nfStar)) (fun _ _ => rfl)
      (A fun k => (keys k).1) s₀).symm
  let check (z : IHAT.ChalBindOutput (ihatTypes C) ×
      (IhatChalBindSimState C ×
        List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) × C.Nullifier) : Bool :=
    let ⟨out, _, nfStar⟩ := z
    match redExtract (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof with
    | none => false
    | some w => decide (belowCap cfg.maxShowsCap w.showIndex) &&
        decide (cfg.deriveNf w.nfKey out.params.ctxRed w.showIndex = nfStar)
  have hnone₀ : readCache jStar s₀ = none := rfl
  have heq := congrArg (fun μ => (μ.map check) true) hsim
  simp only [ProbOracleComp.presampleRelate, hnone₀, PMF.bind_map, hRHS, PMF.map_bind,
    PMF.map_comp, Function.comp_def] at heq
  rw [← heq, Probability.PMF.map_apply_true, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨out, base, cache⟩ =>
    mul_le_mul_of_nonneg_left ?_ zero_le
  cases hget : cache.reverse[jStar]? with
  | none => simp only [evHitAt, hget, Bool.false_eq_true, ↓reduceIte, zero_le]
  | some pair =>
    simp only [evHitAt, readCache, hget, Option.map_some, check, PMF.pure_apply, PMF.map_apply]
    cases redExtract (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof with
    | none => simp only [Bool.false_eq_true, ↓reduceIte, zero_le]
    | some w =>
      rw [tsum_eq_single ((base, cache), pair.2)
        (fun x hx => by simp only [hx, ↓reduceIte, ite_self])]
      simp only [↓reduceIte, eq_comm, le_refl]

private lemma eval_preimage_succ [DecidableEq C.Context] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N q : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Sig))
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) :
    (deriveTargetPreimageExperiment cfg
        (ihatChalBindPreimageAdv cfg N dummyMsg (q + 1) redExtract A)).eval =
      (PMF.uniformOfFintype (Fin (q + 1))).bind fun jStar =>
        (ProbComp.eval (OracleComp.replicateFin N cfg.mint.sig.keyGen)).bind fun keys =>
          (PMF.uniformOfFintype C.Nullifier).bind fun nfStar =>
            (ProbOracleComp.runWith
              (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar.val (PMF.pure nfStar))
                (fun _ _ e => e))
              (A fun k => (keys k).1) (⟨[], [], []⟩, [])).map fun (out, _) =>
                match redExtract (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof with
                | none => false
                | some w => decide (belowCap cfg.maxShowsCap w.showIndex) &&
                    decide (cfg.deriveNf w.nfKey out.params.ctxRed w.showIndex = nfStar) := by
  simp only [deriveTargetPreimageExperiment, ihatChalBindPreimageAdv, ProbOracleComp.eval_runState,
    pmf_norm, ProbComp.eval_uniform, ProbComp.eval_unifFin]
  pmf_swap with jStar keys nfStar
  refine pmf_bind_eq_map_of_map (f := fun x => (x.1, (x.2.base, x.2.rfCache)))
    (fun ⟨out, _⟩ => ?_) ?_
  · dsimp only
    cases redExtract (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof <;>
      simp only [Option.map_none, Option.map_some, pmf_norm]
  · refine ProbOracleComp.runWith_map_state _
      (dummySimStep cfg keys dummyMsg (g3FlatDerive jStar.val (PMF.pure nfStar)) (fun _ _ e => e))
      (fun st : IhatChalBindG3State C => (st.base, st.rfCache)) (fun qry st => ?_) _ _
    let evalM {α : Type}
        (x : StateT (List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) ProbComp α)
        (c : List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)) :=
      (x.run c).eval
    simp only [StateT.run, pmf_norm]
    have hcomp (p : PMF ((IHAT.chalBindReply (ihatTypes C) qry × IhatChalBindSimState C) ×
        List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier))) :
        (p.bind fun ⟨⟨r, b⟩, c⟩ => PMF.pure (r, b, c)) =
          p.map fun ⟨⟨r, b⟩, c⟩ => (r, b, c) := rfl
    rw [hcomp]
    refine eval_ihatChalBindSimStep_eq_dummySimStep cfg keys dummyMsg evalM _ _ _ _ _ _ _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ qry (st.base, st.rfCache)
    · exact fun a c => by simp only [evalM, StateT.run_pure, pmf_norm]
    · exact fun x f c => by simp only [evalM, StateT.run_bind, pmf_norm]
    · exact fun p c => by simp only [evalM, StateT.run_lift, pmf_norm, PMF.map]
    · exact fun _ c => by simp only [evalM, StateT.run_lift, pmf_norm, PMF.map]
    · exact fun _ _ c => by simp only [evalM, StateT.run_lift, pmf_norm, PMF.map]
    · exact fun tid _ arg c => by
        dsimp only [evalM, StateT.run, g3FlatDerive]
        cases c.lookup ⟨tid, arg⟩ with
        | some _ => simp only [pmf_norm]
        | none =>
          by_cases hlen : c.length = jStar.val <;>
            simp only [hlen, ↓reduceIte, pmf_norm, PMF.map, ProbComp.eval_uniform]
    · exact fun _ _ _ c => by simp only [evalM, StateT.run_lift, pmf_norm, PMF.map]

private lemma g3_logged_pointwise_split
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) {N q : ℕ} (keys : Fin N → C.PK × C.SK)
    (dummyMsg : IhatComMsg C.NfKey C.Context)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Sig))
    (A : IHAT.ChalBindAdversary (ihatTypes C) N)
    (hQ : (A fun k => (keys k).1).IsQueryBounded (q + 1))
    {out : IHAT.ChalBindOutput (ihatTypes C)} {base : IhatChalBindSimState C}
    {cache : List (MultiKeyPrfQuery (IhatDeriveArg C.Context) × C.Nullifier)}
    {log : List (IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier × C.RedeemProof)}
    (hm : (out, base, cache, log) ∈ (ProbOracleComp.runWith (g3LoggedStep cfg keys dummyMsg)
      (A fun k => (keys k).1) (⟨[], [], []⟩, [], [])).support)
    (hacc : ihatChalBindSimAccept cfg (fun k => (keys k).1) base out = true) :
    evSimExtFail cfg (fun k => (keys k).1) redExtract (out, base, cache, log) = true ∨
      ∃ j : Fin (q + 1), evHitAt cfg redExtract j.val (out, base, cache) = true := by
  by_cases hse : evSimExtFail cfg (fun k => (keys k).1) redExtract (out, base, cache, log) = true
  · exact Or.inl hse
  · right
    obtain ⟨hlog, hnf, hlen⟩ := g3LoggedStep_invariant cfg keys dummyMsg A hQ hm
    have hacc' := hacc
    simp only [ihatChalBindSimAccept, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hacc'
    rcases hacc' with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hpfV⟩, hhn⟩, hnoPerm⟩
    have hfresh : IhatRedeemStmt.ofParams out.params out.req.nf ∉ log.map Prod.fst := by
      rw [hlog, List.mem_reverse]
      exact ihatRedeemStmt_fresh_of_not_perm_match hnoPerm
    simp only [evSimExtFail, hacc, ↓reduceIte, hfresh, not_false_eq_true, decide_true, hpfV,
      Bool.true_and, Bool.and_true] at hse
    cases hext : redExtract (IhatRedeemStmt.ofParams out.params out.req.nf) out.req.proof with
    | none => simp only [hext, not_true_eq_false] at hse
    | some w =>
      simp only [hext, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hse
      have hrel := (cfg.redeemRel_iff _ _).mp hse
      have hbelow : belowCap cfg.maxShowsCap w.showIndex := by
        cases hcap : cfg.maxShowsCap with
        | none => trivial
        | some k =>
          exact Nat.lt_of_lt_of_le hrel.showIndex_lt
            (of_decide_eq_true (by simpa only [hcap, withinCap] using hrel.maxShows_cap))
      have hmemRev : out.req.nf ∈ cache.reverse.map Prod.snd := by
        rw [List.map_reverse, List.mem_reverse]
        exact hnf out.req.nf hhn
      obtain ⟨pair, hpairMem, hpairNf⟩ := List.mem_map.mp hmemRev
      obtain ⟨k, hkLt, hkEq⟩ := List.mem_iff_getElem.mp hpairMem
      have hkBound : k < q + 1 :=
        Nat.lt_of_lt_of_le (by simpa only [List.length_reverse] using hkLt) hlen
      refine ⟨⟨k, hkBound⟩, ?_⟩
      have hnfEq : cfg.deriveNf w.nfKey out.params.ctxRed w.showIndex = out.req.nf := hrel.nf_eq
      simp only [evHitAt, List.getElem?_eq_getElem hkLt, hkEq, hext, hbelow, decide_true, hpairNf,
        hnfEq, Bool.and_self]

private lemma g3_zero_eval_true
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) (hQ : ∀ pks, (A pks).IsQueryBounded 0) :
    (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
      (ihatChalBindPrfProg cfg N dummyMsg 0 A) true).eval true = 0 := by
  rw [eval_multiKeyPrfIdeal_eq_g3Flat cfg N dummyMsg 0 A hQ, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun keys => ?_
  let ev : IHAT.ChalBindOutput (ihatTypes C) × IhatChalBindSimState C × G3LogExtra C → Bool :=
    fun ⟨out, base, _, _⟩ => ihatChalBindSimAccept cfg (fun k => (keys k).1) base out
  rw [← g3LoggedStep_proj cfg keys dummyMsg 0 A, PMF.map_comp]
  change (ProbComp.eval (OracleComp.replicateFin N cfg.mint.sig.keyGen)) keys *
    (PMF.map ev (ProbOracleComp.runWith (g3LoggedStep cfg keys dummyMsg)
      (A fun k => (keys k).1) (⟨[], [], []⟩, [], []))) true = 0
  rw [Probability.PMF.map_apply_true]
  suffices h0 : ∑' a, ProbOracleComp.runWith (g3LoggedStep cfg keys dummyMsg)
      (A fun k => (keys k).1) (⟨[], [], []⟩, [], []) a * (if ev a = true then 1 else 0) = 0 by
    simp only [h0, mul_zero]
  refine tsum_eq_zero_iff.mpr fun ⟨out, base, cache, log⟩ => ?_
  by_cases hm : (out, base, cache, log) ∈ (ProbOracleComp.runWith
      (g3LoggedStep cfg keys dummyMsg) (A fun k => (keys k).1) (⟨[], [], []⟩, [], [])).support
  · obtain ⟨_, hnf, hlen⟩ := g3LoggedStep_invariant cfg keys dummyMsg A (hQ _) hm
    have hnil : cache = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    have hhn : out.req.nf ∉ base.honestNullifiers := fun hmem => by
      simpa only [hnil, List.map_nil, List.not_mem_nil] using hnf out.req.nf hmem
    simp only [ev, ihatChalBindSimAccept, hhn, decide_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, mul_zero]
  · rw [PMF.mem_support_iff, not_not] at hm
    simp only [hm, zero_mul]

private lemma g3_succProbability_le
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Sig))
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) {Q : ℕ}
    (hQ : ∀ pks, (A pks).IsQueryBounded Q) :
    Experiment.succProbability
        (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
          (ihatChalBindPrfProg cfg N dummyMsg Q A) true) ≤
      Experiment.succProbability
        (simExtractFailExperiment cfg.redeemSys redExtract
          (ihatChalBindSimExtAdv cfg N dummyMsg A)) +
      (Q : ℝ≥0) * Experiment.succProbability
        (deriveTargetPreimageExperiment cfg
          (ihatChalBindPreimageAdv cfg N dummyMsg Q redExtract A)) := by
  cases Q with
  | zero =>
    simp only [Experiment.succProbability, Game.succProbability,
      g3_zero_eval_true cfg N dummyMsg A hQ, ENNReal.toNNReal_zero, zero_le]
  | succ q =>
    have hcomb :
        (PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
            (ihatChalBindPrfProg cfg N dummyMsg (q + 1) A) true).eval true ≤
          (simExtractFailExperiment cfg.redeemSys redExtract
              (ihatChalBindSimExtAdv cfg N dummyMsg A)).eval true +
          ((q + 1 : ℕ) : ℝ≥0∞) *
            (deriveTargetPreimageExperiment cfg
              (ihatChalBindPreimageAdv cfg N dummyMsg (q + 1) redExtract A)).eval true := by
      rw [eval_multiKeyPrfIdeal_eq_g3Flat cfg N dummyMsg 0 A hQ,
        eval_simExtractFail_eq_logged, eval_preimage_succ, PMF.bind_apply, PMF.bind_apply,
        PMF.bind_apply]
      conv_rhs =>
        enter [2, 2]
        rw [tsum_fintype]
      simp_rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
      rw [← Finset.mul_sum, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))
          (ENNReal.natCast_ne_top _), one_mul]
      simp_rw [PMF.bind_apply, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
        ← tsum_add]
      refine tsum_le_tsum fun keys => ?_
      rw [← Finset.mul_sum, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      let μ := ProbOracleComp.runWith (g3LoggedStep cfg keys dummyMsg)
        (A fun k => (keys k).1) (⟨[], [], []⟩, [], [])
      rw [← g3LoggedStep_proj cfg keys dummyMsg 0 A, PMF.map_comp]
      refine (Probability.PMF.map_true_le_add μ
        (B := fun ⟨out, base, cache, _⟩ => (Finset.univ : Finset (Fin (q + 1))).toList.any
          fun j => evHitAt cfg redExtract j.val (out, base, cache))
        fun ⟨out, base, cache, log⟩ hm hacc =>
          (g3_logged_pointwise_split cfg keys dummyMsg redExtract A (hQ _) hm hacc).imp id
            fun ⟨j, hj⟩ => List.any_eq_true.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ _),
              hj⟩).trans (add_le_add le_rfl ?_)
      refine (Probability.PMF.map_true_le_sum μ Finset.univ fun _ _ h => by
        obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
        exact ⟨j, Finset.mem_univ j, hj⟩).trans (Finset.sum_le_sum fun j _ => ?_)
      have hproj : (μ.map fun ⟨out, base, cache, _⟩ =>
          evHitAt cfg redExtract j.val (out, base, cache)) true =
          ((ProbOracleComp.runWith (dummySimStep cfg keys dummyMsg
            (g3FlatDerive j.val (PMF.uniformOfFintype C.Nullifier)) (fun _ _ e => e))
            (A fun k => (keys k).1) (⟨[], [], []⟩, [])).map
              (evHitAt cfg redExtract j.val)) true := by
        rw [← g3LoggedStep_proj cfg keys dummyMsg j.val A, PMF.map_comp]
        rfl
      rw [hproj]
      exact hitAt_le_preimage_fixed cfg keys dummyMsg j.val redExtract A
    ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using hcomb

/-! ### Main concrete `IHAT-ChalBind` reduction lemma -/

/-- **Concrete redemption challenge-binding reduction lemma (`IHAT.chalBindExperiment`, including
colluding `.issue` queries and `List.Perm` Anchor-Set comparison):** intermediate
extractor-parameterized bound (not an asymptotic PPT theorem; `#7068`). Requires
`redeemSys.Complete` so every honest `clientRedeem` in `G₀` is logged before hopping to simulated
proofs. -/
theorem commitProveIHAT_chalBindExperiment_succProbability_le
    [DecidableEq C.Context] [DecidableEq C.Challenge] [DecidableEq C.Nullifier]
    [DecidableEq C.Com] [Fintype C.Nullifier] [Nonempty C.Nullifier]
    (cfg : IhatConfig C) (hRed : cfg.redeemSys.Complete)
    (N : ℕ) (dummyMsg : IhatComMsg C.NfKey C.Context)
    (redExtract : IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier →
      C.RedeemProof → Option (IhatRedeemWit C.NfKey C.Opening C.Sig))
    (A : IHAT.ChalBindAdversary (ihatTypes C) N) {Q : ℕ}
    (hQ : ∀ pks, (A pks).IsQueryBounded Q) :
    Experiment.succProbability (IHAT.chalBindExperiment (commitProveIHAT cfg) N A) ≤
      secretOpeningZKAdvantage cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatChalBindZKDist cfg N A) +
      (Q : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatChalBindHideDist cfg N dummyMsg Q A) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatChalBindHideDist cfg N dummyMsg Q A) true) +
      (Q : ℝ≥0) * prfAdvantage cfg.nfKeyGen cfg.deriveEval
        (ihatChalBindPrfDist cfg N dummyMsg Q A) +
      Experiment.succProbability
        (simExtractFailExperiment cfg.redeemSys redExtract
          (ihatChalBindSimExtAdv cfg N dummyMsg A)) +
      (Q : ℝ≥0) * Experiment.succProbability
        (deriveTargetPreimageExperiment cfg
          (ihatChalBindPreimageAdv cfg N dummyMsg Q redExtract A)) := by
  let eZK := secretOpeningZKExperiment cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
    (ihatChalBindZKDist cfg N A)
  let eHide := Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
    (fun _ => ihatChalBindHideProg cfg N dummyMsg A)
  let ePrf := PRF.multiKeyPrfExperiment cfg.nfKeyGen cfg.deriveEval
    (ihatChalBindPrfProg cfg N dummyMsg Q A)
  have h0 : (IHAT.chalBindExperiment (commitProveIHAT cfg) N A).succProbability =
      (eZK false).succProbability := by
    simp only [Experiment.succProbability, eZK, IhatChalBind.eval_chalBind_eq_zkReal cfg hRed N A]
  have h1 : (eZK true).succProbability = (eHide false).succProbability := by
    simp only [Experiment.succProbability, eZK, eHide,
      IhatChalBind.eval_zkSim_eq_multiCommitFalse cfg N dummyMsg A]
  have h2 : (eHide true).succProbability = (ePrf false).succProbability := by
    simp only [Experiment.succProbability, eHide, ePrf,
      eval_multiCommitTrue_eq_multiKeyPrfReal cfg N dummyMsg A hQ]
  have hHide := Commitment.adaptiveMultiCommit_hiding_eq cfg.mint.com.toCommitmentScheme dummyMsg
    (fun _ => ihatChalBindHideProg cfg N dummyMsg A)
    (fun _ _ => ihatChalBindHideProg_queryBound cfg N dummyMsg A hQ)
  have hPrf := PRF.multiKeyPrf_advantage_eq cfg.nfKeyGen cfg.deriveEval Q
    (ihatChalBindPrfProg cfg N dummyMsg Q A)
    (IhatChalBind.ihatChalBindPrfProg_queriesSatisfy cfg N dummyMsg Q A fun _ _ hlt _ => hlt)
  have hhop (e₀ e₁ : Experiment) : e₀.succProbability ≤ e₀.advantage e₁ + e₁.succProbability := by
    simpa only [Experiment.succProbability, Experiment.advantage, Game.advantage_pure_false]
      using Game.advantage_triangle e₀.eval e₁.eval (PMF.pure false)
  have hzk := hhop (eZK false) (eZK true)
  have hhi := hhop (eHide false) (eHide true)
  have hpr := hhop (ePrf false) (ePrf true)
  have hg3 := g3_succProbability_le cfg N dummyMsg redExtract A hQ
  calc (IHAT.chalBindExperiment (commitProveIHAT cfg) N A).succProbability
      = (eZK false).succProbability := h0
    _ ≤ (eZK false).advantage (eZK true) + (eHide false).succProbability :=
          h1 ▸ hzk
    _ ≤ (eZK false).advantage (eZK true) +
          ((eHide false).advantage (eHide true) + (ePrf false).succProbability) :=
          add_le_add le_rfl (h2 ▸ hhi)
    _ ≤ (eZK false).advantage (eZK true) +
          ((eHide false).advantage (eHide true) +
            ((ePrf false).advantage (ePrf true) + (ePrf true).succProbability)) :=
          add_le_add le_rfl (add_le_add le_rfl hpr)
    _ ≤ _ := by
          rw [hHide, hPrf]
          refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl hg3))).trans_eq ?_
          dsimp only [eZK, secretOpeningZKAdvantage, ihatChalBindHideDist, ihatChalBindPrfDist]
          ring

end ChalBind

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let C : IhatCarriers :=
      { PK := Bool, SK := Bool, Context := Bool, Challenge := Bool, NfKey := Bool
        Nullifier := Fin 2, Com := IhatComMsg Bool Bool, Opening := Unit
        Target := IhatComMsg Bool Bool, Sig := Bool × IhatComMsg Bool Bool
        IssueProof := Unit, RedeemProof := IhatRedeemWit Bool Unit (Bool × IhatComMsg Bool Bool) }
    let com : BlindCom (IhatComMsg Bool Bool) (IhatComMsg Bool Bool) Unit :=
      ⟨pure (), fun m _ => m⟩
    let sig : Signature.Scheme Bool Bool (IhatComMsg Bool Bool) (Bool × IhatComMsg Bool Bool) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let derive : Bool → Bool → ℕ → Fin 2 := fun k ctx idx =>
      if xor k ctx then ⟨idx % 2, Nat.mod_lt _ (by decide)⟩ else 0
    let cfg : IhatConfig C :=
      { nfKeyGen := pure true
        deriveNf := derive
        proofFreeIssue := true
        maxShowsCap := some 2
        maxAnchorsCap := some 2
        mint :=
          { com := com, tag := fun c _ => c, sig := sig
            issueProof :=
              { rel := fun _ _ => True, prove := fun _ _ => pure ()
                verify := fun _ _ => true, simProve := fun _ => pure () } }
        redeemSys :=
          { rel := IhatRedeemRel (some 2) (some 2) derive com (fun c _ => c) sig
            prove := fun _ wit => pure wit
            verify := fun stmt pf =>
              checkIhatRedeemRel (some 2) (some 2) derive com (fun c _ => c) sig stmt pf
            simProve := fun _ => pure ⟨0, false, (), 0, (false, ⟨false, false⟩)⟩ }
        issueRel_iff := fun _ _ => Iff.rfl
        redeemRel_iff := fun _ _ => Iff.rfl }
    let dummyMsg : IhatComMsg Bool Bool := ⟨false, false⟩
    let redExt : IhatRedeemStmt Bool Bool Bool (Fin 2) →
        IhatRedeemWit Bool Unit (Bool × IhatComMsg Bool Bool) →
        Option (IhatRedeemWit Bool Unit (Bool × IhatComMsg Bool Bool)) := fun _ pf => some pf
    let AZero : IHAT.ChalBindAdversary (ihatTypes C) 1 := fun pks =>
      pure ⟨⟨[pks 0], false, false, false, 1⟩, ⟨0, ⟨0, true, (), 0, (true, ⟨true, false⟩)⟩⟩⟩
    let AForge : IHAT.ChalBindAdversary (ihatTypes C) 1 := fun pks => do
      let _ ← ProbOracleComp.query (IHAT.ChalBindQuery.clientIssue 0 false)
      let _ ← ProbOracleComp.query (IHAT.ChalBindQuery.clientRedeem 0 [pks 0] false false 0 2)
      return ⟨⟨[pks 0], false, false, true, 2⟩, ⟨0, ⟨0, true, (), 0, (true, ⟨true, false⟩)⟩⟩⟩
    let IPos : Fin 2 → ProbComp (Option (IhatDerivePreimage Bool Bool)) :=
      fun _ => pure (some ⟨true, false, 1⟩)
    let IOut : Fin 2 → ProbComp (Option (IhatDerivePreimage Bool Bool)) :=
      fun _ => pure (some ⟨true, false, 2⟩)
    let eLog : IHAT.ChalBindEntry (ihatTypes C) := ⟨0, ⟨[false, true], false, false, false, 2⟩⟩
    let pPerm : IHAT.RedeemParams (ihatTypes C) := ⟨[true, false], false, false, false, 2⟩
    let pFresh : IHAT.RedeemParams (ihatTypes C) := ⟨[true, false], false, false, true, 2⟩
    ([eLog].any fun e => decide (e.nf = 0 ∧ e.params.anchors.Perm pPerm.anchors ∧
        e.params.ctxIss = pPerm.ctxIss ∧ e.params.ctxRed = pPerm.ctxRed ∧
        e.params.chal = pPerm.chal ∧ e.params.maxShows = pPerm.maxShows)) = true ∧
    IhatRedeemStmt.ofParams pFresh 0 ∉
      [eLog].map (fun e => IhatRedeemStmt.ofParams e.params e.nf) ∧
    (ihatChalBindZKDist cfg 1 AForge).IsQueryBounded 4 ∧
    (ihatChalBindHideProg cfg 1 dummyMsg AForge).IsQueryBounded 2 ∧
    (ihatChalBindPrfDist cfg 1 dummyMsg 2 AForge).IsQueryBounded 2 ∧
    (ihatChalBindPrfDist cfg 1 dummyMsg 2 AForge).QueriesSatisfy
      (fun arg => belowCap cfg.maxShowsCap arg.showIndex) ∧
    (ihatChalBindSimExtAdv cfg 1 dummyMsg AForge).IsQueryBounded 2 ∧
    (deriveTargetPreimageExperiment cfg IPos).succProbability = (2 : ℝ≥0)⁻¹ ∧
    (deriveTargetPreimageExperiment cfg IOut).succProbability = 0 ∧
    (IHAT.chalBindExperiment (commitProveIHAT cfg) 1 AZero).succProbability = 0 ∧
    (IHAT.chalBindExperiment (commitProveIHAT cfg) 1 AForge).succProbability = 1 ∧
    (IHAT.chalBindExperiment (commitProveIHAT cfg) 1 AForge).succProbability ≤
      secretOpeningZKAdvantage cfg.mint.com (ihatCombinedSys cfg) ihatMkWit
        (ihatChalBindZKDist cfg 1 AForge) +
      (2 : ℝ≥0) * Experiment.advantage
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatChalBindHideDist cfg 1 dummyMsg 2 AForge) false)
        (cfg.mint.com.toCommitmentScheme.hidingExperiment
          (ihatChalBindHideDist cfg 1 dummyMsg 2 AForge) true) +
      (2 : ℝ≥0) * prfAdvantage cfg.nfKeyGen cfg.deriveEval
        (ihatChalBindPrfDist cfg 1 dummyMsg 2 AForge) +
      Experiment.succProbability
        (simExtractFailExperiment cfg.redeemSys redExt
          (ihatChalBindSimExtAdv cfg 1 dummyMsg AForge)) +
      (2 : ℝ≥0) * Experiment.succProbability
        (deriveTargetPreimageExperiment cfg
          (ihatChalBindPreimageAdv cfg 1 dummyMsg 2 redExt AForge)) := by
  intro C com sig derive cfg dummyMsg redExt AZero AForge IPos IOut eLog pPerm pFresh
  have hRed : cfg.redeemSys.Complete := fun stmt wit hrel pf hpf => by
    dsimp only [cfg] at hrel hpf ⊢
    supp_cases hpf
    exact (checkIhatRedeemRel_eq_true_iff _ _ _ _ _ _ stmt pf).mpr hrel
  have hQ2 : ∀ pks, (AForge pks).IsQueryBounded 2 := fun _ =>
    ProbOracleComp.isCostBounded_query_bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind_pure
  refine ⟨by decide, ihatRedeemStmt_fresh_of_not_perm_match (by decide),
    ihatChalBindZKDist_queryBound cfg 1 AForge hQ2,
    ihatChalBindHideProg_queryBound cfg 1 dummyMsg AForge hQ2,
    ihatChalBindPrfDist_queryBound cfg 1 dummyMsg AForge hQ2,
    ihatChalBindPrfDist_queriesSatisfy cfg 1 dummyMsg 2 AForge,
    ihatChalBindSimExtAdv_queryBound cfg 1 dummyMsg AForge hQ2,
    ?_, ?_, ?_, ?_,
    commitProveIHAT_chalBindExperiment_succProbability_le cfg hRed 1 dummyMsg redExt AForge hQ2⟩
  · have hpos : (deriveTargetPreimageExperiment cfg IPos).eval true = (2 : ℝ≥0∞)⁻¹ := by
      simp only [deriveTargetPreimageExperiment, IPos, cfg, C, ProbComp.eval_uniform, pmf_norm,
        PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
        PMF.pure_apply]
      rw [tsum_fintype, Fin.sum_univ_two]
      have hb : belowCap (some 2) 1 := by decide
      have h1 : derive true false 1 = (1 : Fin 2) := by decide
      have h10 : ((1 : Fin 2) ≠ 0) := by decide
      simp only [hb, h1, h10, decide_true, decide_false, Bool.true_and, Bool.true_eq_false,
        ↓reduceIte, mul_zero, zero_add, mul_one]
    simp only [Experiment.succProbability, Game.succProbability, hpos, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_ofNat]
  · have hout : (deriveTargetPreimageExperiment cfg IOut).eval = PMF.pure false := by
      simp only [deriveTargetPreimageExperiment, IOut, cfg, C, belowCap, pmf_norm,
        show ¬(2 < 2) by decide, decide_false, Bool.false_and, PMF.bind_const]
    simp only [Experiment.succProbability, Game.succProbability, hout, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]
  · have hzero : (IHAT.chalBindExperiment (commitProveIHAT cfg) 1 AZero).eval = PMF.pure false := by
      simp only [IHAT.chalBindExperiment, commitProveIHAT, cfg, sig, AZero,
        OracleComp.replicateFin_succ, OracleComp.replicateFin_zero, ProbOracleComp.runState_pure,
        StateT.run_pure, IHAT.chalBindAccept, List.not_mem_nil, decide_false, Bool.false_and,
        pmf_norm]
      split_ifs <;> rfl
    simp only [Experiment.succProbability, Game.succProbability, hzero, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]
  · have hforge :
        (IHAT.chalBindExperiment (commitProveIHAT cfg) 1 AForge).eval = PMF.pure true := by
      simp only [IHAT.chalBindExperiment, commitProveIHAT, cfg, sig, com, derive, AForge,
        OracleComp.replicateFin_succ, OracleComp.replicateFin_zero, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure, IHAT.chalBindOracle,
        IHAT.chalBindAccept, IHAT.validAnchorSet, IHAT.allHonestAnchors, IhatConfig.withinCaps,
        withinCap, checkIhatRedeemRel, IhatRedeemStmt.ofParams, List.findLastMatchIdx?,
        Fin.cons_zero, List.foldl_cons, List.foldl_nil, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.nil_append, List.getElem?_cons_zero, List.isEmpty_cons, Bool.not_false,
        List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
        decide_true, List.length_cons, List.length_nil, Nat.reduceLeDiff, Bool.true_and,
        Nat.zero_lt_succ, xor, Bool.bne_false, List.mem_singleton, List.any_cons, List.any_nil,
        Bool.or_false, Bool.and_true, List.all_cons, List.all_nil, List.finRange_succ,
        List.finRange_zero, List.map_nil,
        show (⟨0 % 2, Nat.mod_lt 0 (by decide)⟩ : Fin 2) = 0 from rfl, pmf_norm]
      exact congrArg PMF.pure (by decide)
    simp only [Experiment.succProbability, Game.succProbability, hforge, PMF.pure_apply,
      ↓reduceIte, ENNReal.toNNReal_one]

end Cslib.Crypto.AnonymousToken.MintPresent
