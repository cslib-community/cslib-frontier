/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingNoReissue.Hops
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Positive Non-Reissue Spend Challenge Binding for Generic Commit-and-Prove ACT

Establishes the positive non-reissue spend challenge-binding theorem for
`Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT` against the unmodified
`Cslib.Crypto.AnonymousToken.ACT.chalBindExperiment` (in both `.pub` and `.priv` verifiability
modes and in both proof-free and proof-bearing issuance modes), complementing the colluding-reissue
separation and one-way `deriveNf` reduction in `ACT.ChallengeBinding`:

* **No-reissue query predicate (`isNotColludingIssue`):** rules out colluding `.issue` oracle
  queries while permitting all other `ACT.ChalBindQuery` operations (`.spend`, `.refund`,
  `.clientIssue`, `.clientSpend`, `.clientFinalize`).
* **Latched first-fresh-spend reduction (`commitProveACT_chalBindNoReissue_succProbability_le`):**
  even for raw client-chosen nullifiers (`deriveNf = id`), any `Q`-query adversary satisfying
  `isNotColludingIssue` reduces concretely to multi-instance secret-opening zero-knowledge,
  `Q`-slot adaptive commitment hiding, fresh-statement Sim-Ext, signature EUF-CMA, commitment-only
  tag collision (`actTagDistinctCom`), commitment binding, and `Q` times opening inversion of
  `Com(⟨dummyNfSec, dummyCtx, 0⟩, ·)`.

## Scope

All security bounds in this module are **original concrete, finite-query reduction lemmas**
(`Adv(A) ≤ ∑ Adv(B_A)`) over `ProbComp` and `ProbOracleComp` with explicit reduction programs and
explicit `IsQueryBounded` query bounds. They are **not** asymptotic PPT security theorems (no
Turing-machine runtime certificates; tracked under `#7068`). The challenge-binding reduction is
parameterized by a caller-supplied straight-line spend extractor `spendExtract`, retaining the
simulation-extractability failure probability explicitly on the right-hand side with an
extractor-independent Sim-Ext adversary (`actNoReissueSimExtAdv`). Shared latched-state definitions,
query/credit bounds, ghost-to-latched coupling, and Events 1–4 are defined in
`MintPresent.ACT.ChallengeBindingNoReissue.Hops` and re-exported here.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT_chalBindNoReissue_succProbability_le`:
  concrete 7-term finite-query challenge-binding reduction for adversaries without colluding
  `.issue` queries (valid even when `deriveNf = id`).

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], generic commit-and-prove ACT challenge binding.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section ChalBindNoReissue

variable {C : ActCarriers}

/-! #### Event 5 (Opening inversion) via opening-stripped presampling -/

private structure ActNoReissueNoOpen (C : ActCarriers) where
  base : ActChalBindSimState C
  simStmts : List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com)
  honestComs : List C.Com
  signed : List (ActTagPair C.Com C.Context)
  firstFresh : Option (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)

private def stripOpen (st : ActNoReissueState C) : ActNoReissueNoOpen C where
  base := st.base
  simStmts := st.simStmts
  honestComs := st.honestComs.map Prod.fst
  signed := st.signed
  firstFresh := st.firstFresh

private def ActNoReissueNoOpen.pickFresh
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (pk : C.PK) (st : ActNoReissueNoOpen C)
    (out : ACT.ChalBindOutput (actTypes C)) :
    Option (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof) :=
  match st.firstFresh with
  | some sp => some sp
  | none =>
    let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
      ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
    if decide (out.req.debit ≤ cfg.maxCredit) && cfg.spendSys.verify stmt out.req.proof &&
        decide (stmt ∉ st.simStmts) then
      some (stmt, out.req.proof)
    else none

private def actNoReissueNoOpenStep
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (allocCom : ℕ → ProbComp C.Com)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueNoOpen C) :
    ProbComp (ACT.chalBindReply (actTypes C) q × ActNoReissueNoOpen C) :=
  if st.firstFresh.isSome then
    match q with
    | .issue _ _ _ | .spend _ _ _ | .refund _ _ | .clientIssue _ _
    | .clientSpend _ _ _ | .clientFinalize _ _ => pure (none, st)
  else match q with
  | .issue _ _ _ => pure (none, st)
  | .spend req ctxIss chal =>
    let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
      ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩
    if !(decide (req.debit ≤ cfg.maxCredit) && cfg.spendSys.verify stmt req.proof) then
      pure (none, st)
    else if decide (stmt ∈ st.simStmts) then
      let rid := st.base.pendingRef.length
      pure (some ⟨req.nf, req.debit, rid⟩,
        { st with base := { st.base with
            pendingRef := st.base.pendingRef ++ [some ⟨req.cNext, ctxIss⟩] } })
    else
      pure (none, { st with firstFresh := some (stmt, req.proof) })
  | .refund rid amount =>
    match st.base.pendingRef[rid]? with
    | some (some refSt) =>
      let st' := { st with base := { st.base with pendingRef := st.base.pendingRef.set rid none } }
      if !decide (amount ≤ cfg.maxCredit) then pure (none, st')
      else do
        let attr : ActTagAttr C.Context := ⟨false, amount, refSt.ctxIss⟩
        let σ ← cfg.mint.sig.sign sk (cfg.mint.tag refSt.cNext attr)
        return (some ⟨amount, σ⟩, { st' with signed := ⟨refSt.cNext, attr⟩ :: st'.signed })
    | _ => pure (none, st)
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀) then pure (none, st)
    else do
      let c ← allocCom st.honestComs.length
      let stC := { st with honestComs := st.honestComs ++ [c] }
      let pf ← cfg.mint.issueProof.simProve ⟨ctxIss, c₀, c⟩
      if !cfg.mint.issueProof.verify ⟨ctxIss, c₀, c⟩ pf then return (none, stC)
      let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
      let σ ← cfg.mint.sig.sign sk (cfg.mint.tag c attr)
      let stS := { stC with signed := ⟨c, attr⟩ :: stC.signed }
      if !cfg.mint.sig.verify pk (cfg.mint.tag c attr) σ then return (none, stS)
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let xInit := if cfg.proofFreeIssue then c₀ else 0
      let tid := stS.base.tokens.length
      return (some ⟨tid, ⟨c, pf⟩, ⟨c₀, σ⟩⟩,
        { stS with base := { stS.base with tokens := stS.base.tokens ++
            [some ⟨0, ctxIss, dm.nfSec, tInit, xInit, cfg.proofFreeIssue, c, σ⟩] } })
  | .clientSpend tid chal debit =>
    match st.base.tokens[tid]? with
    | some (some ht) =>
      if !decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit) then pure (none, st)
      else do
        let nfSec ← cfg.nfSecretGen
        let cNext ← allocCom st.honestComs.length
        let tNext := ht.t + ht.x - debit
        let nf := cfg.deriveNf nfSec
        let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
          ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
        let pf ← cfg.spendSys.simProve stmt
        let psid := st.base.pendingSpends.length
        return (some (psid, ⟨nf, debit, cNext, pf⟩),
          { st with
            honestComs := st.honestComs ++ [cNext]
            simStmts := stmt :: st.simStmts
            base := { st.base with
              tokens := st.base.tokens.set tid none
              pendingSpends := st.base.pendingSpends ++
                [some ⟨0, ht.ctxIss, dm.nfSec, tNext, cNext⟩]
              honestNullifiers := nf :: st.base.honestNullifiers
              logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.base.logged } })
    | _ => pure (none, st)
  | .clientFinalize psid resp =>
    match st.base.pendingSpends[psid]? with
    | some (some hps) =>
      if decide (resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pk
            (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig then
        let tid := st.base.tokens.length
        pure (some tid,
          { st with base := { st.base with
              pendingSpends := st.base.pendingSpends.set psid none
              tokens := st.base.tokens ++ [some ⟨0, hps.ctxIss, dm.nfSec, hps.tNext,
                resp.refund, false, hps.cNext, resp.sig⟩] } })
      else pure (none, st)
    | _ => pure (none, st)


private lemma actNoReissue_stripOpen_step_clientIssue
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (alloc : ℕ → ProbComp (C.Com × C.Opening)) (alloc' : ℕ → ProbComp C.Com)
    (halloc : ∀ i, (alloc i).eval.map Prod.fst = (alloc' i).eval)
    (c₀ : ℕ) (ctxIss : C.Context) (st : ActNoReissueState C) (hff : st.firstFresh.isSome = false) :
    (ProbComp.eval (actNoReissueStep cfg dm pk id (cfg.mint.sig.sign sk) cfg.spendSys.simProve
        alloc (.clientIssue c₀ ctxIss) st)).map (fun x => (x.1, stripOpen x.2)) =
      ProbComp.eval (actNoReissueNoOpenStep cfg dm pk sk alloc' (.clientIssue c₀ ctxIss)
        (stripOpen st)) := by
  dsimp only [actNoReissueStep, actNoReissueNoOpenStep, stripOpen]
  simp only [hff, Bool.false_eq_true, ↓reduceIte]
  cases decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀
  · simp only [Bool.not_false, ↓reduceIte, pmf_norm]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, id_eq, List.length_map,
      pmf_norm, ← halloc st.honestComs.length]
    refine congrArg _ (funext fun ⟨c, _⟩ => congrArg _ (funext fun pf => ?_))
    cases cfg.mint.issueProof.verify ⟨ctxIss, c₀, c⟩ pf
    · simp only [Bool.not_false, ↓reduceIte, List.map_append, List.map_singleton, pmf_norm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
      refine congrArg _ (funext fun σ => ?_)
      cases cfg.mint.sig.verify pk (cfg.mint.tag c
          (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.map_append, List.map_singleton, pmf_norm]

private lemma actNoReissue_stripOpen_step
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (alloc : ℕ → ProbComp (C.Com × C.Opening)) (alloc' : ℕ → ProbComp C.Com)
    (halloc : ∀ i, (alloc i).eval.map Prod.fst = (alloc' i).eval)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueState C) :
    (ProbComp.eval (actNoReissueStep cfg dm pk id (cfg.mint.sig.sign sk) cfg.spendSys.simProve
        alloc q st)).map (fun x => (x.1, stripOpen x.2)) =
      ProbComp.eval (actNoReissueNoOpenStep cfg dm pk sk alloc' q (stripOpen st)) := by
  cases hff : st.firstFresh.isSome
  · cases q with
    | clientIssue c₀ ctxIss =>
      exact actNoReissue_stripOpen_step_clientIssue cfg dm pk sk alloc alloc' halloc c₀ ctxIss
        st hff
    | issue _ _ _ =>
      simp only [actNoReissueStep, actNoReissueNoOpenStep, stripOpen, hff, Bool.false_eq_true,
        ↓reduceIte, pmf_norm]
    | spend _ _ _ =>
      dsimp only [actNoReissueStep, actNoReissueNoOpenStep, stripOpen]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [pmf_norm]
      · split <;> simp only [pmf_norm]
    | refund rid amount =>
      dsimp only [actNoReissueStep, actNoReissueNoOpenStep, stripOpen]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      rcases st.base.pendingRef[rid]? with _ | _ | _ <;>
        try (simp only [pmf_norm]; done)
      cases decide (amount ≤ cfg.maxCredit) <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    | clientSpend tid chal debit =>
      dsimp only [actNoReissueStep, actNoReissueNoOpenStep, stripOpen]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      rcases st.base.tokens[tid]? with _ | _ | ht <;>
        try (simp only [pmf_norm]; done)
      by_cases hb : (!decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit)) = true
      · simp only [hb, ↓reduceIte, pmf_norm]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, id_eq, List.length_map, pmf_norm,
          ← halloc st.honestComs.length, List.map_append, List.map_singleton]
    | clientFinalize psid resp =>
      dsimp only [actNoReissueStep, actNoReissueNoOpenStep, stripOpen]
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      rcases st.base.pendingSpends[psid]? with _ | _ | hps <;>
        try (simp only [pmf_norm]; done)
      by_cases hb : (decide (resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pk (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩)
            resp.sig) = true
      · simp only [hb, ↓reduceIte, pmf_norm]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  · cases q <;>
      simp only [actNoReissueStep, actNoReissueNoOpenStep, stripOpen, hff, ↓reduceIte, pmf_norm]

private lemma actNoReissueNoOpen_honestComs_unchanged
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (alloc : ℕ → ProbComp C.Com) (q : ACT.ChalBindQuery (actTypes C))
    (h1 : ∀ c₀ ctxIss, q ≠ .clientIssue c₀ ctxIss)
    (h2 : ∀ tid chal debit, q ≠ .clientSpend tid chal debit)
    (st : ActNoReissueNoOpen C) (a : ACT.chalBindReply (actTypes C) q)
    (st' : ActNoReissueNoOpen C)
    (hm : (a, st') ∈ (ProbComp.eval (actNoReissueNoOpenStep cfg dm pk sk alloc q st)).support) :
    st'.honestComs = st.honestComs := by
  cases hff : st.firstFresh.isSome
  · cases q with
    | clientIssue c₀ ctxIss => exact (h1 c₀ ctxIss rfl).elim
    | clientSpend tid chal debit => exact (h2 tid chal debit rfl).elim
    | issue _ _ _ =>
      simp only [actNoReissueNoOpenStep, hff, Bool.false_eq_true, ↓reduceIte] at hm
      supp_cases hm
      rfl
    | spend _ _ _ =>
      simp only [actNoReissueNoOpenStep, hff, Bool.false_eq_true, ↓reduceIte] at hm
      split at hm
      · supp_cases hm
        rfl
      · split at hm <;> supp_cases hm <;> rfl
    | refund rid _ =>
      simp only [actNoReissueNoOpenStep, hff, Bool.false_eq_true, ↓reduceIte] at hm
      rcases hget : st.base.pendingRef[rid]? with _ | _ | _ <;> simp only [hget] at hm
      · supp_cases hm
        rfl
      · supp_cases hm
        rfl
      · split at hm <;> supp_cases hm <;> rfl
    | clientFinalize psid _ =>
      simp only [actNoReissueNoOpenStep, hff, Bool.false_eq_true, ↓reduceIte] at hm
      rcases hget : st.base.pendingSpends[psid]? with _ | _ | _ <;> simp only [hget] at hm
      · supp_cases hm
        rfl
      · supp_cases hm
        rfl
      · split at hm <;> supp_cases hm <;> rfl
  · cases q <;> simp only [actNoReissueNoOpenStep, hff, ↓reduceIte] at hm <;> supp_cases hm <;> rfl

private lemma actNoReissueNoOpen_alloc_indep
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (alloc₁ alloc₂ : ℕ → ProbComp C.Com) (q : ACT.ChalBindQuery (actTypes C))
    (h1 : ∀ c₀ ctxIss, q ≠ .clientIssue c₀ ctxIss)
    (h2 : ∀ tid chal debit, q ≠ .clientSpend tid chal debit)
    (st : ActNoReissueNoOpen C) :
    actNoReissueNoOpenStep cfg dm pk sk alloc₁ q st =
      actNoReissueNoOpenStep cfg dm pk sk alloc₂ q st := by
  cases q with
  | clientIssue c₀ ctxIss => exact (h1 c₀ ctxIss rfl).elim
  | clientSpend tid chal debit => exact (h2 tid chal debit rfl).elim
  | issue _ _ _ | spend _ _ _ | refund _ _ | clientFinalize _ _ => rfl

private lemma getElem?_append_singleton_of_ne {α : Type} {l : List α} {j : ℕ}
    (hne : l.length ≠ j) (x : α) : (l ++ [x])[j]? = l[j]? := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega),
      List.getElem?_eq_none (by omega)]
  · exact List.getElem?_append_left hgt

private lemma actNoReissue_presample_step_clientIssue
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (jVal : ℕ) (c₀ : ℕ) (ctxIss : C.Context) (st : ActNoReissueNoOpen C)
    (hff : ¬st.firstFresh.isSome = true) :
    let dCom : PMF C.Com := (cfg.mint.com.eval dm <$> cfg.mint.com.openSample).eval
    let read : ActNoReissueNoOpen C → Option C.Com := fun s => s.honestComs[jVal]?
    (ProbComp.eval (actNoReissueNoOpenStep cfg dm pk sk
        (fun _ => cfg.mint.com.eval dm <$> cfg.mint.com.openSample)
        (.clientIssue c₀ ctxIss) st)).bind
        (fun x => (ProbOracleComp.presampleRelate dCom read x.2).map (x.1, ·)) =
      (ProbOracleComp.presampleRelate dCom read st).bind fun p =>
        (ProbComp.eval (actNoReissueNoOpenStep cfg dm pk sk
          (fun idx => if idx = jVal then pure p.2 else cfg.mint.com.eval dm <$>
            cfg.mint.com.openSample) (.clientIssue c₀ ctxIss) p.1)).map
            fun x => (x.1, (x.2, p.2)) := by
  intro dCom read
  cases hg : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀
  · simp only [actNoReissueNoOpenStep, hff, hg, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure]
    exact ProbOracleComp.presample_pure_step rfl fun _ => by
      simp only [hff, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
  · by_cases hlen : st.honestComs.length = jVal
    · have hnone : read st = none := by simp only [read, List.getElem?_eq_none_iff, hlen, le_refl]
      have hidx : st.honestComs.length ≤ jVal := le_of_eq hlen
      simp only [actNoReissueNoOpenStep, hff, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.presampleRelate, hnone, hlen, dCom, PMF.map, pmf_norm]
      refine congrArg _ (funext fun r => congrArg _ (funext fun pf => ?_))
      cases cfg.mint.issueProof.verify ⟨ctxIss, c₀, cfg.mint.com.eval dm r⟩ pf
      · simp only [Bool.not_false, ↓reduceIte, read, List.getElem?_append_right hidx, hlen,
          Nat.sub_self, List.getElem?_cons_zero, pmf_norm]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
        refine congrArg _ (funext fun σ => ?_)
        cases cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval dm r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, read,
            List.getElem?_append_right hidx, hlen, Nat.sub_self, List.getElem?_cons_zero, pmf_norm]
    · refine ProbOracleComp.presample_indep_step _ (fun _ _ hm => ?_) (fun _ => by
        simp only [actNoReissueNoOpenStep, hff, hg, hlen, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte])
      simp only [actNoReissueNoOpenStep, hff, hg, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hm
      supp_cases hm with ⟨r, _, pf, _, hm⟩
      split at hm
      · supp_cases hm
        exact getElem?_append_singleton_of_ne hlen _
      · supp_cases hm with ⟨_, _, hm⟩
        split at hm <;> supp_cases hm <;> exact getElem?_append_singleton_of_ne hlen _

private lemma actNoReissue_presample_step_clientSpend
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (jVal : ℕ) (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (st : ActNoReissueNoOpen C)
    (hff : ¬st.firstFresh.isSome = true) :
    let dCom : PMF C.Com := (cfg.mint.com.eval dm <$> cfg.mint.com.openSample).eval
    let read : ActNoReissueNoOpen C → Option C.Com := fun s => s.honestComs[jVal]?
    (ProbComp.eval (actNoReissueNoOpenStep cfg dm pk sk
        (fun _ => cfg.mint.com.eval dm <$> cfg.mint.com.openSample)
        (.clientSpend tid chal debit) st)).bind
        (fun x => (ProbOracleComp.presampleRelate dCom read x.2).map (x.1, ·)) =
      (ProbOracleComp.presampleRelate dCom read st).bind fun p =>
        (ProbComp.eval (actNoReissueNoOpenStep cfg dm pk sk
          (fun idx => if idx = jVal then pure p.2 else cfg.mint.com.eval dm <$>
            cfg.mint.com.openSample) (.clientSpend tid chal debit) p.1)).map
            fun x => (x.1, (x.2, p.2)) := by
  intro dCom read
  rcases hget : st.base.tokens[tid]? with _ | _ | ht <;>
    try (simp only [actNoReissueNoOpenStep, hff, hget, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_pure]
         exact ProbOracleComp.presample_pure_step rfl fun _ => by
           simp only [hff, hget, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map])
  cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
      ht.t + ht.x - debit ≤ cfg.maxCredit)
  · simp only [actNoReissueNoOpenStep, hff, hget, hg, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_pure]
    exact ProbOracleComp.presample_pure_step rfl fun _ => by
      simp only [hff, hget, hg, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_map]
  · by_cases hlen : st.honestComs.length = jVal
    · have hnone : read st = none := by simp only [read, List.getElem?_eq_none_iff, hlen, le_refl]
      have hidx : st.honestComs.length ≤ jVal := le_of_eq hlen
      simp only [actNoReissueNoOpenStep, hff, hget, hg, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.presampleRelate, hnone, hlen, dCom, PMF.map, pmf_norm]
      pmf_swap with r nfSec pf
      simp only [read, List.getElem?_append_right hidx, hlen, Nat.sub_self,
        List.getElem?_cons_zero, pmf_norm]
    · refine ProbOracleComp.presample_indep_step _ (fun _ _ hm => ?_) (fun _ => by
        simp only [actNoReissueNoOpenStep, hff, hget, hg, hlen, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte])
      simp only [actNoReissueNoOpenStep, hff, hget, hg, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hm
      supp_cases hm
      exact getElem?_append_singleton_of_ne hlen _

private lemma actNoReissue_presample_step
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (jVal : ℕ) (q : ACT.ChalBindQuery (actTypes C)) (st : ActNoReissueNoOpen C) :
    let dCom : PMF C.Com := (cfg.mint.com.eval dm <$> cfg.mint.com.openSample).eval
    let read : ActNoReissueNoOpen C → Option C.Com := fun s => s.honestComs[jVal]?
    (ProbComp.eval (actNoReissueNoOpenStep cfg dm pk sk
        (fun _ => cfg.mint.com.eval dm <$> cfg.mint.com.openSample) q st)).bind
        (fun x => (ProbOracleComp.presampleRelate dCom read x.2).map (x.1, ·)) =
      (ProbOracleComp.presampleRelate dCom read st).bind fun p =>
        (ProbComp.eval (actNoReissueNoOpenStep cfg dm pk sk
          (fun idx => if idx = jVal then pure p.2 else cfg.mint.com.eval dm <$>
            cfg.mint.com.openSample) q p.1)).map fun x => (x.1, (x.2, p.2)) := by
  intro dCom read
  by_cases hff : st.firstFresh.isSome = true
  · refine ProbOracleComp.presample_indep_step _ (fun a s' hm => ?_) (fun _ => by
      cases q <;> simp only [actNoReissueNoOpenStep, hff, ↓reduceIte])
    cases q <;> simp only [actNoReissueNoOpenStep, hff, ↓reduceIte] at hm <;> supp_cases hm <;> rfl
  · cases q with
    | clientIssue c₀ ctxIss =>
      exact actNoReissue_presample_step_clientIssue cfg dm pk sk jVal c₀ ctxIss st hff
    | clientSpend tid chal debit =>
      exact actNoReissue_presample_step_clientSpend cfg dm pk sk jVal tid chal debit st hff
    | issue _ _ _ | spend _ _ _ | refund _ _ | clientFinalize _ _ =>
      refine ProbOracleComp.presample_indep_step _ (fun a s' hm => ?_) (fun _ => by
        rw [actNoReissueNoOpen_alloc_indep cfg dm pk sk _ _ _ (fun _ _ h => by cases h)
          (fun _ _ _ h => by cases h)])
      simp only [read, actNoReissueNoOpen_honestComs_unchanged cfg dm pk sk _ _
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) st a s' hm]

private lemma actNoReissue_presample_slot
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) (kp : C.PK × C.SK) (jVal : ℕ) :
    let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
    let vk? : Option C.PK := match mode with | .pub => some kp.1 | .priv => none
    let init : ActNoReissueNoOpen C := ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
    let extOpen (out : ACT.ChalBindOutput (actTypes C)) (st : ActNoReissueNoOpen C) :
        ProbComp C.Opening :=
      match (st.pickFresh cfg kp.1 out).bind (fun sp => spendExtract sp.1 sp.2) with
      | some w => pure w.r | none => cfg.mint.com.openSample
    (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (actNoReissueNoOpenStep cfg dm kp.1 kp.2
          (fun _ => cfg.mint.com.eval dm <$> cfg.mint.com.openSample) q s))
        (A kp.1 vk?) init).bind (fun ⟨out, st⟩ =>
          (ProbOracleComp.presampleRelate (cfg.mint.com.eval dm <$> cfg.mint.com.openSample).eval
            (fun s => s.honestComs[jVal]?) st).bind fun p =>
              (extOpen out p.1).eval.map fun r => (cfg.mint.com.eval dm r == p.2)) =
      cfg.mint.com.openSample.eval.bind fun rStar =>
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (actNoReissueNoOpenStep cfg dm kp.1 kp.2
            (fun idx => if idx = jVal then pure (cfg.mint.com.eval dm rStar)
              else cfg.mint.com.eval dm <$> cfg.mint.com.openSample) q s))
          (A kp.1 vk?) init).bind fun ⟨out, st⟩ =>
            (extOpen out st).eval.map fun r =>
              (cfg.mint.com.eval dm r == cfg.mint.com.eval dm rStar) := by
  intro dm vk? init extOpen
  have hsim := ProbOracleComp.runWith_simulation
    (fun q s => ProbComp.eval (actNoReissueNoOpenStep cfg dm kp.1 kp.2
      (fun _ => cfg.mint.com.eval dm <$> cfg.mint.com.openSample) q s))
    (fun q p => (ProbComp.eval (actNoReissueNoOpenStep cfg dm kp.1 kp.2
      (fun idx => if idx = jVal then pure p.2 else cfg.mint.com.eval dm <$>
        cfg.mint.com.openSample) q p.1)).map fun x => (x.1, (x.2, p.2)))
    (ProbOracleComp.presampleRelate (cfg.mint.com.eval dm <$> cfg.mint.com.openSample).eval
      fun s => s.honestComs[jVal]?)
    (actNoReissue_presample_step cfg dm kp.1 kp.2 jVal) (A kp.1 vk?) init
  have hinit : ProbOracleComp.presampleRelate
      (cfg.mint.com.eval dm <$> cfg.mint.com.openSample).eval
      (fun s : ActNoReissueNoOpen C => s.honestComs[jVal]?) init =
      (cfg.mint.com.eval dm <$> cfg.mint.com.openSample).eval.map (init, ·) := by
    simp only [ProbOracleComp.presampleRelate, init, List.getElem?_nil]
  rw [hinit, PMF.bind_map] at hsim
  have hbind := congrArg (·.bind fun x =>
    (extOpen x.1 x.2.1).eval.map fun r => (cfg.mint.com.eval dm r == x.2.2)) hsim
  simp only [pmf_norm, Function.comp_def] at hbind
  rw [ProbComp.eval_map, hbind]
  refine congrArg _ (funext fun rStar => ?_)
  rw [← ProbOracleComp.runWith_map_state
    (fun q s => ProbComp.eval (actNoReissueNoOpenStep cfg dm kp.1 kp.2
      (fun idx => if idx = jVal then pure (cfg.mint.com.eval dm rStar)
        else cfg.mint.com.eval dm <$> cfg.mint.com.openSample) q s))
    (fun q p => (ProbComp.eval (actNoReissueNoOpenStep cfg dm kp.1 kp.2
      (fun idx => if idx = jVal then pure p.2 else cfg.mint.com.eval dm <$>
        cfg.mint.com.openSample) q p.1)).map fun x => (x.1, (x.2, p.2)))
    (·, cfg.mint.com.eval dm rStar) (fun _ _ => rfl)]
  simp only [pmf_norm, Function.comp_def]

private lemma actNoReissueOpenInverter_eval_eq
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (q : ℕ)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
    let initN : ActNoReissueNoOpen C := ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
    (inversionExperiment cfg.mint.com.openSample (cfg.mint.com.eval dm)
        (actNoReissueOpenInverter cfg mode dummyNfSec dummyCtx (q + 1) spendExtract A)).eval =
      (PMF.uniformOfFintype (Fin (q + 1))).bind fun j =>
        cfg.mint.sig.keyGen.eval.bind fun kp => cfg.mint.com.openSample.eval.bind fun rStar =>
          (ProbOracleComp.runWith
            (fun qry s => ProbComp.eval (actNoReissueNoOpenStep cfg dm kp.1 kp.2
              (fun idx => if idx = j.val then pure (cfg.mint.com.eval dm rStar)
                else cfg.mint.com.eval dm <$> cfg.mint.com.openSample) qry s))
            (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
            initN).bind fun ⟨out, st⟩ =>
              (match (st.pickFresh cfg kp.1 out).bind (fun sp => spendExtract sp.1 sp.2) with
              | some w => pure w.r | none => cfg.mint.com.openSample).eval.map fun r =>
                (cfg.mint.com.eval dm r == cfg.mint.com.eval dm rStar) := by
  intro dm initN
  let init : ActNoReissueState C := ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
  simp only [inversionExperiment, actNoReissueOpenInverter, ProbOracleComp.eval_runState,
    ProbComp.eval_unifFin, PMF.map, pmf_norm]
  pmf_swap with j kp rStar
  have hstrip := ProbOracleComp.runWith_map_state
    (fun qry s => ProbComp.eval (actNoReissueStep cfg dm kp.1 id (cfg.mint.sig.sign kp.2)
      cfg.spendSys.simProve (fun idx => do
        let r ← cfg.mint.com.openSample
        return (if idx = j.val then cfg.mint.com.eval dm rStar else cfg.mint.com.eval dm r, r))
      qry s))
    (fun qry s => ProbComp.eval (actNoReissueNoOpenStep cfg dm kp.1 kp.2
      (fun idx => if idx = j.val then pure (cfg.mint.com.eval dm rStar)
        else cfg.mint.com.eval dm <$> cfg.mint.com.openSample) qry s))
    stripOpen
    (actNoReissue_stripOpen_step cfg dm kp.1 kp.2 _ _ fun idx => by
      by_cases hij : idx = j.val
      · simp only [hij, ↓reduceIte, PMF.map, pmf_norm, PMF.bind_const]
      · simp only [hij, ↓reduceIte, PMF.map, pmf_norm])
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none)) init
  simp only [stripOpen, init, List.map_nil, dm] at hstrip
  rw [← hstrip, PMF.bind_map]
  refine congrArg _ (funext fun ⟨out, st⟩ => ?_)
  have hpk : ActNoReissueNoOpen.pickFresh cfg kp.1
      { base := st.base, simStmts := st.simStmts, honestComs := st.honestComs.map Prod.fst,
        signed := st.signed, firstFresh := st.firstFresh } out =
      st.pickFresh cfg kp.1 out := rfl
  simp only [Function.comp_def, hpk]
  rfl

private lemma actNoReissue_inv_slot_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (q : ℕ)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) (j : Fin (q + 1)) :
    let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
    let initN : ActNoReissueNoOpen C := ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
    ((actNoReissueRun cfg mode dummyNfSec dummyCtx A).map fun ⟨⟨pk, _⟩, out, st⟩ =>
        match st.pickFresh cfg pk out with
        | none => false
        | some (stmt, pf) =>
          match spendExtract stmt pf with
          | none => false
          | some w =>
            decide ((st.honestComs.map Prod.fst)[j.val]? = some w.c ∧
              cfg.mint.com.eval dm w.r = w.c)) true ≤
      (cfg.mint.sig.keyGen.eval.bind fun kp => cfg.mint.com.openSample.eval.bind fun rStar =>
        (ProbOracleComp.runWith
          (fun qry s => ProbComp.eval (actNoReissueNoOpenStep cfg dm kp.1 kp.2
            (fun idx => if idx = j.val then pure (cfg.mint.com.eval dm rStar)
              else cfg.mint.com.eval dm <$> cfg.mint.com.openSample) qry s))
          (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
          initN).bind fun ⟨out, st⟩ =>
            (match (st.pickFresh cfg kp.1 out).bind (fun sp => spendExtract sp.1 sp.2) with
            | some w => pure w.r | none => cfg.mint.com.openSample).eval.map fun r =>
              (cfg.mint.com.eval dm r == cfg.mint.com.eval dm rStar)) true := by
  intro dm initN
  let init : ActNoReissueState C := ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩
  simp only [actNoReissueRun, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
  have hstrip := ProbOracleComp.runWith_map_state (actNoReissueOracle cfg dm kp.1 kp.2)
    (fun qry s => ProbComp.eval (actNoReissueNoOpenStep cfg dm kp.1 kp.2
      (fun _ => cfg.mint.com.eval dm <$> cfg.mint.com.openSample) qry s))
    stripOpen
    (actNoReissue_stripOpen_step cfg dm kp.1 kp.2 _ _ fun _ => by
      simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def])
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none)) init
  simp only [stripOpen, init, List.map_nil, dm] at hstrip
  rw [← actNoReissue_presample_slot cfg mode dummyNfSec dummyCtx spendExtract A kp j.val,
    ← hstrip, PMF.bind_map, PMF.map]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st⟩ _ => ?_
  dsimp only [Function.comp_def]
  cases hpick : st.pickFresh cfg kp.1 out with
  | none => simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  | some sp =>
    cases hext : spendExtract sp.1 sp.2 with
    | none => simp only [hext, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    | some w =>
      by_cases hm : (st.honestComs.map Prod.fst)[j.val]? = some w.c ∧
          cfg.mint.com.eval dm w.r = w.c
      · have hpickN : ActNoReissueNoOpen.pickFresh cfg kp.1
            { base := st.base, simStmts := st.simStmts,
              honestComs := st.honestComs.map Prod.fst, signed := st.signed,
              firstFresh := st.firstFresh } out = some sp := hpick
        have hcom : cfg.mint.com.eval { nfSec := dummyNfSec, ctxIss := dummyCtx, credit := 0 }
            w.r = w.c := hm.2
        simp only [hm.1, hm.2, and_self, decide_true, ProbOracleComp.presampleRelate, hpickN,
          Option.bind_some, hext, pmf_norm, hcom, beq_self_eq_true, le_refl]
      · simp only [hext, hm, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

private lemma succProb_noReissue_inv_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q) :
    Game.succProbability ((actNoReissueRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          match st.pickFresh cfg pk out with
          | none => false
          | some (stmt, pf) =>
            match spendExtract stmt pf with
            | none => false
            | some w =>
              decide (w.c ∈ st.honestComs.map Prod.fst ∧
                cfg.mint.com.eval ⟨dummyNfSec, dummyCtx, 0⟩ w.r = w.c)) ≤
      (Q : ℝ≥0) * Experiment.succProbability
        (inversionExperiment cfg.mint.com.openSample
          (cfg.mint.com.eval ⟨dummyNfSec, dummyCtx, 0⟩)
          (actNoReissueOpenInverter cfg mode dummyNfSec dummyCtx Q spendExtract A)) := by
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  let invPred :
      (C.PK × C.SK) × (ACT.ChalBindOutput (actTypes C) × ActNoReissueState C) → Bool :=
    fun ⟨⟨pk, _⟩, out, st⟩ =>
      match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) =>
        match spendExtract stmt pf with
        | none => false
        | some w => decide (w.c ∈ st.honestComs.map Prod.fst ∧ cfg.mint.com.eval dm w.r = w.c)
  change Game.succProbability ((actNoReissueRun cfg mode dummyNfSec dummyCtx A).map invPred) ≤ _
  have hlenOf : ∀ {kp out st}, (kp, out, st) ∈
      (actNoReissueRun cfg mode dummyNfSec dummyCtx A).support →
      st.honestComs.length ≤ Q := fun hm => by
    supp_cases hm [actNoReissueRun] with ⟨_, _, _, hrun, rfl, rfl⟩
    exact actNoReissue_honestComs_len_le cfg dm _ _ (hQ _ _) hrun
  cases Q with
  | zero =>
    suffices ((actNoReissueRun cfg mode dummyNfSec dummyCtx A).map invPred) true = 0 by
      simp only [Game.succProbability, this, ENNReal.toNNReal_zero, zero_le]
    rw [Probability.PMF.map_apply_true]
    refine tsum_eq_zero_iff.mpr fun ⟨kp, out, st⟩ => ?_
    by_cases hm : (kp, out, st) ∈ (actNoReissueRun cfg mode dummyNfSec dummyCtx A).support
    · have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlenOf hm))
      cases hpick : st.pickFresh cfg kp.1 out with
      | none => simp only [invPred, hpick, Bool.false_eq_true, ↓reduceIte, mul_zero]
      | some sp =>
        cases hext : spendExtract sp.1 sp.2 <;>
          simp only [invPred, hpick, hext, he, List.map_nil, List.not_mem_nil, false_and,
            decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hm, zero_mul]
  | succ q =>
    refine succProb_le_card_mul_unif _ invPred
      (fun j ⟨⟨pk, _⟩, out, st⟩ =>
        match st.pickFresh cfg pk out with
        | none => false
        | some (stmt, pf) =>
          match spendExtract stmt pf with
          | none => false
          | some w =>
            decide ((st.honestComs.map Prod.fst)[j.val]? = some w.c ∧
              cfg.mint.com.eval dm w.r = w.c))
      _ _ ?_
      (actNoReissue_inv_slot_le cfg mode dummyNfSec dummyCtx q spendExtract A)
      (actNoReissueOpenInverter_eval_eq cfg mode dummyNfSec dummyCtx q spendExtract A)
    rintro ⟨kp, out, st⟩ hm hinv
    cases hpick : st.pickFresh cfg kp.1 out with
    | none => simp only [invPred, hpick, Bool.false_eq_true] at hinv
    | some sp =>
      cases hext : spendExtract sp.1 sp.2 with
      | none => simp only [invPred, hpick, hext, Bool.false_eq_true] at hinv
      | some w =>
        simp only [invPred, hpick, hext, decide_eq_true_eq] at hinv
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hinv.1
        exact ⟨⟨idx, Nat.lt_of_lt_of_le (List.length_map _ ▸ hidx) (hlenOf hm)⟩, Finset.mem_univ _,
          by simp only [hpick, hext, List.getElem?_eq_getElem hidx, hget, hinv.2, and_self,
            decide_true]⟩

/-! #### Main non-reissue challenge-binding theorem -/

private lemma succProb_map_le_add5 {α : Type} (d : PMF α) (p₀ p₁ p₂ p₃ p₄ p₅ : α → Bool)
    (hcov : ∀ z ∈ d.support, p₀ z = true →
      p₁ z = true ∨ p₂ z = true ∨ p₃ z = true ∨ p₄ z = true ∨ p₅ z = true) :
    Game.succProbability (d.map p₀) ≤
      Game.succProbability (d.map p₁) + Game.succProbability (d.map p₂) +
      Game.succProbability (d.map p₃) + Game.succProbability (d.map p₄) +
      Game.succProbability (d.map p₅) := by
  have ha := Game.succProbability_bind_pure_le_add d (f := p₀)
    (g₁ := p₁) (g₂ := fun z => p₂ z || p₃ z || p₄ z || p₅ z) fun z hm hs => by
    rcases hcov z hm hs with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [h, Bool.true_or])
    · exact Or.inr (by simp only [h, Bool.or_true, Bool.true_or])
    · exact Or.inr (by simp only [h, Bool.or_true, Bool.true_or])
    · exact Or.inr (by simp only [h, Bool.or_true])
  have hb := Game.succProbability_bind_pure_le_add d
    (f := fun z => p₂ z || p₃ z || p₄ z || p₅ z) (g₁ := p₂)
    (g₂ := fun z => p₃ z || p₄ z || p₅ z) fun z _ hs => by
    cases hp : p₂ z <;> simp only [hp, Bool.false_or, Bool.true_or] at hs ⊢
    · exact Or.inr hs
    · exact Or.inl trivial
  have hc := Game.succProbability_bind_pure_le_add d (f := fun z => p₃ z || p₄ z || p₅ z)
    (g₁ := p₃) (g₂ := fun z => p₄ z || p₅ z) fun z _ hs => by
    cases hp : p₃ z <;> simp only [hp, Bool.false_or, Bool.true_or] at hs ⊢
    · exact Or.inr hs
    · exact Or.inl trivial
  have hd := Game.succProbability_bind_pure_le_add d (f := fun z => p₄ z || p₅ z)
    (g₁ := p₄) (g₂ := p₅) fun z _ hs => by
    cases hp : p₄ z <;> simp only [hp, Bool.false_or, Bool.true_or] at hs ⊢
    · exact Or.inr hs
    · exact Or.inl trivial
  have hall := ha.trans (add_le_add le_rfl (hb.trans (add_le_add le_rfl
    (hc.trans (add_le_add le_rfl hd)))))
  simpa only [PMF.map, Function.comp_def, add_assoc] using hall

private lemma actNoReissue_fresh_event_split
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.NfSecret] [DecidableEq C.Nullifier] [DecidableEq C.Com] [DecidableEq C.Target]
    (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    {out : ACT.ChalBindOutput (actTypes C)} {st : ActNoReissueState C}
    (hinv : ActNoReissueInv cfg dm pk st) (hsome : (st.pickFresh cfg pk out).isSome = true) :
    (match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) => match spendExtract stmt pf with
        | none => true
        | some w => !@decide (cfg.spendSys.rel stmt w) (Classical.propDecidable _)) = true ∨
    (match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) => match spendExtract stmt pf with
        | none => false
        | some w => decide (cfg.mint.sig.verify pk
            (cfg.mint.tag w.c ⟨w.isInit, w.x, stmt.ctxIss⟩) w.s = true ∧
          cfg.mint.tag w.c ⟨w.isInit, w.x, stmt.ctxIss⟩ ∉
            st.signed.map fun p => cfg.mint.tag p.c p.attr)) = true ∨
    (match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) => match spendExtract stmt pf with
        | none => false
        | some w =>
          let q₂ : ActTagPair C.Com C.Context := ⟨w.c, ⟨w.isInit, w.x, stmt.ctxIss⟩⟩
          decide (w.x ≤ cfg.maxCredit ∧ ∃ q₁ ∈ st.signed, actTagDistinctCom q₁ q₂ = true ∧
            cfg.mint.tag q₁.c q₁.attr = cfg.mint.tag q₂.c q₂.attr)) = true ∨
    (match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) => match spendExtract stmt pf with
        | none => false
        | some w => checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
            cfg.mint.tag cfg.mint.sig stmt w &&
          decide (w.c ∈ st.honestComs.map Prod.fst ∧ dm ≠ ⟨w.nfSec, stmt.ctxIss, w.t⟩)) = true ∨
    (match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) => match spendExtract stmt pf with
        | none => false
        | some w => decide (w.c ∈ st.honestComs.map Prod.fst ∧
          cfg.mint.com.eval dm w.r = w.c)) = true := by
  obtain ⟨⟨stmt, pf⟩, hpick⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hpk, _, _, _⟩ := actNoReissue_pickFresh_ok hinv hpick
  cases hext : spendExtract stmt pf with
  | none => exact Or.inl (by simp only [hpick, hext])
  | some w =>
    by_cases hrel : cfg.spendSys.rel stmt w
    · have hsp := (cfg.spendRel_iff _ _).mp hrel
      have hchk : checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
          cfg.mint.tag cfg.mint.sig stmt w = true := (checkActSpendRel_eq_true_iff ..).mpr hsp
      let q₂ : ActTagPair C.Com C.Context := ⟨w.c, ⟨w.isInit, w.x, stmt.ctxIss⟩⟩
      by_cases htag : cfg.mint.tag q₂.c q₂.attr ∈
          st.signed.map fun p => cfg.mint.tag p.c p.attr
      · obtain ⟨q₁, hq₁, hteq⟩ := List.mem_map.mp htag
        by_cases hceq : q₁.c = w.c
        · have hcom : w.c ∈ st.honestComs.map Prod.fst :=
            let ⟨r, hr⟩ := (hinv.signed_ok q₁ hq₁).1
            List.mem_map.mpr ⟨(q₁.c, r), hr, hceq⟩
          by_cases hdm : dm = ⟨w.nfSec, stmt.ctxIss, w.t⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by
              simp only [hpick, hext, hcom, hdm, hsp.com_eq, and_self, decide_true]))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by
              simp only [hpick, hext, hchk, hcom, ne_eq, hdm, not_false_eq_true, and_self,
                decide_true, Bool.and_true]))))
        · exact Or.inr (Or.inr (Or.inl (by
            simp only [hpick, hext, decide_eq_true_eq]
            exact ⟨hsp.x_le, q₁, hq₁, decide_eq_true hceq, hteq⟩)))
      · exact Or.inr (Or.inl (by
          simp only [hpick, hext, decide_eq_true_eq]
          exact ⟨hpk ▸ hsp.sig_valid, htag⟩))
    · exact Or.inl (by simp only [hpick, hext, hrel, decide_false, Bool.not_false])

/-- **(c) Positive `ACT-ChalBind-NoReissue` concrete reduction lemma (holds even for raw
`deriveNf = id` as in raw-nullifier VOLE-ACT instantiations):** for any `Q`-query adversary making
zero colluding `.issue` queries (`isNotColludingIssue`), winning `ACT.chalBindExperiment` reduces
to `SecretOpeningZK`, commitment hiding, fresh-statement Sim-Ext, `sig` EUF-CMA, tag-commitment
collision, commitment binding, and opening inversion of `Com(⟨dummyNfSec, dummyCtx, 0⟩, ·)` (which
further reduces to hiding + binding via `blindCom_inversion_le_hiding_add_binding` when
`1 ≤ cfg.maxCredit`). Intermediate extractor-parameterized step (`#7068`). -/
theorem commitProveACT_chalBindNoReissue_succProbability_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.NfSecret] [DecidableEq C.Nullifier] [DecidableEq C.Com] [DecidableEq C.Target]
    [Inhabited C.Target] [Inhabited C.Sig]
    (cfg : ActConfig C) (hSpend : cfg.spendSys.Complete)
    (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ pk vk?, (A pk vk?).IsQueryBounded Q)
    (hNoIssue : ∀ pk vk?, (A pk vk?).QueriesSatisfy isNotColludingIssue) :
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
          (actNoReissueSimExtAdv cfg mode dummyNfSec dummyCtx A)) +
      Experiment.succProbability
        (cfg.mint.sig.eufCmaExperiment
          (actNoReissueSigForger cfg mode dummyNfSec dummyCtx spendExtract A)) +
      Experiment.succProbability
        (actTagCollisionExperiment cfg.maxCredit cfg.mint.tag actTagDistinctCom
          (actNoReissueTagCollider cfg mode dummyNfSec dummyCtx spendExtract A)) +
      Experiment.succProbability
        (cfg.mint.com.toCommitmentScheme.bindingExperiment
          (actNoReissueComBinder cfg mode dummyNfSec dummyCtx spendExtract A)) +
      (Q : ℝ≥0) * Experiment.succProbability
        (inversionExperiment cfg.mint.com.openSample
          (cfg.mint.com.eval ⟨dummyNfSec, dummyCtx, 0⟩)
          (actNoReissueOpenInverter cfg mode dummyNfSec dummyCtx Q spendExtract A)) := by
  have h1 := (commitProveACT_chalBindExperiment_le_zk_add_hide_add_sim cfg hSpend mode dummyNfSec
    dummyCtx A hQ).trans (add_le_add le_rfl
      (succProb_simExt_le_noReissue_pickFresh cfg mode dummyNfSec dummyCtx A hNoIssue))
  have hunion := succProb_map_le_add5 (actNoReissueRun cfg mode dummyNfSec dummyCtx A)
    (fun ⟨⟨pk, _⟩, out, st⟩ => (st.pickFresh cfg pk out).isSome)
    (fun ⟨⟨pk, _⟩, out, st⟩ => match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) => match spendExtract stmt pf with
        | none => true
        | some w => !@decide (cfg.spendSys.rel stmt w) (Classical.propDecidable _))
    (fun ⟨⟨pk, _⟩, out, st⟩ => match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) => match spendExtract stmt pf with
        | none => false
        | some w => decide (cfg.mint.sig.verify pk
            (cfg.mint.tag w.c ⟨w.isInit, w.x, stmt.ctxIss⟩) w.s = true ∧
          cfg.mint.tag w.c ⟨w.isInit, w.x, stmt.ctxIss⟩ ∉
            st.signed.map fun p => cfg.mint.tag p.c p.attr))
    (fun ⟨⟨pk, _⟩, out, st⟩ => match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) => match spendExtract stmt pf with
        | none => false
        | some w =>
          let q₂ : ActTagPair C.Com C.Context := ⟨w.c, ⟨w.isInit, w.x, stmt.ctxIss⟩⟩
          decide (w.x ≤ cfg.maxCredit ∧ ∃ q₁ ∈ st.signed, actTagDistinctCom q₁ q₂ = true ∧
            cfg.mint.tag q₁.c q₁.attr = cfg.mint.tag q₂.c q₂.attr))
    (fun ⟨⟨pk, _⟩, out, st⟩ => match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) => match spendExtract stmt pf with
        | none => false
        | some w => checkActSpendRel cfg.maxCredit cfg.proofFreeIssue cfg.deriveNf cfg.mint.com
            cfg.mint.tag cfg.mint.sig stmt w &&
          decide (w.c ∈ st.honestComs.map Prod.fst ∧
            (⟨dummyNfSec, dummyCtx, 0⟩ : ActComMsg C.NfSecret C.Context) ≠
              ⟨w.nfSec, stmt.ctxIss, w.t⟩))
    (fun ⟨⟨pk, _⟩, out, st⟩ => match st.pickFresh cfg pk out with
      | none => false
      | some (stmt, pf) => match spendExtract stmt pf with
        | none => false
        | some w => decide (w.c ∈ st.honestComs.map Prod.fst ∧
          cfg.mint.com.eval ⟨dummyNfSec, dummyCtx, 0⟩ w.r = w.c))
    fun ⟨kp, out, st⟩ hm hsome => by
      supp_cases hm [actNoReissueRun] with ⟨kp', _, _, hrun, rfl, rfl⟩
      exact actNoReissue_fresh_event_split cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp'.1 spendExtract
        (actNoReissue_run_inv hrun) hsome
  have hbounds := add_le_add (add_le_add (add_le_add (add_le_add
    (succProb_noReissue_simExt_le cfg mode dummyNfSec dummyCtx spendExtract A)
    (succProb_noReissue_sig_le cfg mode dummyNfSec dummyCtx spendExtract A))
    (succProb_noReissue_tag_le cfg mode dummyNfSec dummyCtx spendExtract A))
    (succProb_noReissue_bind_le cfg mode dummyNfSec dummyCtx spendExtract A))
    (succProb_noReissue_inv_le cfg mode dummyNfSec dummyCtx spendExtract A hQ)
  simpa only [add_assoc] using h1.trans (add_le_add le_rfl (hunion.trans hbounds))

end ChalBindNoReissue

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
    letI : Inhabited C.Target := ⟨⟨⟨0, (), 0⟩, ⟨false, 0, ()⟩⟩⟩
    isNotColludingIssue (T := actTypes C) (.clientIssue 1 ()) ∧
    ¬ isNotColludingIssue (T := actTypes C) (.issue ⟨⟨0, (), 0⟩, ()⟩ 1 ()) ∧
    (actNoReissueSimExtAdv cfg .pub 0 () A0).IsQueryBounded 0 ∧
    (actNoReissueSigForger cfg .pub 0 () (fun _ _ => none) A0 ()).IsQueryBounded 0 ∧
    Experiment.succProbability (ACT.chalBindExperiment (commitProveACT cfg) .pub A0) < 1 := by
  intro C cfg A0
  let _ : Inhabited C.Target := ⟨⟨⟨0, (), 0⟩, ⟨false, 0, ()⟩⟩⟩
  have hQ0 : ∀ pk vk?, (A0 pk vk?).IsQueryBounded 0 := fun _ _ => .pure _ 0
  have hNoIss : ∀ pk vk?, (A0 pk vk?).QueriesSatisfy isNotColludingIssue := fun _ _ =>
    OracleComp.QueriesSatisfy.pure _
  have hSpend : cfg.spendSys.Complete := by
    intro s w hrel p hp
    supp_cases hp [cfg]
    exact (checkActSpendRel_eq_true_iff (C := C) ..).mpr hrel
  have _ := commitProveACT_chalBindNoReissue_succProbability_le cfg hSpend .pub 0 ()
    (fun _ _ => none) A0 hQ0 hNoIss
  have hA0 : Experiment.succProbability (ACT.chalBindExperiment (commitProveACT cfg) .pub A0) = 0 :=
    NNReal.eq (by
      simp only [Experiment.succProbability, Game.succProbability, ACT.chalBindExperiment,
        commitProveACT, cfg, A0, ProbOracleComp.runState_pure, StateT.run_pure, ACT.chalBindAccept,
        pmf_norm]
      split <;> simp only [List.not_mem_nil, false_and, decide_false, PMF.pure_apply,
        Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, NNReal.coe_zero])
  exact ⟨trivial, id, actNoReissueSimExtAdv_queryBound cfg .pub 0 () A0 hQ0,
    actNoReissueSigForger_queryBound cfg .pub 0 () (fun _ _ => none) A0 hQ0 (),
    hA0.symm ▸ (by norm_num : (0 : ℝ≥0) < 1)⟩

end Cslib.Crypto.AnonymousToken.MintPresent
