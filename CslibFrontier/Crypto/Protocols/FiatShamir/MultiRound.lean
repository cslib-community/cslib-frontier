/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.FiatShamir.MultiRound.Core
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Crypto.Quantum.QROM.FiatShamirQrom
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.UntilBad.TwoCost
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-Round Fiat–Shamir Soundness: BCS State-Restoration, ROM, QROM, and Weak-FS Witness

Soundness and attack-witness layer for the unified multi-round Fiat–Shamir framework (Refs #18076),
built on `CslibFrontier.Crypto.Protocols.FiatShamir.MultiRound.Core`:

* **BCS State-Restoration & Round-by-Round Soundness**: `SRQuery`, `SRSpec`, `srHandler`,
  `srSoundnessGame`, `StateRestorationSound`, `RoundByRoundSound`, `HasAcceptingSubtree`, and
  `TreeSpecialSoundness` ⇒ `RoundByRoundSound` ⇒ `StateRestorationSound`.
* **Multi-Round ROM Transform & Reduction**: `FSQuery`, `FSSpec`, `fsQueryToBytes`, `fsProveROM`,
  `fsVerifyROM`, `fsNIZK_complete`, `fsSoundnessGame`, and explicit state-restoration reduction
  `fsToSRProver` with exact query budget `Q + k` and zero out-of-order collision loss for `k ≤ 1`.
* **QROM Hook**: `MultiRoundProtocol.toPublicCoinIP`, `qrom_soundness_of_roundByRound`, and
  `ofSigmaProtocol_qrom_soundness` connecting directly into
  `CslibFrontier.Crypto.Quantum.QROM.FiatShamirQrom`.
* **Checked Weak Fiat–Shamir Attack & Non-Vacuity Witnesses**: exact advantage-`1` Frozen-Heart
  attack (`weakFiatShamir_missingStatement_advantage_one`) when the statement is omitted from the
  hash, contrasted with Strong Fiat–Shamir (`strongFiatShamir_prevents_missingStatement_attack`).

## Main definitions

* `SRQuery`, `SRSpec`, `srHandler`, `SRTranscriptUnlocked`, `srSoundnessGame`,
  `StateRestorationSound`, `RoundByRoundSound`, `HasAcceptingSubtree`, `maxArityPred`.
* `FSQuery`, `FSSpec`, `fsQueryToBytes`, `fsChallengesPrefix`, `fsChallengesProg`, `fsVerifyROM`,
  `fsProveRounds`, `fsProveROM`, `fsSoundnessGame`, `ValidFSChain`, `WellFormedFSQuery`,
  `fsToSRHandler`, `fsToSRProver`.
* `extractInlPairs`, `MultiRoundProtocol.toPublicCoinIP`, `WeakFSQuery`, `WeakFSSpec`,
  `weakFSChallengesPrefix`, `weakFSVerifyROM`, `weakFSSoundnessGame`, `subgroupSchnorr`,
  `weakFSAttackProver`.

## Main results

* `stateRestorationSound_of_roundByRound`, `roundByRoundSound_of_treeSpecialSoundness`,
  `roundByRoundSound_ofSigmaProtocol`, `stateRestorationSound_ofSigmaProtocol`.
* `fsQueryToBytes_injective`, `isQueryBounded_fsChallengesProg`, `fsNIZK_complete`,
  `isQueryBounded_fsToSRProver`, `fsSoundnessGame_le_of_stateRestoration`,
  `fsSoundnessGame_le_of_stateRestoration_of_le_one`, `fsSoundnessGame_le_of_roundByRound`,
  `fsSoundnessGame_le_of_treeSpecialSoundness`, `fsSoundnessGame_ofSigmaProtocol_le`.
* `ipFSVerify_ofSigmaProtocol_eq`, `qrom_soundness_of_roundByRound`,
  `ofSigmaProtocol_qrom_soundness`.
* `subgroupRel_nontrivial`, `isQueryBounded_weakFSAttackProver`,
  `weakFiatShamir_missingStatement_advantage_one`,
  `strongFiatShamir_prevents_missingStatement_attack`, `not_stateRestorationSound_alwaysAccept`.

## Scope and model notes

ROM bounds are query-bounded over `OracleComp`; the QROM hook inherits the sequential unitary
single-query model of `FiatShamirQrom`. Downstream multi-round protocols and sponge-transcript
Fiat–Shamir instances consume this interface under #18076.

## References

* [FiatShamir1986]; [BenSassonChiesaSpooner2016]; [CanettiCHLRRW2019] (locator not verified);
  [ChiesaYogev2024], Version 1.2 (2026-03-25), Definitions 23.2.1–23.2.2 and Theorem 31.2.1;
  [BonehShoup2023], Sections 19.4 and 20.3; [CMS2019] (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.FiatShamir

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols
open scoped NNReal BigOperators

/-! ## Section 3: BCS State-Restoration Soundness, Round-by-Round Soundness, ROM & QROM -/

section StateRestorationAndRBR

variable {k : ℕ} {Witness Statement Msg Chal Resp : Type}

/-- Query to the BCS state-restoration challenge oracle. -/
structure SRQuery (Statement Msg Chal : Type) where
  /-- Public statement on which the partial transcript is extended. -/
  stmt : Statement
  /-- Previously reached partial transcript `[(m_0, c_0), …, (m_{i-1}, c_{i-1})]`. -/
  prefixTranscript : List (Msg × Chal)
  /-- Next prover message `m_i` extending `prefixTranscript`. -/
  msg : Msg

/-- Oracle specification for the BCS state-restoration challenge oracle. -/
abbrev SRSpec (Statement Msg Chal : Type) : OracleSpec (SRQuery Statement Msg Chal) :=
  fun _ => Chal

/-- Stateful handler for the BCS state-restoration challenge oracle: extending any unlocked prefix
of length `< k` samples a fresh uniform challenge `c ← Chal` (permitting arbitrary rewinding) and
unlocks `(q.stmt, q.prefixTranscript ++ [(q.msg, c)])`. -/
@[expose] noncomputable def srHandler (k : ℕ) (Statement Msg Chal : Type)
    [Fintype Chal] [Nonempty Chal] (q : SRQuery Statement Msg Chal) :
    StateT (List (Statement × List (Msg × Chal))) PMF (SRSpec Statement Msg Chal q) :=
  fun unlocked =>
    open Classical in
    if q.prefixTranscript.length < k ∧
        (q.prefixTranscript = [] ∨ (q.stmt, q.prefixTranscript) ∈ unlocked) then
      (PMF.uniformOfFintype Chal).map fun c =>
        (c, (q.stmt, q.prefixTranscript ++ [(q.msg, c)]) :: unlocked)
    else
      PMF.pure (Classical.choice ‹Nonempty Chal›, unlocked)

/-- A full `k`-round transcript `tr` on `x` is unlocked iff `tr.roundPairs` is empty or recorded. -/
@[expose] def SRTranscriptUnlocked (unlocked : List (Statement × List (Msg × Chal)))
    (x : Statement) (tr : MultiRoundTranscript k Msg Chal Resp) : Prop :=
  tr.roundPairs = [] ∨ (x, tr.roundPairs) ∈ unlocked

open Classical in
/-- **BCS State-Restoration Soundness Game** for a `MultiRoundProtocol`. -/
@[expose] noncomputable def srSoundnessGame [Fintype Chal] [Nonempty Chal]
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) (lang : Set Statement)
    (P_SR : OracleComp (SRSpec Statement Msg Chal)
      (Statement × MultiRoundTranscript k Msg Chal Resp)) : Game :=
  ((OracleComp.interpret (srHandler k Statement Msg Chal) P_SR).run []).map
    fun ((x, tr), unlocked) =>
      decide (x ∉ lang ∧ SRTranscriptUnlocked unlocked x tr ∧
        P.verify x tr.msgs tr.chals tr.resp = true)

/-- **BCS State-Restoration Soundness** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024],
Definition 23.2.2) with error budget `ε_sr : ℕ → ℝ≥0`. -/
@[expose] def StateRestorationSound [Fintype Chal] [Nonempty Chal]
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) (lang : Set Statement)
    (ε_sr : ℕ → ℝ≥0) : Prop :=
  ∀ (Q : ℕ)
    (P_SR : OracleComp (SRSpec Statement Msg Chal)
      (Statement × MultiRoundTranscript k Msg Chal Resp)),
    P_SR.IsQueryBounded Q → Game.succProbability (srSoundnessGame P lang P_SR) ≤ ε_sr Q

/-- **Round-by-Round Soundness** ([CanettiCHLRRW2019]; [ChiesaYogev2024], Definition 31.1.1) with
state predicate `State : Statement → List (Msg × Chal) → Prop` (false on doomed prefixes, true on
escaped prefixes) and per-round escape probability at most `ε_rbr`. -/
structure RoundByRoundSound [Fintype Chal] [Nonempty Chal]
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp)
    (lang : Set Statement) (State : Statement → List (Msg × Chal) → Prop) (ε_rbr : ℝ≥0) : Prop where
  /-- Every false statement starts in the doomed state (`¬ State x []`). -/
  init_doomed : ∀ x, x ∉ lang → ¬ State x []
  /-- From any doomed proper prefix (`pref.length < k`) and any prover message `m`, a uniform
  challenge `c ← Chal` enters `State` with probability at most `ε_rbr`. -/
  step_escape_le : ∀ x, x ∉ lang → ∀ pref m, pref.length < k → ¬ State x pref →
    Pr[PMF.uniformOfFintype Chal, {c | State x (pref ++ [(m, c)])}] ≤ (ε_rbr : ℝ)
  /-- Every full `k`-round transcript remaining doomed is rejected for every final response. -/
  reject_of_doomed : ∀ x (msgs : Fin k → Msg) (chals : Fin k → Chal) (resp : Resp),
    ¬ State x (List.ofFn fun j => (msgs j, chals j)) → P.verify x msgs chals resp = false

private theorem toOuterMeasure_srBad_le [Fintype Chal] [Nonempty Chal]
    {P : MultiRoundProtocol k Witness Statement Msg Chal Resp} {lang : Set Statement}
    {State : Statement → List (Msg × Chal) → Prop} {ε_rbr : ℝ≥0}
    (hrbr : RoundByRoundSound P lang State ε_rbr) {Q : ℕ}
    (P_SR : OracleComp (SRSpec Statement Msg Chal)
      (Statement × MultiRoundTranscript k Msg Chal Resp))
    (hQ : P_SR.IsQueryBounded Q) :
    ((OracleComp.interpret (srHandler k Statement Msg Chal) P_SR).run []).toOuterMeasure
      {out | ∃ e ∈ out.2, e.1 ∉ lang ∧ State e.1 e.2} ≤ (Q : ENNReal) * (ε_rbr : ENNReal) := by
  classical
  refine OracleComp.toOuterMeasure_bad_le_const
    (bad := fun unlocked : List (Statement × List (Msg × Chal)) =>
      ∃ e ∈ unlocked, e.1 ∉ lang ∧ State e.1 e.2)
    (fun _ => 1) (ε_rbr : ENNReal) (fun q unlocked hnot => ?_) hQ
    (by rintro ⟨_, hmem, _⟩; exact List.not_mem_nil hmem)
  simp only [Nat.cast_one, one_mul, srHandler]
  split_ifs with hq
  · rw [PMF.toOuterMeasure_map_apply]
    by_cases hx : q.stmt ∉ lang
    · have hdom : ¬ State q.stmt q.prefixTranscript := hq.2.elim
        (fun hnil => hnil ▸ hrbr.init_doomed q.stmt hx)
        (fun hmem hs => hnot ⟨(q.stmt, q.prefixTranscript), hmem, hx, hs⟩)
      have henn : (PMF.uniformOfFintype Chal).toOuterMeasure
          {c | State q.stmt (q.prefixTranscript ++ [(q.msg, c)])} ≤ (ε_rbr : ENNReal) := by
        simpa only [ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _),
          ENNReal.ofReal_coe_nnreal] using
          ENNReal.ofReal_le_ofReal
            (hrbr.step_escape_le q.stmt hx q.prefixTranscript q.msg hq.1 hdom)
      refine ((PMF.uniformOfFintype Chal).toOuterMeasure.mono
        (s₂ := {c | State q.stmt (q.prefixTranscript ++ [(q.msg, c)])}) fun c hc => by
        rcases hc with ⟨e, he, hex, hes⟩
        exact (List.mem_cons.mp he).elim (fun h => by rw [h] at hes; exact hes)
          (fun hold => False.elim (hnot ⟨e, hold, hex, hes⟩))).trans henn
    · refine ((PMF.uniformOfFintype Chal).toOuterMeasure.mono (s₂ := ∅) fun c hc => by
        rcases hc with ⟨e, he, hex, hes⟩
        exact (List.mem_cons.mp he).elim (fun h => hx (by rw [h] at hex; exact hex))
          (fun hold => hnot ⟨e, hold, hex, hes⟩)).trans
        (by simp only [MeasureTheory.OuterMeasure.empty, zero_le])
  · simpa only [Probability.PMF.monad_pure_eq_pure, PMF.toOuterMeasure_pure_apply,
      Set.mem_ofPred_eq, ite_eq_right hnot] using zero_le

/-- **Round-by-round soundness implies state-restoration soundness** ([ChiesaYogev2024],
Theorem 31.2.1): `RoundByRoundSound P lang State ε_rbr` implies `StateRestorationSound` with
`Q`-query error at most `Q * ε_rbr`. -/
theorem stateRestorationSound_of_roundByRound [Fintype Chal] [Nonempty Chal]
    {P : MultiRoundProtocol k Witness Statement Msg Chal Resp} {lang : Set Statement}
    {State : Statement → List (Msg × Chal) → Prop} {ε_rbr : ℝ≥0}
    (hrbr : RoundByRoundSound P lang State ε_rbr) :
    StateRestorationSound P lang (fun Q => (Q : ℝ≥0) * ε_rbr) := by
  classical
  intro Q P_SR hQ
  have henn : srSoundnessGame P lang P_SR true ≤ (Q : ENNReal) * (ε_rbr : ENNReal) := by
    refine (Probability.PMF.map_apply_le_toOuterMeasure _ _ _
      fun ⟨⟨x, tr⟩, unlocked⟩ _ hwin => ?_).trans (toOuterMeasure_srBad_le hrbr P_SR hQ)
    rcases decide_eq_true_eq.mp hwin with ⟨hx, hunl, hacc⟩
    by_contra hnot
    have hdom : ¬ State x tr.roundPairs := hunl.elim
      (fun hnil => hnil ▸ hrbr.init_doomed x hx)
      (fun hmem hs => hnot ⟨(x, tr.roundPairs), hmem, hx, hs⟩)
    exact Bool.false_ne_true
      ((hrbr.reject_of_doomed x tr.msgs tr.chals tr.resp hdom).symm.trans hacc)
  ennreal_to_nnreal [Game.succProbability] using henn

/-! ### Connecting `(k₀, …, k_{r-1})`-Tree Special Soundness to RBR & State Restoration -/

section TreeSpecialSoundToRBR

variable [Fintype Chal] [Nonempty Chal] [DecidableEq Chal]

/-- Existence of an accepting `(ks j, …, ks (k - 1))`-branching suffix transcript tree extending
`pref` for statement `y`. -/
@[expose] def HasAcceptingSubtree (P : MultiRoundProtocol k Witness Statement Msg Chal Resp)
    (ks : Fin k → ℕ) (y : Statement) (pref : List (Msg × Chal)) : Prop :=
  if hlt : pref.length < k then
    ∃ (m : Msg) (S : Finset Chal),
      ks ⟨pref.length, hlt⟩ ≤ S.card ∧
      ∀ c ∈ S, HasAcceptingSubtree P ks y (pref ++ [(m, c)])
  else if hlen : pref.length = k then
    ∃ resp : Resp,
      P.verify y (fun j => (pref[j.val]'(by omega)).1) (fun j => (pref[j.val]'(by omega)).2) resp =
        true
  else False
termination_by k - pref.length
decreasing_by
  simp only [List.length_append, List.length_singleton]
  omega

/-- Maximum per-round branching predecessor `max_j (ks j - 1)`. -/
@[expose] def maxArityPred (ks : Fin k → ℕ) : ℕ :=
  Finset.univ.sup fun j : Fin k => ks j - 1

private def prefixThen {α : Type} {rem : ℕ} (xs : List α) (hrem : xs.length + rem = k)
    (f : Fin rem → α) (j : Fin k) : α :=
  if h : j.val < xs.length then xs[j.val]'h else f ⟨j.val - xs.length, by omega⟩

private theorem prefixThen_append_singleton {α : Type} {rem : ℕ} (xs : List α) (a : α)
    (hrem : xs.length + (rem + 1) = k) (f : Fin rem → α) :
    prefixThen (xs ++ [a]) (by simp only [List.length_append, List.length_singleton]; omega) f =
      prefixThen xs hrem (Fin.cases a f) := by
  funext j
  have hj := j.isLt
  simp only [prefixThen, List.length_append, List.length_singleton]
  split_ifs with h1 h2 h2
  · simp only [List.getElem_append_left h2]
  · rw [show (⟨j.val - xs.length, by omega⟩ : Fin (rem + 1)) = 0 from
        Fin.ext (show j.val - xs.length = 0 by omega), Fin.cases_zero]
    simp only [show j.val = xs.length by omega, List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_singleton]
  · omega
  · rw [show (⟨j.val - xs.length, by omega⟩ : Fin (rem + 1)) =
        Fin.succ ⟨j.val - (xs.length + 1), by omega⟩ from
        Fin.ext (show j.val - xs.length = (j.val - (xs.length + 1)) + 1 by omega), Fin.cases_succ]

private def verifyPref (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) (y : Statement)
    {rem : ℕ} (pref : List (Msg × Chal)) (hrem : pref.length + rem = k)
    (ms : TreeSpecialSound.AllMsgs (List.replicate rem (roundSpec Msg Chal)))
    (cs : TreeSpecialSound.AllChals (List.replicate rem (roundSpec Msg Chal))) (r : Resp) : Bool :=
  P.verify y
    (prefixThen (pref.map Prod.fst) (by rw [List.length_map]; exact hrem) (allMsgsToFin ms))
    (prefixThen (pref.map Prod.snd) (by rw [List.length_map]; exact hrem) (allChalsToFin cs)) r

private theorem verifyPref_append_singleton
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) (y : Statement)
    {rem : ℕ} (pref : List (Msg × Chal)) (m : Msg) (c : Chal)
    (hrem : pref.length + (rem + 1) = k)
    (hrem' : (pref ++ [(m, c)]).length + rem = k) :
    verifyPref P y (pref ++ [(m, c)]) hrem' =
      fun ms cs r => verifyPref P y pref hrem (m, ms) (c, cs) r :=
  funext fun ms => funext fun cs => funext fun r => by
    have hfst : (pref.map Prod.fst).length + (rem + 1) = k := by rw [List.length_map]; exact hrem
    have hsnd : (pref.map Prod.snd).length + (rem + 1) = k := by rw [List.length_map]; exact hrem
    have h1 : prefixThen ((pref ++ [(m, c)]).map Prod.fst)
        (by rw [List.length_map]; exact hrem') (allMsgsToFin ms) =
        prefixThen (pref.map Prod.fst) hfst (Fin.cases m (allMsgsToFin ms)) := by
      rw [← prefixThen_append_singleton (pref.map Prod.fst) m hfst (allMsgsToFin ms)]
      congr 1
      simp only [List.map_append, List.map_singleton]
    have h2 : prefixThen ((pref ++ [(m, c)]).map Prod.snd)
        (by rw [List.length_map]; exact hrem') (allChalsToFin cs) =
        prefixThen (pref.map Prod.snd) hsnd (Fin.cases c (allChalsToFin cs)) := by
      rw [← prefixThen_append_singleton (pref.map Prod.snd) c hsnd (allChalsToFin cs)]
      congr 1
      simp only [List.map_append, List.map_singleton]
    simp only [verifyPref, allMsgsToFin, allChalsToFin, h1, h2]

private theorem exists_transcriptTree_of_hasAcceptingSubtree
    {P : MultiRoundProtocol k Witness Statement Msg Chal Resp} {ks : Fin k → ℕ} {y : Statement} :
    ∀ (rem : ℕ) (pref : List (Msg × Chal)) (hrem : pref.length + rem = k),
      HasAcceptingSubtree P ks y pref →
      ∃ (ks' : List ℕ) (_ : ks' = (List.ofFn ks).drop pref.length)
        (t : TreeSpecialSound.TranscriptTree Resp (List.replicate rem (roundSpec Msg Chal)) ks'),
        t.AllAccept (verifyPref P y pref hrem)
  | 0, pref, hrem, hsub => by
    have hlen : pref.length = k := by omega
    rw [HasAcceptingSubtree] at hsub
    simp only [show ¬ pref.length < k by omega, ↓reduceDIte] at hsub
    simp only [hlen, ↓reduceDIte] at hsub
    obtain ⟨resp, hacc⟩ := hsub
    have hdrop : (List.ofFn ks).drop pref.length = [] := by
      simp only [List.drop_eq_nil_iff, List.length_ofFn, hlen, le_rfl]
    refine ⟨[], hdrop.symm, TreeSpecialSound.TranscriptTree.leaf resp, ?_⟩
    have h1 : prefixThen (k := k) (pref.map Prod.fst) (by rw [List.length_map]; exact hrem)
        (allMsgsToFin (k := 0) (Chal := Chal) PUnit.unit) =
        fun j : Fin k => (pref[j.val]'(by omega)).1 :=
      funext fun j => by
        simp only [prefixThen, List.length_map, hlen, j.isLt, ↓reduceDIte, List.getElem_map]
    have h2 : prefixThen (k := k) (pref.map Prod.snd) (by rw [List.length_map]; exact hrem)
        (allChalsToFin (k := 0) (Msg := Msg) PUnit.unit) =
        fun j : Fin k => (pref[j.val]'(by omega)).2 :=
      funext fun j => by
        simp only [prefixThen, List.length_map, hlen, j.isLt, ↓reduceDIte, List.getElem_map]
    simpa only [TreeSpecialSound.TranscriptTree.AllAccept, verifyPref, h1, h2] using hacc
  | rem + 1, pref, hrem, hsub => by
    classical
    have hlt : pref.length < k := by omega
    rw [HasAcceptingSubtree] at hsub
    simp only [hlt, ↓reduceDIte] at hsub
    obtain ⟨m, S, hcard, hS⟩ := hsub
    let e : Fin S.card ≃ S := (S.equivFin).symm
    let chal : Fin (ks ⟨pref.length, hlt⟩) → Chal := fun i => (e (Fin.castLE hcard i)).val
    have hinj : Function.Injective chal := fun _ _ hij =>
      Fin.castLE_injective hcard (e.injective (Subtype.ext hij))
    have hrem' (i : Fin (ks ⟨pref.length, hlt⟩)) : (pref ++ [(m, chal i)]).length + rem = k := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hchild : ∀ i, ∃ t : TreeSpecialSound.TranscriptTree Resp
        (List.replicate rem (roundSpec Msg Chal)) ((List.ofFn ks).drop (pref.length + 1)),
        t.AllAccept (verifyPref P y (pref ++ [(m, chal i)]) (hrem' i)) := fun i => by
      obtain ⟨ks', hks', t, ht⟩ := exists_transcriptTree_of_hasAcceptingSubtree rem
        (pref ++ [(m, chal i)]) (hrem' i) (hS (chal i) (e (Fin.castLE hcard i)).property)
      simp only [List.length_append, List.length_singleton] at hks'
      subst hks'
      exact ⟨t, ht⟩
    have hdrop : (List.ofFn ks).drop pref.length =
        ks ⟨pref.length, hlt⟩ :: (List.ofFn ks).drop (pref.length + 1) := by
      rw [List.drop_eq_getElem_cons (by simp only [List.length_ofFn]; exact hlt), List.getElem_ofFn]
    refine ⟨ks ⟨pref.length, hlt⟩ :: (List.ofFn ks).drop (pref.length + 1), hdrop.symm,
      TreeSpecialSound.TranscriptTree.node m chal hinj (fun i => Classical.choose (hchild i)),
      fun i => ?_⟩
    simpa only [verifyPref_append_singleton P y pref m (chal i) hrem (hrem' i)] using
      Classical.choose_spec (hchild i)

/-- **Multi-round `(k₀, …, k_{r-1})`-tree special soundness implies round-by-round soundness**
with per-round escape error `(max_j (ks j - 1)) / |Chal|`. -/
theorem roundByRoundSound_of_treeSpecialSoundness
    {W : Type} {P : MultiRoundProtocol k Witness Statement Msg Chal Resp}
    {R : W → Statement → Prop} {ks : Fin k → ℕ}
    {extract : Statement →
      TreeSpecialSound.TranscriptTree Resp (List.replicate k (roundSpec Msg Chal)) (List.ofFn ks) →
      W}
    (htss : P.TreeSpecialSoundness R ks extract) :
    RoundByRoundSound P (language R) (HasAcceptingSubtree P ks)
      ((maxArityPred ks : ℝ≥0) / (Fintype.card Chal : ℝ≥0)) where
  init_doomed y hy hsub := by
    obtain ⟨ks', hks', t, ht⟩ := exists_transcriptTree_of_hasAcceptingSubtree k []
      (by simp only [List.length_nil, Nat.zero_add]) hsub
    simp only [List.length_nil, List.drop_zero] at hks'
    subst hks'
    have hpred : verifyPref P y [] (by simp only [List.length_nil, Nat.zero_add]) =
        fun ms cs r => P.verify y (allMsgsToFin ms) (allChalsToFin cs) r :=
      funext fun ms => funext fun cs => funext fun r => by
        have h1 : prefixThen (([] : List (Msg × Chal)).map Prod.fst)
            (by simp only [List.map_nil, List.length_nil, Nat.zero_add]) (allMsgsToFin ms) =
            allMsgsToFin ms := funext fun j => by
          simp only [prefixThen, List.map_nil, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
            Nat.sub_zero]
        have h2 : prefixThen (([] : List (Msg × Chal)).map Prod.snd)
            (by simp only [List.map_nil, List.length_nil, Nat.zero_add]) (allChalsToFin cs) =
            allChalsToFin cs := funext fun j => by
          simp only [prefixThen, List.map_nil, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
            Nat.sub_zero]
        simp only [verifyPref, h1, h2]
    exact hy ⟨extract y t, htss y t (hpred ▸ ht)⟩
  step_escape_le y _ pref m hlt hdom := by
    classical
    let S := Finset.univ.filter fun c : Chal => HasAcceptingSubtree P ks y (pref ++ [(m, c)])
    have hcard_lt : S.card < ks ⟨pref.length, hlt⟩ := by
      by_contra hge
      rw [HasAcceptingSubtree] at hdom
      simp only [hlt, ↓reduceDIte] at hdom
      exact hdom ⟨m, S, Nat.le_of_not_lt hge, fun c hc => (Finset.mem_filter.mp hc).2⟩
    have hcard_le : S.card ≤ maxArityPred ks := (Nat.le_sub_one_of_lt hcard_lt).trans
      (Finset.le_sup (f := fun j : Fin k => ks j - 1)
        (Finset.mem_univ (⟨pref.length, hlt⟩ : Fin k)))
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal,
      show (Finset.univ.filter (· ∈ {c | HasAcceptingSubtree P ks y (pref ++ [(m, c)])})).card =
        S.card by congr 1]
    push_cast
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
  reject_of_doomed y msgs chals resp hdom := by
    by_contra hne
    apply hdom
    rw [HasAcceptingSubtree]
    simp only [List.length_ofFn, lt_irrefl, ↓reduceDIte, List.getElem_ofFn]
    exact ⟨resp, Bool.eq_true_of_not_eq_false hne⟩

/-- Any `2`-special-sound `SigmaProtocol` embedded via `ofSigmaProtocol` satisfies
round-by-round soundness with per-round error `1 / |C|`. -/
theorem roundByRoundSound_ofSigmaProtocol {X Y T C Z W : Type}
    [Fintype C] [Nonempty C] {P : SigmaProtocol X Y T C Z}
    {R : W → Y → Prop} {extract : Y → T → C → Z → C → Z → W}
    (hsound : P.SpecialSoundness R extract) :
    RoundByRoundSound (ofSigmaProtocol P) (language R)
      (HasAcceptingSubtree (ofSigmaProtocol P) (fun _ => 2))
      ((1 : ℝ≥0) / (Fintype.card C : ℝ≥0)) := by
  classical
  have htss := (ofSigmaProtocol_treeSpecialSoundness_iff P R extract).mpr hsound
  have hmax : maxArityPred (k := 1) (fun _ => 2) = 1 := by
    simp only [maxArityPred, Finset.sup_const Finset.univ_nonempty]
  simpa only [hmax, Nat.cast_one] using roundByRoundSound_of_treeSpecialSoundness htss

/-- Any `2`-special-sound `SigmaProtocol` embedded via `ofSigmaProtocol` satisfies `Q`-query
BCS state-restoration soundness with error `Q / |C|`. -/
theorem stateRestorationSound_ofSigmaProtocol {X Y T C Z W : Type}
    [Fintype C] [Nonempty C] {P : SigmaProtocol X Y T C Z}
    {R : W → Y → Prop} {extract : Y → T → C → Z → C → Z → W}
    (hsound : P.SpecialSoundness R extract) :
    StateRestorationSound (ofSigmaProtocol P) (language R)
      (fun Q => (Q : ℝ≥0) / (Fintype.card C : ℝ≥0)) := by
  simpa only [mul_one_div] using
    stateRestorationSound_of_roundByRound (roundByRoundSound_ofSigmaProtocol hsound)

end TreeSpecialSoundToRBR

/-! ### Multi-Round Fiat–Shamir ROM Transform & State-Restoration Reduction -/

section MultiRoundROM

/-- Transcript-chained multi-round Fiat–Shamir random-oracle query. -/
@[ext]
structure FSQuery (Statement Msg Chal : Type) where
  /-- Public statement absorbed into the challenge hash. -/
  stmt : Statement
  /-- Prover messages `[m_0, …, m_i]` through round `i`. -/
  msgs : List Msg
  /-- Prior challenges `[c_0, …, c_{i-1}]` from rounds strictly before `i`. -/
  prevChals : List Chal
  deriving DecidableEq

/-- Oracle specification for the multi-round Fiat–Shamir random oracle. -/
abbrev FSSpec (Statement Msg Chal : Type) : OracleSpec (FSQuery Statement Msg Chal) :=
  fun _ => Chal

/-- Encode a structured `FSQuery` into a prefix-free domain-separated byte stream. -/
@[expose] def fsQueryToBytes (iv protocolId : List Byte)
    (encStmt : Statement ↪ List Byte) (encMsg : Msg ↪ List Byte) (encChal : Chal ↪ List Byte)
    (q : FSQuery Statement Msg Chal) : List Byte :=
  encodeTranscriptFrame ⟨iv, protocolId, encStmt q.stmt, q.msgs.map encMsg⟩ ++
    frameBytesList (q.prevChals.map encChal)

/-- `fsQueryToBytes` is injective on multi-round Fiat–Shamir queries. -/
theorem fsQueryToBytes_injective (iv protocolId : List Byte)
    (encStmt : Statement ↪ List Byte) (encMsg : Msg ↪ List Byte) (encChal : Chal ↪ List Byte) :
    Function.Injective (fsQueryToBytes iv protocolId encStmt encMsg encChal) := by
  intro q₁ q₂ h
  obtain ⟨htf, hchals⟩ := encodeTranscriptFrame_prefix_free h
  exact FSQuery.ext
    (encStmt.injective (congrArg TranscriptFrame.statement htf))
    (List.map_injective_iff.mpr encMsg.injective (congrArg TranscriptFrame.roundMessages htf))
    (List.map_injective_iff.mpr encChal.injective
      (frameBytesList_prefix_free (rest₁ := []) (rest₂ := [])
        (by simpa only [List.append_nil] using hchals)).1)

/-- Recursively derive the first `m ≤ k` Fiat–Shamir challenges for `(x, msgs)`. -/
@[expose] def fsChallengesPrefix (x : Statement) (msgs : Fin k → Msg) :
    (m : ℕ) → (hm : m ≤ k) → OracleComp (FSSpec Statement Msg Chal) (List Chal)
  | 0, _ => pure []
  | m + 1, hm => do
    let prev ← fsChallengesPrefix x msgs m (Nat.le_of_succ_le hm)
    let c ← OracleComp.query (spec := FSSpec Statement Msg Chal)
      ⟨x, (List.ofFn msgs).take (m + 1), prev⟩
    return prev ++ [c]

private theorem isQueryBounded_fsChallengesPrefix (x : Statement) (msgs : Fin k → Msg) :
    ∀ (m : ℕ) (hm : m ≤ k), (fsChallengesPrefix (Chal := Chal) x msgs m hm).IsQueryBounded m
  | 0, _ => OracleComp.IsCostBounded.pure [] 0
  | m + 1, hm => by
    unfold fsChallengesPrefix
    exact ((isQueryBounded_fsChallengesPrefix x msgs m (Nat.le_of_succ_le hm)).bind fun prev =>
      (OracleComp.IsCostBounded.query _).bind fun c =>
        OracleComp.IsCostBounded.pure (prev ++ [c]) 0).mono (by omega)

/-- Derive all `k` chained Fiat–Shamir challenges `Fin k → Chal` for `(x, msgs)`. -/
@[expose] noncomputable def fsChallengesProg [Nonempty Chal] (x : Statement) (msgs : Fin k → Msg) :
    OracleComp (FSSpec Statement Msg Chal) (Fin k → Chal) := do
  let cs ← fsChallengesPrefix x msgs k le_rfl
  return fun j => cs.getD j.val (Classical.choice ‹Nonempty Chal›)

/-- `fsChallengesProg` makes at most `k` random-oracle queries. -/
theorem isQueryBounded_fsChallengesProg [Nonempty Chal] (x : Statement) (msgs : Fin k → Msg) :
    (fsChallengesProg (Chal := Chal) x msgs).IsQueryBounded k :=
  (isQueryBounded_fsChallengesPrefix x msgs k le_rfl).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- Multi-round Fiat–Shamir non-interactive verifier in the ROM. -/
@[expose] noncomputable def fsVerifyROM [Nonempty Chal]
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp)
    (x : Statement) (prf : MultiRoundProof k Msg Resp) :
    OracleComp (FSSpec Statement Msg Chal) Bool := do
  let chals ← fsChallengesProg x prf.msgs
  return P.verify x prf.msgs chals prf.resp

/-- Execute a Fiat–Shamir ROM prover `A` and derive the `k` verification challenges. -/
@[expose] noncomputable def fsExec [Nonempty Chal]
    (A : OracleComp (FSSpec Statement Msg Chal) (Statement × MultiRoundProof k Msg Resp)) :
    OracleComp (FSSpec Statement Msg Chal) (Statement × MultiRoundTranscript k Msg Chal Resp) := do
  let (x, prf) ← A
  let chals ← fsChallengesProg x prf.msgs
  return (x, ⟨prf.msgs, chals, prf.resp⟩)

private theorem isQueryBounded_fsExec [Nonempty Chal]
    {A : OracleComp (FSSpec Statement Msg Chal) (Statement × MultiRoundProof k Msg Resp)} {Q : ℕ}
    (hA : A.IsQueryBounded Q) : (fsExec A).IsQueryBounded (Q + k) :=
  hA.bind fun (x, prf) =>
    (isQueryBounded_fsChallengesProg x prf.msgs).bind fun _ => OracleComp.IsCostBounded.pure _ 0

section ROMCompleteness

variable [DecidableEq Statement] [DecidableEq Msg] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]

/-- Honest multi-round Fiat–Shamir prover rounds `0, …, m - 1` against the lazy random oracle. -/
@[expose] noncomputable def fsProveRounds
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) (x : Witness) (y : Statement) :
    (m : ℕ) → (hm : m ≤ k) → List (FSQuery Statement Msg Chal × Chal) →
    PMF ((Fin m → Msg) × List Chal × P.State × List (FSQuery Statement Msg Chal × Chal))
  | 0, _, cache => (P.init x y).map fun st => (Fin.elim0, [], st, cache)
  | m + 1, hm, cache =>
    (fsProveRounds P x y m (Nat.le_of_succ_le hm) cache).bind fun res =>
      let (prevMsgs, prevChals, st, cache₁) := res
      let chFn : Fin m → Chal := fun i => prevChals.getD i.val (Classical.choice ‹Nonempty Chal›)
      (P.proverMsg ⟨m, hm⟩ x y st chFn).bind fun (msg, st') =>
        let nextMsgs := Fin.snoc prevMsgs msg
        (ROMSignature.oracle Chal ⟨y, List.ofFn nextMsgs, prevChals⟩ cache₁).map fun (c, cache₂) =>
          (nextMsgs, prevChals ++ [c], st', cache₂)

/-- Honest multi-round Fiat–Shamir prover in the lazy random-oracle model. -/
@[expose] noncomputable def fsProveROM
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp)
    (x : Witness) (y : Statement) (cache : List (FSQuery Statement Msg Chal × Chal)) :
    PMF (MultiRoundProof k Msg Resp × List (FSQuery Statement Msg Chal × Chal)) :=
  (fsProveRounds P x y k le_rfl cache).map fun (msgs, chals, st, cache') =>
    let chFn : Fin k → Chal := fun j => chals.getD j.val (Classical.choice ‹Nonempty Chal›)
    (⟨msgs, P.finalResponse x y st chFn⟩, cache')

private theorem fsProveRounds_inv
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) (x : Witness) (y : Statement) :
    ∀ (m : ℕ) (hm : m ≤ k) (cache : List (FSQuery Statement Msg Chal × Chal))
      (msgs : Fin m → Msg) (cs : List Chal) (st : P.State)
      (cache' : List (FSQuery Statement Msg Chal × Chal)),
      (msgs, cs, st, cache') ∈ (fsProveRounds P x y m hm cache).support →
      ∃ hlen : cs.length = m,
        (∀ i (hi : i < m),
          cache'.lookup ⟨y, (List.ofFn msgs).take (i + 1), cs.take i⟩ =
            some (cs[i]'(hlen.symm ▸ hi))) ∧
        ∀ (fullChals : Fin k → Chal),
          (∀ i (hi : i < m), fullChals ⟨i, Nat.lt_of_lt_of_le hi hm⟩ = cs[i]'(hlen.symm ▸ hi)) →
          (msgs, st) ∈ (P.runRounds x y fullChals m hm).support
  | 0, _, _, _, _, _, _, h => by
    supp_cases h [fsProveRounds] with ⟨st, hst, heq⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ =>
      (PMF.mem_support_map_iff _ _ _).mpr ⟨st, hst, rfl⟩⟩
  | m + 1, hm, cache, msgs, cs, st, cache', h => by
    supp_cases h [fsProveRounds] with
      ⟨⟨prevMsgs, prevChals, st₀, cache₁⟩, h1, ⟨msg, st'⟩, h2, ⟨c, cache₂⟩, h3, heq⟩
    dsimp only at h2 h3 heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    obtain ⟨hlen, hlook, hrun⟩ :=
      fsProveRounds_inv P x y m (Nat.le_of_succ_le hm) cache prevMsgs prevChals st₀ cache₁ h1
    obtain ⟨hcur, hpres, _⟩ := RandomOracle.mem_support_memoize_lookup _ _ h3
    have hlen' : (prevChals ++ [c]).length = m + 1 := by
      simp only [List.length_append, List.length_singleton, hlen]
    refine ⟨hlen', fun i hi => ?_, fun fullChals hfull => ?_⟩
    · by_cases him : i < m
      · have htk : (List.ofFn (Fin.snoc prevMsgs msg)).take (i + 1) =
            (List.ofFn prevMsgs).take (i + 1) :=
          List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega)
            fun j hj _ => by
              simp only [List.length_take, List.length_ofFn] at hj
              simp only [List.getElem_take, List.getElem_ofFn, Fin.snoc, show j < m by omega,
                ↓reduceDIte, cast_eq, Fin.castLT]
        rw [htk, List.take_append_of_le_length (by omega), List.getElem_append_left (by omega)]
        exact hpres _ _ (hlook i him)
      · have hi_eq : i = m := by omega
        subst i
        have hidx : (prevChals ++ [c])[m]'(hlen'.symm ▸ hi) = c := by
          simp only [List.getElem_append_right hlen.le, hlen, Nat.sub_self, List.getElem_singleton]
        rw [List.take_of_length_le (by simp only [List.length_ofFn, le_rfl]),
          show (prevChals ++ [c]).take m = prevChals by
            simpa only [hlen] using List.take_left (l₁ := prevChals) (l₂ := [c]), hidx]
        exact hcur
    · have hprev_eq : (fun i : Fin m =>
            fullChals ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩) =
          (fun i : Fin m => prevChals.getD i.val (Classical.choice ‹Nonempty Chal›)) :=
        funext fun i => by
          have hi := hfull i.val (Nat.lt_succ_of_lt i.isLt)
          rw [List.getElem_append_left (by omega)] at hi
          rw [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ i.isLt),
            Option.getD_some]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨(prevMsgs, st₀),
        hrun fullChals fun i hi => by
          have h' := hfull i (Nat.lt_succ_of_lt hi)
          rw [List.getElem_append_left (hlen.symm ▸ hi)] at h'
          exact h',
        (PMF.mem_support_map_iff _ _ _).mpr ⟨(msg, st'), by simpa only [hprev_eq] using h2, rfl⟩⟩

private theorem fsChallengesPrefix_eq_of_lookup (x : Statement) (msgs : Fin k → Msg)
    (cs : List Chal) (cache : List (FSQuery Statement Msg Chal × Chal)) :
    ∀ (m : ℕ) (hm : m ≤ k) (hlen : m ≤ cs.length),
      (∀ i (hi : i < m),
        cache.lookup ⟨x, (List.ofFn msgs).take (i + 1), cs.take i⟩ = some (cs[i]'(by omega))) →
      (OracleComp.interpret (ROMSignature.oracle Chal) (fsChallengesPrefix x msgs m hm)).run cache =
        PMF.pure (cs.take m, cache)
  | 0, _, _, _ => by
    simp only [fsChallengesPrefix, OracleComp.run_interpret_pure, List.take_zero,
      Probability.PMF.monad_pure_eq_pure]
  | m + 1, hm, hlen, hlook => by
    simp only [fsChallengesPrefix, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      Probability.PMF.monad_bind_eq_bind]
    rw [fsChallengesPrefix_eq_of_lookup x msgs cs cache m (Nat.le_of_succ_le hm) (by omega)
      (fun i hi => hlook i (Nat.lt_succ_of_lt hi)), PMF.pure_bind, ROMSignature.oracle,
      memoize_of_some _ _ _ _ (hlook m (Nat.lt_succ_self m)), Probability.PMF.monad_pure_eq_pure,
      PMF.pure_bind, OracleComp.run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      ← List.take_succ_eq_append_getElem (by omega)]

/-- **Perfect completeness** of multi-round Fiat–Shamir NIZK in the lazy random-oracle model. -/
theorem fsNIZK_complete {P : MultiRoundProtocol k Witness Statement Msg Chal Resp}
    {R : Witness → Statement → Prop} (hP : P.Complete R) {x : Witness} {y : Statement}
    (hxy : R x y) (cache : List (FSQuery Statement Msg Chal × Chal)) :
    (do
      let (prf, cache') ← fsProveROM P x y cache
      let (acc, _) ←
        (OracleComp.interpret (ROMSignature.oracle Chal) (fsVerifyROM P y prf)).run cache'
      return acc) = PMF.pure true := by
  simp only [fsProveROM, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
    fun ⟨msgs, cs, st, cache'⟩ hres => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hlen, hlook, hrun⟩ := fsProveRounds_inv P x y k le_rfl cache msgs cs st cache' hres
  let chFn : Fin k → Chal := fun j => cs.getD j.val (Classical.choice ‹Nonempty Chal›)
  have hpref := fsChallengesPrefix_eq_of_lookup y msgs cs cache' k le_rfl hlen.ge hlook
  simp only [fsVerifyROM, fsChallengesProg, Function.comp_def, OracleComp.run_interpret_bind,
    OracleComp.run_interpret_pure, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, hpref, List.take_of_length_le hlen.le, PMF.pure_bind]
  have hprf : (⟨msgs, P.finalResponse x y st chFn⟩ : MultiRoundProof k Msg Resp) ∈
      (P.transcript x y chFn).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(msgs, st),
      hrun chFn fun i hi => by
        simp only [chFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hi),
          Option.getD_some], rfl⟩
  exact congrArg PMF.pure (hP x y hxy chFn _ hprf)

open Classical in
/-- **Adaptive Multi-Round Fiat–Shamir ROM Soundness Game**. -/
@[expose] noncomputable def fsSoundnessGame
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) (lang : Set Statement)
    (A : OracleComp (FSSpec Statement Msg Chal) (Statement × MultiRoundProof k Msg Resp)) : Game :=
  ((OracleComp.interpret (ROMSignature.oracle Chal) (fsExec A)).run []).map
    fun ((x, tr), _) => decide (x ∉ lang ∧ P.verify x tr.msgs tr.chals tr.resp = true)

end ROMCompleteness

/-! ### Explicit Multi-Round Fiat–Shamir to State-Restoration Reduction -/

/-- Valid recorded Fiat–Shamir chain: every round `i < ms.length` is recorded in `tr`. -/
@[expose] def ValidFSChain (tr : List (FSQuery Statement Msg Chal × Chal))
    (x : Statement) (ms : List Msg) (cs : List Chal) : Prop :=
  ∃ hlen : ms.length = cs.length,
    ∀ i (hi : i < ms.length), (⟨x, ms.take (i + 1), cs.take i⟩, cs[i]'(hlen ▸ hi)) ∈ tr

/-- Well-formedness of a Fiat–Shamir query relative to round count `k` and recorded trace `tr`. -/
structure WellFormedFSQuery (k : ℕ) (tr : List (FSQuery Statement Msg Chal × Chal))
    (q : FSQuery Statement Msg Chal) : Prop where
  /-- At least one prover message is present. -/
  msgs_pos : 1 ≤ q.msgs.length
  /-- Round index does not exceed `k`. -/
  msgs_le : q.msgs.length ≤ k
  /-- One prior challenge per strictly earlier message. -/
  prev_len : q.prevChals.length + 1 = q.msgs.length
  /-- Strictly earlier Fiat–Shamir queries in the chain are already recorded in `tr`. -/
  valid_prefix : ValidFSChain tr q.stmt q.msgs.dropLast q.prevChals

@[ext]
private structure FSSRState (Statement Msg Chal : Type) where
  fs : List (FSQuery Statement Msg Chal × Chal)
  unlocked : List (Statement × List (Msg × Chal))

private def FSCoupledInv (k : ℕ) (s : FSSRState Statement Msg Chal) : Prop :=
  ∀ x ms cs, ms.length ≤ k → ValidFSChain s.fs x ms cs → ms = [] ∨ (x, ms.zip cs) ∈ s.unlocked

private def fsOutOfOrderTargets (k : ℕ) (tr : List (FSQuery Statement Msg Chal × Chal))
    (q : FSQuery Statement Msg Chal) : List Chal :=
  tr.filterMap fun (q', _) =>
    if q'.msgs.length ≤ k ∧ q'.prevChals.length + 1 = q'.msgs.length then
      q'.prevChals[q.msgs.length - 1]?
    else none

private theorem fsOutOfOrderTargets_eq_nil_of_le_one {k : ℕ} (hk : k ≤ 1)
    (tr : List (FSQuery Statement Msg Chal × Chal)) (q : FSQuery Statement Msg Chal) :
    fsOutOfOrderTargets k tr q = [] := by
  induction tr with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨q', _⟩
    rw [fsOutOfOrderTargets, List.filterMap_cons]
    dsimp only
    split_ifs with h
    · rw [List.getElem?_eq_none (by omega : q'.prevChals.length ≤ q.msgs.length - 1)]
      exact ih
    · exact ih

private theorem fsCoupledInv_empty :
    FSCoupledInv k (FSSRState.mk ([] : List (FSQuery Statement Msg Chal × Chal)) []) :=
  fun _ ms _ _ ⟨_, hmem⟩ => match ms with
    | [] => Or.inl rfl
    | _ :: _ => False.elim (List.not_mem_nil (hmem 0 (Nat.zero_lt_succ _)))

private noncomputable def fsNextUnlocked (k : ℕ) (s : FSSRState Statement Msg Chal)
    (q : FSQuery Statement Msg Chal) (c : Chal) : List (Statement × List (Msg × Chal)) :=
  open Classical in
  if hwf : WellFormedFSQuery k s.fs q then
    (q.stmt, q.msgs.dropLast.zip q.prevChals ++
      [(q.msgs.getLast (List.ne_nil_of_length_pos (by have := hwf.msgs_pos; omega)), c)]) ::
      s.unlocked
  else s.unlocked

private theorem validFSChain_prefix_in_old {tr : List (FSQuery Statement Msg Chal × Chal)}
    {q : FSQuery Statement Msg Chal} {c : Chal}
    (hnoHit : c ∉ fsOutOfOrderTargets k tr q) {x : Statement} {ms : List Msg} {cs : List Chal}
    (hms_le : ms.length ≤ k) (hchain : ValidFSChain ((q, c) :: tr) x ms cs)
    (i : ℕ) (hi : i + 1 < ms.length) :
    (⟨x, ms.take (i + 1), cs.take i⟩, cs[i]'(by obtain ⟨hl, _⟩ := hchain; omega)) ∈ tr := by
  obtain ⟨hlen_mc, hmem⟩ := hchain
  rcases List.mem_cons.mp (hmem i (Nat.lt_of_succ_lt hi)) with heq | hold
  · obtain ⟨hq_eq, hc_eq⟩ := Prod.mk.inj heq
    rcases List.mem_cons.mp (hmem (i + 1) hi) with heq2 | hold2
    · have hlen := congrArg (fun p : FSQuery Statement Msg Chal × Chal => p.1.msgs.length)
        (heq.trans heq2.symm)
      simp only [List.length_take] at hlen
      omega
    · refine False.elim (hnoHit (List.mem_filterMap.mpr
        ⟨(⟨x, ms.take (i + 2), cs.take (i + 1)⟩, cs[i + 1]'(by omega)), hold2, ?_⟩))
      have hq_len : q.msgs.length = i + 1 := by
        simpa only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] using
          (congrArg (fun p => p.msgs.length) hq_eq).symm
      have hcond : (ms.take (i + 2)).length ≤ k ∧
          (cs.take (i + 1)).length + 1 = (ms.take (i + 2)).length := by
        simp only [List.length_take]
        omega
      dsimp only
      rw [ite_eq_left hcond, hq_len, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by simp only [List.length_take]; omega), List.getElem_take, hc_eq]
  · exact hold

private theorem fsCoupledInv_step {s : FSSRState Statement Msg Chal} (hinv : FSCoupledInv k s)
    {q : FSQuery Statement Msg Chal} {c : Chal} (hnoHit : c ∉ fsOutOfOrderTargets k s.fs q) :
    FSCoupledInv k ⟨(q, c) :: s.fs, fsNextUnlocked k s q c⟩ := by
  classical
  intro x ms cs hms_le hchain
  cases hms_eq : ms with
  | nil => exact Or.inl rfl
  | cons _ _ =>
    rw [← hms_eq]
    have hms_pos : 0 < ms.length := by rw [hms_eq]; exact Nat.zero_lt_succ _
    have hprev := validFSChain_prefix_in_old hnoHit hms_le hchain
    obtain ⟨hlen_mc, hmem⟩ := hchain
    rcases List.mem_cons.mp (hmem (ms.length - 1) (Nat.sub_lt hms_pos Nat.one_pos)) with
      heq | hold
    · obtain ⟨hq_eq, hc_eq⟩ := Prod.mk.inj heq
      rw [Nat.sub_add_cancel hms_pos, List.take_length] at hq_eq
      subst hq_eq
      have hlen_c : cs.length = ms.length := hlen_mc.symm
      have hwf : WellFormedFSQuery k s.fs ⟨x, ms, cs.take (ms.length - 1)⟩ := by
        refine ⟨hms_pos, hms_le, by simp only [List.length_take]; omega,
          ⟨by simp only [List.length_dropLast, List.length_take]; omega, fun i hi => ?_⟩⟩
        simp only [List.length_dropLast] at hi
        simpa only [List.dropLast_eq_take, List.take_take,
          Nat.min_eq_left (by omega : i + 1 ≤ ms.length - 1),
          Nat.min_eq_left (by omega : i ≤ ms.length - 1), List.getElem_take] using
          hprev i (by omega)
      right
      simp only [fsNextUnlocked, hwf, ↓reduceDIte]
      have hzip : ms.dropLast.zip (cs.take (ms.length - 1)) ++
          [(ms.getLast (List.ne_nil_of_length_pos hms_pos), c)] = ms.zip cs := by
        have hlen_l : (ms.dropLast.zip (cs.take (ms.length - 1))).length = ms.length - 1 := by
          simp only [List.length_zip, List.length_dropLast, List.length_take]
          omega
        refine List.ext_getElem (by simp only [List.length_append, hlen_l, List.length_singleton,
          List.length_zip, hlen_c, min_self]; omega) fun i hi _ => ?_
        simp only [List.length_append, hlen_l, List.length_singleton] at hi
        by_cases hlt : i < ms.length - 1
        · simp only [List.getElem_append_left (hlen_l ▸ hlt), List.getElem_zip,
            List.getElem_dropLast, List.getElem_take]
        · obtain rfl : i = ms.length - 1 := by omega
          simp only [List.getElem_append_right hlen_l.le, hlen_l, Nat.sub_self,
            List.getElem_singleton, List.getElem_zip, List.getLast_eq_getElem, hc_eq]
      rw [hzip]
      exact List.mem_cons_self
    · have hvalid_old : ValidFSChain s.fs x ms cs := ⟨hlen_mc, fun i hi =>
        if hlt : i + 1 < ms.length then hprev i hlt else (show i = ms.length - 1 by omega) ▸ hold⟩
      refine (hinv x ms cs hms_le hvalid_old).imp_right fun hunl => ?_
      dsimp only [fsNextUnlocked]
      split_ifs
      · exact List.mem_cons_of_mem _ hunl
      · exact hunl

section ReductionAnalysis

variable [DecidableEq Statement] [DecidableEq Msg] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]

/-- Stateful `ProbOracleComp (SRSpec ...)` handler translating multi-round Fiat–Shamir ROM queries
into state-restoration oracle queries. -/
@[expose] noncomputable def fsToSRHandler (k : ℕ) (q : FSQuery Statement Msg Chal) :
    StateT (List (FSQuery Statement Msg Chal × Chal))
      (ProbOracleComp (SRSpec Statement Msg Chal)) Chal :=
  fun tr =>
    open Classical in
    match tr.lookup q with
    | some c => pure (c, tr)
    | none => do
      let c ←
        if hwf : WellFormedFSQuery k tr q then
          ProbOracleComp.query ⟨q.stmt, q.msgs.dropLast.zip q.prevChals,
            q.msgs.getLast
              (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hwf.msgs_pos))⟩
        else
          ProbOracleComp.sample (ProbComp.uniform Chal)
      pure (c, (q, c) :: tr)

/-- **Explicit Multi-Round Fiat–Shamir to State-Restoration Prover Reduction** (`fsToSRProver`). -/
@[expose] noncomputable def fsToSRProver (k : ℕ)
    (A : OracleComp (FSSpec Statement Msg Chal) (Statement × MultiRoundProof k Msg Resp)) :
    ProbOracleComp (SRSpec Statement Msg Chal)
      (Statement × MultiRoundTranscript k Msg Chal Resp) :=
  Prod.fst <$> (OracleComp.interpret (fsToSRHandler k) (fsExec A)).run []

private theorem isQueryBounded_fsToSRHandler (q : FSQuery Statement Msg Chal)
    (tr : List (FSQuery Statement Msg Chal × Chal)) :
    ProbOracleComp.IsQueryBounded ((fsToSRHandler k q).run tr) 1 := by
  classical
  dsimp only [fsToSRHandler, StateT.run]
  cases tr.lookup q with
  | some c => exact OracleComp.IsCostBounded.pure (c, tr) 1
  | none =>
    split_ifs
    · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · exact ((ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform Chal)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

variable {P : MultiRoundProtocol k Witness Statement Msg Chal Resp} {lang : Set Statement}
variable {A : OracleComp (FSSpec Statement Msg Chal) (Statement × MultiRoundProof k Msg Resp)}
variable {Q : ℕ}

/-- `fsToSRProver k A` makes at most `Q + k` state-restoration queries when `A` makes `≤ Q`. -/
theorem isQueryBounded_fsToSRProver (hA : A.IsQueryBounded Q) :
    ProbOracleComp.IsQueryBounded (fsToSRProver k A) (Q + k) :=
  (OracleComp.isCostBounded_map_iff Prod.fst _ _).mpr
    (OracleComp.IsCostBounded.run_interpret (isQueryBounded_fsToSRHandler (k := k))
      (isQueryBounded_fsExec hA) [])

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by cases h
  | (k', v') :: tl, h => by
    simp only [List.lookup_cons] at h
    cases hbeq : (a == k')
    · rw [hbeq] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)
    · rw [hbeq] at h
      obtain rfl := beq_iff_eq.mp hbeq
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self

private noncomputable def fsSRStepWith (k : ℕ)
    (fsWellFormed : Statement → List (Msg × Chal) → Msg →
      List (Statement × List (Msg × Chal)) → PMF (Chal × List (Statement × List (Msg × Chal))))
    (q : FSQuery Statement Msg Chal) (s : FSSRState Statement Msg Chal) :
    PMF (Chal × (FSSRState Statement Msg Chal × Bool)) :=
  open Classical in
  let badPre := !(decide (FSCoupledInv k s))
  match s.fs.lookup q with
  | some c => PMF.pure (c, (s, badPre))
  | none =>
    let res :=
      if hwf : WellFormedFSQuery k s.fs q then
        fsWellFormed q.stmt (q.msgs.dropLast.zip q.prevChals)
          (q.msgs.getLast (List.ne_nil_of_length_pos (by have := hwf.msgs_pos; omega))) s.unlocked
      else (PMF.uniformOfFintype Chal).map (·, s.unlocked)
    res.map fun (c, unlocked') =>
      (c, ⟨(q, c) :: s.fs, unlocked'⟩, badPre || decide (c ∈ fsOutOfOrderTargets k s.fs q))

private noncomputable def fsMemHandler (k : ℕ) (q : FSQuery Statement Msg Chal) :
    StateT (FSSRState Statement Msg Chal × Bool) PMF Chal :=
  withBadFlag (fsSRStepWith k fun x pref msg unl =>
    (PMF.uniformOfFintype Chal).map fun c => (c, (x, pref ++ [(msg, c)]) :: unl)) q

private noncomputable def fsCoupledHandler (k : ℕ) (q : FSQuery Statement Msg Chal) :
    StateT (FSSRState Statement Msg Chal × Bool) PMF Chal :=
  withBadFlag (fsSRStepWith k fun x pref msg unl =>
    srHandler k Statement Msg Chal ⟨x, pref, msg⟩ unl) q

private theorem fsMemHandler_none_eq {s : FSSRState Statement Msg Chal}
    {q : FSQuery Statement Msg Chal} (hl : s.fs.lookup q = none) (fl : Bool) :
    fsMemHandler k q (s, fl) =
      open Classical in
      (PMF.uniformOfFintype Chal).map fun c =>
        (c, (⟨(q, c) :: s.fs, fsNextUnlocked k s q c⟩,
          fl || (!(decide (FSCoupledInv k s)) || decide (c ∈ fsOutOfOrderTargets k s.fs q)))) := by
  classical
  dsimp only [fsMemHandler, withBadFlag, fsSRStepWith, fsNextUnlocked]
  rw [hl]
  split_ifs <;> simp only [PMF.map_comp, Function.comp_def, Prod.map, id_eq]

private theorem run_interpret_fsMemHandler_map_fs {γ : Type}
    (prog : OracleComp (FSSpec Statement Msg Chal) γ)
    (s : FSSRState Statement Msg Chal) (flag : Bool) :
    ((OracleComp.interpret (fsMemHandler k) prog).run (s, flag)).map
        (fun (res, (st, _)) => (res, st.fs)) =
      (OracleComp.interpret (ROMSignature.oracle Chal) prog).run s.fs := by
  refine OracleComp.run_interpret_map_state (fsMemHandler k) (ROMSignature.oracle Chal)
    (fun (st, _) => st.fs) (fun q ⟨s, fl⟩ => ?_) prog (s, flag)
  cases h : s.fs.lookup q with
  | some c =>
    dsimp only [fsMemHandler, withBadFlag, fsSRStepWith]
    rw [h, ROMSignature.oracle, memoize_of_some _ _ _ _ h]
    simp only [PMF.pure_map, Prod.map, id_eq, Probability.PMF.monad_pure_eq_pure]
  | none =>
    rw [fsMemHandler_none_eq h fl, ROMSignature.oracle, memoize_of_none _ _ _ h]
    simp only [PMF.map_comp, Function.comp_def, pmf_norm]
    rfl

private theorem runWith_srHandler_fsToSRHandler {γ : Type}
    (prog : OracleComp (FSSpec Statement Msg Chal) γ)
    (s : FSSRState Statement Msg Chal) (flag : Bool) :
    (ProbOracleComp.runWith (srHandler k Statement Msg Chal)
        ((OracleComp.interpret (fsToSRHandler k) prog).run s.fs) s.unlocked).map
        (fun ((res, tr'), unl') => (res, FSSRState.mk tr' unl')) =
      ((OracleComp.interpret (fsCoupledHandler k) prog).run (s, flag)).map
        (Prod.map id Prod.fst) := by
  classical
  unfold fsCoupledHandler
  rw [OracleComp.run_interpret_withBadFlag_map_fst _ _ (fun _ _ => rfl)]
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    simp only [ProbOracleComp.runWith, OracleComp.run_interpret_pure,
      OracleComp.runWith_pure, pmf_norm]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, Probability.PMF.monad_bind_eq_bind]
    rw [ProbOracleComp.runWith_bind, PMF.map_bind]
    have hstep :
        (ProbOracleComp.runWith (srHandler k Statement Msg Chal)
          ((fsToSRHandler k q).run s.fs) s.unlocked).map
          (fun ((c, tr'), unl') => (c, FSSRState.mk tr' unl')) =
        (fsSRStepWith k (fun x pref msg unl =>
          srHandler k Statement Msg Chal ⟨x, pref, msg⟩ unl) q s).map (Prod.map id Prod.fst) := by
      dsimp only [fsToSRHandler, fsSRStepWith, StateT.run]
      cases h : s.fs.lookup q with
      | some c =>
        simp only [ProbOracleComp.runWith, OracleComp.runWith_pure, pmf_norm, PMF.pure_map,
          Prod.map, id_eq]
      | none =>
        split_ifs
        · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          simp only [ProbOracleComp.runWith_pure, pmf_norm, PMF.map_bind, PMF.pure_map,
            PMF.map_comp, Function.comp_def, Prod.map, id_eq]
          rfl
        · rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.run_interpret_bind,
            ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]
          simp only [pmf_norm, ← ProbOracleComp.runWith_eq_run_interpret,
            ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
            PMF.map_comp, Function.comp_def, Prod.map]
          rfl
    rw [← hstep, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ((c, tr'), unl') => ih c ⟨tr', unl'⟩)

private theorem identicalUntilBad_fsHandlers :
    OracleComp.IdenticalUntilBad
      (fsMemHandler (Statement := Statement) (Msg := Msg) (Chal := Chal) k)
      (fsCoupledHandler k) FlagBad := by
  classical
  refine OracleComp.identicalUntilBad_withBadFlag _ _ fun q s a s' => ?_
  dsimp only [fsSRStepWith]
  cases h : s.fs.lookup q with
  | some _ => rfl
  | none =>
    split_ifs with hwf
    · by_cases hinv : FSCoupledInv k s
      · have hpref_len : (q.msgs.dropLast.zip q.prevChals).length < k := by
          simp only [List.length_zip, List.length_dropLast]
          have := hwf.msgs_le
          have := hwf.prev_len
          omega
        have hpref_unl : q.msgs.dropLast.zip q.prevChals = [] ∨
            (q.stmt, q.msgs.dropLast.zip q.prevChals) ∈ s.unlocked :=
          (hinv q.stmt q.msgs.dropLast q.prevChals
            (by rw [List.length_dropLast]; have := hwf.msgs_le; omega) hwf.valid_prefix).imp_left
            fun hnil => by simp only [hnil, List.zip_nil_left]
        simp only [srHandler, hpref_len, hpref_unl, and_self, ↓reduceIte]
      · have hzero : ∀ (res : PMF (Chal × List (Statement × List (Msg × Chal)))),
            (res.map fun (c, unl') =>
              (c, (FSSRState.mk ((q, c) :: s.fs) unl',
                true || decide (c ∈ fsOutOfOrderTargets k s.fs q)))) (a, (s', false)) = 0 := by
          intro res
          rw [PMF.apply_eq_zero_iff]
          intro hmem
          obtain ⟨_, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
          exact Bool.false_ne_true.symm (congrArg (fun (_, (_, fl)) => fl) hEq)
        simp only [hinv, decide_false, Bool.not_false, hzero]
    · rfl

private theorem fsMemHandler_support_step {q : FSQuery Statement Msg Chal}
    {s s' : FSSRState Statement Msg Chal} {fl fl' : Bool} {c : Chal}
    (hmem : (c, (s', fl')) ∈ (fsMemHandler k q (s, fl)).support) :
    (q, c) ∈ s'.fs ∧ (∀ e ∈ s.fs, e ∈ s'.fs) ∧ s'.fs.length ≤ s.fs.length + 1 ∧
      (fl = false → fl' = false → FSCoupledInv k s → FSCoupledInv k s') := by
  classical
  cases hl : s.fs.lookup q with
  | some _ =>
    simp only [fsMemHandler, withBadFlag, fsSRStepWith, hl] at hmem
    supp_cases hmem
    exact ⟨mem_of_lookup_eq_some hl, fun _ he => he, Nat.le_succ _, fun _ _ h => h⟩
  | none =>
    rw [fsMemHandler_none_eq hl fl] at hmem
    obtain ⟨c', _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    obtain ⟨rfl, hst⟩ := Prod.mk.inj hEq
    obtain ⟨hs', hfl'⟩ := Prod.mk.inj hst
    refine ⟨hs' ▸ List.mem_cons_self, fun _ he => hs' ▸ List.mem_cons_of_mem _ he,
      by rw [← hs', List.length_cons], fun h0 h1 hinv => ?_⟩
    subst h0
    simp only [hinv, decide_true, Bool.not_true, Bool.false_or, h1,
      decide_eq_false_iff_not] at hfl'
    exact hs' ▸ fsCoupledInv_step hinv hfl'

private theorem toOuterMeasure_fsMemHandler_bad_le {γ : Type}
    {prog : OracleComp (FSSpec Statement Msg Chal) γ} {n : ℕ} (hn : prog.IsQueryBounded n) :
    ((OracleComp.interpret (fsMemHandler k) prog).run (FSSRState.mk [] [], false)).toOuterMeasure
        {x | FlagBad x.2} ≤
      (if k ≤ 1 then 0
        else ((n * n : ℕ) : ENNReal) * ((1 : ENNReal) / Fintype.card Chal)) := by
  classical
  let Bad (p : FSSRState Statement Msg Chal × Bool) : Prop := p.2 = true ∨ ¬ FSCoupledInv k p.1
  let u : ENNReal := if k ≤ 1 then 0 else (1 : ENNReal) / Fintype.card Chal
  have hbound := OracleComp.toOuterMeasure_bad_le (handler := fsMemHandler k) (bad := Bad)
    (fun _ => 1) (fun (st, _) => (st.fs.length : ENNReal) * u) u
    (fun q ⟨s, fl⟩ hnot => by
      obtain ⟨rfl, hinv⟩ : fl = false ∧ FSCoupledInv k s :=
        ⟨Bool.eq_false_iff.mpr fun ht => hnot (Or.inl ht), not_not.mp fun hn' => hnot (Or.inr hn')⟩
      simp only [Nat.cast_one, one_mul]
      cases hl : s.fs.lookup q with
      | some c =>
        simp only [fsMemHandler, withBadFlag, fsSRStepWith, hl, hinv, decide_true, Bool.not_true,
          Bool.false_or, PMF.pure_map, Prod.map, id_eq, PMF.toOuterMeasure_pure_apply,
          Set.mem_ofPred_eq, Bad, Bool.false_eq_true, false_or, not_true_eq_false, ↓reduceIte,
          zero_le]
      | none =>
        rw [fsMemHandler_none_eq hl false, PMF.toOuterMeasure_map_apply]
        have hsub : (fun c => (c, (FSSRState.mk ((q, c) :: s.fs) (fsNextUnlocked k s q c),
            false || (!(decide (FSCoupledInv k s)) ||
              decide (c ∈ fsOutOfOrderTargets k s.fs q))))) ⁻¹'
              {x | Bad x.2} ⊆ {c | c ∈ fsOutOfOrderTargets k s.fs q} := fun c hc => by
          by_contra hno
          rcases hc with ht | hni
          · simp only [hinv, decide_true, Bool.not_true, Bool.false_or] at ht
            exact hno (decide_eq_true_eq.mp ht)
          · exact hni (fsCoupledInv_step hinv hno)
        refine ((PMF.uniformOfFintype Chal).toOuterMeasure.mono hsub).trans ?_
        by_cases hk : k ≤ 1
        · simp only [fsOutOfOrderTargets_eq_nil_of_le_one hk, List.not_mem_nil, Set.ofPred_false,
            MeasureTheory.OuterMeasure.empty, zero_le]
        · simp only [u, hk, ↓reduceIte]
          exact (Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le _).trans
            (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (List.length_filterMap_le _ s.fs)) zero_le))
    (fun _ ⟨s, _⟩ _ ⟨_, ⟨s', _⟩⟩ hmem _ => by
      obtain ⟨_, _, hlen, _⟩ := fsMemHandler_support_step hmem
      calc (s'.fs.length : ENNReal) * u ≤ ((s.fs.length + 1 : ℕ) : ENNReal) * u :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) zero_le
        _ = (s.fs.length : ENNReal) * u + u := by
            simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul])
    hn hn (s := (FSSRState.mk [] [], false))
    (by simp only [Bad, not_or, not_not]; exact ⟨Bool.false_ne_true, fsCoupledInv_empty⟩)
  refine (((OracleComp.interpret (fsMemHandler k) prog).run
      (FSSRState.mk [] [], false)).toOuterMeasure.mono fun _ hx => Or.inl hx).trans
    (hbound.trans ?_)
  by_cases hk : k ≤ 1 <;>
    simp only [u, hk, ↓reduceIte, List.length_nil, Nat.cast_zero, zero_mul, zero_add,
      mul_zero, Nat.cast_mul, mul_assoc, le_rfl]

private theorem validFSChain_of_mem_support_fsChallengesPrefix
    {x : Statement} {msgs : Fin k → Msg} :
    ∀ (m : ℕ) (hm : m ≤ k) (s s' : FSSRState Statement Msg Chal) (fl fl' : Bool) (cs : List Chal),
      (cs, (s', fl')) ∈
        ((OracleComp.interpret (fsMemHandler k) (fsChallengesPrefix x msgs m hm)).run
          (s, fl)).support →
      ValidFSChain s'.fs x ((List.ofFn msgs).take m) cs ∧ (∀ e ∈ s.fs, e ∈ s'.fs)
  | 0, _, _, _, _, _, _, h => by
    supp_cases h [fsChallengesPrefix, OracleComp.run_interpret_pure]
    exact ⟨⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩, fun _ he => he⟩
  | m + 1, hm, s, s', fl, fl', cs, h => by
    supp_cases h [fsChallengesPrefix, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, OracleComp.run_interpret_pure] with
      ⟨⟨prev, ⟨s₁, fl₁⟩⟩, h1, ⟨c, ⟨s₂, fl₂⟩⟩, h2, heq⟩
    dsimp only at h2 heq
    obtain ⟨rfl, hst⟩ := heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
    obtain ⟨⟨hval_len, hval_mem⟩, hsub1⟩ :=
      validFSChain_of_mem_support_fsChallengesPrefix m (Nat.le_of_succ_le hm) s s₁ fl fl₁ prev h1
    obtain ⟨hmem_cur, hsub2, _, _⟩ := fsMemHandler_support_step h2
    have hlen_prev : prev.length = m := by
      simpa only [List.length_take, List.length_ofFn,
        Nat.min_eq_left (Nat.le_of_succ_le hm)] using hval_len.symm
    refine ⟨⟨by simp only [List.length_take, List.length_ofFn, List.length_append,
        List.length_singleton, Nat.min_eq_left hm, hlen_prev], fun i hi => ?_⟩,
      fun e he => hsub2 e (hsub1 e he)⟩
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hm] at hi
    by_cases him : i < m
    · have h1' := hval_mem i (by simp only [List.length_take, List.length_ofFn,
        Nat.min_eq_left (Nat.le_of_succ_le hm)]; exact him)
      rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt him)] at h1'
      rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt (Nat.lt_succ_of_lt him)),
        List.take_append_of_le_length (by omega), List.getElem_append_left (by omega)]
      exact hsub2 _ h1'
    · have hi_eq : i = m := by omega
      subst i
      have hlt_app : m < (prev ++ [c]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hidx : (prev ++ [c])[m]'hlt_app = c := by
        simp only [List.getElem_append_right hlen_prev.le, hlen_prev, Nat.sub_self,
          List.getElem_singleton]
      rw [List.take_take, Nat.min_self,
        show (prev ++ [c]).take m = prev by
          simpa only [hlen_prev] using List.take_left (l₁ := prev) (l₂ := [c]), hidx]
      exact hmem_cur

private theorem unlocked_of_good_fsMemRun
    {x : Statement} {tr : MultiRoundTranscript k Msg Chal Resp} {s' : FSSRState Statement Msg Chal}
    (hmem : ((x, tr), (s', false)) ∈
      ((OracleComp.interpret (fsMemHandler k) (fsExec A)).run
        (FSSRState.mk [] [], false)).support) :
    SRTranscriptUnlocked s'.unlocked x tr := by
  have hinv_final : FSCoupledInv k s' :=
    OracleComp.run_interpret_invariant (fsMemHandler k) (fun p => p.2 = false → FSCoupledInv k p.1)
      (fun q ⟨s, fl⟩ hpre _ ⟨_, _⟩ hstep hfl'' => by
        subst hfl''
        have hfl0 : fl = false := Bool.eq_false_iff.mpr fun ht =>
          Bool.false_ne_true ((OracleComp.isFlagMonotone_withBadFlag _).absorb q (s, true) rfl
            _ (ht ▸ hstep))
        obtain ⟨_, _, _, hpres⟩ := fsMemHandler_support_step hstep
        exact hpres hfl0 rfl (hpre hfl0))
      (fsExec A) (⟨[], []⟩, false) (fun _ => fsCoupledInv_empty) (x, tr) (s', false) hmem rfl
  supp_cases hmem [fsExec, fsChallengesProg, OracleComp.run_interpret_bind,
    OracleComp.run_interpret_pure] with ⟨⟨⟨x₀, prf⟩, ⟨s₁, fl₁⟩⟩, _, ⟨chFn, ⟨s₂, fl₂⟩⟩, hcs, heq⟩
  dsimp only at hcs heq
  obtain ⟨⟨rfl, rfl⟩, hst⟩ := heq
  obtain ⟨rfl, rfl⟩ := hst
  obtain ⟨⟨cs, ⟨s₃, fl₃⟩⟩, hcsList, heq_cs⟩ := hcs
  obtain ⟨rfl, hst2⟩ := Prod.mk.inj heq_cs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst2
  obtain ⟨hval, _⟩ :=
    validFSChain_of_mem_support_fsChallengesPrefix k le_rfl s₁ s' fl₁ false cs hcsList
  rw [List.take_of_length_le (by simp only [List.length_ofFn, le_rfl])] at hval
  have hlen_cs : cs.length = k := by
    obtain ⟨hl, _⟩ := hval
    simpa only [List.length_ofFn] using hl.symm
  have hzip : (List.ofFn prf.msgs).zip cs =
      (MultiRoundTranscript.mk prf.msgs
        (fun j : Fin k => cs.getD j.val (Classical.choice ‹Nonempty Chal›))
        prf.resp).roundPairs :=
    List.ext_getElem
      (by simp only [MultiRoundTranscript.roundPairs, List.length_zip, List.length_ofFn, hlen_cs,
        min_self])
      fun i hi _ => by
        simp only [List.length_zip, List.length_ofFn, hlen_cs, min_self] at hi
        simp only [MultiRoundTranscript.roundPairs, List.getElem_zip, List.getElem_ofFn,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen_cs.symm ▸ hi),
          Option.getD_some]
  exact (hinv_final x (List.ofFn prf.msgs) cs (by simp only [List.length_ofFn, le_rfl]) hval).imp
    (fun hnil => by rw [← hzip, hnil, List.zip_nil_left]) (fun hu => by rwa [← hzip])

open Classical in
private theorem coupled_srWin_le {ε_sr : ℕ → ℝ≥0}
    (hsr : StateRestorationSound P lang ε_sr) (hA : A.IsQueryBounded Q) :
    (((OracleComp.interpret (fsCoupledHandler k) (fsExec A)).run (FSSRState.mk [] [], false)).map
      fun ((x, tr), (s', _)) =>
        decide (x ∉ lang ∧ SRTranscriptUnlocked s'.unlocked x tr ∧
          P.verify x tr.msgs tr.chals tr.resp = true)) true ≤ (ε_sr (Q + k) : ENNReal) := by
  have hmap_eq : (ProbOracleComp.runWith (srHandler k Statement Msg Chal) (fsToSRProver k A) []).map
      (fun ((x, tr), unl) => decide (x ∉ lang ∧ SRTranscriptUnlocked unl x tr ∧
        P.verify x tr.msgs tr.chals tr.resp = true)) =
      ((OracleComp.interpret (fsCoupledHandler k) (fsExec A)).run (FSSRState.mk [] [], false)).map
        (fun ((x, tr), (s', _)) => decide (x ∉ lang ∧ SRTranscriptUnlocked s'.unlocked x tr ∧
          P.verify x tr.msgs tr.chals tr.resp = true)) := by
    rw [fsToSRProver, ProbOracleComp.runWith_map, PMF.map_comp]
    simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using
      congrArg (PMF.map fun ((x, tr), (s' : FSSRState Statement Msg Chal)) =>
        decide (x ∉ lang ∧ SRTranscriptUnlocked s'.unlocked x tr ∧
          P.verify x tr.msgs tr.chals tr.resp = true))
        (runWith_srHandler_fsToSRHandler (k := k) (fsExec A) ⟨[], []⟩ false)
  rw [← hmap_eq, ← ProbOracleComp.coinLaw_bind_runWith_fixCoins, PMF.map_bind,
    ← PMF.toOuterMeasure_apply_singleton]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ω => ?_
  rw [PMF.toOuterMeasure_apply_singleton]
  have hcast := ENNReal.coe_le_coe.mpr (hsr (Q + k) (ProbOracleComp.fixCoins (fsToSRProver k A) ω)
    (ProbOracleComp.isQueryBounded_fixCoins (isQueryBounded_fsToSRProver hA) ω))
  rwa [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), srSoundnessGame,
    ← OracleComp.runWith_eq_run_interpret] at hcast

private theorem fsSoundnessGame_ennreal_le {ε_sr : ℕ → ℝ≥0}
    (hsr : StateRestorationSound P lang ε_sr) (hA : A.IsQueryBounded Q) :
    fsSoundnessGame P lang A true ≤
      (ε_sr (Q + k) : ENNReal) +
        (if k ≤ 1 then 0
          else (((Q + k) * (Q + k) : ℕ) : ENNReal) * ((1 : ENNReal) / Fintype.card Chal)) := by
  classical
  let μMem := (OracleComp.interpret (fsMemHandler k) (fsExec A)).run (FSSRState.mk [] [], false)
  let μCoup :=
    (OracleComp.interpret (fsCoupledHandler k) (fsExec A)).run (FSSRState.mk [] [], false)
  let winPred : (Statement × MultiRoundTranscript k Msg Chal Resp) ×
      (FSSRState Statement Msg Chal × Bool) → Bool :=
    fun ((x, tr), _) => decide (x ∉ lang ∧ P.verify x tr.msgs tr.chals tr.resp = true)
  let winGood : (Statement × MultiRoundTranscript k Msg Chal Resp) ×
      (FSSRState Statement Msg Chal × Bool) → Bool :=
    fun z => decide (¬ FlagBad z.2 ∧ winPred z = true)
  let srWin : (Statement × MultiRoundTranscript k Msg Chal Resp) ×
      (FSSRState Statement Msg Chal × Bool) → Bool :=
    fun ((x, tr), (s', _)) =>
      decide (x ∉ lang ∧ SRTranscriptUnlocked s'.unlocked x tr ∧
        P.verify x tr.msgs tr.chals tr.resp = true)
  have hgame : fsSoundnessGame P lang A true = (μMem.map winPred) true := by
    simpa only [fsSoundnessGame, μMem, winPred, PMF.map_comp, Function.comp_def] using
      (congrArg (fun p => (p.map fun ((x, tr), _) =>
          decide (x ∉ lang ∧ P.verify x tr.msgs tr.chals tr.resp = true)) true)
        (run_interpret_fsMemHandler_map_fs (k := k) (fsExec A) ⟨[], []⟩ false)).symm
  have hsplit : (μMem.map winPred) true ≤
      (μMem.map winGood) true + μMem.toOuterMeasure {z | FlagBad z.2} := by
    rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    exact (μMem.toOuterMeasure.mono (s₂ := (winGood ⁻¹' {true}) ∪ {z | FlagBad z.2}) fun z hz =>
      if hb : FlagBad z.2 then Or.inr hb else Or.inl (decide_eq_true ⟨hb, hz⟩)).trans
      (MeasureTheory.measure_union_le (μ := μMem.toOuterMeasure) _ _)
  have hgood_eq : (μMem.map winGood) true = (μCoup.map winGood) true := by
    simp only [PMF.map_apply]
    refine tsum_congr fun ⟨out, st⟩ => ?_
    by_cases hwin : true = winGood (out, st)
    · simp only [hwin, ↓reduceIte]
      exact identicalUntilBad_fsHandlers.run_apply (fsExec A) (⟨[], []⟩, false) out st
        (decide_eq_true_eq.mp hwin.symm).1
    · simp only [hwin, ↓reduceIte]
  have hcoupl_le : (μCoup.map winGood) true ≤ (ε_sr (Q + k) : ENNReal) := by
    refine ((Probability.PMF.map_apply_le_toOuterMeasure μCoup winGood true
        (s := {z | srWin z = true}) fun ⟨⟨x, tr⟩, ⟨s', fl'⟩⟩ hmem hwin => ?_).trans
      (Probability.PMF.map_apply_eq_toOuterMeasure μCoup srWin true).symm.le).trans
      (coupled_srWin_le hsr hA)
    obtain ⟨hnotBad, hpred⟩ := decide_eq_true_eq.mp hwin
    obtain rfl : fl' = false := Bool.eq_false_iff.mpr hnotBad
    have hmem_mem : ((x, tr), (s', false)) ∈ μMem.support := by
      rw [PMF.mem_support_iff] at hmem ⊢
      rwa [identicalUntilBad_fsHandlers.run_apply (fsExec A) (⟨[], []⟩, false) (x, tr) (s', false)
        hnotBad]
    obtain ⟨hnl, hacc⟩ := decide_eq_true_eq.mp hpred
    exact decide_eq_true ⟨hnl, unlocked_of_good_fsMemRun hmem_mem, hacc⟩
  rw [hgame]
  exact hsplit.trans (add_le_add (hgood_eq ▸ hcoupl_le)
    (toOuterMeasure_fsMemHandler_bad_le (isQueryBounded_fsExec hA)))

/-- **Multi-Round Fiat–Shamir ROM Soundness from BCS State-Restoration Soundness**:
any adaptive `Q`-query ROM prover breaks a state-restoration sound `k`-round protocol with
probability at most `ε_sr (Q + k) + (Q + k)² / |Chal|`. -/
theorem fsSoundnessGame_le_of_stateRestoration {ε_sr : ℕ → ℝ≥0}
    (hsr : StateRestorationSound P lang ε_sr) (hA : A.IsQueryBounded Q) :
    Game.succProbability (fsSoundnessGame P lang A) ≤
      ε_sr (Q + k) + (((Q + k) * (Q + k) : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0) := by
  have hle : (if k ≤ 1 then (0 : ENNReal)
        else (((Q + k) * (Q + k) : ℕ) : ENNReal) * ((1 : ENNReal) / Fintype.card Chal)) ≤
      (((Q + k) * (Q + k) : ℕ) : ENNReal) * ((1 : ENNReal) / Fintype.card Chal) := by
    by_cases hk : k ≤ 1
    · simp only [hk, ↓reduceIte, zero_le]
    · simp only [hk, ↓reduceIte, le_rfl]
  have henn := (fsSoundnessGame_ennreal_le hsr hA).trans (add_le_add le_rfl hle)
  rw [mul_one_div] at henn
  have : NeZero (Fintype.card Chal) := ⟨Fintype.card_ne_zero⟩
  ennreal_to_nnreal [Game.succProbability] using henn

/-- **Exact Single-Round (`k ≤ 1`) Fiat–Shamir ROM Soundness**: when `k ≤ 1`, out-of-order
chain collisions vanish identically, yielding `≤ ε_sr (Q + k)`. -/
theorem fsSoundnessGame_le_of_stateRestoration_of_le_one (hk : k ≤ 1) {ε_sr : ℕ → ℝ≥0}
    (hsr : StateRestorationSound P lang ε_sr) (hA : A.IsQueryBounded Q) :
    Game.succProbability (fsSoundnessGame P lang A) ≤ ε_sr (Q + k) := by
  have henn := fsSoundnessGame_ennreal_le hsr hA
  simp only [hk, ↓reduceIte, add_zero] at henn
  ennreal_to_nnreal [Game.succProbability] using henn

/-- **Multi-Round Fiat–Shamir ROM Soundness from Round-by-Round Soundness**. -/
theorem fsSoundnessGame_le_of_roundByRound {State : Statement → List (Msg × Chal) → Prop}
    {ε_rbr : ℝ≥0} (hrbr : RoundByRoundSound P lang State ε_rbr) (hA : A.IsQueryBounded Q) :
    Game.succProbability (fsSoundnessGame P lang A) ≤
      ((Q + k : ℕ) : ℝ≥0) * ε_rbr +
        (((Q + k) * (Q + k) : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0) :=
  fsSoundnessGame_le_of_stateRestoration (stateRestorationSound_of_roundByRound hrbr) hA

/-- **Multi-Round Fiat–Shamir ROM Soundness from Tree Special Soundness**. -/
theorem fsSoundnessGame_le_of_treeSpecialSoundness {W : Type} {R : W → Statement → Prop}
    {ks : Fin k → ℕ}
    {extract : Statement →
      TreeSpecialSound.TranscriptTree Resp (List.replicate k (roundSpec Msg Chal)) (List.ofFn ks) →
      W}
    (htss : P.TreeSpecialSoundness R ks extract) (hA : A.IsQueryBounded Q) :
    Game.succProbability (fsSoundnessGame P (language R) A) ≤
      ((Q + k : ℕ) : ℝ≥0) * ((maxArityPred ks : ℝ≥0) / (Fintype.card Chal : ℝ≥0)) +
        (((Q + k) * (Q + k) : ℕ) : ℝ≥0) / (Fintype.card Chal : ℝ≥0) :=
  fsSoundnessGame_le_of_roundByRound (roundByRoundSound_of_treeSpecialSoundness htss) hA

end ReductionAnalysis

/-- **Exact `1`-Round Fiat–Shamir ROM Soundness for `ofSigmaProtocol`**:
any adaptive `Q`-query ROM prover wins with probability at most `(Q + 1) / |C|`. -/
theorem fsSoundnessGame_ofSigmaProtocol_le {X Y T C Z W : Type}
    [DecidableEq Y] [DecidableEq T] [DecidableEq C] [Fintype C] [Nonempty C]
    {P : SigmaProtocol X Y T C Z} {R : W → Y → Prop} {extract : Y → T → C → Z → C → Z → W}
    (hsound : P.SpecialSoundness R extract)
    {A : OracleComp (FSSpec Y T C) (Y × MultiRoundProof 1 T Z)} {Q : ℕ}
    (hA : A.IsQueryBounded Q) :
    Game.succProbability (fsSoundnessGame (ofSigmaProtocol P) (language R) A) ≤
      ((Q + 1 : ℕ) : ℝ≥0) / (Fintype.card C : ℝ≥0) :=
  fsSoundnessGame_le_of_stateRestoration_of_le_one (le_rfl : 1 ≤ 1)
    (stateRestorationSound_ofSigmaProtocol hsound) hA

end MultiRoundROM

/-! ### QROM Hook to `CslibFrontier.Crypto.Quantum.QROM.FiatShamirQrom` -/

section QROMHook

/-- Extract all `Sum.inl` messages paired with their challenges from a QROM transcript prefix. -/
@[expose] def extractInlPairs {Msg Resp Chal : Type} :
    List ((Msg ⊕ Resp) × Chal) → Option (List (Msg × Chal))
  | [] => some []
  | (.inl m, c) :: rest => (extractInlPairs rest).map ((m, c) :: ·)
  | (.inr _, _) :: _ => none

private theorem extractInlPairs_append {Msg Resp Chal : Type}
    (xs ys : List ((Msg ⊕ Resp) × Chal)) :
    extractInlPairs (xs ++ ys) =
      (extractInlPairs xs).bind fun a => (extractInlPairs ys).map (a ++ ·) := by
  induction xs with
  | nil => simp only [List.nil_append, extractInlPairs, Option.bind_some, Option.map_id']
  | cons p rest ih =>
    rcases p with ⟨m | r, c⟩
    · simp only [List.cons_append, extractInlPairs, ih]
      cases extractInlPairs rest <;> cases extractInlPairs ys <;> rfl
    · simp only [List.cons_append, extractInlPairs, Option.bind_none]

private theorem length_of_extractInlPairs_eq_some {Msg Resp Chal : Type} :
    ∀ {pref : List ((Msg ⊕ Resp) × Chal)} {out : List (Msg × Chal)},
      extractInlPairs pref = some out → out.length = pref.length
  | [], _, h => by cases h; rfl
  | (.inl _, _) :: _, _, h => by
    simp only [extractInlPairs, Option.map_eq_some_iff] at h
    obtain ⟨tl, htl, rfl⟩ := h
    simp only [List.length_cons, length_of_extractInlPairs_eq_some htl]
  | (.inr _, _) :: _, _, h => by cases h

/-- Lift a `k`-round `MultiRoundProtocol` to a `(k + 1)`-round `QROM.PublicCoinIP` with message
type `Msg ⊕ Resp`: rounds `0, …, k - 1` carry `Sum.inl m_j`, round `k` carries `Sum.inr resp`,
and the trailing challenge `cs k` is ignored by the verifier. -/
@[expose] def MultiRoundProtocol.toPublicCoinIP {k : ℕ} {Witness Statement Msg Chal Resp : Type}
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) :
    QROM.PublicCoinIP (k + 1) Statement (Msg ⊕ Resp) Chal where
  decide x ms cs :=
    match ms ⟨k, Nat.lt_succ_self k⟩,
        extractInlPairs ((List.ofFn fun j : Fin (k + 1) => (ms j, cs j)).take k) with
    | .inr resp, some pairs =>
      if hlen : pairs.length = k then
        P.verify x (fun j => (pairs[j.val]'(by omega)).1)
          (fun j => (pairs[j.val]'(by omega)).2) resp
      else false
    | _, _ => false

/-- For `ofSigmaProtocol P`, `QROM.ipFSVerify` evaluates the genuine `1`-round Fiat–Shamir
verification equation `P.verify x t (f (x, [Sum.inl t], [])) z`. -/
@[simp, scoped grind =] theorem ipFSVerify_ofSigmaProtocol_eq {X Y T C Z : Type}
    (P : SigmaProtocol X Y T C Z) (f : QROM.IPFSQuery Y (T ⊕ Z) C → C)
    (x : Y) (t : T) (z : Z) :
    QROM.ipFSVerify (ofSigmaProtocol P).toPublicCoinIP f x ![Sum.inl t, Sum.inr z] =
      P.verify x t (f (x, [Sum.inl t], [])) z := by
  simp only [QROM.ipFSVerify, MultiRoundProtocol.toPublicCoinIP, ofSigmaProtocol_verify,
    Matrix.cons_val_zero, List.ofFn_succ, List.ofFn_zero, List.take_succ_cons, List.take_zero,
    extractInlPairs, Option.map_some, QROM.ipFSChallenge, QROM.msgPrefix, QROM.ipFSChallenges]
  rfl

private def toQromDoomed (k : ℕ) {Statement Msg Chal Resp : Type} (lang : Set Statement)
    (State : Statement → List (Msg × Chal) → Prop)
    (x : Statement) (pref : List ((Msg ⊕ Resp) × Chal)) : Prop :=
  x ∉ lang ∧
    match extractInlPairs (if pref.length ≤ k then pref else pref.take k) with
    | none => True
    | some base => ¬ State x base

open Classical in
private theorem toQrom_bad_card_le [Fintype Chal] [Nonempty Chal]
    {P : MultiRoundProtocol k Witness Statement Msg Chal Resp} {lang : Set Statement}
    {State : Statement → List (Msg × Chal) → Prop} {ε_rbr : ℝ≥0}
    (hrbr : RoundByRoundSound P lang State ε_rbr)
    (x : Statement) (pref : List ((Msg ⊕ Resp) × Chal)) (m : Msg ⊕ Resp)
    (hlen : pref.length < k + 1) (hdom : toQromDoomed k lang State x pref) :
    ((Finset.univ.filter fun c : Chal =>
        ¬ toQromDoomed k lang State x (pref ++ [(m, c)])).card : ℝ) ≤
      (ε_rbr : ℝ) * (Fintype.card Chal : ℝ) := by
  obtain ⟨hx, hdom⟩ := hdom
  have hempty : (∀ c : Chal, toQromDoomed k lang State x (pref ++ [(m, c)])) →
      ((Finset.univ.filter fun c : Chal =>
        ¬ toQromDoomed k lang State x (pref ++ [(m, c)])).card : ℝ) ≤
      (ε_rbr : ℝ) * (Fintype.card Chal : ℝ) := fun hQ => by
    rw [Finset.filter_eq_empty_iff.mpr fun c _ => not_not.mpr (hQ c), Finset.card_empty,
      Nat.cast_zero]
    positivity
  by_cases hlt : pref.length < k
  · simp only [Nat.le_of_lt hlt, ↓reduceIte] at hdom
    cases hex : extractInlPairs pref with
    | none =>
      refine hempty fun c => ⟨hx, ?_⟩
      simp only [List.length_append, List.length_singleton, show pref.length + 1 ≤ k by omega,
        ↓reduceIte, extractInlPairs_append, hex, Option.bind_none]
    | some base =>
      rw [hex] at hdom
      cases m with
      | inr r =>
        refine hempty fun c => ⟨hx, ?_⟩
        simp only [List.length_append, List.length_singleton, show pref.length + 1 ≤ k by omega,
          ↓reduceIte, extractInlPairs_append, hex, extractInlPairs, Option.bind_some,
          Option.map_none]
      | inl msg =>
        have hreal := hrbr.step_escape_le x hx base msg
          (by rw [length_of_extractInlPairs_eq_some hex]; exact hlt) hdom
        rw [PMF.toOuterMeasure_uniformOfFintype_toReal] at hreal
        have hfil : (Finset.univ.filter fun c : Chal =>
              ¬ toQromDoomed k lang State x (pref ++ [(.inl msg, c)])) =
            Finset.univ.filter fun c : Chal => c ∈ {c | State x (base ++ [(msg, c)])} := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, toQromDoomed,
            hx, not_false_eq_true, List.length_append, List.length_singleton,
            show pref.length + 1 ≤ k by omega, ↓reduceIte, extractInlPairs_append, hex,
            extractInlPairs, Option.map_some, Option.bind_some, not_not]
        rw [hfil]
        exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hreal
  · have heq : pref.length = k := by omega
    refine hempty fun c => ⟨hx, ?_⟩
    simp only [List.length_append, List.length_singleton, heq,
      Nat.not_le.mpr (Nat.lt_succ_self k), ↓reduceIte,
      show (pref ++ [(m, c)]).take k = pref by simpa only [heq] using List.take_left (l₁ := pref)]
    simpa only [heq, le_rfl, ↓reduceIte] using hdom

open Classical in
/-- **Multi-Round QROM Soundness Hook**: connects any `RoundByRoundSound` `MultiRoundProtocol`
directly to `Cslib.Crypto.QROM.fiat_shamir_rbr_qrom_soundness`. -/
theorem qrom_soundness_of_roundByRound {k : ℕ}
    {Witness Statement Msg Chal Resp ι_FS W : Type}
    [Fintype ι_FS] [DecidableEq ι_FS] [Fintype Chal] [AddCommGroup Chal] [Fintype W]
    (R_FS : QROM.QromRange Chal)
    {P : MultiRoundProtocol k Witness Statement Msg Chal Resp} {lang : Set Statement}
    {State : Statement → List (Msg × Chal) → Prop} {ε_rbr : ℝ≥0}
    (hrbr : RoundByRoundSound P lang State ε_rbr)
    (stmt : ι_FS × Chal × W → Statement) (msgs : ι_FS × Chal × W → Fin (k + 1) → Msg ⊕ Resp)
    (fsDecode : ι_FS → QROM.IPFSQuery Statement (Msg ⊕ Resp) Chal)
    (fsEnc : QROM.IPFSQuery Statement (Msg ⊕ Resp) Chal → ι_FS)
    (hfs_inv : ∀ a (j : Fin (k + 1)) (chals : Fin (k + 1) → Chal),
      fsDecode (fsEnc (stmt a, QROM.msgPrefix (msgs a) j, QROM.prevChals chals j)) =
        (stmt a, QROM.msgPrefix (msgs a) j, QROM.prevChals chals j))
    (A : QROM.QuantumOracleAlg ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (q : ℕ) (hq : A.queries ≤ q) :
    (𝔼 H : ι_FS → Chal, Quantum.measureProb (A.run Quantum.addStep H)
        (Finset.univ.filter fun a => stmt a ∉ lang ∧
          QROM.ipFSVerify P.toPublicCoinIP (H ∘ fsEnc) (stmt a) (msgs a) = true)) ≤
      6 * ((q + (k + 1) : ℕ) : ℝ) ^ 2 * (ε_rbr : ℝ) +
        2 * ((k + 1 : ℕ) : ℝ) / (Fintype.card Chal : ℝ) := by
  have : Nonempty Chal := ⟨0⟩
  have hrbrQ : QROM.IPRoundByRoundSoundness P.toPublicCoinIP lang (toQromDoomed k lang State)
      (fun x pref m c => toQromDoomed k lang State x (pref ++ [(m, c)])) :=
    { init_doomed := fun x hx => ⟨hx, by
        simp only [List.length_nil, Nat.zero_le, ↓reduceIte, extractInlPairs]
        exact hrbr.init_doomed x hx⟩
      step_doomed := fun _ _ _ _ _ _ hg => hg
      reject_of_doomed := fun x ms cs ⟨_, hdom⟩ => by
        dsimp only [MultiRoundProtocol.toPublicCoinIP]
        cases ms ⟨k, Nat.lt_succ_self k⟩ with
        | inl _ => rfl
        | inr resp =>
          cases hex : extractInlPairs
              ((List.ofFn fun j : Fin (k + 1) => (ms j, cs j)).take k) with
          | none => rfl
          | some pairs =>
            dsimp only
            split_ifs with hlen
            · simp only [List.length_ofFn, Nat.not_le.mpr (Nat.lt_succ_self k), ↓reduceIte,
                hex] at hdom
              have hp : (List.ofFn fun j : Fin k => ((pairs[j.val]'(by omega)).1,
                  (pairs[j.val]'(by omega)).2)) = pairs :=
                List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun _ _ _ => by
                  simp only [List.getElem_ofFn, Prod.mk.eta]
              exact hrbr.reject_of_doomed x _ _ resp (hp.symm ▸ hdom)
            · rfl }
  exact QROM.fiat_shamir_rbr_qrom_soundness R_FS hrbrQ (NNReal.coe_nonneg ε_rbr)
    (toQrom_bad_card_le hrbr) stmt msgs fsDecode fsEnc hfs_inv A hinit q hq

open Classical in
/-- **1-Round QROM Soundness Hook for `ofSigmaProtocol`**: applies
`Cslib.Crypto.QROM.fiat_shamir_rbr_qrom_soundness` directly to any `2`-special-sound
`SigmaProtocol` embedded via `ofSigmaProtocol` with `ε_rbr = 1 / |C|`. -/
theorem ofSigmaProtocol_qrom_soundness {X Y T C Z W_wit ι_FS W : Type}
    [Fintype ι_FS] [DecidableEq ι_FS] [Fintype C] [AddCommGroup C] [Fintype W]
    (R_FS : QROM.QromRange C) {P : SigmaProtocol X Y T C Z}
    {R : W_wit → Y → Prop} {extract : Y → T → C → Z → C → Z → W_wit}
    (hsound : P.SpecialSoundness R extract)
    (stmt : ι_FS × C × W → Y) (msgs : ι_FS × C × W → Fin 2 → T ⊕ Z)
    (fsDecode : ι_FS → QROM.IPFSQuery Y (T ⊕ Z) C)
    (fsEnc : QROM.IPFSQuery Y (T ⊕ Z) C → ι_FS)
    (hfs_inv : ∀ a (j : Fin 2) (chals : Fin 2 → C),
      fsDecode (fsEnc (stmt a, QROM.msgPrefix (msgs a) j, QROM.prevChals chals j)) =
        (stmt a, QROM.msgPrefix (msgs a) j, QROM.prevChals chals j))
    (A : QROM.QuantumOracleAlg ι_FS C W) (hinit : ‖A.init‖ ≤ 1) (q : ℕ) (hq : A.queries ≤ q) :
    (𝔼 H : ι_FS → C, Quantum.measureProb (A.run Quantum.addStep H)
        (Finset.univ.filter fun a => stmt a ∉ language R ∧
          QROM.ipFSVerify (ofSigmaProtocol P).toPublicCoinIP (H ∘ fsEnc) (stmt a) (msgs a) =
            true)) ≤
      6 * ((q + 2 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / (Fintype.card C : ℝ)) +
        2 * (2 : ℝ) / (Fintype.card C : ℝ) := by
  have : Nonempty C := ⟨0⟩
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast, Nat.reduceAdd,
      Nat.cast_ofNat] using
    qrom_soundness_of_roundByRound R_FS (roundByRoundSound_ofSigmaProtocol hsound)
      stmt msgs fsDecode fsEnc hfs_inv A hinit q hq

end QROMHook

end StateRestorationAndRBR

/-! ## Section 4: Weak Fiat–Shamir Negative Attack Witness & Non-Vacuity Witnesses -/

section WeakFiatShamirWitness

/-- Weak Fiat–Shamir query omitting the public statement `x`. -/
@[ext]
structure WeakFSQuery (Msg Chal : Type) where
  /-- Prover messages `[m_0, …, m_i]` through round `i` (statement omitted). -/
  msgs : List Msg
  /-- Prior challenges `[c_0, …, c_{i-1}]`. -/
  prevChals : List Chal
  deriving DecidableEq

/-- Oracle specification for Weak Fiat–Shamir (statement omitted). -/
abbrev WeakFSSpec (Msg Chal : Type) : OracleSpec (WeakFSQuery Msg Chal) := fun _ => Chal

/-- Derive the first `m ≤ k` Weak Fiat–Shamir challenges without hashing the public statement. -/
@[expose] def weakFSChallengesPrefix {k : ℕ} {Msg Chal : Type} (msgs : Fin k → Msg) :
    (m : ℕ) → (hm : m ≤ k) → OracleComp (WeakFSSpec Msg Chal) (List Chal)
  | 0, _ => pure []
  | m + 1, hm => do
    let prev ← weakFSChallengesPrefix msgs m (Nat.le_of_succ_le hm)
    let c ← OracleComp.query (spec := WeakFSSpec Msg Chal) ⟨(List.ofFn msgs).take (m + 1), prev⟩
    return prev ++ [c]

/-- Weak Fiat–Shamir verifier (omitting the public statement from the challenge hash). -/
@[expose] noncomputable def weakFSVerifyROM {k : ℕ} {Witness Statement Msg Chal Resp : Type}
    [Nonempty Chal] (P : MultiRoundProtocol k Witness Statement Msg Chal Resp)
    (x : Statement) (prf : MultiRoundProof k Msg Resp) :
    OracleComp (WeakFSSpec Msg Chal) Bool := do
  let cs ← weakFSChallengesPrefix prf.msgs k le_rfl
  return P.verify x prf.msgs (fun j => cs.getD j.val (Classical.choice ‹Nonempty Chal›)) prf.resp

open Classical in
/-- Weak Fiat–Shamir adaptive soundness game where the challenge hash omits the statement `x`. -/
@[expose] noncomputable def weakFSSoundnessGame {k : ℕ} {Witness Statement Msg Chal Resp : Type}
    [DecidableEq Msg] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    (P : MultiRoundProtocol k Witness Statement Msg Chal Resp) (lang : Set Statement)
    (A : OracleComp (WeakFSSpec Msg Chal) (Statement × MultiRoundProof k Msg Resp)) : Game :=
  let prog : OracleComp (WeakFSSpec Msg Chal) Bool := do
    let (x, prf) ← A
    let acc ← weakFSVerifyROM P x prf
    pure (decide (x ∉ lang ∧ acc = true))
  ((OracleComp.interpret (ROMSignature.oracle Chal) prog).run []).map Prod.fst

/-- Prime fact for `ZMod 101` used in our concrete witnesses. -/
instance factPrime101 : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- Canonical injection of nonzero field elements `(ZMod 101)ˣ` into `ZMod 101`. -/
@[expose] def unit101Emb : (ZMod 101)ˣ ↪ ZMod 101 := ⟨Units.val, fun _ _ h => Units.ext h⟩

/-- Concrete generator `(1, 0)` of a proper subgroup of `ZMod 101 × ZMod 101`. -/
@[expose] def subgroupGen : ZMod 101 × ZMod 101 := (1, 0)

/-- Concrete non-trivial Schnorr subgroup relation: `w • (1, 0) = y` in `ZMod 101 × ZMod 101`. -/
@[expose] def subgroupRel (w : ZMod 101) (y : ZMod 101 × ZMod 101) : Prop := w • subgroupGen = y

/-- Standard Schnorr Sigma protocol (`SigmaProtocol.schnorr`) over `ZMod 101 × ZMod 101` with
generator `subgroupGen = (1, 0)` and nonzero challenges `(ZMod 101)ˣ`. -/
@[expose] noncomputable def subgroupSchnorr :
    SigmaProtocol (ZMod 101) (ZMod 101 × ZMod 101) (ZMod 101 × ZMod 101) (ZMod 101)ˣ (ZMod 101) :=
  SigmaProtocol.schnorr unit101Emb subgroupGen

/-- Non-triviality of `subgroupRel`: both valid and provably false statements exist. -/
theorem subgroupRel_nontrivial : (∃ w y, subgroupRel w y) ∧ (∃ y, y ∉ language subgroupRel) := by
  refine ⟨⟨0, (0, 0), by simp only [subgroupRel, zero_smul]; rfl⟩, ⟨(0, 1), ?_⟩⟩
  rintro ⟨w, hw⟩
  have h2 := congrArg Prod.snd hw
  simp only [subgroupGen, Prod.smul_snd, smul_zero] at h2
  exact zero_ne_one h2

/-- Explicit `1`-query Weak Fiat–Shamir Frozen-Heart cheating prover: commits to `t = (0, 1)`
outside the subgroup, queries `c = H([t])`, and adaptively solves for `y = (0, -(c⁻¹).val)`. -/
@[expose] def weakFSAttackProver :
    OracleComp (WeakFSSpec (ZMod 101 × ZMod 101) (ZMod 101)ˣ)
      ((ZMod 101 × ZMod 101) × MultiRoundProof 1 (ZMod 101 × ZMod 101) (ZMod 101)) := do
  let t : ZMod 101 × ZMod 101 := (0, 1)
  let c ← OracleComp.query (spec := WeakFSSpec (ZMod 101 × ZMod 101) (ZMod 101)ˣ) ⟨[t], []⟩
  let y : ZMod 101 × ZMod 101 := (0, -((c⁻¹ : (ZMod 101)ˣ) : ZMod 101))
  return (y, ⟨fun _ => t, 0⟩)

/-- `weakFSAttackProver` makes at most `1` oracle query. -/
theorem isQueryBounded_weakFSAttackProver : weakFSAttackProver.IsQueryBounded 1 :=
  (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- **Checked Weak Fiat–Shamir Attack Witness (`weakFiatShamir_missingStatement_advantage_one`)**:
omitting the public statement from the Fiat–Shamir hash lets the `1`-query prover
`weakFSAttackProver` forge an accepting proof on a provably false statement outside
`language subgroupRel` with **exact advantage `1`** and **exact probability `1`**. -/
theorem weakFiatShamir_missingStatement_advantage_one :
    Game.advantage
        (weakFSSoundnessGame (ofSigmaProtocol subgroupSchnorr) (language subgroupRel)
          weakFSAttackProver)
        (PMF.pure false) = 1 ∧
      Pr[weakFSSoundnessGame (ofSigmaProtocol subgroupSchnorr) (language subgroupRel)
        weakFSAttackProver] = 1 := by
  classical
  have hpure : weakFSSoundnessGame (ofSigmaProtocol subgroupSchnorr) (language subgroupRel)
      weakFSAttackProver = PMF.pure true := by
    rw [weakFSSoundnessGame]
    simp only [weakFSAttackProver, weakFSVerifyROM, weakFSChallengesPrefix,
      OracleComp.run_interpret_bind, OracleComp.run_interpret_query, OracleComp.run_interpret_pure,
      ROMSignature.oracle, memoize_of_none _ _ _ (List.lookup_nil), pmf_norm, PMF.map_bind,
      List.ofFn_succ, List.ofFn_zero, List.take_succ_cons, List.take_zero]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun c _ => ?_).trans
      (PMF.bind_const _ _)
    rw [memoize_of_some _ _ _ _ (show ([(WeakFSQuery.mk [(0, 1)] [], c)] :
      List (WeakFSQuery (ZMod 101 × ZMod 101) (ZMod 101)ˣ × (ZMod 101)ˣ)).lookup
      ⟨[(0, 1)], []⟩ = some c by simp only [List.lookup_cons, beq_self_eq_true])]
    simp only [pmf_norm, List.nil_append]
    have hch : ∀ d : (ZMod 101)ˣ, (fun j : Fin 1 => ([c] : List (ZMod 101)ˣ).getD j.val d) =
        fun _ => c := fun _ => funext fun j => by
      have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      simp only [hj, List.getD_cons_zero]
    have hfalse : ((0, -((c⁻¹ : (ZMod 101)ˣ) : ZMod 101)) : ZMod 101 × ZMod 101) ∉
        language subgroupRel := fun ⟨_, hw⟩ => by
      have h2 := congrArg Prod.snd hw
      simp only [subgroupGen, Prod.smul_snd, smul_zero, zero_eq_neg] at h2
      exact (Units.ne_zero c⁻¹) h2
    have hacc : (ofSigmaProtocol subgroupSchnorr).verify
        (0, -((c⁻¹ : (ZMod 101)ˣ) : ZMod 101)) (fun _ => (0, 1)) (fun _ => c) 0 = true := by
      change subgroupSchnorr.Accepts _ _ _ _
      rw [subgroupSchnorr, SigmaProtocol.schnorr_accepts_iff]
      refine Prod.ext (by simp only [subgroupGen, unit101Emb, zero_smul, Prod.fst_zero,
          Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]) ?_
      simp only [subgroupGen, Prod.snd_zero, Prod.snd_add, Prod.smul_snd, zero_smul, smul_eq_mul,
        mul_neg]
      change (0 : ZMod 101) = 1 + -(↑c * ↑c⁻¹)
      rw [Units.mul_inv, add_neg_cancel]
    simp only [hch, hfalse, not_false_eq_true, hacc, and_self, decide_true]
  rw [hpure, Game.advantage_pure_false]
  exact ⟨by simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one],
    by simp only [PMF.pure_apply_self, ENNReal.toReal_one]⟩

private theorem card_units_zmod101 : Fintype.card (ZMod 101)ˣ = 100 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime factPrime101.out]

/-- **Strong Fiat–Shamir prevents the exact same attack**: absorbing the public statement bounds
every `1`-query prover on `ofSigmaProtocol subgroupSchnorr` to success probability `≤ 2 / 100`. -/
theorem strongFiatShamir_prevents_missingStatement_attack
    (A : OracleComp (FSSpec (ZMod 101 × ZMod 101) (ZMod 101 × ZMod 101) (ZMod 101)ˣ)
      ((ZMod 101 × ZMod 101) × MultiRoundProof 1 (ZMod 101 × ZMod 101) (ZMod 101)))
    (hA : A.IsQueryBounded 1) :
    Game.succProbability
      (fsSoundnessGame (ofSigmaProtocol subgroupSchnorr) (language subgroupRel) A) ≤
      (2 : ℝ≥0) / 100 := by
  have hsound : subgroupSchnorr.SpecialSoundness subgroupRel
      (SigmaProtocol.linearExtract unit101Emb) :=
    SigmaProtocol.schnorr_specialSoundness (ι := unit101Emb) (g := subgroupGen)
  simpa only [card_units_zmod101, Nat.reduceAdd, Nat.cast_ofNat] using
    fsSoundnessGame_ofSigmaProtocol_le hsound hA

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity refutation of `StateRestorationSound`: an always-accepting `0`-round protocol
over the empty language fails `StateRestorationSound` for every error schedule with `ε_sr 0 < 1`. -/
theorem not_stateRestorationSound_alwaysAccept {ε_sr : ℕ → ℝ≥0} (hε : ε_sr 0 < 1) :
    ¬ StateRestorationSound
      ({ State := PUnit
         init := fun _ _ => PMF.pure PUnit.unit
         proverMsg := fun j => Fin.elim0 j
         finalResponse := fun _ _ _ _ => PUnit.unit
         verify := fun _ _ _ _ => true } :
        MultiRoundProtocol 0 PUnit PUnit PUnit Bool PUnit)
      ∅ ε_sr := by
  intro hsr
  let P0 : MultiRoundProtocol 0 PUnit PUnit PUnit Bool PUnit :=
    { State := PUnit
      init := fun _ _ => PMF.pure PUnit.unit
      proverMsg := fun j => Fin.elim0 j
      finalResponse := fun _ _ _ _ => PUnit.unit
      verify := fun _ _ _ _ => true }
  let A0 : OracleComp (SRSpec PUnit PUnit Bool)
      (PUnit × MultiRoundTranscript 0 PUnit Bool PUnit) :=
    pure (PUnit.unit, ⟨Fin.elim0, Fin.elim0, PUnit.unit⟩)
  have hQ : A0.IsQueryBounded 0 := .pure _ 0
  have hle := hsr 0 A0 hQ
  have h1 : Game.succProbability (srSoundnessGame P0 ∅ A0) = 1 := by
    simp only [Game.succProbability, srSoundnessGame, A0, P0,
      OracleComp.run_interpret_pure, Probability.PMF.monad_pure_eq_pure, PMF.pure_map,
      SRTranscriptUnlocked, MultiRoundTranscript.roundPairs, List.ofFn_zero,
      Set.mem_empty_iff_false, not_false_eq_true, true_and, true_or, decide_true,
      PMF.pure_apply_self, ENNReal.toNNReal_one]
  exact not_lt_of_ge (h1 ▸ hle) hε

-- Non-vacuity 1: completeness, `StateRestorationSound`, and non-trivial bound `1 / 100 < 1`.
private example :
    (ofSigmaProtocol subgroupSchnorr).Complete subgroupRel ∧
      StateRestorationSound (ofSigmaProtocol subgroupSchnorr) (language subgroupRel)
        (fun Q => (Q : ℝ≥0) / 100) ∧
      ((1 : ℝ≥0) / 100 < 1) := by
  have hsound : subgroupSchnorr.SpecialSoundness subgroupRel
      (SigmaProtocol.linearExtract unit101Emb) :=
    SigmaProtocol.schnorr_specialSoundness (ι := unit101Emb) (g := subgroupGen)
  refine ⟨(ofSigmaProtocol_complete_iff subgroupSchnorr subgroupRel).mpr
      SigmaProtocol.schnorr_complete, ?_, by norm_num⟩
  simpa only [card_units_zmod101, Nat.cast_ofNat] using
    stateRestorationSound_ofSigmaProtocol hsound

-- Non-vacuity 2: framing injectivity, op domain separation, `FSQuery` encoding, and `DuplexSponge`.
private example :
    let toBlk : List Byte → List (BitString 8) :=
      fun bs => BitString.toBlocks 8 (BitString.pad10star 8 (bytesToBitsBE bs))
    let st₁ : DuplexSponge (BitString 8) (BitString 8) := ⟨fun _ => true, fun _ => false⟩
    let st₂ : DuplexSponge (BitString 8) (BitString 8) := ⟨fun _ => false, fun _ => false⟩
    encodeTranscriptFrame ⟨[0x01], [0x46, 0x53], [0x0a], [[0x0b]]⟩ ≠
      encodeTranscriptFrame ⟨[0x01], [0x46, 0x53], [0x0a, 0x0b], []⟩ ∧
      encodeOp (.absorb [0x01] [0x02]) ≠ encodeOp (.squeeze [0x01] 2) ∧
      fsQueryToBytes [0x01] [0x46] (Function.Embedding.refl _) (Function.Embedding.refl _)
          (Function.Embedding.refl _) ⟨[0x0a], [[0x0b]], []⟩ ≠
        fsQueryToBytes [0x01] [0x46] (Function.Embedding.refl _) (Function.Embedding.refl _)
          (Function.Embedding.refl _) ⟨[0x0a, 0x0b], [], []⟩ ∧
      DuplexSponge.ratchet id st₁ = DuplexSponge.ratchet id st₂ ∧
      (DuplexSponge.absorb (C := BitString 8) id toBlk
        (DuplexSponge.init (C := BitString 8) id toBlk [0x01] [0x02] [0x03])
        [0x04] [0x05]).toPair =
        Sponge.absorb (C := BitString 8) id (toBlk (encodeInitHeader [0x01] [0x02] [0x03]) ++
          toBlk (encodeOp (.absorb [0x04] [0x05]))) ∧
      (DuplexSponge.squeeze id toBlk Prod.fst st₁ [0x01] 2).outputs.length = 2 := by
  refine ⟨encodeTranscriptFrame_injective.ne (fun h => by
      have := congrArg TranscriptFrame.roundMessages h
      cases this),
    (fun h => by
      have := (encodeOp_prefix_free (rest₁ := []) (rest₂ := [])
        (by simpa only [List.append_nil] using h)).1
      cases this),
    (fsQueryToBytes_injective _ _ _ _ _).ne (fun h => by
      have := congrArg FSQuery.msgs h
      cases this),
    DuplexSponge.ratchet_eq_of_capacity_eq id rfl,
    DuplexSponge.init_absorb_toPair (C := BitString 8) _ _ _ _ _ _ _,
    DuplexSponge.length_squeeze_outputs _ _ _ _ _ _⟩

open Classical in
-- Non-vacuity 3: QROM verification bridge and concrete QROM bound (`58 / 101 < 1`).
private example (ι_FS W : Type) [Fintype ι_FS] [DecidableEq ι_FS] [Fintype W]
    (stmt : ι_FS × ZMod 101 × W → ZMod 101 × ZMod 101)
    (msgs : ι_FS × ZMod 101 × W → Fin 2 → (ZMod 101 × ZMod 101) ⊕ ZMod 101)
    (fsDecode : ι_FS →
      QROM.IPFSQuery (ZMod 101 × ZMod 101) ((ZMod 101 × ZMod 101) ⊕ ZMod 101) (ZMod 101))
    (fsEnc : QROM.IPFSQuery (ZMod 101 × ZMod 101)
      ((ZMod 101 × ZMod 101) ⊕ ZMod 101) (ZMod 101) → ι_FS)
    (hinv : ∀ a (j : Fin 2) (chals : Fin 2 → ZMod 101),
      fsDecode (fsEnc (stmt a, QROM.msgPrefix (msgs a) j, QROM.prevChals chals j)) =
        (stmt a, QROM.msgPrefix (msgs a) j, QROM.prevChals chals j))
    (A : QROM.QuantumOracleAlg ι_FS (ZMod 101) W) (hinit : ‖A.init‖ ≤ 1) (hq : A.queries ≤ 1) :
    let P := SigmaProtocol.schnorr (Function.Embedding.refl (ZMod 101)) subgroupGen
    (∀ f x t z, QROM.ipFSVerify (ofSigmaProtocol P).toPublicCoinIP f x ![Sum.inl t, Sum.inr z] =
        P.verify x t (f (x, [Sum.inl t], [])) z) ∧
      (𝔼 H : ι_FS → ZMod 101, Quantum.measureProb (A.run Quantum.addStep H)
        (Finset.univ.filter fun a => stmt a ∉ language subgroupRel ∧
          QROM.ipFSVerify (ofSigmaProtocol P).toPublicCoinIP (H ∘ fsEnc) (stmt a) (msgs a) =
            true)) ≤ (58 : ℝ) / 101 ∧ ((58 : ℝ) / 101 < 1) := by
  refine ⟨fun f x t z => ipFSVerify_ofSigmaProtocol_eq _ f x t z, ?_, by norm_num⟩
  have hsound :
      (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod 101)) subgroupGen).SpecialSoundness
        subgroupRel (SigmaProtocol.linearExtract (Function.Embedding.refl (ZMod 101))) :=
    SigmaProtocol.schnorr_specialSoundness (ι := Function.Embedding.refl (ZMod 101))
      (g := subgroupGen)
  have h := ofSigmaProtocol_qrom_soundness (QROM.zModQromRange 101) hsound
    stmt msgs fsDecode fsEnc hinv A hinit 1 hq
  have hcard : (Fintype.card (ZMod 101) : ℝ) = 101 := by rw [ZMod.card]; norm_num
  rw [hcard] at h
  linarith

end WeakFiatShamirWitness

end Cslib.Crypto.Protocols.FiatShamir
