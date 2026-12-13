/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.ROM.VerifyBounds
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.UntilBad.TwoCost
import CslibFrontier.Probability.PMF.EventCalculus

/-!
# State-restoration IOPs and round-by-round soundness reductions

Defines the stateful state-restoration IOP challenge oracle (`SRIOPQuery`, `SRIOPSpec`,
`SRIOPTranscript`, `sriopHandler`), the state-restoration soundness and straight-line knowledge
soundness games and security predicates (`sriopSoundnessGame`, `sriopKnowledgeGame`,
`IOPStateRestorationSoundness`, `IOPStateRestorationKnowledgeSoundness`), and proves that
round-by-round soundness implies state-restoration soundness with error `b * ε_rbr`
([ChiesaYogev2024], Version 1.2 (2026-03-25), Chapter 23 Definitions 23.2.1–23.2.3, printed
pp. 261–262 / PDF pp. 277–278; Chapter 31 Definitions 31.1.1–31.1.2 and Theorem 31.2.1, printed
pp. 382–383 and 388 / PDF pp. 398–399 and 404), alongside the deterministic-extraction special case
`stateRestorationKnowledgeSoundness_of_deterministicRoundByRound`.

## Implementation notes

* **Non-memoizing restoration oracle:** `sriopHandler` tracks `unlocked : List (Stmt × List
  (OracleTable d Sym × Chal))`. Whenever `q.pref.length < r` and `(q.stmt, q.pref)` is unlocked, it
  samples a fresh uniform challenge `c ← PMF.uniformOfFintype Chal` without memoizing
  `(q.stmt, q.pref, q.table)` across queries, modeling state restoration to the same prefix.
  Locked or round-excess queries return a fixed dummy challenge without modifying `unlocked`.
* **Zero-round boundary (`r = 0`):** `SRTranscriptUnlocked` includes `tr.toList = []` so that
  empty transcripts require no prior unlocking query.
* **Deterministic quantifiers and coin fixing:** `IOPStateRestorationSoundness` and
  `IOPStateRestorationKnowledgeSoundness` quantify over deterministic `b`-query
  `OracleComp` provers; randomized `ProbOracleComp` reductions transfer via coin fixing
  (`ProbOracleComp.coinLaw_bind_runWith_fixCoins`) in `ROM.StateRestoration.Reduction`.
* **Deterministic-extraction scope:** `IOPDeterministicRoundByRoundKnowledgeSoundness` requires
  deterministic `extract_of_doomed` on complete `doomed` transcripts, which is strictly stronger
  than [ChiesaYogev2024], Definition 31.1.6's two-phase per-round experiment. Accordingly,
  `stateRestorationKnowledgeSoundness_of_deterministicRoundByRound` is an intermediate special case
  rather than a formalization of Theorem 31.3.1 (which remains open in #6042 and #5293).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.SRIOPQuery`, `Cslib.Crypto.Protocols.BCS.SRIOPSpec`,
  `Cslib.Crypto.Protocols.BCS.SRIOPTranscript`, `Cslib.Crypto.Protocols.BCS.SRIOPTranscript.toList`:
  state-restoration IOP query, oracle specification, and transcript structures.
* `Cslib.Crypto.Protocols.BCS.sriopHandler`, `Cslib.Crypto.Protocols.BCS.SRTranscriptUnlocked`,
  `Cslib.Crypto.Protocols.BCS.sriopSoundnessGame`,
  `Cslib.Crypto.Protocols.BCS.sriopKnowledgeGame`: state-restoration oracle handler and soundness /
  straight-line knowledge-soundness games ([ChiesaYogev2024], Definitions 23.2.1–23.2.3).
* `Cslib.Crypto.Protocols.BCS.IOPStateRestorationSoundness`,
  `Cslib.Crypto.Protocols.BCS.IOPStateRestorationKnowledgeSoundness`: bounded-query
  state-restoration soundness and straight-line knowledge soundness predicates.

## Main results

* `Cslib.Crypto.Protocols.BCS.stateRestorationSoundness_of_roundByRound`: round-by-round soundness
  implies state-restoration soundness with error `b * ε_rbr` ([ChiesaYogev2024], Chapter 31,
  Theorem 31.2.1, printed p. 388 / PDF p. 404).
* `Cslib.Crypto.Protocols.BCS.stateRestorationKnowledgeSoundness_of_deterministicRoundByRound`:
  deterministic-extraction special case lifting `IOPDeterministicRoundByRoundKnowledgeSoundness` to
  `IOPStateRestorationKnowledgeSoundness` with error `b * ε_rbr` (not [ChiesaYogev2024], Theorem
  31.3.1, which remains open in #6042 and #5293).

## References

* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 23 (Definitions 23.2.1–23.2.3, printed pp. 261–262 / PDF pp.
  277–278) and Chapter 31 (Definitions 31.1.1–31.1.2 and Theorem 31.2.1, printed pp. 382–383 and
  388 / PDF pp. 398–399 and 404).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability Cslib.OracleComp
open scoped ENNReal

section StateRestorationDefs

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- A query to the state-restoration IOP challenge oracle: statement `stmt`, prior round
transcript prefix `pref`, and current prover oracle table `table`. -/
structure SRIOPQuery (r d : ℕ) (Stmt Sym Chal : Type) where
  /-- Statement on which the state-restoration query is made. -/
  stmt : Stmt
  /-- Prior round transcript prefix `[(π_0, c_0), ..., (π_{k-1}, c_{k-1})]`. -/
  pref : List (OracleTable d Sym × Chal)
  /-- Current prover oracle table `π_k`. -/
  table : OracleTable d Sym

/-- Oracle specification of the state-restoration IOP challenge oracle: each query
`q : SRIOPQuery r d Stmt Sym Chal` returns a verifier challenge in `Chal`. -/
abbrev SRIOPSpec (r d : ℕ) (Stmt Sym Chal : Type) :
    OracleSpec (SRIOPQuery r d Stmt Sym Chal) :=
  fun _ => Chal

/-- A complete state-restoration IOP transcript for an `r`-round public-coin IOP: prover oracle
tables `oracles` and verifier challenges `chals`. -/
structure SRIOPTranscript (r d : ℕ) (Sym Chal : Type) where
  /-- Prover oracle tables across all `r` rounds. -/
  oracles : Fin r → OracleTable d Sym
  /-- Verifier challenges across all `r` rounds. -/
  chals : Fin r → Chal

/-- Full round list `[(oracles 0, chals 0), ..., (oracles (r - 1), chals (r - 1))]` of a
state-restoration transcript. -/
@[expose] def SRIOPTranscript.toList {r d : ℕ} {Sym Chal : Type}
    (tr : SRIOPTranscript r d Sym Chal) : List (OracleTable d Sym × Chal) :=
  List.ofFn fun j : Fin r => (tr.oracles j, tr.chals j)

/-- Stateful handler for the state-restoration IOP challenge oracle ([ChiesaYogev2024], Chapter 23,
Definition 23.2.1, printed p. 261 / PDF p. 277): given the list `unlocked` of unlocked
`(stmt, pref)` pairs, if `q.pref.length < r` and `(q.stmt, q.pref)` is unlocked (`q.pref = []` or
`(q.stmt, q.pref) ∈ unlocked`), the oracle samples a fresh uniform challenge
`c ← PMF.uniformOfFintype Chal` and unlocks `(q.stmt, q.pref ++ [(q.table, c)])`. Otherwise
(locked prefix or round limit reached), it returns a fixed dummy challenge without unlocking any
prefix. -/
@[expose] noncomputable def sriopHandler (r d : ℕ) (Stmt Sym Chal : Type)
    [Fintype Chal] [Nonempty Chal] (q : SRIOPQuery r d Stmt Sym Chal) :
    StateT (List (Stmt × List (OracleTable d Sym × Chal))) PMF (SRIOPSpec r d Stmt Sym Chal q) :=
  fun unlocked =>
    open Classical in
    if q.pref.length < r ∧ (q.pref = [] ∨ (q.stmt, q.pref) ∈ unlocked) then
      (PMF.uniformOfFintype Chal).map fun c =>
        (c, (q.stmt, q.pref ++ [(q.table, c)]) :: unlocked)
    else
      PMF.pure (Classical.choice ‹Nonempty Chal›, unlocked)

/-- A complete state-restoration transcript `tr` for statement `x` is unlocked relative to
`unlocked` if either `tr.toList` is empty (`r = 0`) or `(x, tr.toList) ∈ unlocked`. -/
@[expose] def SRTranscriptUnlocked {r d : ℕ} {Stmt Sym Chal : Type}
    (unlocked : List (Stmt × List (OracleTable d Sym × Chal)))
    (x : Stmt) (tr : SRIOPTranscript r d Sym Chal) : Prop :=
  tr.toList = [] ∨ (x, tr.toList) ∈ unlocked

open Classical in
/-- **State-restoration soundness game** for a `PublicCoinIOP`: executes `P_SR` against
`sriopHandler r d Stmt Sym Chal []` and returns `true` iff `P_SR` outputs `(x, tr)` with `x ∉ lang`,
`SRTranscriptUnlocked unlocked x tr`, and `iopVerify iop x tr.chals tr.oracles = true`. -/
@[expose] noncomputable def sriopSoundnessGame
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (lang : Set Stmt)
    [Fintype Chal] [Nonempty Chal]
    (P_SR : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal)) :
    PMF Bool :=
  ((OracleComp.interpret (sriopHandler r d Stmt Sym Chal) P_SR).run []).map
    fun ((x, tr), unlocked) =>
      decide (x ∉ lang ∧ SRTranscriptUnlocked unlocked x tr ∧
        iopVerify iop x tr.chals tr.oracles = true)

open Classical in
/-- **State-restoration knowledge soundness game** for a `PublicCoinIOP` with straight-line IOP
extractor `iopExtract`: executes `P_SR` against `sriopHandler r d Stmt Sym Chal []` and returns
`true` iff `P_SR` outputs `(x, tr)` with `SRTranscriptUnlocked unlocked x tr`,
`iopVerify iop x tr.chals tr.oracles = true`, and `¬ rel x (iopExtract x tr.oracles)`. -/
@[expose] noncomputable def sriopKnowledgeGame
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (rel : Stmt → Wit → Prop)
    (iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit)
    [Fintype Chal] [Nonempty Chal]
    (P_SR : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal)) :
    PMF Bool :=
  ((OracleComp.interpret (sriopHandler r d Stmt Sym Chal) P_SR).run []).map
    fun ((x, tr), unlocked) =>
      decide (SRTranscriptUnlocked unlocked x tr ∧ iopVerify iop x tr.chals tr.oracles = true ∧
        ¬ rel x (iopExtract x tr.oracles))

/-- **State-restoration soundness** ([ChiesaYogev2024], Chapter 23, Definition 23.2.2, printed
p. 262 / PDF p. 278) of `iop` for `lang` with error `ε_sr : ℕ → ℝ≥0∞`: every deterministic
`b`-query state-restoration prover `P_SR` wins `sriopSoundnessGame` with probability at most
`ε_sr b`. -/
@[expose] def IOPStateRestorationSoundness
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (lang : Set Stmt)
    [Fintype Chal] [Nonempty Chal] (ε_sr : ℕ → ℝ≥0∞) : Prop :=
  ∀ (b : ℕ) (P_SR : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal)),
    P_SR.IsQueryBounded b → sriopSoundnessGame iop lang P_SR true ≤ ε_sr b

/-- **State-restoration straight-line knowledge soundness** ([ChiesaYogev2024], Chapter 23,
Definition 23.2.3, printed p. 262 / PDF p. 278) of `iop` for `rel` with deterministic straight-line
IOP extractor `iopExtract` and knowledge error `κ_sr : ℕ → ℝ≥0∞`: every deterministic `b`-query
state-restoration prover `P_SR` wins `sriopKnowledgeGame` with probability at most `κ_sr b`. -/
@[expose] def IOPStateRestorationKnowledgeSoundness
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (rel : Stmt → Wit → Prop)
    (iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit)
    [Fintype Chal] [Nonempty Chal] (κ_sr : ℕ → ℝ≥0∞) : Prop :=
  ∀ (b : ℕ) (P_SR : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal)),
    P_SR.IsQueryBounded b → sriopKnowledgeGame iop rel iopExtract P_SR true ≤ κ_sr b

end StateRestorationDefs

section RoundByRoundToStateRestoration

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Bad event for the round-by-round to state-restoration union bound: some unlocked entry
`(x, pref)` with `x ∈ S` has escaped the `doomed` state set. -/
private def SRBad (S : Set Stmt) (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (unlocked : List (Stmt × List (OracleTable d Sym × Chal))) : Prop :=
  ∃ e ∈ unlocked, e.1 ∈ S ∧ ¬ doomed e.1 e.2

private theorem toOuterMeasure_run_sriopHandler_srBad_le
    [Fintype Chal] [Nonempty Chal] (S : Set Stmt)
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {ε_rbr : ℝ≥0∞} (hinit : ∀ x ∈ S, doomed x [])
    (hstep : ∀ x ∈ S, ∀ pref π c, doomed x pref → goodStep x pref π c → doomed x (pref ++ [(π, c)]))
    (hescape : ∀ x ∈ S, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {b : ℕ} (P_SR : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal))
    (hb : P_SR.IsQueryBounded b) :
    ((OracleComp.interpret (sriopHandler r d Stmt Sym Chal) P_SR).run []).toOuterMeasure
        {out | SRBad S doomed out.2} ≤ (b : ℝ≥0∞) * ε_rbr := by
  classical
  refine OracleComp.toOuterMeasure_bad_le_const (fun _ => 1) ε_rbr (fun q unlocked hnot => ?_)
    hb (fun ⟨_, hmem, _⟩ => List.not_mem_nil hmem)
  simp only [Nat.cast_one, one_mul, sriopHandler]
  split_ifs with hq
  · rw [PMF.toOuterMeasure_map_apply]
    by_cases hx : q.stmt ∈ S
    · -- On an unlocked `S`-statement query, `q.pref` is doomed, so escaping requires `¬ goodStep`.
      obtain ⟨_, hpref⟩ := hq
      have hdoomed_pref : doomed q.stmt q.pref := by
        rcases hpref with hnil | hmem
        · simpa only [hnil] using hinit q.stmt hx
        · exact not_not.mp fun hnd => hnot ⟨(q.stmt, q.pref), hmem, hx, hnd⟩
      refine ((PMF.uniformOfFintype Chal).toOuterMeasure.mono
          (s₂ := {c | ¬ goodStep q.stmt q.pref q.table c}) fun c hc hgs => ?_).trans
          (hescape q.stmt hx q.pref q.table hdoomed_pref)
      rcases hc with ⟨e, he, heS, hnd⟩
      rcases List.mem_cons.mp he with rfl | heold
      · exact hnd (hstep q.stmt hx q.pref q.table c hdoomed_pref hgs)
      · exact hnot ⟨e, heold, heS, hnd⟩
    · -- Queries on statements outside `S` cannot introduce an `S`-entry into `unlocked`.
      refine ((PMF.uniformOfFintype Chal).toOuterMeasure.mono (s₂ := ∅) fun c hc => ?_).trans
        (by simp)
      rcases hc with ⟨e, he, heS, hnd⟩
      rcases List.mem_cons.mp he with rfl | heold
      · exact hx heS
      · exact hnot ⟨e, heold, heS, hnd⟩
  · simpa only [Probability.PMF.monad_pure_eq_pure, PMF.toOuterMeasure_pure_apply,
      Set.mem_ofPred_eq, ite_eq_right hnot] using zero_le

/-- **Round-by-round soundness implies state-restoration soundness** ([ChiesaYogev2024],
Chapter 31, Theorem 31.2.1, printed p. 388 / PDF p. 404): if `iop` has
`IOPRoundByRoundSoundness iop lang doomed goodStep` with per-round challenge escape probability
`≤ ε_rbr`, then any adaptive deterministic `b`-query state-restoration prover breaks soundness with
probability at most `b * ε_rbr` (fixed oracle-table size `2 ^ d`, information-theoretic
query-bounded model). -/
theorem stateRestorationSoundness_of_roundByRound [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep) {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr) :
    IOPStateRestorationSoundness iop lang (fun b => (b : ℝ≥0∞) * ε_rbr) := by
  classical
  intro b P_SR hb
  rw [sriopSoundnessGame]
  refine (Probability.PMF.map_apply_le_toOuterMeasure _ _ _
      fun ⟨⟨x, tr⟩, unlocked⟩ _ hwin => ?_).trans
    (toOuterMeasure_run_sriopHandler_srBad_le langᶜ hrbr.init_doomed
      (fun x _ => hrbr.step_doomed x) hescape P_SR hb)
  rcases decide_eq_true_eq.mp hwin with ⟨hx, hunl, hacc⟩
  by_contra hnot
  have hdoomed : doomed x tr.toList := by
    rcases hunl with hnil | hmem
    · simpa only [hnil] using hrbr.init_doomed x hx
    · exact not_not.mp fun hnd => hnot ⟨(x, tr.toList), hmem, hx, hnd⟩
  exact Bool.false_ne_true ((hrbr.reject_of_doomed x tr.oracles tr.chals hdoomed).symm.trans hacc)

/-- Deterministic-extraction special case lifting round-by-round extraction to straight-line
state-restoration knowledge soundness (strictly stronger hypothesis than [ChiesaYogev2024],
Definition 31.1.6's two-phase per-round experiment; this helper is not a formalization of
[ChiesaYogev2024], Chapter 31, Theorem 31.3.1, which remains open in #6042 and #5293): if `iop`
satisfies `IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep` with
per-round challenge escape probability `≤ ε_rbr`, then any adaptive deterministic `b`-query
state-restoration prover breaks straight-line knowledge soundness with probability at most
`b * ε_rbr` (fixed oracle-table size `2 ^ d`, information-theoretic query-bounded model). -/
theorem stateRestorationKnowledgeSoundness_of_deterministicRoundByRound
    [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr) :
    IOPStateRestorationKnowledgeSoundness iop rel iopExtract (fun b => (b : ℝ≥0∞) * ε_rbr) := by
  classical
  intro b P_SR hb
  rw [sriopKnowledgeGame]
  refine (Probability.PMF.map_apply_le_toOuterMeasure _ _ _
      fun ⟨⟨x, tr⟩, unlocked⟩ _ hwin => ?_).trans
    (toOuterMeasure_run_sriopHandler_srBad_le Set.univ (fun x _ => hks.init_doomed x)
      (fun x _ => hks.step_doomed x) (fun x _ => hescape x) P_SR hb)
  rcases decide_eq_true_eq.mp hwin with ⟨hunl, hacc, hnot_rel⟩
  by_contra hnot
  have hdoomed : doomed x tr.toList := by
    rcases hunl with hnil | hmem
    · simpa only [hnil] using hks.init_doomed x
    · exact not_not.mp fun hnd => hnot ⟨(x, tr.toList), hmem, Set.mem_univ x, hnd⟩
  exact hnot_rel (hks.extract_of_doomed x tr.oracles tr.chals hdoomed hacc)

end RoundByRoundToStateRestoration

end Cslib.Crypto.Protocols.BCS
