/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness
public import CslibFrontier.Crypto.Protocols.BCS.ROM.Soundness
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
-- `import all` only to reuse the private list-membership elimination
-- (`mem_bcsForbiddenDigests_not_elim`), `bcsChallengesProg` chain invariant
-- (`validFSChain_of_mem_support_bcsChallengesProg`), and `bcsVerifyROM` trace-consistency lemma
-- (`exists_validFSChain_and_iopVerify_of_mem_support_bcsVerifyROM`) without expanding the public
-- API of those internal modules.
import all CslibFrontier.Crypto.Protocols.BCS.ROM.StickyBad
import all CslibFrontier.Crypto.Protocols.BCS.ROM.VerifyBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.OfFn

/-!
# State-restoration IOPs and BCS random-oracle soundness reductions

Formalizes **state-restoration soundness** and **state-restoration straight-line knowledge
soundness** for multi-round `PublicCoinIOP`s, bridges **round-by-round soundness / knowledge
soundness** to state-restoration security, and proves **adaptive BCS random-oracle soundness and
straight-line knowledge soundness** from any state-restoration secure `PublicCoinIOP`
([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Version 1.2 (2026-03-25), Chapter 23 Definitions
23.2.1–23.2.3, printed pp. 261–262 / PDF pp. 277–278; Chapter 25 Theorem 25.2.1, Lemma 25.2.2,
and Construction 25.2.3, printed pp. 278–280 / PDF pp. 294–296; Chapter 26 Theorem 26.1.1, Lemma
26.1.2, and Construction 26.1.3, printed pp. 288–290 / PDF pp. 304–306; and Chapter 31 Definitions
31.1.1–31.1.2, Definition 31.1.6, Theorem 31.2.1, and Theorem 31.3.1, printed pp. 383, 386, 388,
391 / PDF pp. 399, 402, 404, 407).

## Design and model conventions

* A state-restoration prover `P_SR : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt ×
  SRIOPTranscript r d Sym Chal)` interacts with the stateful challenge oracle `sriopHandler`, which
  maintains `unlocked : List (Stmt × List (OracleTable d Sym × Chal))`. The empty transcript prefix
  `[]` requires no prior unlocking. Whenever `q.pref.length < r` and `(q.stmt, q.pref)` is unlocked,
  `sriopHandler` samples a fresh uniform challenge `c ← PMF.uniformOfFintype Chal` and unlocks
  `(q.stmt, q.pref ++ [(q.table, c)])` (without memoizing `(q.stmt, q.pref, q.table)` across
  queries, modeling restoration to the same prefix). Locked or round-excess queries return a fixed
  dummy challenge without modifying `unlocked`.
* `SRTranscriptUnlocked unlocked x tr` holds iff `tr.toList = []` (covering `r = 0`) or
  `(x, tr.toList) ∈ unlocked`.
* `IOPStateRestorationSoundness` and `IOPStateRestorationKnowledgeSoundness` quantify over all
  deterministic `b`-query state-restoration provers (`OracleComp.IsQueryBounded P_SR b`). Randomized
  `ProbOracleComp` reductions such as `bcsToSRProver` transfer cleanly via coin fixing
  (`ProbOracleComp.coinLaw_bind_runWith_fixCoins`).
* `bcsToSRProver` simulates a BCS ROM prover + verifier pair `(P, bcsVerifyROM)` using at most
  `t_FS + r` state-restoration queries, accounting cleanly for out-of-order Fiat–Shamir chain
  guesses (`(t_FS + r) * ((t_FS + r) * (1 / Fintype.card Chal))`) and Merkle digest collisions or
  post-FS root overwrites (`Q_MT * ((3 * Q_MT + r * (t_FS + r)) * (1 / 2 ^ σ))`).

## Source-to-Lean scope and deviations

1. **Two-channel unsalted ROM (`s_MT = s_FS = 0`):** `BCSROMSpec Stmt Chal := MerkleHashSpec ⊕ₒ
   BCSFSSpec Stmt Chal` uses one shared `σ`-bit Merkle hash channel and one transcript-chained
   Fiat–Shamir channel (`[ChiesaYogev2024]`, Remark 25.1.3, printed p. 276 / PDF p. 292) without
   salts, yielding the explicit additive error bound
   `err (t_FS + r) + (t_FS + r)^2 / |Chal| + Q_MT * (3 * Q_MT + r * (t_FS + r)) / 2^σ` rather than
   the book's salted single-oracle multi-instance Merkle extraction formula.
2. **Fixed-depth Merkle trees and symbol codec:** IOP oracle tables have fixed size `2 ^ d` with a
   symbol decoder `decSym` satisfying `Function.LeftInverse decSym encSym`.
3. **Straight-line SR knowledge soundness branch only:** formalizes Definitions 23.2.1–23.2.3 via
   a deterministic transcript-only IOP extractor
   `iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit` and straight-line BCS extractor
   `bcsExtractWitness`. Rewinding state-restoration knowledge soundness (`[ChiesaYogev2024]`,
   Definition 23.2.5), zero-knowledge salts, and BCS zero knowledge remain open in #6042.
4. **Stronger deterministic RBR knowledge extractor:** `IOPRoundByRoundKnowledgeSoundness` requires
   deterministic `extract_of_doomed` on complete `doomed` transcripts, which is stronger than
   Definition 31.1.6's two-phase per-round experiment.
5. **Information-theoretic query-bounded provers:** `P_SR` and `P` are bounded solely by oracle
   query counts (`b`, `t_FS`, `t_MT`, `q_V` / `Q_MT`), with no runtime bound on `bcsToSRProver` or
   `iopExtract` (`CslibFrontier.Crypto.Protocols.BCS.ROM.PolyTime` certifies `bcsExtractWitness`
   separately).
6. **Adaptive statement choice:** the prover outputs both statement and transcript/proof `(x, tr)`
   or `(x, prf)` adaptively after querying the oracle.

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
* `Cslib.Crypto.Protocols.BCS.bcsToSRProver`: explicit `ProbOracleComp` state-restoration prover
  simulating a BCS prover-and-verifier execution in `≤ t_FS + r` queries.

## Main results

* `Cslib.Crypto.Protocols.BCS.stateRestorationSoundness_of_roundByRound`,
  `Cslib.Crypto.Protocols.BCS.stateRestorationKnowledgeSoundness_of_roundByRound`: round-by-round
  soundness and knowledge soundness imply state-restoration soundness and knowledge soundness with
  error `b * ε_rbr` ([ChiesaYogev2024], Chapter 31, Theorems 31.2.1 and 31.3.1, printed pp. 388 and
  391 / PDF pp. 404 and 407).
* `Cslib.Crypto.Protocols.BCS.isQueryBounded_bcsToSRProver`: `bcsToSRProver` makes at most
  `t_FS + r` state-restoration queries.
* `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_of_stateRestoration`,
  `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_of_stateRestoration_of_prover_verifier`: adaptive
  BCS ROM soundness from state-restoration soundness ([BenSassonChiesaSpooner2016];
  [ChiesaYogev2024], Theorem 25.2.1, Lemma 25.2.2, and Construction 25.2.3, printed pp. 278–280 /
  PDF pp. 294–296).
* `Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_of_stateRestoration`,
  `Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier`:
  adaptive straight-line BCS ROM knowledge soundness from state-restoration knowledge soundness
  ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Theorem 26.1.1, Lemma 26.1.2, and Construction
  26.1.3, printed pp. 288–290 / PDF pp. 304–306).

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 23 (Definitions 23.2.1–23.2.3, printed pp. 261–262 / PDF pp.
  277–278), Chapter 25 (Remark 25.1.3, Theorem 25.2.1, Lemma 25.2.2, and Construction 25.2.3,
  printed pp. 276, 278–280 / PDF pp. 292, 294–296), Chapter 26 (Theorem 26.1.1, Lemma 26.1.2, and
  Construction 26.1.3, printed pp. 288–290 / PDF pp. 304–306), and Chapter 31 (Definitions
  31.1.1–31.1.2, Definition 31.1.6, Theorem 31.2.1, and Theorem 31.3.1, printed pp. 383, 386, 388,
  391 / PDF pp. 399, 402, 404, 407).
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
    · have hdoomed_pref : doomed q.stmt q.pref := by
        rcases hq.2 with hnil | hmem
        · simpa only [hnil] using hinit q.stmt hx
        · exact not_not.mp fun hnd => hnot ⟨(q.stmt, q.pref), hmem, hx, hnd⟩
      refine ((PMF.uniformOfFintype Chal).toOuterMeasure.mono
          (s₂ := {c | ¬ goodStep q.stmt q.pref q.table c}) fun c hc hgs => ?_).trans
          (hescape q.stmt hx q.pref q.table hdoomed_pref)
      rcases hc with ⟨e, he, heS, hnd⟩
      rcases List.mem_cons.mp he with rfl | heold
      · exact hnd (hstep q.stmt hx q.pref q.table c hdoomed_pref hgs)
      · exact hnot ⟨e, heold, heS, hnd⟩
    · refine ((PMF.uniformOfFintype Chal).toOuterMeasure.mono (s₂ := ∅) fun c hc => ?_).trans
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
  rw [sriopSoundnessGame, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ fun ⟨⟨x, tr⟩, unlocked⟩ ⟨hwin, _⟩ => ?_).trans
    (toOuterMeasure_run_sriopHandler_srBad_le langᶜ hrbr.init_doomed
      (fun x _ => hrbr.step_doomed x) hescape P_SR hb)
  simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hwin
  rcases hwin with ⟨hx, hunl, hacc⟩
  by_contra hnot
  have hdoomed : doomed x tr.toList := by
    rcases hunl with hnil | hmem
    · simpa only [hnil] using hrbr.init_doomed x hx
    · exact not_not.mp fun hnd => hnot ⟨(x, tr.toList), hmem, hx, hnd⟩
  exact Bool.false_ne_true ((hrbr.reject_of_doomed x tr.oracles tr.chals hdoomed).symm.trans hacc)

/-- **Round-by-round knowledge soundness implies state-restoration knowledge soundness**
([ChiesaYogev2024], Chapter 31, Theorem 31.3.1, printed p. 391 / PDF p. 407): if `iop` has
`IOPRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep` (using deterministic
straight-line extraction `extract_of_doomed`, which is stronger than Definition 31.1.6's two-phase
per-round experiment) with per-round challenge escape probability `≤ ε_rbr`, then any adaptive
deterministic `b`-query state-restoration prover breaks straight-line knowledge soundness with
probability at most `b * ε_rbr` (fixed oracle-table size `2 ^ d`, information-theoretic
query-bounded model). -/
theorem stateRestorationKnowledgeSoundness_of_roundByRound [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep) {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr) :
    IOPStateRestorationKnowledgeSoundness iop rel iopExtract (fun b => (b : ℝ≥0∞) * ε_rbr) := by
  classical
  intro b P_SR hb
  rw [sriopKnowledgeGame, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ fun ⟨⟨x, tr⟩, unlocked⟩ ⟨hwin, _⟩ => ?_).trans
    (toOuterMeasure_run_sriopHandler_srBad_le Set.univ (fun x _ => hks.init_doomed x)
      (fun x _ => hks.step_doomed x) (fun x _ => hescape x) P_SR hb)
  simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hwin
  rcases hwin with ⟨hunl, hacc, hnot_rel⟩
  by_contra hnot
  have hdoomed : doomed x tr.toList := by
    rcases hunl with hnil | hmem
    · simpa only [hnil] using hks.init_doomed x
    · exact not_not.mp fun hnd => hnot ⟨(x, tr.toList), hmem, Set.mem_univ x, hnd⟩
  exact hnot_rel (hks.extract_of_doomed x tr.oracles tr.chals hdoomed hacc)

end RoundByRoundToStateRestoration

section BCSToStateRestoration

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Stateful `ProbOracleComp (SRIOPSpec ...)` handler simulating the two-channel BCS random oracle:
Merkle queries (`Sum.inl`) sample private `σ`-bit strings lazily; cached Fiat–Shamir queries return
cached challenges; fresh well-formed chained Fiat–Shamir queries query `SRIOPSpec`; fresh
malformed/out-of-order Fiat–Shamir queries sample a private uniform challenge without querying
`SRIOPSpec`. -/
private noncomputable def bcsToSRHandler (r d : ℕ) [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) :
    StateT (BCSTraceState Stmt Chal) (ProbOracleComp (SRIOPSpec r d Stmt Sym Chal))
      (BCSROMSpec Stmt Chal q) :=
  fun (tr_MT, tr_FS) =>
    open Classical in
    match q with
    | .inl msg =>
      match tr_MT.lookup msg with
      | some ans => pure (ans, (tr_MT, tr_FS))
      | none => do
        let ans ← ProbOracleComp.sample (BitString.sampleList σ)
        pure (ans, ((msg, ans) :: tr_MT, tr_FS))
    | .inr (x, rts, prevChals) =>
      match tr_FS.lookup (x, rts, prevChals) with
      | some c => pure (c, (tr_MT, tr_FS))
      | none => do
        let c ←
          if hwf : 1 ≤ rts.length ∧ rts.length ≤ r ∧ prevChals.length + 1 = rts.length ∧
              ValidFSChain tr_FS x rts.dropLast prevChals then
            ProbOracleComp.query ⟨x,
              bcsExtractTranscript decSym defaultSym d tr_MT rts.dropLast prevChals,
              bcsExtractTable decSym defaultSym tr_MT d (rts[rts.length - 1]'(by omega))⟩
          else
            ProbOracleComp.sample (ProbComp.uniform Chal)
        pure (c, (tr_MT, ((x, rts, prevChals), c) :: tr_FS))

/-- **Explicit BCS-to-state-restoration prover reduction** (`bcsToSRProver`): simulates an
adaptive two-channel BCS prover `P` followed by the BCS verifier (`bcsChallengesProg` and
`bcsVerifyOpeningsProg`) against `bcsToSRHandler`, forwarding each fresh chained Fiat–Shamir query
to the state-restoration oracle and returning `(x, ⟨bcsExtractOracles decSym defaultSym st₁.1 d
prf.roots, chals⟩)` extracted from the prover's pre-verifier Merkle trace `st₁.1`. -/
noncomputable def bcsToSRProver [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    ProbOracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal) := do
  let ((x, prf), st₁) ←
    (OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ) P).run ([], [])
  let (chals, st₂) ←
    (OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
      (OracleComp.liftRight (spec₁ := MerkleHashSpec) (bcsChallengesProg x prf.roots))).run st₁
  let _ ←
    (OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
      (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
        (bcsVerifyOpeningsProg iop encSym x prf chals))).run st₂
  return (x, { oracles := bcsExtractOracles decSym defaultSym st₁.1 d prf.roots, chals := chals })

private theorem isQueryBounded_bcsToSRHandler [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) (st : BCSTraceState Stmt Chal) :
    ProbOracleComp.IsQueryBounded ((bcsToSRHandler r d decSym defaultSym σ q).run st)
      (bcsFSCost q) := by
  classical
  rcases st with ⟨tr_MT, tr_FS⟩
  cases q with
  | inl msg =>
    dsimp only [bcsToSRHandler, bcsFSCost, StateT.run]
    cases tr_MT.lookup msg with
    | some ans => exact OracleComp.IsCostBounded.pure (ans, (tr_MT, tr_FS)) 0
    | none =>
      exact (ProbOracleComp.IsQueryBounded.sample _).bind fun ans =>
        OracleComp.IsCostBounded.pure (ans, ((msg, ans) :: tr_MT, tr_FS)) 0
  | inr fsq =>
    rcases fsq with ⟨x, rts, prevChals⟩
    dsimp only [bcsToSRHandler, bcsFSCost, StateT.run]
    cases tr_FS.lookup (x, rts, prevChals) with
    | some c => exact OracleComp.IsCostBounded.pure (c, (tr_MT, tr_FS)) 1
    | none =>
      split_ifs
      · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
      · exact ((ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform Chal)).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- `bcsToSRProver` makes at most `t_FS + r` queries to the state-restoration IOP oracle whenever
`P` makes at most `t_FS` Fiat–Shamir queries. -/
theorem isQueryBounded_bcsToSRProver [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS) :
    ProbOracleComp.IsQueryBounded (bcsToSRProver iop encSym decSym defaultSym σ P) (t_FS + r) := by
  unfold bcsToSRProver
  have h1 : ProbOracleComp.IsQueryBounded
      ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ) P).run ([], [])) t_FS :=
    OracleComp.IsCostBounded.run_interpret
      (isQueryBounded_bcsToSRHandler decSym defaultSym σ) hFS ([], [])
  have h2 (st₁ : BCSTraceState Stmt Chal) (x : Stmt) (prf : BCSProof r Sym) :
      ProbOracleComp.IsQueryBounded
        ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
          (OracleComp.liftRight (spec₁ := MerkleHashSpec)
            (bcsChallengesProg (Chal := Chal) x prf.roots))).run st₁) r :=
    OracleComp.IsCostBounded.run_interpret (isQueryBounded_bcsToSRHandler decSym defaultSym σ)
      ((isQueryBounded_bcsChallengesProg x prf.roots).liftRight fun _ => le_rfl) st₁
  have h3 (st₂ : BCSTraceState Stmt Chal) (x : Stmt) (prf : BCSProof r Sym) (chals : Fin r → Chal) :
      ProbOracleComp.IsQueryBounded
        ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
          (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
            (bcsVerifyOpeningsProg iop encSym x prf chals))).run st₂) 0 :=
    OracleComp.IsCostBounded.run_interpret (isQueryBounded_bcsToSRHandler decSym defaultSym σ)
      (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _) st₂
  exact (h1.bind fun ((x, prf), st₁) => (h2 st₁ x prf).bind fun (chals, st₂) =>
    (h3 st₂ x prf chals).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private abbrev BCSSRState (Stmt Sym Chal : Type) (d : ℕ) :=
  BCSTraceState Stmt Chal × List (Stmt × List (OracleTable d Sym × Chal))

private def BCSCoupledInv (r d : ℕ) {Stmt Sym Chal : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym)
    (st : BCSTraceState Stmt Chal)
    (unlocked : List (Stmt × List (OracleTable d Sym × Chal))) : Prop :=
  TraceCollisionFree st.1 ∧
  (st.1.map Prod.fst).Nodup ∧
  (st.2.map Prod.fst).Nodup ∧
  ∀ x rts chals, rts.length ≤ r → ValidFSChain st.2 x rts chals →
    rts = [] ∨ (x, bcsExtractTranscript decSym defaultSym d st.1 rts chals) ∈ unlocked

private def BCSSRBad (r d : ℕ) {Stmt Sym Chal : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym)
    (p : BCSSRState Stmt Sym Chal d × Bool) : Prop :=
  p.2 = true ∨ ¬ BCSCoupledInv r d decSym defaultSym p.1.1 p.1.2

private theorem nodup_map_fst_cons_of_lookup_none {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} (hnodup : (l.map Prod.fst).Nodup) {k : α} {v : β}
    (hlookup : l.lookup k = none) :
    (((k, v) :: l).map Prod.fst).Nodup := by
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun hmem => ?_, hnodup⟩
  obtain ⟨⟨k', v'⟩, hp, rfl⟩ := List.mem_map.mp hmem
  exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlookup ⟨k', v'⟩ hp) rfl

private theorem eq_of_mem_of_nodup_map_fst {α β : Type} {l : List (α × β)}
    (hnodup : (l.map Prod.fst).Nodup) {k : α} {v₁ v₂ : β}
    (h₁ : (k, v₁) ∈ l) (h₂ : (k, v₂) ∈ l) : v₁ = v₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp h₁ with h₁' | h₁' <;> rcases List.mem_cons.mp h₂ with h₂' | h₂'
    · exact (Prod.mk.inj (h₁'.trans h₂'.symm)).2
    · exact False.elim (hnodup.1 (List.mem_map.mpr ⟨_, h₂', by rw [← h₁']⟩))
    · exact False.elim (hnodup.1 (List.mem_map.mpr ⟨_, h₁', by rw [← h₂']⟩))
    · exact ih hnodup.2 h₁' h₂'

private theorem bcsCoupledInv_nil (r d : ℕ) (Stmt Sym Chal : Type)
    (decSym : List Bool → Sym) (defaultSym : Sym) :
    BCSCoupledInv (Stmt := Stmt) (Chal := Chal) r d decSym defaultSym ([], []) [] := by
  refine ⟨traceCollisionFree_nil, List.nodup_nil, List.nodup_nil, fun x rts chals _ hchain => ?_⟩
  cases rts with
  | nil => exact Or.inl rfl
  | cons _ _ => exact False.elim (List.not_mem_nil (hchain.2 0 (Nat.zero_lt_succ _)))

private noncomputable def bcsSRStepWith (r d : ℕ) [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (fsWellFormed : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym →
      List (Stmt × List (OracleTable d Sym × Chal)) →
      PMF (Chal × List (Stmt × List (OracleTable d Sym × Chal))))
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) (s : BCSSRState Stmt Sym Chal d) :
    PMF (BCSROMSpec Stmt Chal q × (BCSSRState Stmt Sym Chal d × Bool)) :=
  open Classical in
  let badPre := !(decide (BCSCoupledInv r d decSym defaultSym s.1 s.2))
  match q with
  | .inl msg =>
    match s.1.1.lookup msg with
    | some ans => PMF.pure (ans, (s, badPre))
    | none =>
      (BitString.uniformList σ).map fun ans =>
        (ans, (((msg, ans) :: s.1.1, s.1.2), s.2),
          badPre || decide (ans ∈ bcsForbiddenDigests r s.1))
  | .inr (x, rts, prevChals) =>
    match s.1.2.lookup (x, rts, prevChals) with
    | some c => PMF.pure (c, (s, badPre))
    | none =>
      let res : PMF (Chal × List (Stmt × List (OracleTable d Sym × Chal))) :=
        if hwf : 1 ≤ rts.length ∧ rts.length ≤ r ∧ prevChals.length + 1 = rts.length ∧
            ValidFSChain s.1.2 x rts.dropLast prevChals then
          fsWellFormed x
            (bcsExtractTranscript decSym defaultSym d s.1.1 rts.dropLast prevChals)
            (bcsExtractTable decSym defaultSym s.1.1 d
              (rts[rts.length - 1]'(by have := hwf.1; omega)))
            s.2
        else
          (PMF.uniformOfFintype Chal).map (·, s.2)
      res.map fun (c, unlocked') =>
        (c, ((s.1.1, ((x, rts, prevChals), c) :: s.1.2), unlocked'),
          badPre || decide (c ∈ fsOutOfOrderTargets (rts.length - 1) s.1.2))

private noncomputable def bcsSRDirectFS [Fintype Chal] [Nonempty Chal] (x : Stmt)
    (pref : List (OracleTable d Sym × Chal)) (table : OracleTable d Sym)
    (unlocked : List (Stmt × List (OracleTable d Sym × Chal))) :
    PMF (Chal × List (Stmt × List (OracleTable d Sym × Chal))) :=
  (PMF.uniformOfFintype Chal).map fun c => (c, (x, pref ++ [(table, c)]) :: unlocked)

private noncomputable def bcsSRMemHandler (r d : ℕ) [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ) :
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q) :=
  withBadFlag (bcsSRStepWith r d decSym defaultSym σ bcsSRDirectFS)

private noncomputable def bcsSRCoupledHandler (r d : ℕ) [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ) :
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q) :=
  withBadFlag (bcsSRStepWith r d decSym defaultSym σ (fun x pref table unlocked =>
    sriopHandler r d Stmt Sym Chal ⟨x, pref, table⟩ unlocked))

private theorem run_interpret_bcsSRMemHandler_map_proj
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal] {γ : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (prog : OracleComp (BCSROMSpec Stmt Chal) γ)
    (st : BCSTraceState Stmt Chal) (unlocked : List (Stmt × List (OracleTable d Sym × Chal)))
    (flag : Bool) :
    ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ) prog).run
        ((st, unlocked), flag)).map (Prod.map id fun p => p.1.1) =
      (OracleComp.interpret (bcsMemoize σ) prog).run st := by
  have hmap := OracleComp.run_interpret_map_state
    (bcsSRMemHandler (r := r) (d := d) (Stmt := Stmt) (Sym := Sym) (Chal := Chal)
      decSym defaultSym σ)
    (bcsMemoize (Stmt := Stmt) (Chal := Chal) σ) (fun p => p.1.1) (fun q p => by
      rcases p with ⟨⟨⟨tr_MT, tr_FS⟩, unl⟩, fl⟩
      cases q with
      | inl msg =>
        rw [bcsMemoize, RandomOracle.memoizeSum_inl]
        dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith]
        cases h : tr_MT.lookup msg with
        | some ans => simp [memoize_of_some _ _ _ _ h]
        | none =>
          simp only [memoize_of_none _ _ _ h, Probability.PMF.monad_bind_eq_bind,
            Probability.PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp]
          rw [PMF.map]
          rfl
      | inr fsq =>
        rcases fsq with ⟨x, rts, prevChals⟩
        rw [bcsMemoize, RandomOracle.memoizeSum_inr]
        dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith]
        cases h : tr_FS.lookup (x, rts, prevChals) with
        | some c => simp [memoize_of_some _ _ _ _ h]
        | none =>
          rw [memoize_of_none _ _ _ h]
          split_ifs
          · simp only [bcsSRDirectFS, Probability.PMF.monad_bind_eq_bind,
              Probability.PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp]
            rw [PMF.map]
            rfl
          · simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
              PMF.map_bind, PMF.pure_map, PMF.map_comp]
            rw [PMF.map]
            rfl)
    prog ((st, unlocked), flag)
  simpa only [show (Prod.map id fun p : BCSSRState Stmt Sym Chal d × Bool => p.1.1) =
      fun x : γ × (BCSSRState Stmt Sym Chal d × Bool) => (x.1, x.2.1.1) from rfl] using hmap

private theorem runWith_sriopHandler_run_interpret_bcsToSRHandler
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal] {γ : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (prog : OracleComp (BCSROMSpec Stmt Chal) γ)
    (st : BCSTraceState Stmt Chal) (unlocked : List (Stmt × List (OracleTable d Sym × Chal)))
    (flag : Bool) :
    (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
        ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ) prog).run st) unlocked).map
        (fun ((res, st'), unl') => (res, (st', unl'))) =
      ((OracleComp.interpret (bcsSRCoupledHandler r d decSym defaultSym σ) prog).run
        ((st, unlocked), flag)).map (Prod.map id Prod.fst) := by
  classical
  have hsample_bind : ∀ {α β : Type} (p : ProbComp α)
      (next : α → ProbOracleComp (SRIOPSpec r d Stmt Sym Chal) β)
      (unl : List (Stmt × List (OracleTable d Sym × Chal))),
      ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
          (ProbOracleComp.sample p >>= next) unl =
        (ProbComp.eval p).bind fun a =>
          ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal) (next a) unl := by
    intro α β p next unl
    rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.run_interpret_bind,
      ProbOracleComp.run_interpret_sample, Probability.PMF.monad_bind_eq_bind, PMF.bind_map]
    simp only [Function.comp_def, ← ProbOracleComp.runWith_eq_run_interpret]
  have hquery_bind : ∀ {β : Type} (q : SRIOPQuery r d Stmt Sym Chal)
      (next : Chal → ProbOracleComp (SRIOPSpec r d Stmt Sym Chal) β)
      (unl : List (Stmt × List (OracleTable d Sym × Chal))),
      ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
          (ProbOracleComp.query q >>= next) unl =
        (sriopHandler r d Stmt Sym Chal q unl).bind fun (c, unl') =>
          ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal) (next c) unl' := by
    intro β q next unl
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  have hstep : ∀ q (s : BCSSRState Stmt Sym Chal d),
      (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
        ((bcsToSRHandler r d decSym defaultSym σ q).run s.1) s.2).map
        (fun ((a, st'), unl') => (a, (st', unl'))) =
      (bcsSRStepWith r d decSym defaultSym σ
        (fun x pref table unl => sriopHandler r d Stmt Sym Chal ⟨x, pref, table⟩ unl) q s).map
        (Prod.map id Prod.fst) := by
    intro q ⟨⟨tr_MT, tr_FS⟩, unl⟩
    cases q with
    | inl msg =>
      dsimp only [bcsToSRHandler, bcsSRStepWith, StateT.run]
      cases h : tr_MT.lookup msg with
      | some ans => simp [ProbOracleComp.runWith]
      | none =>
        rw [hsample_bind, BitString.eval_sampleList]
        simp only [ProbOracleComp.runWith_pure, PMF.map_comp, PMF.map_bind, PMF.pure_map]
        rw [PMF.map]
        rfl
    | inr fsq =>
      rcases fsq with ⟨x, rts, prevChals⟩
      dsimp only [bcsToSRHandler, bcsSRStepWith, StateT.run]
      cases h : tr_FS.lookup (x, rts, prevChals) with
      | some c => simp [ProbOracleComp.runWith]
      | none =>
        split_ifs
        · rw [hquery_bind]
          simp only [ProbOracleComp.runWith_pure, PMF.map_comp, PMF.map_bind, PMF.pure_map]
          rw [PMF.map]
          rfl
        · rw [hsample_bind, ProbComp.eval_uniform]
          simp only [ProbOracleComp.runWith_pure, PMF.map_comp, PMF.map_bind, PMF.pure_map]
          rw [PMF.map]
          rfl
  rw [show bcsSRCoupledHandler r d decSym defaultSym σ =
      withBadFlag (bcsSRStepWith r d decSym defaultSym σ (fun x pref table unlocked =>
        sriopHandler r d Stmt Sym Chal ⟨x, pref, table⟩ unlocked)) from rfl,
    OracleComp.run_interpret_withBadFlag_map_fst _ _ (fun _ _ => rfl)]
  induction prog using OracleComp.induction generalizing st unlocked with
  | pure a =>
    simp [ProbOracleComp.runWith, OracleComp.runWith_pure]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, Probability.PMF.monad_bind_eq_bind]
    rw [ProbOracleComp.runWith_bind]
    simp only [PMF.map_bind]
    rw [← hstep q (st, unlocked), PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ((a, st'), unl') => ih a st' unl')

private theorem identicalUntilBad_bcsSRHandlers [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ) :
    OracleComp.IdenticalUntilBad
      (bcsSRMemHandler (Stmt := Stmt) (Chal := Chal) r d decSym defaultSym σ)
      (bcsSRCoupledHandler (Stmt := Stmt) (Chal := Chal) r d decSym defaultSym σ)
      FlagBad := by
  classical
  refine OracleComp.identicalUntilBad_withBadFlag
    (bcsSRStepWith r d decSym defaultSym σ bcsSRDirectFS)
    (bcsSRStepWith r d decSym defaultSym σ
      (fun x pref table unlocked => sriopHandler r d Stmt Sym Chal ⟨x, pref, table⟩ unlocked))
    fun q ⟨⟨tr_MT, tr_FS⟩, unl⟩ a s' => ?_
  by_cases hinv : BCSCoupledInv r d decSym defaultSym (tr_MT, tr_FS) unl
  · have hstep_eq :
        bcsSRStepWith r d decSym defaultSym σ bcsSRDirectFS q ((tr_MT, tr_FS), unl) =
          bcsSRStepWith r d decSym defaultSym σ
            (fun x pref table unlocked => sriopHandler r d Stmt Sym Chal ⟨x, pref, table⟩ unlocked)
            q ((tr_MT, tr_FS), unl) := by
      cases q with
      | inl _ => rfl
      | inr fsq =>
        rcases fsq with ⟨x, rts, prevChals⟩
        dsimp only [bcsSRStepWith]
        cases tr_FS.lookup (x, rts, prevChals) with
        | some _ => rfl
        | none =>
          split_ifs with hwf
          · simp only [bcsSRDirectFS, sriopHandler]
            have hdrop_len : rts.dropLast.length = prevChals.length := by
              rw [List.length_dropLast]; omega
            have hlt :
                (bcsExtractTranscript decSym defaultSym d tr_MT rts.dropLast prevChals).length <
                  r := by
              simp only [bcsExtractTranscript, List.length_map, List.length_zip, hdrop_len,
                min_self]
              omega
            have hunl :
                bcsExtractTranscript decSym defaultSym d tr_MT rts.dropLast prevChals = [] ∨
                  (x, bcsExtractTranscript decSym defaultSym d tr_MT rts.dropLast prevChals) ∈
                    unl := by
              rcases hinv.2.2.2 x rts.dropLast prevChals (by rw [List.length_dropLast]; omega)
                  hwf.2.2.2 with hnil | hmem
              · exact Or.inl (by simp [hnil])
              · exact Or.inr hmem
            simp only [hlt, hunl, and_self, ↓reduceIte]
          · rfl
    rw [hstep_eq]
  · have hzero : ∀ f, (bcsSRStepWith r d decSym defaultSym σ f q ((tr_MT, tr_FS), unl))
        (a, (s', false)) = 0 := fun f => by
      rw [PMF.apply_eq_zero_iff]
      intro hmem
      cases q with
      | inl msg =>
        dsimp only [bcsSRStepWith] at hmem
        cases hlookup : tr_MT.lookup msg with
        | some ans =>
          simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq, hinv, decide_false,
            Bool.not_false] at hmem
          exact Bool.false_ne_true hmem.2.2
        | none =>
          simp only [hlookup] at hmem
          obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
          simp only [Prod.mk.injEq, hinv, decide_false, Bool.not_false, Bool.true_or] at heq
          exact Bool.false_ne_true heq.2.2.symm
      | inr fsq =>
        rcases fsq with ⟨x, rts, prevChals⟩
        dsimp only [bcsSRStepWith] at hmem
        cases hlookup : tr_FS.lookup (x, rts, prevChals) with
        | some c =>
          simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq, hinv, decide_false,
            Bool.not_false] at hmem
          exact Bool.false_ne_true hmem.2.2
        | none =>
          simp only [hlookup] at hmem
          obtain ⟨⟨c, _⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
          simp only [Prod.mk.injEq, hinv, decide_false, Bool.not_false, Bool.true_or] at heq
          exact Bool.false_ne_true heq.2.2.symm
    rw [hzero, hzero]

private theorem bcsCoupledInv_of_mem_support_step_mt {decSym : List Bool → Sym}
    {defaultSym : Sym} {tr_MT : List (List Bool × List Bool)}
    {tr_FS : List (BCSFSQuery Stmt Chal × Chal)}
    {unlocked : List (Stmt × List (OracleTable d Sym × Chal))}
    (hinv : BCSCoupledInv r d decSym defaultSym (tr_MT, tr_FS) unlocked)
    {msg ans : List Bool} (hlookup : tr_MT.lookup msg = none)
    (hnot_forb : ans ∉ bcsForbiddenDigests r (tr_MT, tr_FS)) :
    BCSCoupledInv r d decSym defaultSym ((msg, ans) :: tr_MT, tr_FS) unlocked := by
  obtain ⟨hsnd, hchildren, hfs⟩ := mem_bcsForbiddenDigests_not_elim hnot_forb
  refine ⟨traceCollisionFree_cons_iff.mpr ⟨hinv.1, fun q hq heq => (hsnd q hq heq).elim⟩,
    nodup_map_fst_cons_of_lookup_none hinv.2.1 hlookup, hinv.2.2.1,
    fun x rts chals hr hchain => ?_⟩
  rcases rts with _ | ⟨rt₀, rest⟩
  · exact Or.inl rfl
  · have hlast : ((x, rt₀ :: rest, chals.take rest.length),
        chals[rest.length]'(by simpa using hchain.1 ▸ Nat.lt_succ_self rest.length)) ∈ tr_FS := by
      simpa [List.take_length] using hchain.2 rest.length (Nat.lt_succ_self rest.length)
    have hrts : ∀ rt ∈ rt₀ :: rest, ans ≠ rt := fun rt hrt heq =>
      hfs (List.mem_flatMap.mpr ⟨_, hlast, by dsimp only; rwa [List.take_of_length_le hr, heq]⟩)
    rw [bcsExtractTranscript_cons_of_ne decSym defaultSym d tr_MT msg chals hrts hchildren]
    exact hinv.2.2.2 x (rt₀ :: rest) chals hr hchain

open Classical in
private theorem bcsCoupledInv_of_mem_support_step_fs [DecidableEq Stmt] [DecidableEq Chal]
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {tr_MT : List (List Bool × List Bool)} {tr_FS : List (BCSFSQuery Stmt Chal × Chal)}
    {unlocked unlocked' : List (Stmt × List (OracleTable d Sym × Chal))}
    (hinv : BCSCoupledInv r d decSym defaultSym (tr_MT, tr_FS) unlocked)
    {x₀ : Stmt} {rts₀ : List (List Bool)} {prev₀ : List Chal} {c : Chal}
    (hlookup : tr_FS.lookup (x₀, rts₀, prev₀) = none)
    (hnot_ooo : c ∉ fsOutOfOrderTargets (rts₀.length - 1) tr_FS)
    (hunl' : unlocked' =
      if hwf : 1 ≤ rts₀.length ∧ rts₀.length ≤ r ∧ prev₀.length + 1 = rts₀.length ∧
          ValidFSChain tr_FS x₀ rts₀.dropLast prev₀ then
        (x₀, bcsExtractTranscript decSym defaultSym d tr_MT rts₀.dropLast prev₀ ++
          [(bcsExtractTable decSym defaultSym tr_MT d
            (rts₀[rts₀.length - 1]'(by have := hwf.1; omega)), c)]) ::
          unlocked
      else unlocked) :
    BCSCoupledInv r d decSym defaultSym (tr_MT, ((x₀, rts₀, prev₀), c) :: tr_FS) unlocked' := by
  refine ⟨hinv.1, hinv.2.1, nodup_map_fst_cons_of_lookup_none hinv.2.2.1 hlookup,
    fun x rts chals hr ⟨hlen, hsteps⟩ => ?_⟩
  by_cases hold : ∀ i (hi : i < rts.length),
      ((x, rts.take (i + 1), chals.take i), chals[i]'(hlen ▸ hi)) ∈ tr_FS
  · rcases hinv.2.2.2 x rts chals hr ⟨hlen, hold⟩ with rfl | hmem
    · exact Or.inl rfl
    · right; rw [hunl']; split_ifs <;> simp [hmem]
  · push Not at hold
    obtain ⟨i₀, hi₀, hnot_old⟩ := hold
    have heq₀ : ((x, rts.take (i₀ + 1), chals.take i₀), chals[i₀]'(hlen ▸ hi₀)) =
        ((x₀, rts₀, prev₀), c) :=
      (List.mem_cons.mp (hsteps i₀ hi₀)).resolve_right hnot_old
    simp only [Prod.mk.injEq] at heq₀
    obtain ⟨⟨hx_eq, hrts₀_eq, hprev₀_eq⟩, hc_eq⟩ := heq₀
    subst hx_eq
    have hrts₀_len : rts₀.length = i₀ + 1 := hrts₀_eq ▸ List.length_take_of_le hi₀
    by_cases hlast : i₀ + 1 < rts.length
    · exfalso
      have hnext_mem : ((x, rts.take (i₀ + 2), chals.take (i₀ + 1)),
          chals[i₀ + 1]'(hlen ▸ hlast)) ∈ tr_FS :=
        (List.mem_cons.mp (hsteps (i₀ + 1) hlast)).resolve_left fun hsame => by
          have hlen_eq := congrArg (fun e : BCSFSQuery Stmt Chal × Chal => e.1.2.1.length) hsame
          simp only [List.length_take, hrts₀_len] at hlen_eq
          omega
      refine hnot_ooo (List.mem_filterMap.mpr ⟨_, hnext_mem, ?_⟩)
      dsimp only
      have hidx : rts₀.length - 1 < (chals.take (i₀ + 1)).length := by
        rw [List.length_take_of_le (by omega)]; omega
      rw [List.getElem?_eq_getElem hidx]
      exact congrArg some (by simpa [hrts₀_len] using hc_eq)
    · have hi₀_last : i₀ + 1 = rts.length := by omega
      have hrts_eq : rts = rts₀ := by
        rw [← hrts₀_eq, List.take_of_length_le (by omega)]
      have hchals_eq : chals = prev₀ ++ [c] := by
        have hlen_c : chals.length = i₀ + 1 := by omega
        calc chals = chals.take (i₀ + 1) := (List.take_of_length_le hlen_c.le).symm
          _ = chals.take i₀ ++ [chals[i₀]'(hlen ▸ hi₀)] := by
              rw [List.take_succ_eq_append_getElem (by omega)]
          _ = prev₀ ++ [c] := by rw [hprev₀_eq, hc_eq]
      have hprev₀_len : prev₀.length = i₀ := by
        have hlc := congrArg List.length hchals_eq
        simp at hlc; omega
      have hdrop_chain : ValidFSChain tr_FS x rts₀.dropLast prev₀ := by
        refine ⟨by rw [List.length_dropLast]; omega, fun j hj => ?_⟩
        rw [List.length_dropLast] at hj
        have hjr : j < rts.length := by omega
        have hmem_old : ((x, rts.take (j + 1), chals.take j), chals[j]'(hlen ▸ hjr)) ∈ tr_FS :=
          (List.mem_cons.mp (hsteps j hjr)).resolve_left fun hsame => by
            have hlen_eq := congrArg (fun e : BCSFSQuery Stmt Chal × Chal => e.1.2.1.length) hsame
            simp only [List.length_take, hrts₀_len] at hlen_eq
            omega
        have htake_rts : rts₀.dropLast.take (j + 1) = rts.take (j + 1) := by
          rw [hrts_eq, List.dropLast_eq_take, List.take_take]
          exact congrArg (rts₀.take ·) (by omega)
        have htake_ch : prev₀.take j = chals.take j := by
          rw [← hprev₀_eq, List.take_take]; exact congrArg (chals.take ·) (by omega)
        have hget_ch : prev₀[j]'(by omega) = chals[j]'(hlen ▸ hjr) := by
          simp only [← hprev₀_eq, List.getElem_take]
        simpa only [htake_rts, htake_ch, hget_ch] using hmem_old
      have hwf : 1 ≤ rts₀.length ∧ rts₀.length ≤ r ∧ prev₀.length + 1 = rts₀.length ∧
          ValidFSChain tr_FS x rts₀.dropLast prev₀ :=
        ⟨by omega, by omega, by omega, hdrop_chain⟩
      right
      rw [hunl']
      simp only [hwf]
      rw [hrts_eq, hchals_eq]
      have hne : rts₀ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hrts₀_split : rts₀ = rts₀.dropLast ++ [rts₀[rts₀.length - 1]'(by omega)] := by
        simpa [List.getLast_eq_getElem] using (List.dropLast_append_getLast hne).symm
      have hgoal :
          bcsExtractTranscript decSym defaultSym d tr_MT rts₀ (prev₀ ++ [c]) =
            bcsExtractTranscript decSym defaultSym d tr_MT rts₀.dropLast prev₀ ++
              [(bcsExtractTable decSym defaultSym tr_MT d
                (rts₀[rts₀.length - 1]'(by omega)), c)] := by
        calc bcsExtractTranscript decSym defaultSym d tr_MT rts₀ (prev₀ ++ [c])
            = bcsExtractTranscript decSym defaultSym d tr_MT
                (rts₀.dropLast ++ [rts₀[rts₀.length - 1]'(by omega)]) (prev₀ ++ [c]) := by
              conv_lhs => rw [hrts₀_split]
          _ = bcsExtractTranscript decSym defaultSym d tr_MT rts₀.dropLast prev₀ ++
                [(bcsExtractTable decSym defaultSym tr_MT d
                  (rts₀[rts₀.length - 1]'(by omega)), c)] := by
              rw [bcsExtractTranscript_append_singleton decSym defaultSym d tr_MT
                (by rw [List.length_dropLast]; omega)]
      rw [hgoal]
      exact List.mem_cons_self

private theorem bcsSRMemHandler_step_bad_le [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] {decSym : List Bool → Sym} {defaultSym : Sym} (σ : ℕ)
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) {p : BCSSRState Stmt Sym Chal d × Bool}
    (hp : ¬ BCSSRBad r d decSym defaultSym p) :
    (bcsSRMemHandler r d decSym defaultSym σ q p).toOuterMeasure
        {x | BCSSRBad r d decSym defaultSym x.2} ≤
      (bcsMTCost q : ℝ≥0∞) *
          (((3 * p.1.1.1.length + r * p.1.1.2.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) +
        (bcsFSCost q : ℝ≥0∞) *
          ((p.1.1.2.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) := by
  classical
  rcases p with ⟨⟨⟨tr_MT, tr_FS⟩, unl⟩, flag⟩
  obtain ⟨rfl, hinv⟩ : flag = false ∧ BCSCoupledInv r d decSym defaultSym (tr_MT, tr_FS) unl := by
    simpa [BCSSRBad] using hp
  cases q with
  | inl msg =>
    dsimp only [bcsSRMemHandler, bcsMTCost, bcsFSCost]
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
    rw [withBadFlag_false]
    dsimp only [bcsSRStepWith]
    cases hlookup : tr_MT.lookup msg with
    | some ans => simp [BCSSRBad, hinv]
    | none =>
      rw [PMF.toOuterMeasure_map_apply]
      refine ((BitString.uniformList σ).toOuterMeasure.mono
          (s₂ := {ans | ans ∈ bcsForbiddenDigests r (tr_MT, tr_FS)}) fun ans hbad => by
        by_contra hnot_mem
        rcases hbad with hflag' | hnot_inv'
        · simp only [hinv, decide_true, Bool.not_true, Bool.false_or,
            decide_eq_true_eq] at hflag'
          exact hnot_mem hflag'
        · exact hnot_inv' (bcsCoupledInv_of_mem_support_step_mt hinv hlookup hnot_mem)).trans
        ((toOuterMeasure_uniformList_mem_list_le σ (bcsForbiddenDigests r (tr_MT, tr_FS))).trans
          (mul_le_mul_left (Nat.cast_le.mpr (length_bcsForbiddenDigests_le r (tr_MT, tr_FS)))
            ((1 : ℝ≥0∞) / 2 ^ σ)))
  | inr fsq =>
    rcases fsq with ⟨x₀, rts₀, prev₀⟩
    dsimp only [bcsSRMemHandler, bcsMTCost, bcsFSCost]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add]
    rw [withBadFlag_false]
    dsimp only [bcsSRStepWith]
    cases hlookup : tr_FS.lookup (x₀, rts₀, prev₀) with
    | some c => simp [BCSSRBad, hinv]
    | none =>
      have hbind :
          ((if hwf : 1 ≤ rts₀.length ∧ rts₀.length ≤ r ∧ prev₀.length + 1 = rts₀.length ∧
              ValidFSChain tr_FS x₀ rts₀.dropLast prev₀ then
            bcsSRDirectFS x₀
              (bcsExtractTranscript decSym defaultSym d tr_MT rts₀.dropLast prev₀)
              (bcsExtractTable decSym defaultSym tr_MT d (rts₀[rts₀.length - 1]'(by omega))) unl
          else (PMF.uniformOfFintype Chal).map (·, unl)).map
            fun (c, unl') =>
              (c, ((tr_MT, ((x₀, rts₀, prev₀), c) :: tr_FS), unl'),
                !(decide (BCSCoupledInv r d decSym defaultSym (tr_MT, tr_FS) unl)) ||
                  decide (c ∈ fsOutOfOrderTargets (rts₀.length - 1) tr_FS))).toOuterMeasure
              {x | BCSSRBad r d decSym defaultSym x.2} ≤
            (PMF.uniformOfFintype Chal).toOuterMeasure
              {c | c ∈ fsOutOfOrderTargets (rts₀.length - 1) tr_FS} := by
        split_ifs with hwf
        · simp only [bcsSRDirectFS, PMF.map_comp, PMF.toOuterMeasure_map_apply]
          refine (PMF.uniformOfFintype Chal).toOuterMeasure.mono fun c hc => by
            by_contra hnot_ooo
            rcases hc with hflag' | hnot_inv'
            · simp only [Function.comp_def, hinv, decide_true, Bool.not_true, Bool.false_or,
                decide_eq_true_eq] at hflag'
              exact hnot_ooo hflag'
            · exact hnot_inv' (bcsCoupledInv_of_mem_support_step_fs hinv hlookup hnot_ooo
                (by simp [hwf]))
        · simp only [PMF.map_comp, PMF.toOuterMeasure_map_apply]
          refine (PMF.uniformOfFintype Chal).toOuterMeasure.mono fun c hc => by
            by_contra hnot_ooo
            rcases hc with hflag' | hnot_inv'
            · simp only [Function.comp_def, hinv, decide_true, Bool.not_true, Bool.false_or,
                decide_eq_true_eq] at hflag'
              exact hnot_ooo hflag'
            · exact hnot_inv' (bcsCoupledInv_of_mem_support_step_fs hinv hlookup hnot_ooo
                (by simp [hwf]))
      exact hbind.trans
        ((PMF.toOuterMeasure_uniformOfFintype_mem_list_le
          (fsOutOfOrderTargets (rts₀.length - 1) tr_FS)).trans
          (mul_le_mul_left (Nat.cast_le.mpr (length_fsOutOfOrderTargets_le (rts₀.length - 1) tr_FS))
            ((1 : ℝ≥0∞) / Fintype.card Chal)))

private theorem toOuterMeasure_run_bcsSRMemHandler_bad_le
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal] {γ : Type}
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    {prog : OracleComp (BCSROMSpec Stmt Chal) γ} {Q_MT Q_FS : ℕ}
    (hMT : IsCostBounded bcsMTCost prog Q_MT) (hFS : IsCostBounded bcsFSCost prog Q_FS) :
    ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ) prog).run
        ((([], []), []), false)).toOuterMeasure
        {out | FlagBad out.2} ≤
      (Q_FS : ℝ≥0∞) * ((Q_FS : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * Q_FS : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  refine ((PMF.toOuterMeasure _).mono (s₂ := {out | BCSSRBad r d decSym defaultSym out.2})
    fun _ h => Or.inl h).trans ?_
  refine (OracleComp.toOuterMeasure_bad_le_two_budgets
    (handler := bcsSRMemHandler r d decSym defaultSym σ)
    (bad := BCSSRBad r d decSym defaultSym)
    bcsMTCost bcsFSCost
    (fun p => ((3 * p.1.1.1.length + r * p.1.1.2.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ))
    (fun p => (p.1.1.2.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal))
    (3 * ((1 : ℝ≥0∞) / 2 ^ σ)) ((r : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) 0
    ((1 : ℝ≥0∞) / Fintype.card Chal)
    (fun q p hp => bcsSRMemHandler_step_bad_le σ q hp)
    (fun q ⟨⟨⟨tr_MT, tr_FS⟩, unl⟩, flag⟩ _ x hx _ => by
      cases q with
      | inl msg =>
        dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith] at hx
        obtain ⟨⟨_, ⟨⟨tr_MT', tr_FS'⟩, _⟩, _⟩, hmem, rfl⟩ :=
          (PMF.mem_support_map_iff _ _ _).mp hx
        cases hlookup : tr_MT.lookup msg with
        | some ans =>
          simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, ⟨⟨rfl, rfl⟩, _⟩, _⟩
          simp [bcsMTCost, bcsFSCost]
        | none =>
          simp only [hlookup, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
          obtain ⟨ans, _, _, ⟨⟨rfl, rfl⟩, _⟩, _⟩ := hmem
          simp only [bcsMTCost, bcsFSCost, Prod.map, id_eq, List.length_cons, Nat.cast_one,
            Nat.cast_zero, one_mul, zero_mul, add_zero]
          exact le_of_eq (by push_cast; ring)
      | inr fsq =>
        rcases fsq with ⟨x₀, rts₀, prev₀⟩
        dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith] at hx
        obtain ⟨⟨_, ⟨⟨tr_MT', tr_FS'⟩, _⟩, _⟩, hmem, rfl⟩ :=
          (PMF.mem_support_map_iff _ _ _).mp hx
        cases hlookup : tr_FS.lookup (x₀, rts₀, prev₀) with
        | some c =>
          simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, ⟨⟨rfl, rfl⟩, _⟩, _⟩
          simp [bcsMTCost, bcsFSCost]
        | none =>
          simp only [hlookup] at hmem
          obtain ⟨⟨c, unl'⟩, _, hmem'⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
          simp only [Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨_, ⟨⟨rfl, rfl⟩, _⟩, _⟩
          simp only [bcsMTCost, bcsFSCost, Prod.map, id_eq, List.length_cons, Nat.cast_zero,
            Nat.cast_one, zero_mul, one_mul, add_zero]
          exact le_of_eq (by push_cast; ring))
    (fun q ⟨⟨⟨tr_MT, tr_FS⟩, unl⟩, flag⟩ _ x hx _ => by
      cases q with
      | inl msg =>
        dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith] at hx
        obtain ⟨⟨_, ⟨⟨tr_MT', tr_FS'⟩, _⟩, _⟩, hmem, rfl⟩ :=
          (PMF.mem_support_map_iff _ _ _).mp hx
        cases hlookup : tr_MT.lookup msg with
        | some ans =>
          simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, ⟨⟨rfl, rfl⟩, _⟩, _⟩
          simp [bcsMTCost, bcsFSCost]
        | none =>
          simp only [hlookup, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
          obtain ⟨ans, _, _, ⟨⟨rfl, rfl⟩, _⟩, _⟩ := hmem
          simp [bcsMTCost, bcsFSCost]
      | inr fsq =>
        rcases fsq with ⟨x₀, rts₀, prev₀⟩
        dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith] at hx
        obtain ⟨⟨_, ⟨⟨tr_MT', tr_FS'⟩, _⟩, _⟩, hmem, rfl⟩ :=
          (PMF.mem_support_map_iff _ _ _).mp hx
        cases hlookup : tr_FS.lookup (x₀, rts₀, prev₀) with
        | some c =>
          simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, ⟨⟨rfl, rfl⟩, _⟩, _⟩
          simp [bcsMTCost, bcsFSCost]
        | none =>
          simp only [hlookup] at hmem
          obtain ⟨⟨c, unl'⟩, _, hmem'⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
          simp only [Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨_, ⟨⟨rfl, rfl⟩, _⟩, _⟩
          simp only [bcsMTCost, bcsFSCost, Prod.map, id_eq, List.length_cons, Nat.cast_zero,
            Nat.cast_one, zero_mul, one_mul, add_zero]
          exact le_of_eq (by push_cast; ring))
    hMT hFS (s := ((([], []), []), false))
    (fun h => h.elim Bool.false_ne_true
      (· (bcsCoupledInv_nil r d Stmt Sym Chal decSym defaultSym)))
    ).trans_eq (by simp only [List.length_nil, mul_zero, add_zero]; push_cast; ring)

private theorem bcsSRMemHandler_goodFlagInv [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] {decSym : List Bool → Sym} {defaultSym : Sym} (σ : ℕ) :
    ∀ q (p : BCSSRState Stmt Sym Chal d × Bool),
      (p.2 = false → BCSCoupledInv r d decSym defaultSym p.1.1 p.1.2) →
      ∀ a p', (a, p') ∈ (bcsSRMemHandler r d decSym defaultSym σ q p).support →
        p'.2 = false → BCSCoupledInv r d decSym defaultSym p'.1.1 p'.1.2 := by
  classical
  rintro q ⟨⟨⟨tr_MT, tr_FS⟩, unl⟩, flag⟩ hp a ⟨⟨⟨tr_MT', tr_FS'⟩, unl'⟩, flag'⟩ hmem hflag'
  have hflp : flag = false := by
    by_contra htf
    have hpt : flag = true := Bool.eq_true_of_not_eq_false htf
    have hmono : IsFlagMonotone (bcsSRMemHandler (r := r) (d := d) (Stmt := Stmt) (Sym := Sym)
        (Chal := Chal) decSym defaultSym σ) :=
      OracleComp.isFlagMonotone_withBadFlag _
    have hfl' := hmono.absorb q (((tr_MT, tr_FS), unl), flag) hpt _ hmem
    exact Bool.false_ne_true (hflag'.symm.trans hfl')
  subst hflp
  have hinv : BCSCoupledInv r d decSym defaultSym (tr_MT, tr_FS) unl := hp rfl
  have hmem' : (a, ((tr_MT', tr_FS'), unl'), false) ∈
      (bcsSRMemHandler r d decSym defaultSym σ q (((tr_MT, tr_FS), unl), false)).support :=
    hflag' ▸ hmem
  cases q with
  | inl msg =>
    dsimp only [bcsSRMemHandler] at hmem'
    rw [withBadFlag_false] at hmem'
    dsimp only [bcsSRStepWith] at hmem'
    cases hlookup : tr_MT.lookup msg with
    | some ans =>
      simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, ⟨⟨rfl, rfl⟩, rfl⟩, _⟩
      exact hinv
    | none =>
      simp only [hlookup, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem'
      obtain ⟨ans, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, hfl⟩ := hmem'
      have hnot_mem : ans ∉ bcsForbiddenDigests r (tr_MT, tr_FS) := by
        simp only [hinv, decide_true, Bool.not_true, Bool.false_or,
          decide_eq_false_iff_not] at hfl
        exact hfl
      exact bcsCoupledInv_of_mem_support_step_mt hinv hlookup hnot_mem
  | inr fsq =>
    rcases fsq with ⟨x₀, rts₀, prev₀⟩
    dsimp only [bcsSRMemHandler] at hmem'
    rw [withBadFlag_false] at hmem'
    dsimp only [bcsSRStepWith] at hmem'
    cases hlookup : tr_FS.lookup (x₀, rts₀, prev₀) with
    | some c =>
      simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, ⟨⟨rfl, rfl⟩, rfl⟩, _⟩
      exact hinv
    | none =>
      simp only [hlookup] at hmem'
      obtain ⟨⟨c, unl₀⟩, hres, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨_, ⟨⟨rfl, rfl⟩, rfl⟩, hfl⟩ := heq
      have hnot_ooo : c ∉ fsOutOfOrderTargets (rts₀.length - 1) tr_FS := by
        simp only [hinv, decide_true, Bool.not_true, Bool.false_or,
          decide_eq_false_iff_not] at hfl
        exact hfl
      by_cases hwf : 1 ≤ rts₀.length ∧ rts₀.length ≤ r ∧ prev₀.length + 1 = rts₀.length ∧
          ValidFSChain tr_FS x₀ rts₀.dropLast prev₀
      · simp only [hwf] at hres
        obtain ⟨_, _, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
        exact bcsCoupledInv_of_mem_support_step_fs hinv hlookup hnot_ooo (by simp [hwf])
      · simp only [hwf, ↓reduceDIte] at hres
        obtain ⟨_, _, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
        exact bcsCoupledInv_of_mem_support_step_fs hinv hlookup hnot_ooo (by simp [hwf])

private theorem fst_eq_of_mem_support_bcsSRMem_liftRight {γ : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (prog : OracleComp (BCSFSSpec Stmt Chal) γ)
    {p p' : BCSSRState Stmt Sym Chal d × Bool} {res : γ}
    (hmem : (res, p') ∈
      ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ)
        (OracleComp.liftRight (spec₁ := MerkleHashSpec) prog)).run p).support) :
    p'.1.1.1 = p.1.1.1 := by
  induction prog using OracleComp.induction generalizing p with
  | pure a =>
    supp_cases hmem [liftRight_pure, run_interpret_pure]
    rfl
  | query_bind q cont ih =>
    rcases p with ⟨⟨⟨tr_MT, tr_FS⟩, unl⟩, flag⟩
    rw [← OracleComp.runWith_eq_run_interpret] at hmem
    supp_cases hmem [liftRight_freeMBind, liftRight_query, OracleComp.runWith_freeMBind,
      OracleComp.runWith_query] with ⟨⟨c, p₁⟩, hq, hcont⟩
    rcases q with ⟨x₀, rts₀, prev₀⟩
    dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith] at hq
    obtain ⟨⟨c', ⟨⟨⟨tr_MT₁, tr_FS₁⟩, unl₁⟩, b₁⟩⟩, hstep, heq⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp hq
    have htr : p₁.1.1.1 = tr_MT := by
      have hp₁ : p₁.1.1.1 = tr_MT₁ := congrArg (fun z => z.2.1.1.1) heq.symm
      rw [hp₁]
      cases hlookup : tr_FS.lookup (x₀, rts₀, prev₀) with
      | some _ =>
        rw [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
        exact congrArg (fun z => z.1.1.1) hstep.2
      | none =>
        rw [hlookup, PMF.mem_support_map_iff] at hstep
        obtain ⟨⟨_, _⟩, _, heq'⟩ := hstep
        exact congrArg (fun z => z.2.1.1.1) heq'.symm
    rw [OracleComp.runWith_eq_run_interpret] at hcont
    exact (ih c hcont).trans htr

private theorem extractTable_eq_of_mem_support_bcsSRMem_liftLeft {γ : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (prog : OracleComp MerkleHashSpec γ)
    {p p' : BCSSRState Stmt Sym Chal d × Bool} {res : γ}
    (hmem : (res, p') ∈
      ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ)
        (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal) prog)).run p).support)
    (hflag' : p'.2 = false) :
    p.2 = false ∧ p'.1.1.2 = p.1.1.2 ∧
      ∀ rt ∈ p.1.1.2.flatMap (fun ((_, rts, _), _) => rts.take r),
        bcsExtractTable decSym defaultSym p'.1.1.1 d rt =
          bcsExtractTable decSym defaultSym p.1.1.1 d rt := by
  induction prog using OracleComp.induction generalizing p with
  | pure a =>
    supp_cases hmem [liftLeft_pure, run_interpret_pure]
    exact ⟨hflag', rfl, fun _ _ => rfl⟩
  | query_bind msg cont ih =>
    rcases p with ⟨⟨⟨tr_MT, tr_FS⟩, unl⟩, flag⟩
    rw [← OracleComp.runWith_eq_run_interpret] at hmem
    supp_cases hmem [liftLeft_freeMBind, liftLeft_query, OracleComp.runWith_freeMBind,
      OracleComp.runWith_query] with ⟨⟨ans₂, p₁⟩, hq, hcont⟩
    rw [OracleComp.runWith_eq_run_interpret] at hcont
    obtain ⟨hflag₁, hfs_eq, hextract_tail⟩ := ih ans₂ hcont
    dsimp only at hflag₁ hfs_eq hextract_tail
    dsimp only [bcsSRMemHandler, withBadFlag, bcsSRStepWith] at hq
    obtain ⟨⟨ans₀, ⟨⟨⟨tr_MT₁, tr_FS₁⟩, unl₁⟩, b₁⟩⟩, hstep, heq⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp hq
    have hp₁ : p₁ = (((tr_MT₁, tr_FS₁), unl₁), flag || b₁) := congrArg Prod.snd heq.symm
    rw [hp₁] at hflag₁ hfs_eq hextract_tail
    have hfl' : (flag || b₁) = false := hflag₁
    simp only [Bool.or_eq_false_iff] at hfl'
    obtain ⟨rfl, rfl⟩ := hfl'
    cases hlookup : tr_MT.lookup msg with
    | some ans =>
      simp only [hlookup, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, ⟨⟨rfl, rfl⟩, _⟩, _⟩
      exact ⟨rfl, hfs_eq, hextract_tail⟩
    | none =>
      simp only [hlookup, PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
      obtain ⟨ans, _, _, ⟨⟨rfl, rfl⟩, _⟩, hb₁⟩ := hstep
      have hnot_forb : ans ∉ bcsForbiddenDigests r (tr_MT, tr_FS) := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb₁
        exact hb₁.2
      obtain ⟨_, hchildren, hnot_fs⟩ := mem_bcsForbiddenDigests_not_elim hnot_forb
      refine ⟨rfl, hfs_eq, fun rt hrt => ?_⟩
      rw [hextract_tail rt hrt]
      exact bcsExtractTable_cons_of_ne decSym defaultSym tr_MT msg
        (fun heq => hnot_fs (heq ▸ hrt)) hchildren

private theorem eq_of_validFSChain_ofFn {tr_FS : List (BCSFSQuery Stmt Chal × Chal)}
    (hnodup : (tr_FS.map Prod.fst).Nodup) {x : Stmt} {roots : Fin r → List Bool}
    {c₁ c₂ : Fin r → Chal}
    (h₁ : ValidFSChain tr_FS x (List.ofFn roots) (List.ofFn c₁))
    (h₂ : ValidFSChain tr_FS x (List.ofFn roots) (List.ofFn c₂)) :
    c₁ = c₂ := by
  suffices h : ∀ (i : ℕ) (hi : i < r), c₁ ⟨i, hi⟩ = c₂ ⟨i, hi⟩ from funext fun j => h j.val j.isLt
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have htake_c : (List.ofFn c₁).take i = (List.ofFn c₂).take i :=
      List.ext_getElem (by simp) fun k hk _ => by
        simp only [List.length_take, List.length_ofFn, min_eq_left hi.le] at hk
        simpa only [List.getElem_take, List.getElem_ofFn] using
          ih k hk (lt_trans hk hi)
    have hir : i < (List.ofFn roots).length := by simp; omega
    have hm₁ := h₁.2 i hir
    have hm₂ := h₂.2 i hir
    rw [← htake_c] at hm₂
    have heq := eq_of_mem_of_nodup_map_fst hnodup hm₁ hm₂
    simp only [List.getElem_ofFn] at heq
    exact heq

private noncomputable def bcsJointExec
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    (handler : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q)) :
    PMF (((Stmt × BCSProof r Sym) × (BCSSRState Stmt Sym Chal d × Bool)) ×
      ((Fin r → Chal) × (BCSSRState Stmt Sym Chal d × Bool)) ×
      (Bool × (BCSSRState Stmt Sym Chal d × Bool))) := do
  let ((x, prf), s₁) ← (OracleComp.interpret handler P).run ((([], []), []), false)
  let (chals, s₂) ←
    (OracleComp.interpret handler (OracleComp.liftRight (spec₁ := MerkleHashSpec)
      (bcsChallengesProg x prf.roots))).run s₁
  let (ok, s₃) ←
    (OracleComp.interpret handler (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
      (bcsVerifyOpeningsProg iop encSym x prf chals))).run s₂
  return (((x, prf), s₁), (chals, s₂), (ok, s₃))

private theorem bcsJointExec_bind_verify
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    (handler : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q)) :
    (bcsJointExec iop encSym P handler).map (fun (((x, prf), _), _, (ok, s₃)) =>
        ((x, prf), ok, s₃)) =
      ((OracleComp.interpret handler P).run ((([], []), []), false)).bind fun ((x, prf), s₁) =>
        ((OracleComp.interpret handler (bcsVerifyROM iop encSym x prf)).run s₁).map
          fun (ok, s₃) => ((x, prf), ok, s₃) := by
  simp only [bcsJointExec, bcsVerifyROM, OracleComp.run_interpret_bind,
    Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map]
  rfl

private theorem bcsJointExec_map_execROM
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    (handler : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q)) :
    (bcsJointExec iop encSym P handler).map
        (fun (((x, prf), _), _, (ok, s₃)) => (((x, prf), ok), s₃)) =
      (OracleComp.interpret handler (bcsExecROM iop encSym P)).run ((([], []), []), false) := by
  have hbv := congrArg (PMF.map fun (xp, ok, s₃) => ((xp, ok), s₃))
    (bcsJointExec_bind_verify iop encSym P handler)
  rw [bcsExecROM]
  simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_pure,
    Probability.PMF.monad_pure_eq_pure, Probability.PMF.monad_bind_eq_bind,
    PMF.map_bind, PMF.map_comp, Function.comp_def] at hbv ⊢
  rw [hbv]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [← PMF.bind_pure_comp]
  rfl

private theorem bcsJointExec_apply_eq_of_not_flagBad [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    (z : ((Stmt × BCSProof r Sym) × (BCSSRState Stmt Sym Chal d × Bool)) ×
      ((Fin r → Chal) × (BCSSRState Stmt Sym Chal d × Bool)) ×
      (Bool × (BCSSRState Stmt Sym Chal d × Bool)))
    (hz : ¬ FlagBad z.2.2.2) :
    bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ) z =
      bcsJointExec iop encSym P (bcsSRCoupledHandler r d decSym defaultSym σ) z := by
  classical
  have hiub := identicalUntilBad_bcsSRHandlers (r := r) (d := d) (Stmt := Stmt) (Sym := Sym)
    (Chal := Chal) decSym defaultSym σ
  rcases z with ⟨⟨xp, s₁⟩, ⟨ch, s₂⟩, ⟨ok, s₃⟩⟩
  have hs₃ : ¬ FlagBad s₃ := hz
  have hval (h : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q)) :
      bcsJointExec iop encSym P h ((xp, s₁), (ch, s₂), (ok, s₃)) =
        ((OracleComp.interpret h P).run ((([], []), []), false)) (xp, s₁) *
          ((OracleComp.interpret h (OracleComp.liftRight (spec₁ := MerkleHashSpec)
            (bcsChallengesProg xp.1 xp.2.roots))).run s₁) (ch, s₂) *
          ((OracleComp.interpret h (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
            (bcsVerifyOpeningsProg iop encSym xp.1 xp.2 ch))).run s₂) (ok, s₃) := by
    simp only [bcsJointExec, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      PMF.bind_apply, PMF.pure_apply]
    rw [tsum_eq_single (xp, s₁)]
    · rw [tsum_eq_single (ch, s₂)]
      · rw [tsum_eq_single (ok, s₃)]
        · simp [mul_assoc]
        · rintro y hy
          split_ifs with heq
          · exact False.elim (hy (Prod.ext (congrArg (fun t => t.2.2.1) heq.symm)
              (congrArg (fun t => t.2.2.2) heq.symm)))
          · simp
      · rintro y hy
        refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun a => ?_)
        split_ifs with heq
        · exact False.elim (hy (Prod.ext (congrArg (fun t => t.2.1.1) heq.symm)
            (congrArg (fun t => t.2.1.2) heq.symm)))
        · simp
    · rintro y hy
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun a =>
        mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun b => ?_))
      split_ifs with heq
      · exact False.elim (hy (Prod.ext (congrArg (fun t => t.1.1) heq.symm)
          (congrArg (fun t => t.1.2) heq.symm)))
      · simp
  rw [hval _, hval _]
  by_cases hs₁ : FlagBad s₁
  · have h0 (h : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
        StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q))
        (habsorb : ∀ q (s : BCSSRState Stmt Sym Chal d × Bool),
          FlagBad s → ∀ y ∈ (h q s).support, FlagBad y.2) :
        ((OracleComp.interpret h (OracleComp.liftRight (spec₁ := MerkleHashSpec)
          (bcsChallengesProg xp.1 xp.2.roots))).run s₁) (ch, s₂) *
          ((OracleComp.interpret h (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
            (bcsVerifyOpeningsProg iop encSym xp.1 xp.2 ch))).run s₂) (ok, s₃) = 0 := by
      by_cases hs₂ : FlagBad s₂
      · rw [(PMF.apply_eq_zero_iff _ (ok, s₃)).mpr fun hmem =>
          hs₃ (OracleComp.bad_of_mem_support_run habsorb _ hs₂ (ok, s₃) hmem), mul_zero]
      · rw [(PMF.apply_eq_zero_iff _ (ch, s₂)).mpr fun hmem =>
          hs₂ (OracleComp.bad_of_mem_support_run habsorb _ hs₁ (ch, s₂) hmem), zero_mul]
    rw [mul_assoc, h0 _ hiub.absorb_first]
    conv_rhs => rw [mul_assoc, h0 _ hiub.absorb_second]
    simp only [mul_zero]
  · by_cases hs₂ : FlagBad s₂
    · have h0 (h : (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
          StateT (BCSSRState Stmt Sym Chal d × Bool) PMF (BCSROMSpec Stmt Chal q))
          (habsorb : ∀ q (s : BCSSRState Stmt Sym Chal d × Bool),
            FlagBad s → ∀ y ∈ (h q s).support, FlagBad y.2) :
          ((OracleComp.interpret h (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
            (bcsVerifyOpeningsProg iop encSym xp.1 xp.2 ch))).run s₂) (ok, s₃) = 0 :=
        (PMF.apply_eq_zero_iff _ (ok, s₃)).mpr fun hmem =>
          hs₃ (OracleComp.bad_of_mem_support_run habsorb _ hs₂ (ok, s₃) hmem)
      rw [h0 _ hiub.absorb_first, h0 _ hiub.absorb_second, mul_zero, mul_zero]
    · rw [hiub.run_apply P _ xp s₁ hs₁,
        hiub.run_apply (OracleComp.liftRight (spec₁ := MerkleHashSpec)
          (bcsChallengesProg xp.1 xp.2.roots)) s₁ ch s₂ hs₂,
        hiub.run_apply (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
          (bcsVerifyOpeningsProg iop encSym xp.1 xp.2 ch)) s₂ ok s₃ hs₃]

private theorem sriopPred_probOracleComp_le [Fintype Chal] [Nonempty Chal]
    (P_SR : ProbOracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal))
    {b : ℕ} (hb : P_SR.IsQueryBounded b)
    (P_win : List (Stmt × List (OracleTable d Sym × Chal)) →
      Stmt → SRIOPTranscript r d Sym Chal → Prop)
    {ε : ℝ≥0∞}
    (hdet : ∀ (Q : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal)),
      Q.IsQueryBounded b →
      ((OracleComp.interpret (sriopHandler r d Stmt Sym Chal) Q).run []).toOuterMeasure
        {((x, tr), unlocked) | P_win unlocked x tr} ≤ ε) :
    (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal) P_SR []).toOuterMeasure
        {((x, tr), unlocked) | P_win unlocked x tr} ≤ ε := by
  classical
  have : ∀ q, Fintype (SRIOPSpec r d Stmt Sym Chal q) := fun _ => inferInstance
  rw [← ProbOracleComp.coinLaw_bind_runWith_fixCoins (sriopHandler r d Stmt Sym Chal) P_SR [],
    PMF.toOuterMeasure_bind_apply]
  have hω : ∀ ω, ((OracleComp.runWith (sriopHandler r d Stmt Sym Chal)
      (ProbOracleComp.fixCoins P_SR ω) []).toOuterMeasure
        {((x, tr), unlocked) | P_win unlocked x tr}) ≤ ε := fun ω => by
    rw [OracleComp.runWith_eq_run_interpret]
    exact hdet _ (ProbOracleComp.isQueryBounded_fixCoins hb ω)
  calc ∑' ω, (ProbOracleComp.coinLaw P_SR ω) *
        (OracleComp.runWith (sriopHandler r d Stmt Sym Chal)
          (ProbOracleComp.fixCoins P_SR ω) []).toOuterMeasure
            {((x, tr), unlocked) | P_win unlocked x tr}
      ≤ ∑' ω, ProbOracleComp.coinLaw P_SR ω * ε :=
        tsum_le_tsum fun ω => mul_le_mul_of_nonneg_left (hω ω) zero_le
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem bcsJointExec_mem_good_properties [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym))
    {x : Stmt} {prf : BCSProof r Sym} {s₁ s₂ s₃ : BCSSRState Stmt Sym Chal d × Bool}
    {chals : Fin r → Chal}
    (hmem : (((x, prf), s₁), (chals, s₂), (true, s₃)) ∈
      (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).support)
    (hs₃ : ¬ FlagBad s₃) :
    let tr : SRIOPTranscript r d Sym Chal :=
      { oracles := bcsExtractOracles decSym defaultSym s₁.1.1.1 d prf.roots, chals := chals }
    SRTranscriptUnlocked s₃.1.2 x tr ∧ iopVerify iop x tr.chals tr.oracles = true := by
  supp_cases hmem [bcsJointExec] with
    ⟨⟨⟨x', prf'⟩, s₁'⟩, hP, ⟨chals', s₂'⟩, hch, ⟨ok', s₃'⟩, hopen, h1, h2, h3⟩
  simp only at h1 h2 h3
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨rfl, rfl⟩ := h3
  have hflag₃ : s₃.2 = false := Bool.eq_false_iff.mpr hs₃
  have hinv_fn {α : Type} (prog : OracleComp (BCSROMSpec Stmt Chal) α) :=
    OracleComp.run_interpret_invariant
      (bcsSRMemHandler (Stmt := Stmt) (Chal := Chal) r d decSym defaultSym σ)
      (fun p => p.2 = false → BCSCoupledInv r d decSym defaultSym p.1.1 p.1.2)
      (fun q p hp a p' hm => bcsSRMemHandler_goodFlagInv σ q p hp a p' hm) prog
  have hg₁ := hinv_fn P ((([], []), []), false)
    (fun _ => bcsCoupledInv_nil r d Stmt Sym Chal decSym defaultSym) _ _ hP
  have hg₂ := hinv_fn _ s₁ hg₁ _ _ hch
  have hg₃ := hinv_fn _ s₂ hg₂ _ _ hopen
  have hinv₃ : BCSCoupledInv r d decSym defaultSym s₃.1.1 s₃.1.2 := hg₃ hflag₃
  have hproj {γ : Type} (prog : OracleComp (BCSROMSpec Stmt Chal) γ) {res : γ}
      {p p' : BCSSRState Stmt Sym Chal d × Bool}
      (h : (res, p') ∈
        ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ) prog).run p).support) :
      (res, p'.1.1) ∈ ((OracleComp.interpret (bcsMemoize σ) prog).run p.1.1).support :=
    run_interpret_bcsSRMemHandler_map_proj decSym defaultSym σ prog p.1.1 p.1.2 p.2 ▸
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(res, p'), h, rfl⟩
  have hP_mem := hproj P hP
  have hch_mem := hproj _ hch
  have hopen_mem := hproj _ hopen
  have hV_mem :
      (true, s₃.1.1) ∈
        ((OracleComp.interpret (bcsMemoize σ)
          (bcsVerifyROM iop encSym x prf)).run s₁.1.1).support := by
    rw [bcsVerifyROM, OracleComp.run_interpret_bind, Probability.PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff]
    exact ⟨(chals, s₂.1.1), hch_mem, hopen_mem⟩
  obtain ⟨⟨hnodup_MT₁, hsupp_MT₁⟩, hnodup_FS₁, hsupp_FS₁⟩ :=
    RandomOracle.mem_support_run_interpret_memoizeSum _ _
      (fun tr => (tr.map Prod.fst).Nodup ∧ ∀ e ∈ tr, e.2 ∈ (BitString.uniformList σ).support)
      (fun tr => (tr.map Prod.fst).Nodup ∧ ∀ e ∈ tr, e.2 ∈ (PMF.uniformOfFintype Chal).support)
      (fun q _ _ _ h hm => (mem_support_memoize_nodup _ q h.1 h.2 hm).2.2)
      (fun q _ _ _ h hm => (mem_support_memoize_nodup _ q h.1 h.2 hm).2.2) P
      (st := ([], [])) (by simp) hP_mem
  obtain ⟨chals', hchain', hiop_acc'⟩ :=
    exists_validFSChain_and_iopVerify_of_mem_support_bcsVerifyROM iop hdec defaultSym σ x prf
      hnodup_MT₁ hsupp_MT₁ hnodup_FS₁ hsupp_FS₁ hV_mem hinv₃.1
  have hch_mem' : (chals, s₂.1.1.2) ∈
      ((OracleComp.interpret (memoize (fun _ : BCSFSQuery Stmt Chal => PMF.uniformOfFintype Chal))
        (bcsChallengesProg x prf.roots)).run s₁.1.1.2).support := by
    rw [bcsMemoize, RandomOracle.run_interpret_memoizeSum_liftRight,
      PMF.mem_support_map_iff] at hch_mem
    obtain ⟨⟨c, tr_FS'⟩, hc, heq'⟩ := hch_mem
    simp only [Prod.mk.injEq] at heq'
    obtain ⟨rfl, hst⟩ := heq'
    rw [← hst]
    exact hc
  have hchain₂ : ValidFSChain s₂.1.1.2 x (List.ofFn prf.roots) (List.ofFn chals) :=
    validFSChain_of_mem_support_bcsChallengesProg x prf.roots hnodup_FS₁ hsupp_FS₁ hch_mem'
  have htr₁₂ : s₂.1.1.1 = s₁.1.1.1 :=
    fst_eq_of_mem_support_bcsSRMem_liftRight decSym defaultSym σ (bcsChallengesProg x prf.roots) hch
  obtain ⟨_, hfs₂₃, hextract₂₃⟩ :=
    extractTable_eq_of_mem_support_bcsSRMem_liftLeft decSym defaultSym σ
      (bcsVerifyOpeningsProg iop encSym x prf chals) hopen hflag₃
  have hchain₃ : ValidFSChain s₃.1.1.2 x (List.ofFn prf.roots) (List.ofFn chals) := by
    simpa only [hfs₂₃] using hchain₂
  have hch_eq : chals' = chals :=
    eq_of_validFSChain_ofFn hinv₃.2.2.1 hchain' hchain₃
  have horacles_eq :
      bcsExtractOracles decSym defaultSym s₁.1.1.1 d prf.roots =
        bcsExtractOracles decSym defaultSym s₃.1.1.1 d prf.roots := funext fun j => by
    have hmem_forb : prf.roots j ∈ s₂.1.1.2.flatMap (fun ((_, rts, _), _) => rts.take r) := by
      rw [List.mem_flatMap]
      refine ⟨_, hchain₂.2 j.val (by simp [j.isLt]), ?_⟩
      dsimp only
      rw [List.take_of_length_le (by simp [Nat.succ_le_of_lt j.isLt]), ← rootPrefix_eq_take_ofFn]
      exact List.mem_ofFn.mpr ⟨Fin.last j.val, by simp⟩
    exact (htr₁₂ ▸ hextract₂₃ (prf.roots j) hmem_forb).symm
  have hiop_acc :
      iopVerify iop x chals (bcsExtractOracles decSym defaultSym s₁.1.1.1 d prf.roots) = true := by
    simpa only [horacles_eq, hch_eq] using hiop_acc'
  refine ⟨?_, hiop_acc⟩
  rcases hinv₃.2.2.2 x (List.ofFn prf.roots) (List.ofFn chals) (by simp) hchain₃ with
    hnil | hmem_unl
  · left
    simp only [SRIOPTranscript.toList]
    have hr0 : r = 0 := by simpa using congrArg List.length hnil
    subst hr0
    simp
  · right
    have htr_eq : bcsExtractTranscript decSym defaultSym d s₃.1.1.1
        (List.ofFn prf.roots) (List.ofFn chals) =
        SRIOPTranscript.toList
          (SRIOPTranscript.mk
            (bcsExtractOracles decSym defaultSym s₁.1.1.1 d prf.roots) chals) := by
      rw [SRIOPTranscript.toList, horacles_eq, bcsExtractTranscript_ofFn]
    simpa only [htr_eq] using hmem_unl

private theorem map_bcsJointExec_coupled
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    (bcsJointExec iop encSym P (bcsSRCoupledHandler r d decSym defaultSym σ)).map
        (fun (((x, prf), s₁), (chals, _), (_, s₃)) =>
          ((x, SRIOPTranscript.mk (bcsExtractOracles decSym defaultSym s₁.1.1.1 d prf.roots) chals),
            s₃.1.2)) =
      ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
        (bcsToSRProver iop encSym decSym defaultSym σ P) [] := by
  classical
  have bind_map_run {α β : Type} (prog : OracleComp (BCSROMSpec Stmt Chal) α)
      (s : BCSSRState Stmt Sym Chal d × Bool) (g : α × BCSSRState Stmt Sym Chal d → PMF β) :
      ((OracleComp.interpret (bcsSRCoupledHandler r d decSym defaultSym σ) prog).run s).bind
          (fun p => g (p.1, p.2.1)) =
        (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
          ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ) prog).run s.1.1)
          s.1.2).bind (fun p => g (p.1.1, (p.1.2, p.2))) := by
    have h1 := runWith_sriopHandler_run_interpret_bcsToSRHandler (r := r) (d := d)
      decSym defaultSym σ prog s.1.1 s.1.2 s.2
    have h2 := congrArg (PMF.bind · g) h1
    simp only [PMF.bind_map] at h2
    exact h2.symm
  rw [bcsJointExec, bcsToSRProver]
  simp only [PMF.map_bind, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    PMF.pure_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  have h1 := bind_map_run P ((([], []), []), false) fun ((x, prf), (st₁, unl₁)) =>
    (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
      ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
        (OracleComp.liftRight (spec₁ := MerkleHashSpec)
          (bcsChallengesProg x prf.roots))).run st₁) unl₁).bind fun ((chals, st₂), unl₂) =>
      (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
        ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
          (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
            (bcsVerifyOpeningsProg iop encSym x prf chals))).run st₂) unl₂).bind fun (_, unl₃) =>
        PMF.pure ((x, SRIOPTranscript.mk (bcsExtractOracles decSym defaultSym st₁.1 d prf.roots)
          chals), unl₃)
  refine Eq.trans ?_ h1
  refine congrArg (PMF.bind _) (funext fun ((x, prf), s₁) => ?_)
  have h2 := bind_map_run (OracleComp.liftRight (spec₁ := MerkleHashSpec)
      (bcsChallengesProg x prf.roots)) s₁ fun (chals, st₂, unl₂) =>
    (ProbOracleComp.runWith (sriopHandler r d Stmt Sym Chal)
      ((OracleComp.interpret (bcsToSRHandler r d decSym defaultSym σ)
        (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
          (bcsVerifyOpeningsProg iop encSym x prf chals))).run st₂) unl₂).bind fun (_, unl₃) =>
      PMF.pure ((x, SRIOPTranscript.mk (bcsExtractOracles decSym defaultSym s₁.1.1.1 d prf.roots)
        chals), unl₃)
  refine Eq.trans ?_ h2
  refine congrArg (PMF.bind _) (funext fun (chals, s₂) => ?_)
  exact bind_map_run (OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
    (bcsVerifyOpeningsProg iop encSym x prf chals)) s₂ fun (_, _, unl₃) =>
      PMF.pure ((x, SRIOPTranscript.mk (bcsExtractOracles decSym defaultSym s₁.1.1.1 d prf.roots)
        chals), unl₃)

private theorem bcsJointExec_pred_le [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (bcsExecROM iop encSym P) Q_MT)
    (P_win : Stmt → SRIOPTranscript r d Sym Chal → Prop)
    {ε : ℝ≥0∞}
    (hsr : ∀ (Q : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal)),
      Q.IsQueryBounded (t_FS + r) →
      ((OracleComp.interpret (sriopHandler r d Stmt Sym Chal) Q).run []).toOuterMeasure
        {((x, tr), unlocked) |
          SRTranscriptUnlocked unlocked x tr ∧
          iopVerify iop x tr.chals tr.oracles = true ∧
          P_win x tr} ≤ ε) :
    (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).toOuterMeasure
        {(((x, prf), s₁), (chals, _), (ok, _)) |
          ok = true ∧
            P_win x (SRIOPTranscript.mk
              (bcsExtractOracles decSym defaultSym s₁.1.1.1 d prf.roots) chals)} ≤
      ε + ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  classical
  set jf := bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)
  set jc := bcsJointExec iop encSym P (bcsSRCoupledHandler r d decSym defaultSym σ)
  set E := {z : ((Stmt × BCSProof r Sym) × (BCSSRState Stmt Sym Chal d × Bool)) ×
      ((Fin r → Chal) × (BCSSRState Stmt Sym Chal d × Bool)) ×
      (Bool × (BCSSRState Stmt Sym Chal d × Bool)) |
    z.2.2.1 = true ∧
      P_win z.1.1.1 (SRIOPTranscript.mk
        (bcsExtractOracles decSym defaultSym z.1.2.1.1.1 d z.1.1.2.roots) z.2.1.1)}
  have hsplit : jf.toOuterMeasure E ≤
      jf.toOuterMeasure {z | z ∈ E ∧ ¬ FlagBad z.2.2.2} +
        jf.toOuterMeasure {z | FlagBad z.2.2.2} := by
    simp only [PMF.toOuterMeasure_apply, ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ E <;> rcases Bool.dichotomy z.2.2.2.2 with hfl | hfl <;>
      simp [FlagBad, hz, hfl]
  have hgood_eq : jf.toOuterMeasure {z | z ∈ E ∧ ¬ FlagBad z.2.2.2} ≤
      jc.toOuterMeasure {z |
        let x := z.1.1.1
        let tr := SRIOPTranscript.mk
          (bcsExtractOracles decSym defaultSym z.1.2.1.1.1 d z.1.1.2.roots) z.2.1.1
        SRTranscriptUnlocked z.2.2.2.1.2 x tr ∧
          iopVerify iop x tr.chals tr.oracles = true ∧ P_win x tr} := by
    simp only [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ E ∧ ¬ FlagBad z.2.2.2
    · by_cases hsupp : z ∈ jf.support
      · rw [Set.indicator_of_mem hz, bcsJointExec_apply_eq_of_not_flagBad _ _ _ _ _ _ z hz.2]
        rcases z with ⟨⟨⟨x, prf⟩, s₁⟩, ⟨chals, s₂⟩, ⟨ok, s₃⟩⟩
        obtain ⟨rfl : ok = true, hwin⟩ := hz.1
        obtain ⟨hunl, hacc⟩ :=
          bcsJointExec_mem_good_properties iop encSym hdec defaultSym σ P hsupp hz.2
        have hmem_rhs :
            ((((x, prf), s₁), (chals, s₂), (true, s₃)) :
              ((Stmt × BCSProof r Sym) × (BCSSRState Stmt Sym Chal d × Bool)) ×
                ((Fin r → Chal) × (BCSSRState Stmt Sym Chal d × Bool)) ×
                (Bool × (BCSSRState Stmt Sym Chal d × Bool))) ∈
              {z |
                let x := z.1.1.1
                let tr := SRIOPTranscript.mk
                  (bcsExtractOracles decSym defaultSym z.1.2.1.1.1 d z.1.1.2.roots) z.2.1.1
                SRTranscriptUnlocked z.2.2.2.1.2 x tr ∧
                  iopVerify iop x tr.chals tr.oracles = true ∧ P_win x tr} :=
          ⟨hunl, hacc, hwin⟩
        rw [Set.indicator_of_mem hmem_rhs]
      · have h0 : jf z = 0 := (PMF.apply_eq_zero_iff jf z).mpr hsupp
        simp only [Set.indicator_apply, h0, ite_self]
        exact bot_le
    · rw [Set.indicator_of_notMem hz]
      exact bot_le
  have hsr_bound :
      jc.toOuterMeasure {z |
        let x := z.1.1.1
        let tr := SRIOPTranscript.mk
          (bcsExtractOracles decSym defaultSym z.1.2.1.1.1 d z.1.1.2.roots) z.2.1.1
        SRTranscriptUnlocked z.2.2.2.1.2 x tr ∧
          iopVerify iop x tr.chals tr.oracles = true ∧ P_win x tr} ≤ ε := by
    have hsriop := sriopPred_probOracleComp_le
      (bcsToSRProver iop encSym decSym defaultSym σ P)
      (isQueryBounded_bcsToSRProver iop encSym decSym defaultSym σ hFS)
      (fun unlocked x tr =>
        SRTranscriptUnlocked unlocked x tr ∧ iopVerify iop x tr.chals tr.oracles = true ∧
          P_win x tr)
      hsr
    refine le_trans (le_of_eq ?_) hsriop
    rw [← map_bcsJointExec_coupled iop encSym decSym defaultSym σ P, PMF.toOuterMeasure_map_apply]
    rfl
  have hbad_bound : jf.toOuterMeasure {z | FlagBad z.2.2.2} ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
    have hmap : jf.map (fun z => ((), z.2.2.2)) =
        ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ)
          (bcsExecROM iop encSym P)).run ((([], []), []), false)).map
          (fun (_, s₃) => ((), s₃)) := by
      rw [← bcsJointExec_map_execROM iop encSym P _, PMF.map_comp]
      rfl
    have hproj_bad : jf.toOuterMeasure {z | FlagBad z.2.2.2} =
        ((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ)
          (bcsExecROM iop encSym P)).run ((([], []), []), false)).toOuterMeasure
          {out | FlagBad out.2} := by
      have h1 := congrArg (PMF.toOuterMeasure · {x : Unit × (BCSSRState Stmt Sym Chal d × Bool) |
        FlagBad x.2}) hmap
      simpa only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq] using h1
    rw [hproj_bad]
    exact toOuterMeasure_run_bcsSRMemHandler_bad_le decSym defaultSym σ hMT
      (isCostBounded_bcsFSCost_bcsExecROM iop encSym hFS)
  exact (hsplit.trans (add_le_add (hgood_eq.trans hsr_bound) hbad_bound)).trans_eq (by ring)

/-- **Adaptive BCS ROM soundness from state-restoration soundness** ([BenSassonChiesaSpooner2016];
[ChiesaYogev2024], Theorem 25.2.1, Lemma 25.2.2, and Construction 25.2.3, printed pp. 278–280 /
PDF pp. 294–296): in the unsalted (`s_MT = s_FS = 0`) two-channel transcript-chained ROM (Remark
25.1.3) for fixed-depth `2 ^ d` Merkle trees with symbol codec `Function.LeftInverse decSym encSym`,
if `iop` has state-restoration soundness error `ε_sr` for `lang`, then any adaptive query-bounded
prover `P` making at most `t_FS` Fiat–Shamir queries such that `bcsSoundnessProg iop encSym lang P`
makes at most `Q_MT` Merkle hash queries convinces `bcsVerifyROM` on an adaptively chosen false
statement `x ∉ lang` with probability at most
`ε_sr (t_FS + r) + (t_FS + r) * ((t_FS + r) * (1 / Fintype.card Chal)) +`
`Q_MT * ((3 * Q_MT + r * (t_FS + r)) * (1 / 2 ^ σ))` (explicit additive ROM loss;
information-theoretic query-bounded model without salts or runtime certificates). -/
theorem bcsROMSoundness_of_stateRestoration
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {ε_sr : ℕ → ℝ≥0∞} (hsr : IOPStateRestorationSoundness iop lang ε_sr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (bcsSoundnessProg iop encSym lang P) Q_MT) :
    bcsSoundnessGame iop encSym lang P σ true ≤
      ε_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  classical
  have hmap_prog : bcsSoundnessProg iop encSym lang P =
      (fun ((x, _), ok) => decide (x ∉ lang) && ok) <$> bcsExecROM iop encSym P := by
    unfold bcsSoundnessProg bcsExecROM
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  have hMT_exec : IsCostBounded bcsMTCost (bcsExecROM iop encSym P) Q_MT :=
    (isCostBounded_map_iff (fun ((x, _), ok) => decide (x ∉ lang) && ok)
      (bcsExecROM iop encSym P) Q_MT).mp (hmap_prog ▸ hMT)
  have hgame : bcsSoundnessGame iop encSym lang P σ true =
      (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).toOuterMeasure
        {(((x, _), _), (_, _), (ok, _)) | ok = true ∧ x ∉ lang} := by
    rw [bcsSoundnessGame_eq_run_bcsMemoize, ← PMF.toOuterMeasure_apply_singleton, hmap_prog,
      OracleComp.run_interpret_map, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply,
      ← run_interpret_bcsSRMemHandler_map_proj (r := r) (d := d) decSym defaultSym σ
        (bcsExecROM iop encSym P) ([], []) [] false,
      ← bcsJointExec_map_execROM iop encSym P _, PMF.map_comp, PMF.toOuterMeasure_map_apply]
    congr 1
    apply Set.ext
    rintro ⟨⟨⟨x, prf⟩, s₁⟩, ⟨chals, s₂⟩, ⟨ok, s₃⟩⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map, id_eq,
      Set.mem_singleton_iff, Bool.and_eq_true, decide_eq_true_eq]
    tauto
  rw [hgame]
  refine (bcsJointExec_pred_le iop hdec defaultSym σ hFS hMT_exec (fun x _ => x ∉ lang)
    fun Q hQ => ?_)
  have hsr' := hsr (t_FS + r) Q hQ
  simp only [sriopSoundnessGame, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply] at hsr'
  refine le_trans (le_of_eq ?_) hsr'
  congr 1
  apply Set.ext
  rintro ⟨⟨x, tr⟩, unlocked⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, decide_eq_true_eq]
  tauto

/-- **Adaptive BCS ROM soundness from state-restoration soundness (separate prover/verifier
Merkle budgets on `P.support`)** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Theorem 25.2.1,
Lemma 25.2.2, and Construction 25.2.3, printed pp. 278–280 / PDF pp. 294–296): unsalted
(`s_MT = s_FS = 0`) two-channel ROM corollary of `bcsROMSoundness_of_stateRestoration` when `P`
makes at most `t_MT` Merkle hash queries and `t_FS` Fiat–Shamir queries, and
`bcsVerifyROM iop encSym x prf` makes at most `q_V` Merkle hash queries for outputs `(x, prf) ∈
P.support`, bounding acceptance on an adaptively chosen false statement by
`ε_sr (t_FS + r) + (t_FS + r) * ((t_FS + r) * (1 / Fintype.card Chal)) +`
`(t_MT + q_V) * ((3 * (t_MT + q_V) + r * (t_FS + r)) * (1 / 2 ^ σ))`. -/
theorem bcsROMSoundness_of_stateRestoration_of_prover_verifier
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {ε_sr : ℕ → ℝ≥0∞} (hsr : IOPStateRestorationSoundness iop lang ε_sr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) q_V) :
    bcsSoundnessGame iop encSym lang P σ true ≤
      ε_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_of_stateRestoration hsr hdec defaultSym σ hFS
    (isCostBounded_bcsMTCost_bcsSoundnessProg iop encSym lang hMT hV)

/-- **Adaptive straight-line BCS ROM knowledge soundness from state-restoration knowledge
soundness** ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Theorem 26.1.1, Lemma 26.1.2, and
Construction 26.1.3, printed pp. 288–290 / PDF pp. 304–306): in the unsalted (`s_MT = s_FS = 0`)
two-channel transcript-chained ROM (Remark 25.1.3) for fixed-depth `2 ^ d` Merkle trees with
`Function.LeftInverse decSym encSym`, if `iop` has straight-line state-restoration knowledge
soundness error `κ_sr` for `rel` with deterministic transcript-only extractor `iopExtract`, then
for any adaptive query-bounded prover `P` making at most `t_FS` Fiat–Shamir queries such that
`bcsExecROM iop encSym P` makes at most `Q_MT` Merkle hash queries, `bcsKnowledgeSoundnessGame`
(which extracts a candidate witness from `P`'s own pre-verifier Merkle trace `tr_P` with zero
rewinding) accepts on an adaptively chosen `(x, prf)` while failing `rel` with probability at most
`κ_sr (t_FS + r) + (t_FS + r) * ((t_FS + r) * (1 / Fintype.card Chal)) +`
`Q_MT * ((3 * Q_MT + r * (t_FS + r)) * (1 / 2 ^ σ))` (straight-line branch only, without rewinding
state-restoration KS, privacy salts, or runtime certificates). -/
theorem bcsROMKnowledgeSoundness_of_stateRestoration
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {κ_sr : ℕ → ℝ≥0∞} (hks : IOPStateRestorationKnowledgeSoundness iop rel iopExtract κ_sr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (bcsExecROM iop encSym P) Q_MT) :
    bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ true ≤
      κ_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  classical
  have hgame : bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ true =
      (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).toOuterMeasure
        {(((x, prf), s₁), (_, _), (ok, _)) |
          ok = true ∧
            ¬ rel x (iopExtract x (bcsExtractOracles decSym defaultSym s₁.1.1.1 d prf.roots))} := by
    have hks_bind :
        bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ =
          ((OracleComp.interpret (bcsMemoize σ) P).run ([], [])).bind
            fun ((x, prf), (tr_P, tr_FS)) =>
              let w := bcsExtractWitness iopExtract decSym defaultSym tr_P x prf.roots
              ((OracleComp.interpret (bcsMemoize σ) (bcsVerifyROM iop encSym x prf)).run
                (tr_P, tr_FS)).map fun (ok, _) => ok && decide (¬ rel x w) := by
      simp only [bcsKnowledgeSoundnessGame, StateT.run'_eq, StateT.run_bind, StateT.run_get,
        StateT.run_pure, pmf_norm, PMF.monad_map_eq_map, PMF.map]
    rw [hks_bind,
      ← run_interpret_bcsSRMemHandler_map_proj (r := r) (d := d) decSym defaultSym σ P ([], []) []
        false,
      PMF.bind_map, ← PMF.toOuterMeasure_apply_singleton]
    dsimp only [Function.comp_def, Prod.map, id_eq]
    have hbind :
        (((OracleComp.interpret (bcsSRMemHandler r d decSym defaultSym σ) P).run
            ((([], []), []), false)).bind fun ((x, prf), s₁) =>
          let w := bcsExtractWitness iopExtract decSym defaultSym s₁.1.1.1 x prf.roots
          ((OracleComp.interpret (bcsMemoize σ) (bcsVerifyROM iop encSym x prf)).run
            s₁.1.1).map fun (ok, _) => ok && decide (¬ rel x w)) =
        (bcsJointExec iop encSym P (bcsSRMemHandler r d decSym defaultSym σ)).map
          fun (((x, prf), s₁), (_, _), (ok, _)) =>
            ok && decide (¬ rel x
              (bcsExtractWitness iopExtract decSym defaultSym s₁.1.1.1 x prf.roots)) := by
      rw [bcsJointExec]
      simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.pure_map]
      refine congrArg (PMF.bind _) (funext fun ((x, prf), s₁) => ?_)
      rw [← run_interpret_bcsSRMemHandler_map_proj (r := r) (d := d) decSym defaultSym σ
        (bcsVerifyROM iop encSym x prf) s₁.1.1 s₁.1.2 s₁.2, bcsVerifyROM,
        OracleComp.run_interpret_bind, PMF.map_comp]
      simp only [Probability.PMF.monad_bind_eq_bind, PMF.map_bind, Function.comp_def]
      rfl
    rw [hbind, PMF.toOuterMeasure_map_apply]
    congr 1
    apply Set.ext
    rintro ⟨⟨⟨x, prf⟩, s₁⟩, ⟨chals, s₂⟩, ⟨ok, s₃⟩⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, bcsExtractWitness,
      Bool.and_eq_true]
    exact and_congr_right fun _ => decide_eq_true_eq.to_iff
  rw [hgame]
  refine (bcsJointExec_pred_le iop hdec defaultSym σ hFS hMT
    (fun x tr => ¬ rel x (iopExtract x tr.oracles)) fun Q hQ => ?_)
  have hks' := hks (t_FS + r) Q hQ
  simp only [sriopKnowledgeGame, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply] at hks'
  refine le_trans (le_of_eq ?_) hks'
  congr 1
  apply Set.ext
  rintro ⟨⟨x, tr⟩, unlocked⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, decide_eq_true_eq]

/-- **Adaptive straight-line BCS ROM knowledge soundness from state-restoration knowledge soundness
(separate prover/verifier Merkle budgets on `P.support`)** ([BenSassonChiesaSpooner2016];
[ChiesaYogev2024], Theorem 26.1.1, Lemma 26.1.2, and Construction 26.1.3, printed pp. 288–290 / PDF
pp. 304–306): unsalted (`s_MT = s_FS = 0`) two-channel straight-line corollary of
`bcsROMKnowledgeSoundness_of_stateRestoration` when `P` makes at most `t_MT` Merkle hash queries and
`t_FS` Fiat–Shamir queries, and `bcsVerifyROM iop encSym x prf` makes at most `q_V` Merkle hash
queries for outputs `(x, prf) ∈ P.support`, bounding extraction failure on an accepted proof by
`κ_sr (t_FS + r) + (t_FS + r) * ((t_FS + r) * (1 / Fintype.card Chal)) +`
`(t_MT + q_V) * ((3 * (t_MT + q_V) + r * (t_FS + r)) * (1 / 2 ^ σ))`. -/
theorem bcsROMKnowledgeSoundness_of_stateRestoration_of_prover_verifier
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {κ_sr : ℕ → ℝ≥0∞} (hks : IOPStateRestorationKnowledgeSoundness iop rel iopExtract κ_sr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) q_V) :
    bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ true ≤
      κ_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMKnowledgeSoundness_of_stateRestoration hks hdec defaultSym σ hFS
    (isCostBounded_bcsMTCost_bcsExecROM iop encSym hMT hV)

end BCSToStateRestoration

end Cslib.Crypto.Protocols.BCS
