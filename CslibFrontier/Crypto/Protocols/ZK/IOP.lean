/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration.Basic
public import CslibFrontier.Crypto.Protocols.Ligero.IOP
public import CslibFrontier.Crypto.Protocols.SpartanSumcheck
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventCalculus

/-!
# Canonical Interactive Oracle Proofs (`IOP`)

Canonical Interactive Oracle Proof (`IOP`) hub with explicit per-round and total oracle query
accounting (`roundQueryCount`, `queryComplexity`, `HasRoundQueryBound`, `HasQueryBound`),
round-by-round soundness (`RoundByRoundSoundness`), and state-restoration soundness
(`StateRestorationSoundness`) in `ℝ≥0` via `Cslib.Crypto.Game.succProbability`
([BenSassonChiesaSpooner2016]; [ChiesaYogev2024]). All `ℝ≥0∞` conversions stay internal.

## Main definitions & results

* `OracleQuery`, `IOP`, `IOPCheatingProver`, `IOP.roundQueryCount`, `IOP.queryComplexity`,
  `IOP.HasRoundQueryBound`, `IOP.HasQueryBound`, `IOP.sum_roundQueryCount_eq_queryComplexity`,
  `IOP.HasRoundQueryBound.hasQueryBound`, `IOP.HasQueryBound.hasRoundQueryBound`.
* `IOP.Completeness`, `IOP.PerfectCompleteness`, `IOP.Soundness`, `IOP.RoundByRoundSoundness`,
  `IOP.StateRestorationSoundness`, `IOP.stateRestorationSoundness_of_roundByRound`.
* `PublicCoinIOP.toZKIOP`, `IOP.toPublicCoinIOP`, `PublicCoinIOP.toZKIOP_complete`,
  `PublicCoinIOP.toZKIOP_roundByRoundSoundness`; `ligeroZKIOP`, `ligeroIOP_roundQueryBound`,
  `ligeroIOP_queryComplexity`, `ligeroIOP_hasQueryBound`, `ligeroZKIOP_complete`;
  `spartanAcceptanceGame`, `spartanSoundness_nnreal_le`.
* `challengeMatchIOP`, `challengeMatchIOP_complete`, `challengeMatchIOP_rbr`,
  `challengeMatchIOP_soundness`, `zeroQueryIOP_soundness_advantage_one`.

## References

* [BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Chapters 23 and 31;
  [AmesHazayIshaiVenkitasubramaniam2017]; [Setty2020].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ZK

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.BCS Cslib.Probability
open scoped NNReal ENNReal BigOperators

/-! ### Core IOP structures and query accounting -/

/-- A single verifier oracle query targeting position `index` of round `round`. -/
@[ext] structure OracleQuery (r : ℕ) (Idx : Type) where
  /-- Round index of the queried prover oracle. -/
  round : Fin r
  /-- Position queried within that round's oracle table. -/
  index : Idx

/-- Canonical `r`-round public-coin Interactive Oracle Proof (`IOP`) with statement type `Stmt`,
witness type `Wit`, oracle index type `Idx`, oracle alphabet `Sym`, and challenge type `Chal`. -/
structure IOP (r : ℕ) (Stmt Wit Idx Sym Chal : Type) where
  /-- Honest prover's round-`j` oracle table given statement, witness, and prior challenges. -/
  proveRound : (j : Fin r) → Stmt → Wit → (Fin j.val → Chal) → (Idx → Sym)
  /-- Verifier's query list determined by the statement and all `r` challenges. -/
  queries : Stmt → (Fin r → Chal) → List (OracleQuery r Idx)
  /-- Verifier's decision predicate given statement, challenges, and queried symbols. -/
  decide : Stmt → (Fin r → Chal) → List Sym → Bool

/-- A causal cheating prover against an `r`-round `IOP`: round `j`'s oracle depends only on the
statement and the first `j` challenges. -/
structure IOPCheatingProver (r : ℕ) (Stmt Idx Sym Chal : Type) where
  /-- Cheating prover's round-`j` oracle table from statement and challenge prefix. -/
  proveRound : (j : Fin r) → Stmt → (Fin j.val → Chal) → (Idx → Sym)

namespace IOP

variable {r : ℕ} {Stmt Wit Idx Sym Chal : Type} (iop : IOP r Stmt Wit Idx Sym Chal)

/-- Oracle tables produced by the honest IOP prover on `(x, w, chals)`. -/
def honestOracles (x : Stmt) (w : Wit) (chals : Fin r → Chal) : Fin r → (Idx → Sym) :=
  fun j => iop.proveRound j x w (BCS.prefixChallenges chals j)
/-- Oracle symbols read by the verifier's query schedule `iop.queries x chals`. -/
def answers (x : Stmt) (chals : Fin r → Chal) (oracles : Fin r → (Idx → Sym)) : List Sym :=
  (iop.queries x chals).map fun q => oracles q.round q.index
/-- Evaluate the IOP verifier on statement `x`, challenges `chals`, and oracle tables `oracles`. -/
def verify (x : Stmt) (chals : Fin r → Chal) (oracles : Fin r → (Idx → Sym)) : Bool :=
  iop.decide x chals (iop.answers x chals oracles)
/-- Verifier queries directed specifically to round `j`. -/
def roundQueries (x : Stmt) (chals : Fin r → Chal) (j : Fin r) : List (OracleQuery r Idx) :=
  (iop.queries x chals).filter fun q => q.round == j
/-- Number of oracle queries directed to round `j` on `(x, chals)`. -/
def roundQueryCount (x : Stmt) (chals : Fin r → Chal) (j : Fin r) : ℕ :=
  (iop.roundQueries x chals j).length
/-- Total oracle query complexity on `(x, chals)` (number of verifier oracle queries). -/
def queryComplexity (x : Stmt) (chals : Fin r → Chal) : ℕ := (iop.queries x chals).length

/-- Defining equation for `roundQueryCount`. -/
@[scoped grind =]
theorem roundQueryCount_eq (x : Stmt) (chals : Fin r → Chal) (j : Fin r) :
    iop.roundQueryCount x chals j =
      ((iop.queries x chals).filter fun q => q.round == j).length := rfl
/-- Defining equation for `queryComplexity`. -/
@[scoped grind =]
theorem queryComplexity_eq (x : Stmt) (chals : Fin r → Chal) :
    iop.queryComplexity x chals = (iop.queries x chals).length := rfl
/-- Per-round query count never exceeds total query complexity. -/
theorem roundQueryCount_le_queryComplexity (x : Stmt) (chals : Fin r → Chal) (j : Fin r) :
    iop.roundQueryCount x chals j ≤ iop.queryComplexity x chals := List.length_filter_le _ _

scoped grind_pattern roundQueryCount_le_queryComplexity => iop.roundQueryCount x chals j

/-- Summing per-round query counts across all `r` rounds equals the exact total query complexity. -/
theorem sum_roundQueryCount_eq_queryComplexity (x : Stmt) (chals : Fin r → Chal) :
    ∑ j : Fin r, iop.roundQueryCount x chals j = iop.queryComplexity x chals := by
  simp only [roundQueryCount_eq, queryComplexity_eq]
  induction iop.queries x chals with
  | nil => simp only [List.filter_nil, List.length_nil, Finset.sum_const_zero]
  | cons q qs ih =>
    simp only [List.filter_cons, List.length_cons]
    have hsplit : ∀ j : Fin r,
        (if (q.round == j) = true then q :: qs.filter (fun q' => q'.round == j)
          else qs.filter (fun q' => q'.round == j)).length =
        (if q.round = j then 1 else 0) + (qs.filter (fun q' => q'.round == j)).length := by
      intro j
      by_cases h : q.round = j
      · simp only [h, beq_self_eq_true, ↓reduceIte, List.length_cons, Nat.add_comm]
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, h, Nat.zero_add]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Nat.add_comm]

/-- Per-round query complexity bound `b : Fin r → ℕ`. -/
def HasRoundQueryBound (b : Fin r → ℕ) : Prop := ∀ x chals j, iop.roundQueryCount x chals j ≤ b j

/-- Uniform total query complexity bound `q : ℕ` across all statements and challenges. -/
def HasQueryBound (q : ℕ) : Prop := ∀ x chals, iop.queryComplexity x chals ≤ q

/-- A per-round query bound `b` implies a total query bound `∑ j, b j`. -/
theorem HasRoundQueryBound.hasQueryBound {iop : IOP r Stmt Wit Idx Sym Chal}
    {b : Fin r → ℕ} (hb : iop.HasRoundQueryBound b) :
    iop.HasQueryBound (∑ j : Fin r, b j) := by
  intro x chals
  rw [← iop.sum_roundQueryCount_eq_queryComplexity x chals]
  exact Finset.sum_le_sum fun j _ => hb x chals j

/-- A total query bound `q` implies the uniform per-round query bound `fun _ => q`. -/
theorem HasQueryBound.hasRoundQueryBound {iop : IOP r Stmt Wit Idx Sym Chal}
    {q : ℕ} (hq : iop.HasQueryBound q) :
    iop.HasRoundQueryBound (fun _ => q) :=
  fun x chals j => (iop.roundQueryCount_le_queryComplexity x chals j).trans (hq x chals)

/-! ### Completeness, soundness, round-by-round soundness, and state-restoration soundness -/

/-- Honest execution game under uniform challenges `Fin r → Chal`. -/
noncomputable def honestGame [Fintype Chal] [Nonempty Chal] (x : Stmt) (w : Wit) : Game :=
  (PMF.uniformOfFintype (Fin r → Chal)).map fun chals =>
    iop.verify x chals (iop.honestOracles x w chals)

/-- Perfect completeness for relation `R`: the verifier accepts the honest prover on every valid
`(x, w)` and every challenge vector. -/
def PerfectCompleteness (R : Stmt → Wit → Prop) : Prop :=
  ∀ x w, R x w → ∀ chals : Fin r → Chal, iop.verify x chals (iop.honestOracles x w chals) = true

/-- Completeness with error at most `δ : ℝ≥0`. -/
def Completeness [Fintype Chal] [Nonempty Chal] (R : Stmt → Wit → Prop) (δ : ℝ≥0) : Prop :=
  ∀ x w, R x w → Game.advantage (iop.honestGame x w) (PMF.pure true) ≤ δ

/-- Perfect completeness implies completeness with error `0`. -/
theorem PerfectCompleteness.completeness [Fintype Chal] [Nonempty Chal]
    {iop : IOP r Stmt Wit Idx Sym Chal} {R : Stmt → Wit → Prop}
    (h : iop.PerfectCompleteness R) : iop.Completeness R 0 := by
  intro x w hR
  have hgame : iop.honestGame x w = PMF.pure true := by
    simp only [honestGame, h x w hR, PMF.map, Function.comp_def, PMF.bind_const]
  rw [hgame, Game.advantage_self]
/-- Soundness game against a causal cheating IOP prover `P` on statement `x`. -/
noncomputable def soundnessGame [Fintype Chal] [Nonempty Chal]
    (P : IOPCheatingProver r Stmt Idx Sym Chal) (x : Stmt) : Game :=
  (PMF.uniformOfFintype (Fin r → Chal)).map fun chals =>
    iop.verify x chals (fun j => P.proveRound j x (BCS.prefixChallenges chals j))
/-- Standard interactive soundness with error at most `ε : ℝ≥0`. -/
def Soundness [Fintype Chal] [Nonempty Chal] (R : Stmt → Wit → Prop) (ε : ℝ≥0) : Prop :=
  ∀ (P : IOPCheatingProver r Stmt Idx Sym Chal) (x : Stmt),
    (¬ ∃ w, R x w) → Game.succProbability (iop.soundnessGame P x) ≤ ε
open Classical in
/-- Single-round escape game for round-by-round soundness: draws `c ← Chal` and accepts iff `c`
violates `goodStep x pref π c`. -/
noncomputable def rbrEscapeGame [Fintype Chal] [Nonempty Chal]
    (goodStep : Stmt → List ((Idx → Sym) × Chal) → (Idx → Sym) → Chal → Prop)
    (x : Stmt) (pref : List ((Idx → Sym) × Chal)) (π : Idx → Sym) : Game :=
  (PMF.uniformOfFintype Chal).map fun c => Decidable.decide (¬ goodStep x pref π c)
/-- **Round-by-round soundness** with per-round escape error `ε_rbr : ℝ≥0` ([ChiesaYogev2024],
Chapter 31). -/
structure RoundByRoundSoundness [Fintype Chal] [Nonempty Chal]
    (lang : Set Stmt) (doomed : Stmt → List ((Idx → Sym) × Chal) → Prop)
    (goodStep : Stmt → List ((Idx → Sym) × Chal) → (Idx → Sym) → Chal → Prop)
    (ε_rbr : ℝ≥0) : Prop where
  /-- Every false statement starts doomed on the empty transcript prefix. -/
  init_doomed : ∀ x ∉ lang, doomed x []
  /-- Every non-escaping challenge preserves the doomed invariant. -/
  step_doomed : ∀ x pref π c, doomed x pref → goodStep x pref π c → doomed x (pref ++ [(π, c)])
  /-- Every doomed full transcript is rejected by the verifier. -/
  reject_of_doomed : ∀ x (oracles : Fin r → (Idx → Sym)) (chals : Fin r → Chal),
    doomed x (List.ofFn fun j : Fin r => (oracles j, chals j)) →
      iop.verify x chals oracles = false
  /-- Per-round escape probability in `ℝ≥0` is at most `ε_rbr`. -/
  escape_le : ∀ x ∉ lang, ∀ pref π, doomed x pref →
    Game.succProbability (rbrEscapeGame goodStep x pref π) ≤ ε_rbr
/-- Convert a depth-`d` `ZK.IOP` into a `BCS.PublicCoinIOP`. -/
def toPublicCoinIOP {d : ℕ} (iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal) :
    BCS.PublicCoinIOP r d Stmt Wit Sym Chal where
  proveRound := iop.proveRound
  queries x chals := (iop.queries x chals).map fun q => (q.round, q.index)
  decide := iop.decide
/-- State-restoration soundness game for a depth-`d` `ZK.IOP`. -/
noncomputable def srSoundnessGame {d : ℕ} [Fintype Chal] [Nonempty Chal]
    (iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal) (lang : Set Stmt)
    (P_SR : OracleComp (BCS.SRIOPSpec r d Stmt Sym Chal)
      (Stmt × BCS.SRIOPTranscript r d Sym Chal)) : Game :=
  BCS.sriopSoundnessGame iop.toPublicCoinIOP lang P_SR
/-- **State-restoration soundness** with query-indexed error `κ_sr : ℕ → ℝ≥0` ([ChiesaYogev2024],
Chapter 23). -/
def StateRestorationSoundness {d : ℕ} [Fintype Chal] [Nonempty Chal]
    (iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal) (lang : Set Stmt) (κ_sr : ℕ → ℝ≥0) : Prop :=
  ∀ (b : ℕ) (P_SR : OracleComp (BCS.SRIOPSpec r d Stmt Sym Chal)
      (Stmt × BCS.SRIOPTranscript r d Sym Chal)),
    P_SR.IsQueryBounded b → Game.succProbability (iop.srSoundnessGame lang P_SR) ≤ κ_sr b

/-- **Round-by-round soundness implies state-restoration soundness in `ℝ≥0`** ([ChiesaYogev2024],
Theorem 31.2.1): any depth-`d` `ZK.IOP` satisfying the four `RoundByRoundSoundness` conditions
with per-round error `ε_rbr : ℝ≥0` satisfies `StateRestorationSoundness` with error `b * ε_rbr`. -/
theorem stateRestorationSoundness_of_roundByRound {d : ℕ} [Fintype Chal] [Nonempty Chal]
    {iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (BCS.OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (BCS.OracleTable d Sym × Chal) → BCS.OracleTable d Sym → Chal → Prop}
    {ε_rbr : ℝ≥0}
    (hinit : ∀ x ∉ lang, doomed x [])
    (hstep : ∀ x pref π c, doomed x pref → goodStep x pref π c → doomed x (pref ++ [(π, c)]))
    (hreject : ∀ x (oracles : Fin r → BCS.OracleTable d Sym) (chals : Fin r → Chal),
      doomed x (List.ofFn fun j : Fin r => (oracles j, chals j)) →
        iop.verify x chals oracles = false)
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      Game.succProbability (rbrEscapeGame goodStep x pref π) ≤ ε_rbr) :
    iop.StateRestorationSoundness lang (fun b => (b : ℝ≥0) * ε_rbr) := by
  classical
  have hrbr : BCS.IOPRoundByRoundSoundness iop.toPublicCoinIOP lang doomed goodStep :=
    { init_doomed := hinit
      step_doomed := hstep
      reject_of_doomed := fun x oracles chals hd => by
        simpa only [verify, answers, toPublicCoinIOP, BCS.iopVerify, BCS.iopAnswers,
          List.map_map, Function.comp_def] using hreject x oracles chals hd }
  have hescape' : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ (ε_rbr : ℝ≥0∞) := by
    intro x hx pref π hd
    rw [← Probability.PMF.map_decide_apply_true, ← rbrEscapeGame,
      ← ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    exact ENNReal.coe_le_coe.mpr (hescape x hx pref π hd)
  have hsr := BCS.stateRestorationSoundness_of_roundByRound hrbr hescape'
  intro b P_SR hb
  refine ENNReal.coe_le_coe.mp ?_
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  simpa only [srSoundnessGame, ENNReal.coe_mul, ENNReal.coe_natCast] using hsr b P_SR hb

end IOP

end Cslib.Crypto.Protocols.ZK

/-! ### Connection hooks to `BCS.PublicCoinIOP` -/

namespace Cslib.Crypto.Protocols.BCS

open Cslib.Crypto Cslib.Crypto.Protocols.ZK Cslib.Probability
open scoped NNReal

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Lift a `BCS.PublicCoinIOP` into a canonical `ZK.IOP` over oracle domain `Fin (2 ^ d)`. -/
def PublicCoinIOP.toZKIOP (iop : PublicCoinIOP r d Stmt Wit Sym Chal) :
    ZK.IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal where
  proveRound := iop.proveRound
  queries x chals := (iop.queries x chals).map fun (j, idx) => ⟨j, idx⟩
  decide := iop.decide

/-- Converting `PublicCoinIOP → ZK.IOP → PublicCoinIOP` is the identity. -/
@[simp, scoped grind =]
theorem PublicCoinIOP.toPublicCoinIOP_toZKIOP (iop : PublicCoinIOP r d Stmt Wit Sym Chal) :
    iop.toZKIOP.toPublicCoinIOP = iop := by
  cases iop
  simp only [PublicCoinIOP.toZKIOP, ZK.IOP.toPublicCoinIOP, List.map_map]
  congr
  exact funext fun _ => funext fun _ => List.map_id'' (fun _ => rfl) _

/-- Converting `ZK.IOP → PublicCoinIOP → ZK.IOP` is the identity. -/
@[simp, scoped grind =]
theorem toZKIOP_toPublicCoinIOP (iop : ZK.IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal) :
    iop.toPublicCoinIOP.toZKIOP = iop := by
  cases iop
  simp only [PublicCoinIOP.toZKIOP, ZK.IOP.toPublicCoinIOP, List.map_map]
  congr
  exact funext fun _ => funext fun _ => List.map_id'' (fun _ => rfl) _

/-- `toZKIOP` preserves verifier decisions identically. -/
@[simp, scoped grind =]
theorem PublicCoinIOP.toZKIOP_verify (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (x : Stmt) (chals : Fin r → Chal) (oracles : Fin r → OracleTable d Sym) :
    iop.toZKIOP.verify x chals oracles = iopVerify iop x chals oracles := by
  simp only [ZK.IOP.verify, ZK.IOP.answers, PublicCoinIOP.toZKIOP, iopVerify, iopAnswers,
    List.map_map, Function.comp_def]

/-- `toZKIOP` preserves honest prover oracles identically. -/
@[simp, scoped grind =]
theorem PublicCoinIOP.toZKIOP_honestOracles (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (x : Stmt) (w : Wit) (chals : Fin r → Chal) :
    iop.toZKIOP.honestOracles x w chals = iopProverOracles iop x w chals := rfl

/-- `BCS.IOPCompleteness` lifts to `ZK.IOP.PerfectCompleteness`. -/
theorem PublicCoinIOP.toZKIOP_complete {iop : PublicCoinIOP r d Stmt Wit Sym Chal}
    {rel : Stmt → Wit → Prop} (hcomp : IOPCompleteness iop rel) :
    iop.toZKIOP.PerfectCompleteness rel := fun x w hrel chals => by
  rw [PublicCoinIOP.toZKIOP_verify, PublicCoinIOP.toZKIOP_honestOracles]
  exact hcomp x w hrel chals

/-- `BCS.IOPRoundByRoundSoundness` with `ℝ≥0` escape bound lifts to
`ZK.IOP.RoundByRoundSoundness`. -/
theorem PublicCoinIOP.toZKIOP_roundByRoundSoundness [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep) {ε_rbr : ℝ≥0}
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      Game.succProbability (ZK.IOP.rbrEscapeGame goodStep x pref π) ≤ ε_rbr) :
    iop.toZKIOP.RoundByRoundSoundness lang doomed goodStep ε_rbr where
  init_doomed := hrbr.init_doomed
  step_doomed := hrbr.step_doomed
  reject_of_doomed x oracles chals hd := by
    rw [PublicCoinIOP.toZKIOP_verify]
    exact hrbr.reject_of_doomed x oracles chals hd
  escape_le := hescape

end Cslib.Crypto.Protocols.BCS

/-! ### Ligero and SpartanSumcheck connection hooks -/

namespace Cslib.Crypto.Protocols.ZK

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.Ligero
open Cslib.Crypto.Protocols.Spartan Cslib.BitString Cslib.Interactive Cslib.Probability
open scoped NNReal

section LigeroHook

variable {F : Type} [Field F] {m nLin nQuad w n k d rRep t : ℕ}

/-- Instantiate the 2-round masked Ligero IOP as a canonical `ZK.IOP`. -/
noncomputable def ligeroZKIOP (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep) :
    IOP 2 (LigeroFullStmt F m nLin nQuad w n k α) (Fin m → Fin n → F)
      (Fin (2 ^ d)) (LigeroOracleSym F m n rRep) (LigeroChal F m nLin nQuad n rRep t) :=
  (ligeroPublicCoinIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
    (rRep := rRep) (t := t) α hnd masks).toZKIOP

/-- **Ligero IOP exact query complexity**: `ligeroZKIOP` makes exactly `t + 1` oracle queries on
every statement and challenge vector. -/
@[simp, scoped grind =]
theorem ligeroIOP_queryComplexity (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : LigeroFullStmt F m nLin nQuad w n k α)
    (chals : Fin 2 → LigeroChal F m nLin nQuad n rRep t) :
    (ligeroZKIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
      (rRep := rRep) (t := t) α hnd masks).queryComplexity x chals = t + 1 := by
  simp only [IOP.queryComplexity_eq, ligeroZKIOP, PublicCoinIOP.toZKIOP, ligeroPublicCoinIOP,
    List.length_map, List.length_cons, List.length_ofFn]

/-- **Ligero IOP per-round query bound**: `ligeroZKIOP` issues at most `t` queries to Round 0 and
`1` query to Round 1 (`HasRoundQueryBound ![t, 1]`). -/
theorem ligeroIOP_roundQueryBound (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep) :
    (ligeroZKIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
      (rRep := rRep) (t := t) α hnd masks).HasRoundQueryBound ![t, 1] := by
  intro x chals j
  have hj : j = 0 ∨ j = 1 := by
    rcases j with ⟨_ | _ | _, h⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  rcases hj with rfl | rfl
  · simp only [IOP.roundQueryCount_eq, ligeroZKIOP, PublicCoinIOP.toZKIOP, ligeroPublicCoinIOP,
      List.map_cons, List.map_ofFn, List.filter_cons, Function.comp_def, Matrix.cons_val_zero]
    have h01 : ((1 : Fin 2) == 0) = false := by decide
    have hfilt : (List.ofFn fun q : Fin t => ({ round := (0 : Fin 2), index := ⟨((chals 1).2 q).val,
        lt_of_lt_of_le ((chals 1).2 q).isLt hnd⟩ } : OracleQuery 2 (Fin (2 ^ d)))).filter
        (fun q => q.round == (0 : Fin 2)) = List.ofFn _ :=
      List.filter_eq_self.mpr fun _ hq => by
        rcases List.mem_ofFn.mp hq with ⟨_, rfl⟩
        rfl
    simp only [h01, Bool.false_eq_true, ↓reduceIte, hfilt, List.length_ofFn, le_refl]
  · simp only [IOP.roundQueryCount_eq, ligeroZKIOP, PublicCoinIOP.toZKIOP, ligeroPublicCoinIOP,
      List.map_cons, List.map_ofFn, List.filter_cons, Function.comp_def, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    have h11 : ((1 : Fin 2) == 1) = true := rfl
    have h01 : ¬ ((0 : Fin 2) == 1) = true := by decide
    have hfilt : (List.ofFn fun q : Fin t => ({ round := (0 : Fin 2), index := ⟨((chals 1).2 q).val,
        lt_of_lt_of_le ((chals 1).2 q).isLt hnd⟩ } : OracleQuery 2 (Fin (2 ^ d)))).filter
        (fun q => q.round == (1 : Fin 2)) = [] :=
      List.filter_eq_nil_iff.mpr fun _ hq => by
        rcases List.mem_ofFn.mp hq with ⟨_, rfl⟩
        exact h01
    simp only [h11, ↓reduceIte, hfilt, List.length_singleton, le_refl]

/-- **Ligero IOP total query bound** derived from `ligeroIOP_roundQueryBound` via
`HasRoundQueryBound.hasQueryBound`. -/
theorem ligeroIOP_hasQueryBound (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep) :
    (ligeroZKIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
      (rRep := rRep) (t := t) α hnd masks).HasQueryBound (t + 1) := by
  have hb := (ligeroIOP_roundQueryBound (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
    (rRep := rRep) (t := t) α hnd masks).hasQueryBound
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hb

/-- **Ligero IOP perfect completeness** (unblinded default masks) lifted to `ZK.IOP`. -/
theorem ligeroZKIOP_complete (α : Fin n → F) (hnd : n ≤ 2 ^ d) :
    (ligeroZKIOP (m := m) (nLin := nLin) (nQuad := nQuad) (w := w) (k := k)
      (rRep := rRep) (t := t) α hnd (zeroBlinding F n rRep)).PerfectCompleteness ligeroFullRel :=
  PublicCoinIOP.toZKIOP_complete (ligeroPublicCoinIOP_complete α hnd)

end LigeroHook

section SpartanHook

variable {F Rand Commit Proof α : Type} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}

/-- Boolean acceptance game for `Spartan.spartanVerifier` against a plain-model prover strategy. -/
noncomputable def spartanAcceptanceGame
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (cZ : Commit)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSpec F Proof s) α)) : Game :=
  (World.plain.eval ((spartanVerifier PCS inst cZ).execute () P)).map fun res =>
    res.output.isSome

/-- **Spartan IOP soundness bridge in `ℝ≥0`**: against an unsatisfying committed witness `Z`,
every plain-model prover strategy convinces `spartanVerifier` with `Game.succProbability` at most
`(6 * s + 1) / |F|` in `ℝ≥0`. -/
theorem spartanSoundness_nnreal_le
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) (hUnsat : ¬ inst.Sat Z)
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSpec F Proof s) α)) :
    Game.succProbability
        (spartanAcceptanceGame PCS inst (PCS.commit (multilinearExtension Z) rand) P) ≤
      ((6 * s + 1 : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) := by
  have hs := spartanIOP_sound_le PCS hEval hComp hBind inst Z rand hValid hUnsat P
  have hEq : (spartanAcceptanceGame PCS inst (PCS.commit (multilinearExtension Z) rand) P) true =
      (World.plain.eval
        ((spartanVerifier PCS inst (PCS.commit (multilinearExtension Z) rand)).execute
          () P)).toOuterMeasure {r | r.output = some ()} := by
    rw [spartanAcceptanceGame, Probability.PMF.map_apply_eq_toOuterMeasure]
    congr 1
    ext r
    cases hr : r.output with
    | none =>
      simp only [Set.mem_ofPred_eq, hr, Option.isSome_none, Bool.false_eq_true, reduceCtorEq]
    | some u =>
      cases u
      simp only [Set.mem_ofPred_eq, hr, Option.isSome_some]
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, hEq]
  refine hs.trans_eq ?_
  simp only [NNReal.coe_div, NNReal.coe_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]

end SpartanHook

/-! ### Canonical 1-round sound IOP witness and negative attack witness -/

/-- Simple `Bool` relation for IOP witnesses: `true` has witness `()`, `false` has no witness. -/
def iopBitRel (x : Bool) (_ : Unit) : Prop := x = true

/-- Concrete 1-round, 1-query, depth-`0` IOP over an arbitrary challenge space `Chal`: accepts
statement `x : Bool` iff `x = true` or the single committed oracle entry matches `chals 0`. -/
noncomputable def challengeMatchIOP (Chal : Type) [DecidableEq Chal] [Nonempty Chal] :
    IOP 1 Bool Unit (Fin (2 ^ 0)) Chal Chal where
  proveRound _ _ _ _ _ := Classical.choice ‹Nonempty Chal›
  queries _ _ := [⟨0, ⟨0, by decide⟩⟩]
  decide x chals ans := x || Decidable.decide (ans = [chals 0])

/-- `challengeMatchIOP` has perfect completeness for `iopBitRel`. -/
theorem challengeMatchIOP_complete (Chal : Type) [DecidableEq Chal] [Nonempty Chal] :
    (challengeMatchIOP Chal).PerfectCompleteness iopBitRel := by
  intro x _ hx chals
  subst hx
  simp only [IOP.verify, challengeMatchIOP, Bool.true_or]

/-- `challengeMatchIOP` satisfies `RoundByRoundSoundness` with per-round error `1 / |Chal|`
(lifted via `PublicCoinIOP.toZKIOP_roundByRoundSoundness`). -/
theorem challengeMatchIOP_rbr (Chal : Type) [Fintype Chal] [Nonempty Chal] [DecidableEq Chal] :
    (challengeMatchIOP Chal).RoundByRoundSoundness {true}
      (fun x pref => x = false ∧ ∀ p ∈ pref, p.1 ⟨0, by decide⟩ ≠ p.2)
      (fun _ _ π c => π ⟨0, by decide⟩ ≠ c)
      (Fintype.card Chal : ℝ≥0)⁻¹ := by
  have hrbr : BCS.IOPRoundByRoundSoundness (challengeMatchIOP Chal).toPublicCoinIOP {true}
      (fun x pref => x = false ∧ ∀ p ∈ pref, p.1 ⟨0, by decide⟩ ≠ p.2)
      (fun _ _ π c => π ⟨0, by decide⟩ ≠ c) :=
    { init_doomed := fun x hx => ⟨match x with | false => rfl | true => False.elim (hx rfl),
        fun _ h => absurd h List.not_mem_nil⟩
      step_doomed := fun x pref π c hd hgood => ⟨hd.1, fun p hp =>
        (List.mem_append.mp hp).elim (hd.2 p) fun h => List.mem_singleton.mp h ▸ hgood⟩
      reject_of_doomed := fun x oracles chals ⟨hx, hall⟩ => by
        subst hx
        have hne := hall (oracles 0, chals 0) (List.mem_ofFn.mpr ⟨0, rfl⟩)
        simp only [BCS.iopVerify, BCS.iopAnswers, IOP.toPublicCoinIOP, challengeMatchIOP,
          List.map_cons, List.map_nil, Bool.false_or]
        exact decide_eq_false (fun h => hne (List.cons.inj h).1) }
  have h := PublicCoinIOP.toZKIOP_roundByRoundSoundness hrbr (ε_rbr := (Fintype.card Chal : ℝ≥0)⁻¹)
    fun x _ pref π _ => by
      rw [← Game.advantage_pure_false, IOP.rbrEscapeGame, PMF.map]
      refine Game.advantage_bind_uniformOfFintype_of_ne_le (π ⟨0, by decide⟩) _ _ fun c hne => ?_
      simp only [Function.comp_apply, not_not, decide_eq_false hne.symm]
  rwa [toZKIOP_toPublicCoinIOP] at h

/-- `challengeMatchIOP` has interactive soundness error `≤ 1 / |Chal|`. -/
theorem challengeMatchIOP_soundness (Chal : Type) [Fintype Chal] [Nonempty Chal]
    [DecidableEq Chal] :
    (challengeMatchIOP Chal).Soundness iopBitRel (Fintype.card Chal : ℝ≥0)⁻¹ := by
  intro P x hno
  cases x with
  | true => exact False.elim (hno ⟨(), rfl⟩)
  | false =>
    let committed : Chal := P.proveRound 0 false
      (BCS.prefixChallenges (fun _ => Classical.choice ‹Nonempty Chal›) 0) ⟨0, by decide⟩
    have hcomm_eq : ∀ chals : Fin 1 → Chal,
        P.proveRound 0 false (BCS.prefixChallenges chals 0) ⟨0, by decide⟩ = committed :=
      fun chals => congrArg (fun p => P.proveRound 0 false p ⟨0, by decide⟩)
        (funext fun i => i.elim0)
    rw [← Game.advantage_pure_false, IOP.soundnessGame, PMF.map]
    have hcard : Fintype.card (Fin 1 → Chal) = Fintype.card Chal := by
      simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
    rw [← hcard]
    refine Game.advantage_bind_uniformOfFintype_of_ne_le (fun _ : Fin 1 => committed) _ _
      fun chals hne => ?_
    have hne0 : committed ≠ chals 0 := fun heq => hne (funext fun i => by rw [Fin.eq_zero i, heq])
    simp only [Function.comp_apply, IOP.verify, IOP.answers, challengeMatchIOP, List.map_cons,
      List.map_nil, hcomm_eq chals, Bool.false_or]
    rw [decide_eq_false (fun h => hne0 (List.cons.inj h).1)]

/-- Trivial broken IOP whose verifier makes `0` oracle queries and accepts unconditionally. -/
def zeroQueryAlwaysAcceptIOP : IOP 1 Bool Unit (Fin (2 ^ 0)) Bool Bool where
  proveRound _ _ _ _ _ := false
  queries _ _ := []
  decide _ _ _ := true
/-- Trivial cheating prover for 1-round `Bool` IOPs. -/
def dummyIOPCheatingProver : IOPCheatingProver 1 Bool (Fin (2 ^ 0)) Bool Bool where
  proveRound _ _ _ _ := false

/-- **Negative attack witness**: `zeroQueryAlwaysAcceptIOP` has query bound `0` yet breaks
soundness on `false` with exact advantage `1`. -/
theorem zeroQueryIOP_soundness_advantage_one :
    zeroQueryAlwaysAcceptIOP.HasQueryBound 0 ∧ (¬ ∃ w, iopBitRel false w) ∧
      Game.advantage (zeroQueryAlwaysAcceptIOP.soundnessGame dummyIOPCheatingProver false)
        (PMF.pure false) = 1 := by
  refine ⟨fun _ _ => le_rfl, fun ⟨_, h⟩ => Bool.false_ne_true h, ?_⟩
  have hgame : zeroQueryAlwaysAcceptIOP.soundnessGame dummyIOPCheatingProver false =
      PMF.pure true := by
    simp only [IOP.soundnessGame, IOP.verify, zeroQueryAlwaysAcceptIOP, PMF.map,
      Function.comp_def, PMF.bind_const]
  rw [hgame, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

-- Non-vacuity and negative witness: `challengeMatchIOP Bool` satisfies `HasRoundQueryBound 1`,
-- `Completeness 0`, and `StateRestorationSoundness (b / 2)`; `zeroQueryAlwaysAcceptIOP` fails
-- `Soundness ε` for every `ε < 1`.
private example {ε : ℝ≥0} (hε : ε < 1) :
    (∃ w, iopBitRel true w) ∧ (¬ ∃ w, iopBitRel false w) ∧
      (challengeMatchIOP Bool).HasRoundQueryBound (fun _ => 1) ∧
      (challengeMatchIOP Bool).Completeness iopBitRel 0 ∧
      (challengeMatchIOP Bool).StateRestorationSoundness {true}
        (fun b => (b : ℝ≥0) * (Fintype.card Bool : ℝ≥0)⁻¹) ∧
      ¬ zeroQueryAlwaysAcceptIOP.Soundness iopBitRel ε := by
  have hrbr := challengeMatchIOP_rbr Bool
  have hqb : (challengeMatchIOP Bool).HasQueryBound 1 := fun _ _ => le_rfl
  refine ⟨⟨(), rfl⟩, fun ⟨_, h⟩ => Bool.false_ne_true h, hqb.hasRoundQueryBound,
    (challengeMatchIOP_complete Bool).completeness,
    IOP.stateRestorationSoundness_of_roundByRound hrbr.init_doomed hrbr.step_doomed
      hrbr.reject_of_doomed hrbr.escape_le, fun hs => ?_⟩
  obtain ⟨_, hfalse, hadv⟩ := zeroQueryIOP_soundness_advantage_one
  rw [Game.advantage_pure_false] at hadv
  exact not_le_of_gt hε (hadv ▸ hs dummyIOPCheatingProver false hfalse)

end Cslib.Crypto.Protocols.ZK
