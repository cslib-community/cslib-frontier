/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.WordRAM.Oracle

/-!
# Concrete Oracle Word-RAM resource predicates for cryptographic games

Connects the canonical Oracle Word-RAM machine (`Cslib.WordRAM`) with finite concrete security
(`Cslib.Crypto.Game.IndistinguishableWithin`, `Cslib.Crypto.Game.SuccWithin`, and
`Cslib.Crypto.Game.Concrete`).

Adversaries are concrete `WordOracleComp Op β` programs whose uniform Oracle Word-RAM realization
(`ComputesOracleWordRAM`, requiring base-RAM `InputAdmissible`) runs within a componentwise
`WordRAMBudget Op` (time, code size, workspace, total queries, per-op queries, and max request
length) without scalar collapse. Generic forwarding and concrete reductions reuse
`Cslib.Crypto.Game.Concrete` (`IndistinguishableWithin.of_within`, `.of_reduction`,
`SuccWithin.of_reduction`) directly.

* **Handler-bound runtime vs. structural query bounds:** Machine execution equivalence holds only
  against external handlers satisfying `ValidBitHandler w (replyBound n) oracle`
  (`WithinWordRAM.exists_program_runWith_eq`). General game-level query transfers
  (`IndistinguishableWithin.of_queryBounded_withinWordRAM`) rely solely on the handler-independent
  structural query bound `WithinWordRAMUpTo.withinQueries`.

## Main definitions

* `Cslib.Crypto.Game.WithinWordRAMUpTo`, `Cslib.Crypto.Game.WithinWordRAM`: concrete
  Word-RAM admissibility at parameter `n` within a `WordRAMBudget Op`.
* `Cslib.Crypto.Game.WordRAMBudget.IsPolynomial`: componentwise polynomial Word-RAM schedules.

## Main results

* `Cslib.Crypto.Game.WithinWordRAMUpTo.mono`, `.inputAdmissible`, `.queriesBounded`,
  `.withinQueries`: budget monotonicity, width admission, and structural query extraction.
* `Cslib.Crypto.Game.WithinWordRAM.exists_program_runWith_eq`: runtime equivalence bound to
  `ValidBitHandler` external oracles.
* `Cslib.Crypto.Game.IndistinguishableWithin.of_queryBounded_withinWordRAM`: any query-bounded
  security proof yields concrete `WithinWordRAM` security via structural query bounds.
* `Cslib.Crypto.Game.Indistinguishable.of_withinWordRAM`: uniform finite-control
  concrete-to-asymptotic bridge.
-/

@[expose] public section

namespace Cslib.Crypto.Game

open Cslib.WordRAM Cslib.Probability

/-! ## Polynomial schedules -/

namespace WordRAMBudget

variable {Op : Type*}

/-- A schedule of Word-RAM budgets is polynomial when each coordinate is polynomially bounded
independently. -/
structure IsPolynomial (schedule : ℕ → WordRAMBudget Op) : Prop where
  /-- Time bound grows at most polynomially. -/
  time : PolynomiallyBounded fun n => (schedule n).time
  /-- Static code size grows at most polynomially. -/
  codeSize : PolynomiallyBounded fun n => (schedule n).codeSize
  /-- Accessed cell workspace grows at most polynomially. -/
  workspace : PolynomiallyBounded fun n => (schedule n).workspace
  /-- Total oracle query bound grows at most polynomially. -/
  totalQueries : PolynomiallyBounded fun n => (schedule n).totalQueries
  /-- Each per-operation query count grows at most polynomially. -/
  queries : ∀ op, PolynomiallyBounded fun n => (schedule n).queries op
  /-- Each per-operation max request length grows at most polynomially. -/
  maxReqLen : ∀ op, PolynomiallyBounded fun n => (schedule n).maxReqLen op

end WordRAMBudget

/-! ## Concrete Word-RAM predicates for `Game` -/

/-- At parameter `n`, `adversary` is realized by a uniform Oracle Word-RAM program within
componentwise budget `r` on every auxiliary input of length at most `auxLen n` (with
`InputAdmissible` ensuring a fitting admitted width for every instance). -/
def WithinWordRAMUpTo (B : Basis) {Op β : Type} [DecidableEq Op]
    (output : β ↪ ℕ) (allowed : ℕ × List Bool → ℕ → Prop) (replyBound auxLen : ℕ → ℕ)
    (n : ℕ) (r : WordRAMBudget Op) (adversary : ℕ → List Bool → WordOracleComp Op β) : Prop :=
  ∃ Bsched : ℕ → ℕ → WordRAMBudget Op,
    (∀ m ≤ auxLen n, (Bsched n m).Fits r) ∧
    ComputesOracleWordRAM B output allowed (fun k _ => replyBound k) Bsched adversary

/-- At parameter `n` on empty auxiliary input `[]`, `adversary` is realized by a uniform Oracle
Word-RAM program within componentwise budget `r`. -/
abbrev WithinWordRAM (B : Basis) {Op β : Type} [DecidableEq Op]
    (output : β ↪ ℕ) (allowed : ℕ × List Bool → ℕ → Prop) (replyBound : ℕ → ℕ) :
    ℕ → WordRAMBudget Op → (ℕ → List Bool → WordOracleComp Op β) → Prop :=
  WithinWordRAMUpTo B output allowed replyBound (fun _ => 0)

theorem withinWordRAM_iff {B : Basis} {Op β : Type} [DecidableEq Op]
    {output : β ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop} {replyBound : ℕ → ℕ}
    {n : ℕ} {r : WordRAMBudget Op} {adversary : ℕ → List Bool → WordOracleComp Op β} :
    WithinWordRAM B output allowed replyBound n r adversary ↔
      ∃ Bsched : ℕ → ℕ → WordRAMBudget Op,
        (Bsched n 0).Fits r ∧
        ComputesOracleWordRAM B output allowed (fun k _ => replyBound k) Bsched adversary := by
  simp [WithinWordRAM, WithinWordRAMUpTo]

namespace WithinWordRAMUpTo

variable {B : Basis} {Op β : Type} [DecidableEq Op]
  {output : β ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop} {replyBound auxLen : ℕ → ℕ}
  {n : ℕ} {r r' : WordRAMBudget Op} {adversary : ℕ → List Bool → WordOracleComp Op β}

/-- Componentwise budget monotonicity for `WithinWordRAMUpTo`. -/
theorem mono (h : WithinWordRAMUpTo B output allowed replyBound auxLen n r adversary)
    (hfit : r.Fits r') :
    WithinWordRAMUpTo B output allowed replyBound auxLen n r' adversary :=
  let ⟨Bsched, hle, hcomp⟩ := h
  ⟨Bsched, fun m hm => (hle m hm).trans hfit, hcomp⟩

/-- Every `WithinWordRAMUpTo` witness certifies `InputAdmissible` fitting widths for all
`(k, aux)` pairs. -/
theorem inputAdmissible
    (h : WithinWordRAMUpTo B output allowed replyBound auxLen n r adversary) :
    InputAdmissible (fun (_ : ℕ) (input : ℕ × List Bool) => input.1 :: input.2.map Bool.toNat)
      allowed :=
  let ⟨_, _, hcomp⟩ := h
  hcomp.inputAdmissible

/-- Extract total, per-operation, and request-length query bounds on `adversary n aux` for any
auxiliary input of length at most `auxLen n`. -/
theorem queriesBounded (h : WithinWordRAMUpTo B output allowed replyBound auxLen n r adversary)
    {aux : List Bool} (haux : aux.length ≤ auxLen n) :
    QueriesBounded (adversary n aux) r.totalQueries r.queries r.maxReqLen List.length := by
  obtain ⟨Bsched, hle, hcomp⟩ := h
  have hfit : (Bsched n aux.length).Fits r := hle aux.length haux
  have hqb := ComputesOracleWordRAMOn.query_bounds hcomp (n, aux)
  simpa using hqb.mono hfit.totalQueries hfit.queries hfit.maxReqLen

/-- Extract `Game.WithinQueries` on `adversary n []`. -/
theorem withinQueries (h : WithinWordRAMUpTo B output allowed replyBound auxLen n r adversary) :
    WithinQueries n r.totalQueries adversary :=
  (h.queriesBounded (aux := []) (Nat.zero_le _)).total

end WithinWordRAMUpTo

/-- Runtime realization law for `WithinWordRAM`: extracts a uniform program `p` such that for every
admitted fitting width `w` (`allowed (n, []) w` and `InputFits w [n]`), `0 < w` and against any
stateful handler `oracle` satisfying `ValidBitHandler w (replyBound n) oracle`, `runOracle` agrees
with `adversary n []` and accesses at most `r.workspace` cells. Runtime claims over real games
require checking `ValidBitHandler`; callers needing an arbitrary admitted fitting width can obtain
one from `h.inputAdmissible (n, [])`. -/
theorem WithinWordRAM.exists_program_runWith_eq {B : Basis} {Op β : Type} [DecidableEq Op]
    {output : β ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop} {replyBound : ℕ → ℕ}
    {n : ℕ} {r : WordRAMBudget Op} {adversary : ℕ → List Bool → WordOracleComp Op β}
    (h : WithinWordRAM B output allowed replyBound n r adversary) :
    ∃ (reg : ℕ) (p : OracleProgram B reg Op),
      p.length ≤ r.codeSize ∧
      ∀ w, allowed (n, []) w → InputFits w [n] →
        0 < w ∧
        ∀ (State : Type) (oracle : Op × List Bool → StateT State PMF (List Bool)) (s : State),
          ValidBitHandler w (replyBound n) oracle →
            ProbOracleComp.runWith oracle ((Option.some ∘ output) <$> adversary n []) s =
              ProbOracleComp.runWith oracle
                (OracleCfg.result? <$> runOracle w p r.time (.running (.init [n]))) s ∧
            ∀ cfg acc s',
              ((cfg, acc), s') ∈ (ProbOracleComp.runWith oracle
                (runOracleTraceWith w p (queryWithCodec (.packed w)) r.time
                  (.running (.init [n]), ∅)) s).support →
                acc.card ≤ r.workspace := by
  obtain ⟨Bsched, hfit, hcomp⟩ := withinWordRAM_iff.mp h
  let Bsched' : ℕ → ℕ → WordRAMBudget Op := fun k m => if k = n ∧ m = 0 then r else Bsched k m
  have hle : ∀ a : ℕ × List Bool, (Bsched a.1 a.2.length).Fits (Bsched' a.1 a.2.length) := by
    rintro ⟨k, aux⟩
    dsimp only [Bsched']
    split_ifs with hkn
    · rcases hkn with ⟨rfl, hlen⟩
      rw [hlen]
      exact hfit
    · exact WordRAMBudget.fits_refl _
  have hcomp' := hcomp.mono hle (fun _ _ ha => ha) hcomp.inputAdmissible (fun _ => le_rfl)
  obtain ⟨reg, p, hcode, hrun⟩ := hcomp'.exists_program
  refine ⟨reg, p, by simpa [Bsched'] using hcode (n, []), fun w haw hinput => ?_⟩
  obtain ⟨hwpos, hspec⟩ := hrun (n, []) w haw (by simpa using hinput)
  exact ⟨hwpos, fun State oracle s hval => by simpa [Bsched'] using hspec State oracle s hval⟩

/-! ## Concrete `Game.IndistinguishableWithin` transfers -/

section Transfers

open scoped NNReal

/-- Every query-bounded advantage bound immediately yields concrete `WithinWordRAM` security using
only the unconditional structural query bound (`WithinWordRAMUpTo.withinQueries`), without assuming
handler-specific machine runtime bounds. -/
theorem IndistinguishableWithin.of_queryBounded_withinWordRAM (B : Basis) {Op β : Type}
    [DecidableEq Op] {output : β ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop}
    {replyBound : ℕ → ℕ}
    {game1 game2 : (ℕ → List Bool → WordOracleComp Op β) → ℕ → Game}
    (ε : ℕ → ℕ → ℝ≥0)
    (hbound : ∀ n Q adversary, (adversary n []).IsQueryBounded Q →
      advantage (game1 adversary n) (game2 adversary n) ≤ ε n Q) :
    IndistinguishableWithin game1 game2 (WithinWordRAM B output allowed replyBound)
      (fun n r => ε n r.totalQueries) :=
  fun n r adversary hw => hbound n r.totalQueries adversary hw.withinQueries

/-- **Concrete Word-RAM to asymptotic `Indistinguishable` bridge.** Whenever every `Admissible`
adversary has one uniform `ComputesOracleWordRAM` realization with componentwise-polynomial
schedule `fun n => Bsched n 0` and `ε` is negligible along every polynomial schedule, concrete
`WithinWordRAM` security implies asymptotic security. -/
theorem Indistinguishable.of_withinWordRAM {B : Basis} {Op β : Type} [DecidableEq Op]
    {output : β ↪ ℕ} {allowed : ℕ × List Bool → ℕ → Prop} {replyBound : ℕ → ℕ}
    {game1 game2 : (ℕ → List Bool → WordOracleComp Op β) → ℕ → Game}
    {ε : ℕ → WordRAMBudget Op → ℝ≥0}
    {Admissible : (ℕ → List Bool → WordOracleComp Op β) → Prop}
    (h : IndistinguishableWithin game1 game2 (WithinWordRAM B output allowed replyBound) ε)
    (hsched : ∀ adversary, Admissible adversary →
      ∃ Bsched : ℕ → ℕ → WordRAMBudget Op,
        WordRAMBudget.IsPolynomial (fun n => Bsched n 0) ∧
        ComputesOracleWordRAM B output allowed (fun k _ => replyBound k) Bsched adversary)
    (hneg : ∀ r : ℕ → WordRAMBudget Op, WordRAMBudget.IsPolynomial r →
      Negligible (fun n => ε n (r n))) :
    Indistinguishable game1 game2 Admissible := by
  refine h.indistinguishable WordRAMBudget.IsPolynomial (fun adversary hadm => ?_) hneg
  obtain ⟨Bsched, hpoly, hcomp⟩ := hsched adversary hadm
  exact ⟨fun n => Bsched n 0, hpoly, fun n =>
    withinWordRAM_iff.mpr ⟨Bsched, WordRAMBudget.fits_refl _, hcomp⟩⟩

end Transfers

end Cslib.Crypto.Game
