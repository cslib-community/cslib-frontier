/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SSP.Concrete
import CslibFrontier.Crypto.Protocols.SSP.Hybrid
import CslibFrontier.Crypto.Protocols.UC.Impossibility.CommitmentConcrete

set_option linter.privateModule false

/-!
# State-separating proofs and concrete push-lower tests
-/

/-!
## Tests for the state-separating proofs package calculus

The closed package `bitPkg b` answers every query with the bit `b`; the adversary `askBit` queries
it once and outputs the reply, so it tells `bitPkg true` from `bitPkg false` with advantage `1`
(`advantage_askBit`). Against `m` independent sessions of `bitPkg b`, the adversary `askSession j`
reaches the session `j` and again sees `b` (`eval_run_askSession`), so the hybrid bound
`advantage_parFin_le_sum` splits the multi-session advantage `1` into single-session advantages
whose sum is at least `1`. With a global package, two forwarding sessions `Machine.id` reach the
global package `bitPkg true`, while two sessions of `falsePkg` answer `false` without consulting
it; the global hybrid bound `advantage_globalWorld_le_sum` then splits the advantage `1` of
`askGlobal` into single-session advantages in the presence of the global package. A mutable global
counter `counterPkg` further verifies that session `0`, session `1`, and direct global queries
share a single state (`advantage_askSharedCounter`).
-/

namespace CslibFrontierTests.Crypto.SSP

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SSP
open Cslib.Crypto.Protocols.UC (Machine)
open scoped NNReal

/-- The interface with a single query, answered by a bit. -/
abbrev bitSpec : Unit → Type := fun _ => Bool

/-- The closed package answering every query with the bit `b`. -/
def bitPkg (b : Bool) : Machine OracleSpec.empty bitSpec where
  State := Unit
  init := pure ()
  handle _ := pure b

/-- Query the package once and output its reply. -/
def askBit : ProbOracleComp bitSpec Bool :=
  ProbOracleComp.query (spec := bitSpec) ()

/-- Mapping a distribution to a constant gives the point mass at that constant. -/
private theorem pmf_map_fun_const {α β : Type} (p : PMF α) (b : β) :
    PMF.map (fun _ => b) p = PMF.pure b :=
  PMF.map_const p b

/-- An activation that returns `a` without touching the state, applied to the state `s`. -/
private theorem stateT_pure_apply {σ α : Type} {m : Type → Type} [Monad m] (a : α) (s : σ) :
    (pure a : StateT σ m α) s = pure (a, s) :=
  rfl

/-- `askBit` sees the bit of the package. -/
theorem eval_run_askBit (b : Bool) : ((bitPkg b).run askBit).eval = PMF.pure b := by
  simp [Machine.run, Machine.link, askBit, bitPkg]

/-- `askBit` tells the two packages apart with certainty. -/
theorem advantage_askBit : advantage askBit (bitPkg true) (bitPkg false) = 1 := by
  rw [advantage, Experiment.advantage, eval_run_askBit, eval_run_askBit,
    Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- Query the session `j` once and output its reply. -/
def askSession {m : ℕ} (j : Fin m) : ProbOracleComp (sessionSpec m bitSpec) Bool :=
  ProbOracleComp.query (spec := sessionSpec m bitSpec) (j, ())

/-- Every session of `bitPkg b` answers with `b`. -/
theorem eval_run_askSession {m : ℕ} (b : Bool) (j : Fin m) :
    ((parFin fun _ : Fin m => bitPkg b).run (askSession j)).eval = PMF.pure b := by
  simp [Machine.run, Machine.link, askSession, parFin_handle, bitPkg, pmf_map_fun_const]

/-- `askSession 0` tells two sessions of `bitPkg true` from two of `bitPkg false` with
certainty. -/
theorem advantage_askSession :
    advantage (askSession 0) (parFin fun _ : Fin 2 => bitPkg true)
      (parFin fun _ => bitPkg false) = 1 := by
  rw [advantage, Experiment.advantage, eval_run_askSession, eval_run_askSession,
    Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The multi-session hybrid bound splits the advantage `1` of `askSession 0` between the
single-session distinguishers of its two hops. -/
example : (1 : ℝ≥0) ≤ ∑ j : Fin 2, advantage
    (hybridDistinguisher (fun _ => bitPkg true) (fun _ => bitPkg false) (askSession 0) j)
    (bitPkg true) (bitPkg false) :=
  advantage_askSession.symm.trans_le (advantage_parFin_le_sum _ _ _)

/-- The session package that answers `false` without consulting the global package. -/
def falsePkg : Machine bitSpec bitSpec where
  State := Unit
  init := pure ()
  handle _ := pure false

/-- Query the session `0` of two sessions sharing a global package and output its reply. -/
def askGlobal : ProbOracleComp (sessionSpec 2 bitSpec ⊕ₒ bitSpec) Bool :=
  ProbOracleComp.query (spec := sessionSpec 2 bitSpec ⊕ₒ bitSpec) (Sum.inl (0, ()))

/-- The forwarding sessions reach the global package, which answers `true`. -/
theorem eval_run_askGlobal_id :
    ((globalWorld (fun _ : Fin 2 => Machine.id bitSpec) (bitPkg true)).run askGlobal).eval =
      PMF.pure true := by
  rw [globalWorld, Machine.run_comp]
  simp [Machine.run, Machine.link, askGlobal, par, parFin, prodOfDep, parFinDep, Machine.id,
    bitPkg, StateT.run, stateT_pure_apply]

/-- The sessions of `falsePkg` answer `false` without consulting the global package. -/
theorem eval_run_askGlobal_false :
    ((globalWorld (fun _ : Fin 2 => falsePkg) (bitPkg true)).run askGlobal).eval =
      PMF.pure false := by
  rw [globalWorld, Machine.run_comp]
  simp [Machine.run, Machine.link, askGlobal, par, parFin, prodOfDep, parFinDep, falsePkg,
    bitPkg, StateT.run, pmf_map_fun_const, PMF.bind_const]

/-- `askGlobal` tells the forwarding sessions from the sessions of `falsePkg` with certainty. -/
theorem advantage_askGlobal :
    advantage askGlobal (globalWorld (fun _ : Fin 2 => Machine.id bitSpec) (bitPkg true))
      (globalWorld (fun _ => falsePkg) (bitPkg true)) = 1 := by
  rw [advantage, Experiment.advantage, eval_run_askGlobal_id, eval_run_askGlobal_false,
    Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The global hybrid bound splits the advantage `1` of `askGlobal` between the single-session
distinguishers of its two hops, to each of which the global package port is available (exercised
directly below by `askSharedCounter`). -/
example : (1 : ℝ≥0) ≤ ∑ j : Fin 2, advantage
    (globalDistinguisher (fun _ => Machine.id bitSpec) (fun _ => falsePkg) askGlobal j)
    (eucWorld (Machine.id bitSpec) (bitPkg true)) (eucWorld falsePkg (bitPkg true)) :=
  advantage_askGlobal.symm.trans_le (advantage_globalWorld_le_sum _ _ _ _)

/-! ### Shared mutable global state across direct and multi-session queries -/

/-- Oracle interface for a mutable counter returning its pre-increment value. -/
abbrev counterSpec : Unit → Type := fun _ => ℕ

/-- Global mutable counter starting at `0`: each query returns the current count and increments
it by `1`. -/
def counterPkg : Machine OracleSpec.empty counterSpec where
  State := ℕ
  init := pure 0
  handle _ s := pure (s, s + 1)

/-- Session package that ignores the global counter and always returns `0`. -/
def zeroCounterPkg : Machine counterSpec counterSpec where
  State := Unit
  init := pure ()
  handle _ := pure 0

/-- Distinguisher querying session `0`, session `1`, and the global counter directly in sequence,
checking that all three observe the single shared counter incrementing `0, 1, 2`. -/
def askSharedCounter : ProbOracleComp (sessionSpec 2 counterSpec ⊕ₒ counterSpec) Bool := do
  let c₀ ← ProbOracleComp.query
    (spec := sessionSpec 2 counterSpec ⊕ₒ counterSpec) (Sum.inl (0, ()))
  let c₁ ← ProbOracleComp.query
    (spec := sessionSpec 2 counterSpec ⊕ₒ counterSpec) (Sum.inl (1, ()))
  let c₂ ← ProbOracleComp.query
    (spec := sessionSpec 2 counterSpec ⊕ₒ counterSpec) (Sum.inr ())
  pure (decide (c₀ = 0 ∧ c₁ = 1 ∧ c₂ = 2))

/-- Forwarding sessions and direct queries share one mutable `counterPkg`, observing `0, 1, 2`. -/
theorem eval_run_askSharedCounter_id :
    ((globalWorld (fun _ : Fin 2 => Machine.id counterSpec) counterPkg).run askSharedCounter).eval =
      PMF.pure true := by
  rw [globalWorld, Machine.run_comp]
  simp [Machine.run, Machine.link, askSharedCounter, par, parFin, prodOfDep, parFinDep, Machine.id,
    counterPkg, StateT.run]

/-- When sessions ignore `counterPkg` (`zeroCounterPkg`), session `1` sees `0 ≠ 1` and the direct
query sees `0 ≠ 2`, so `askSharedCounter` outputs `false`. -/
theorem eval_run_askSharedCounter_zero :
    ((globalWorld (fun _ : Fin 2 => zeroCounterPkg) counterPkg).run askSharedCounter).eval =
      PMF.pure false := by
  rw [globalWorld, Machine.run_comp]
  simp [Machine.run, Machine.link, askSharedCounter, par, parFin, prodOfDep, parFinDep,
    zeroCounterPkg, counterPkg, StateT.run, pmf_map_fun_const, PMF.bind_const]

/-- `askSharedCounter` separates shared-counter forwarding sessions from `zeroCounterPkg` with
advantage `1`, exercising both sessions and direct global access in one run. -/
theorem advantage_askSharedCounter :
    advantage askSharedCounter
      (globalWorld (fun _ : Fin 2 => Machine.id counterSpec) counterPkg)
      (globalWorld (fun _ => zeroCounterPkg) counterPkg) = 1 := by
  rw [advantage, Experiment.advantage, eval_run_askSharedCounter_id,
    eval_run_askSharedCounter_zero, Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The global hybrid bound splits the advantage `1` of `askSharedCounter` across the two
single-session hops sharing `counterPkg`. -/
example : (1 : ℝ≥0) ≤ ∑ j : Fin 2, advantage
    (globalDistinguisher (fun _ => Machine.id counterSpec) (fun _ => zeroCounterPkg)
      askSharedCounter j)
    (eucWorld (Machine.id counterSpec) counterPkg) (eucWorld zeroCounterPkg counterPkg) :=
  advantage_askSharedCounter.symm.trans_le (advantage_globalWorld_le_sum _ _ _ _)

/-! ### Heterogeneous dependent sessions (`parFinDep` and `advantage_parFinDep_le_sum`) -/

/-- Query types for two heterogeneous sessions: session `0` takes `Option Bool`, session `1` takes
`Option ℕ`. -/
abbrev hetQuery : Fin 2 → Type
  | 0 => Option Bool
  | 1 => Option ℕ

/-- Response types for two heterogeneous sessions: session `0` returns `Bool`, session `1` returns
`ℕ`. -/
abbrev hetSpec : (j : Fin 2) → hetQuery j → Type
  | 0, _ => Bool
  | 1, _ => ℕ

/-- Stateful boolean cell for session `0`: `some b` writes `b`, `none` reads the current state. -/
def boolCellPkg : Machine OracleSpec.empty (hetSpec 0) where
  State := Bool
  init := pure false
  handle
    | some b, _ => pure (b, b)
    | none, s => pure (s, s)

/-- Constant boolean package returning `false` on every query. -/
def constBoolPkg : Machine OracleSpec.empty (hetSpec 0) where
  State := Unit
  init := pure ()
  handle _ s := pure (false, s)

/-- Stateful additive counter for session `1`: `some d` adds `d`, `none` reads the current sum. -/
def addCellPkg : Machine OracleSpec.empty (hetSpec 1) where
  State := ℕ
  init := pure 10
  handle
    | some d, s => pure (s + d, s + d)
    | none, s => pure (s, s)

/-- Constant additive package returning `10` on every query. -/
def constAddPkg : Machine OracleSpec.empty (hetSpec 1) where
  State := Unit
  init := pure ()
  handle _ s := pure (10, s)

/-- Heterogeneous real session family `(boolCellPkg, addCellPkg)`. -/
def hetRealPkg : (j : Fin 2) → Machine OracleSpec.empty (hetSpec j)
  | 0 => boolCellPkg
  | 1 => addCellPkg

/-- Heterogeneous constant baseline `(constBoolPkg, constAddPkg)`. -/
def hetConstPkg : (j : Fin 2) → Machine OracleSpec.empty (hetSpec j)
  | 0 => constBoolPkg
  | 1 => constAddPkg

/-- Boundary witness issuing repeated interleaved queries across sessions `0` (`Option Bool → Bool`)
and `1` (`Option ℕ → ℕ`), verifying that mutating session `0` leaves session `1` at `10`, mutating
session `1` leaves session `0` at `true`, and both updated states persist across subsequent
reads. -/
def askHetInterleaved : ProbOracleComp (depSessionSpec hetSpec) Bool := do
  let b₀ ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨0, some true⟩
  let n₀ ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨1, none⟩
  let n₁ ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨1, some 5⟩
  let b₁ ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨0, none⟩
  let n₂ ← ProbOracleComp.query (spec := depSessionSpec hetSpec) ⟨1, none⟩
  pure (decide (b₀ = true ∧ n₀ = 10 ∧ n₁ = 15 ∧ b₁ = true ∧ n₂ = 15))

/-- Against `parFinDep hetRealPkg`, interleaved writes and reads observe `(true, 10, 15, true, 15)`
with certainty. -/
theorem eval_run_askHetInterleaved_real :
    ((parFinDep hetRealPkg).run askHetInterleaved).eval = PMF.pure true := by
  simp [Machine.run, Machine.link, askHetInterleaved, hetRealPkg, boolCellPkg, addCellPkg,
    parFinDep, OracleComp.pi, StateT.run, Function.update_of_ne]

/-- Against `parFinDep hetConstPkg`, the constant packages return `false` and `10`, so
`askHetInterleaved` outputs `false`. -/
theorem eval_run_askHetInterleaved_const :
    ((parFinDep hetConstPkg).run askHetInterleaved).eval = PMF.pure false := by
  simp [Machine.run, Machine.link, askHetInterleaved, hetConstPkg, constBoolPkg, constAddPkg,
    parFinDep, OracleComp.pi, StateT.run]

/-- `askHetInterleaved` distinguishes `(boolCellPkg, addCellPkg)` from `(constBoolPkg, constAddPkg)`
with advantage `1`. -/
theorem advantage_askHetInterleaved :
    advantage askHetInterleaved (parFinDep hetRealPkg) (parFinDep hetConstPkg) = 1 := by
  rw [advantage, Experiment.advantage, eval_run_askHetInterleaved_real,
    eval_run_askHetInterleaved_const, Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The heterogeneous hybrid bound splits the advantage `1` of `askHetInterleaved` across the two
differently typed sessions. -/
example : (1 : ℝ≥0) ≤ ∑ j : Fin 2, advantage
    (hybridDistinguisherDep hetRealPkg hetConstPkg askHetInterleaved j)
    (hetRealPkg j) (hetConstPkg j) :=
  advantage_askHetInterleaved.symm.trans_le (advantage_parFinDep_le_sum _ _ _)

end CslibFrontierTests.Crypto.SSP

/-!
## Concrete-Security Tests for `SSP` and Plain UC Bit Commitment

Exercises numerical parameters and non-vacuity of the remaining concrete-security statements:

1. **`SSP.Concrete` & `SSP.Hybrid`:** lazy `SSP.parFinLazy` bound over infinite `SID = ℕ` at budget
   `b = 10` (`advantage_parFinLazy_le_of_isQueryBounded`, error `11 / 2 ^ 128 < 1`, independent of
   `|SID|`), eager `SSP.parFin` bound for `m = 4`, `t = 2`, `qA = 10`
   (`ssp_parFin_const_indistinguishableWithin_queries`, error `436 / 2 ^ 128 < 1`), and global-setup
   `SSP.globalWorld` bound for `m = 3`, `t = 2`, `qA = 4`
   (`ssp_globalWorld_const_indistinguishableWithin_queries`, error `117 / 2 ^ 128 < 1`).
2. **`UC.Impossibility.CommitmentConcrete`:** applying
   `acceptProb_add_le_of_indistinguishableWithin` directly to a trivial `0`-call plain-model scheme
   refutes joint `{1}`/`{0}` `Game.IndistinguishableWithin` at asymmetric errors `1 / 8` (`C = {1}`)
   and `1 / 4` (`C = {0}`), yielding `2 ≤ 7 / 4`.
-/
namespace CslibFrontierTests.Crypto.SSPPushLowerConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.SSP
open scoped NNReal

/-! ### 1. `SSP.Concrete`: `parFinLazy` (`(b + 1) * ε`), `parFin`, and `globalWorld` -/

example {ιE : Type} {E : ιE → Type} (real₀ ideal₀ : Machine OracleSpec.empty E)
    (hreal : real₀.IsBounded 1) (hideal : ideal₀.IsBounded 1)
    (hsec : ∀ D : ProbOracleComp E Bool, OracleComp.IsQueryBounded D 142 →
      advantage D real₀ ideal₀ ≤ 1 / (2 : ℝ≥0) ^ 128)
    {prog : ProbOracleComp (dynSessionSpec ℕ E) Bool} (hprog : OracleComp.IsQueryBounded prog 10) :
    advantage prog (parFinLazy fun _ : ℕ => real₀) (parFinLazy fun _ : ℕ => ideal₀) ≤
      11 / (2 : ℝ≥0) ^ 128 := by
  refine (advantage_parFinLazy_le_of_isQueryBounded (SID := ℕ) hreal hideal hsec hprog).trans_eq ?_
  rw [mul_one_div]
  norm_num

example {ιE : Type} {E : ιE → Type} (real₀ ideal₀ : Machine OracleSpec.empty E)
    (hreal : real₀.IsBounded 2) (hideal : ideal₀.IsBounded 2)
    (hε : Game.IndistinguishableWithin (fun D _ => (real₀.run D).eval)
      (fun D _ => (ideal₀.run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q)
      (fun _ q => (q : ℝ≥0) / (2 : ℝ≥0) ^ 128))
    {A : ProbOracleComp (sessionSpec 4 E) Bool} (hA : OracleComp.IsQueryBounded A 10) :
    advantage A (parFin fun _ : Fin 4 => real₀) (parFin fun _ : Fin 4 => ideal₀) ≤
      436 / (2 : ℝ≥0) ^ 128 := by
  refine (ssp_parFin_const_indistinguishableWithin_queries (m := 4) (fun _ => hreal)
    (fun _ => hideal) hε 0 10 A hA).trans_eq ?_
  push_cast
  norm_num

example {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (real₀ ideal₀ : Machine I E) (G : Machine OracleSpec.empty I)
    (hreal : real₀.IsBounded 2) (hideal : ideal₀.IsBounded 2)
    (hε : Game.IndistinguishableWithin (fun D _ => ((eucWorld real₀ G).run D).eval)
      (fun D _ => ((eucWorld ideal₀ G).run D).eval)
      (fun _ q D => OracleComp.IsQueryBounded D q) (fun _ q => (q : ℝ≥0) / (2 : ℝ≥0) ^ 128))
    {A : ProbOracleComp (sessionSpec 3 E ⊕ₒ I) Bool} (hA : OracleComp.IsQueryBounded A 4) :
    advantage A (globalWorld (fun _ : Fin 3 => real₀) G)
        (globalWorld (fun _ : Fin 3 => ideal₀) G) ≤
      117 / (2 : ℝ≥0) ^ 128 := by
  refine (ssp_globalWorld_const_indistinguishableWithin_queries (m := 3) (fun _ => hreal)
    (fun _ => hideal) hε 0 4 A hA).trans_eq ?_
  push_cast
  norm_num

/-! ### 2. `UC.Impossibility.CommitmentConcrete`: direct plain-model trade-off refutation -/

private def trivialPlainCom : PlainCommitmentScheme Bool Bool where
  commit _ b := pure (b, b)
  verify _ c o := pure (if c = o then some o else none)

private theorem trivialPlainCom_acceptProb (κ : ℕ) (b : Bool) :
    trivialPlainCom.acceptProb κ b = 1 := by
  simp [PlainCommitmentScheme.acceptProb, PlainCommitmentScheme.acceptGame, trivialPlainCom,
    ProbComp.eval_pure, Game.succProbability]

example (S₁ S₀ : PlainCommitmentSim Bool Bool) {tS : ℕ} (κ : ℕ) (z : List Bool)
    (hS : (S₁ κ {1}).IsBounded tS)
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
        (RoutedNetR CommitmentOutput (PlainNetR Bool Bool))) κ' =>
        (exec trivialPlainCom.toProtocol (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec fcom.toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) (fun _ _ => (1 / 8 : ℝ≥0)))
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput (PlainNetQ Bool Bool))
        (RoutedNetR CommitmentOutput (PlainNetR Bool Bool))) κ' =>
        (exec trivialPlainCom.toProtocol (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec fcom.toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) (fun _ _ => (1 / 4 : ℝ≥0))) :
    False := by
  have hle := acceptProb_add_le_of_indistinguishableWithin (scheme := trivialPlainCom)
    (S₁ := S₁) (S₀ := S₀) (κ := κ) (pV := 0) (tS := tS) z
    (fun _ _ => OracleComp.IsCostBounded.pure _ 0) hS h1 h0
  rw [trivialPlainCom_acceptProb, trivialPlainCom_acceptProb, ← NNReal.coe_le_coe] at hle
  push_cast at hle
  norm_num at hle

end CslibFrontierTests.Crypto.SSPPushLowerConcrete
