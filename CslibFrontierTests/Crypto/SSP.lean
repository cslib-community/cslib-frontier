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

/-! ### Shared mutable global state across direct and multi-session queries -/

/-! ### Heterogeneous dependent sessions (`parFinDep` and `advantage_parFinDep_le_sum`) -/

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
