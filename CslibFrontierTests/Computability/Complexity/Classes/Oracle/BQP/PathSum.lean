/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.PathSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for `Oracle.BQP.PathSum`

Concrete checks for `OracleCircuit.toRealOracleCodes`, `OracleCircuit.wellFormed_toRealOracleCodes`,
`oracleHadamardCount`, `oraclePathRun`, `oracleAcceptGap`, `acceptProb_toRealOracleCodes_eq_gap`,
`OracleCircuit.realSimulates_toRealOracleCodes`, and
`OracleCircuit.computableInPolyTime_toRealOracleCodes`.
-/

public section

namespace CslibFrontierTests.OracleBQPPathSum

open Cslib.Quantum Turing.MultiTapeTM

-- Realification maps `.query` to `none` and `PhaseGateCode`s to `some` real `GateCode`s.
example : OracleCircuit.toRealOracleCodes 2 [.query, .gate (false, (true, 0, []))] =
    [none, some (true, 0, [])] := rfl

example : oracleHadamardCount [none, some (true, 0, []), some (false, 1, [0])] = 1 := rfl

-- Realification preserves well-formedness on one extra encoding qubit.
example : ∀ inst ∈ OracleCircuit.toRealOracleCodes 2 [.query, .gate (false, (true, 0, []))],
    RealOracleWellFormed 1 1 3 inst := by
  refine OracleCircuit.wellFormed_toRealOracleCodes (a := 1) (b := 1) (m := 2) fun c hc => ?_
  rcases List.mem_cons.mp hc with rfl | hc
  · decide
  · rw [List.mem_singleton.mp hc]; decide

/-- Concrete realified circuit applying Hadamard on qubit `0` followed by a `.query`. -/
@[expose] def hadamardQueryCodes : List (Option GateCode) :=
  [some (true, 0, []), none]

-- Concrete path run and acceptance probability for `H_0` followed by a `(1, 1)`-query to `{[]}`.
theorem oraclePathRun_hadamardQueryCodes_true :
    oraclePathRun ({[]} : Set (List Bool)) 1 1 hadamardQueryCodes
      [false, false] [true] = ([true, true], false) := by
  simp [hadamardQueryCodes, oraclePathRun, oraclePathStep, pathStep,
    decodeQueryWord, decodeQueryStep]

theorem oraclePathRun_hadamardQueryCodes_false :
    oraclePathRun ({[]} : Set (List Bool)) 1 1 hadamardQueryCodes
      [false, false] [false] = ([false, false], false) := by
  simp [hadamardQueryCodes, oraclePathRun, oraclePathStep, pathStep,
    decodeQueryWord, decodeQueryStep]

theorem oracleAcceptGap_hadamardQueryCodes :
    oracleAcceptGap ({[]} : Set (List Bool)) 1 1 hadamardQueryCodes [false, false] = 1 := by
  have hc : oracleHadamardCount hadamardQueryCodes = 1 := rfl
  let : Unique (Fin (oracleHadamardCount hadamardQueryCodes)) :=
    ⟨⟨⟨0, by omega⟩⟩, fun i => Fin.ext (by have := i.isLt; omega)⟩
  have hsum (f : (Fin (oracleHadamardCount hadamardQueryCodes) → Bool) → ℤ) :
      ∑ π, f π = f (fun _ => false) + f (fun _ => true) := by
    rw [← (Equiv.funUnique (Fin (oracleHadamardCount hadamardQueryCodes)) Bool).symm.sum_comp,
      Fintype.sum_bool, add_comm]
    have h0 : (Equiv.funUnique (Fin (oracleHadamardCount hadamardQueryCodes)) Bool).symm false =
        fun _ => false := funext fun _ => rfl
    have h1 : (Equiv.funUnique (Fin (oracleHadamardCount hadamardQueryCodes)) Bool).symm true =
        fun _ => true := funext fun _ => rfl
    rw [h0, h1]
  simp only [oracleAcceptGap]
  simp_rw [hsum]
  simp [hadamardQueryCodes, oracleHadamardCount, oraclePathRun, oraclePathStep, pathStep,
    decodeQueryWord, decodeQueryStep]

example : measureProb
    (Circuit.run
      (OracleCircuit.toCircuit 2 (languageOracleTable ({[]} : Set (List Bool)) 1 1)
        (hadamardQueryCodes.map realInstToOracleGate))
      ![false, false])
    (accepting 2) = 1 / 2 := by
  rw [acceptProb_toRealOracleCodes_eq_gap ({[]} : Set (List Bool)) hadamardQueryCodes
    (fun inst hinst => by
      rcases List.mem_cons.mp hinst with rfl | hinst
      · exact ⟨by omega, rfl⟩
      · rw [List.mem_singleton.mp hinst]; change 1 + 1 ≤ 2; omega)
    (by omega) ![false, false]]
  have hfn : List.ofFn (![false, false] : Fin 2 → Bool) = [false, false] := rfl
  rw [hfn, oracleAcceptGap_hadamardQueryCodes]
  norm_num [hadamardQueryCodes, oracleHadamardCount]

-- Realification simulates a concrete oracle circuit and runs in polynomial time.
example (H : (Fin 1 → Bool) → Fin 1 → Bool) :
    (OracleCircuit.toCircuit 3 H
      ((OracleCircuit.toRealOracleCodes 2 [.query, .gate (true, (false, 0, []))]).map
        realInstToOracleGate)).RealSimulates
      (OracleCircuit.toCircuit 2 H [.query, .gate (true, (false, 0, []))]) := by
  refine OracleCircuit.realSimulates_toRealOracleCodes H fun inst hinst => ?_
  rcases List.mem_cons.mp hinst with rfl | hinst
  · decide
  · rw [List.mem_singleton.mp hinst]; decide

example : ComputableInPolyTime
    (fun n => OracleCircuit.toRealOracleCodes (n + 1) [.query, .gate (false, (true, 0, []))])
    encUnary (encList (encOption encGateCode)) :=
  OracleCircuit.computableInPolyTime_toRealOracleCodes (by fun_prop) (ComputableInPolyTime.const _)

end CslibFrontierTests.OracleBQPPathSum
