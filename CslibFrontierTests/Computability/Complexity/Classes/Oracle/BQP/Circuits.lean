/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Classical
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.PathSum
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.ReplayGates
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SearchBarrier
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Relativized BQP Circuit, Classical, PathSum, Replay, and Search Barrier Witnesses

Consolidated concrete query framing, 2-coin noisy oracle, path-sum, replay-gate, and BBBV
barrier witnesses.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.OracleBQPBasic

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

-- `10*` query framing and unframing on concrete registers.
example : encodeQueryWord 4 [true, false] = [true, false, true, false] := rfl
example : decodeQueryWord [true, false, true, false] = some [true, false] := rfl
example : decodeQueryWord [false, false, false] = none := rfl
example : encodeQueryWord 2 [true, false] = [false, false] := rfl
example : decodeQueryWord (encodeQueryWord 2 [true, false]) = none := rfl

-- Language-oracle bit/table checks: `[] ∈ A` does not trigger on `0^3`, while `[true]` framed
-- as `[true, true, false]` flips only response wire `0`.
example : languageOracleBit ({[]} : Set (List Bool)) (fun _ : Fin 3 => false) = false := by
  have h : decodeQueryWord (List.ofFn (fun _ : Fin 3 => false)) = none := rfl
  rw [languageOracleBit_eq_false_of_decodeQueryWord_eq_none h]

example : languageOracleTable ({[true]} : Set (List Bool)) 3 2 ![true, true, false] 0 = true := by
  have h : decodeQueryWord (List.ofFn ![true, true, false]) = some [true] := rfl
  simp [languageOracleTable, languageOracleBit_eq_of_decodeQueryWord h]

example : languageOracleTable ({[true]} : Set (List Bool)) 3 2 ![true, true, false] 1 = false := by
  simp [languageOracleTable]

/-- A minimal uniform circuit family with no gates: it measures the first input bit. -/
def readFirst : UniformCircuitFamily where
  width n := n + 1
  gates _ := []
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := ComputableInPolyTime.const _
  le_width n := Nat.le_succ n
  width_pos n := Nat.succ_pos n
  wellFormed _ _ h := by simp at h

/-- Acceptance probability of `readFirst` equals the indicator of the first input bit. -/
theorem acceptProb_readFirst (x : List Bool) :
    readFirst.acceptProb x = if x.headD false then 1 else 0 := by
  change measureProb (Circuit.run (Circuit.ofCodes (x.length + 1) []) (inputState _ x))
    (accepting _) = _
  simp only [Circuit.ofCodes_nil, Circuit.run, Circuit.eval_nil, measureProb_ket,
    mem_accepting (Nat.succ_pos _), inputState]
  cases x <;> rfl

/-- Words whose first bit is `true`. -/
def FirstBit : Set (List Bool) := {x | x.headD false = true}

/-- `FirstBit` lies in `BQPWithOracle A` for every oracle `A` via `ofBQP` and `appendNot`. -/
theorem firstBit_mem_BQPWithOracle (A : Set (List Bool)) :
    FirstBit ∈ BQPWithOracle A encBits := by
  refine BQP_subset_BQPWithOracle A encBits ⟨readFirst, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [encBits_apply, acceptProb_readFirst, show x.headD false = true from hx]
    norm_num
  · rw [encBits_apply, acceptProb_readFirst,
      show x.headD false = false from Bool.eq_false_iff.mpr hx]
    norm_num

example (A : Set (List Bool)) :
    (UniformOracleCircuitFamily.ofBQP readFirst).appendNot.languageAcceptProb A [true] = 0 := by
  rw [UniformOracleCircuitFamily.languageAcceptProb_appendNot,
    UniformOracleCircuitFamily.languageAcceptProb_ofBQP, acceptProb_readFirst]
  norm_num

example (A : Set (List Bool)) : FirstBitᶜ ∈ BQPWithOracle A encBits :=
  compl_mem_BQPWithOracle (firstBit_mem_BQPWithOracle A)

example : FirstBit ∈ BQP encBits := by
  rw [← BQPWithOracle_empty encBits]
  exact firstBit_mem_BQPWithOracle ∅

end CslibFrontierTests.OracleBQPBasic

namespace CslibFrontierTests.OracleBQPClassical

open Cslib.Complexity Turing.MultiTapeTM

open Classical in
/-- A 2-coin bounded-error oracle verifier for `A` with exact two-sided error `1 / 4`: on yes
instances it accepts unless both coins are `false`; on no instances it accepts only when both coins
are `true`. -/
noncomputable def noisyQuery (A : Set (List Bool)) (p : List Bool × List Bool) : Bool :=
  let b₀ := p.2.headD false
  let b₁ := (p.2.drop 1).headD false
  if decide (p.1 ∈ A) then b₀ || b₁ else b₀ && b₁

open Classical in
/-- `noisyQuery A` decides `A` with two-sided error `1 / 4` using 2 random bits, witnessing
`A ∈ BPPWithOracle A encBits` directly and hence `A ∈ BQPWithOracle A encBits`. -/
theorem mem_BPPWithOracle_via_noisyQuery (A : Set (List Bool)) :
    A ∈ BPPWithOracle A encBits := by
  refine ⟨Polynomial.C 2, noisyQuery A, ?_,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have hq : ComputableInPolyTimeWithOracle A (fun p : List Bool × List Bool => decide (p.1 ∈ A))
        (encProd encBits encBits) encBool :=
      (computableInPolyTimeWithOracle_mem A).preprocess (.fst encBits encBits)
    let combine : (List Bool × List Bool) → Bool → Bool := fun p bit =>
      let b₀ := p.2.headD false
      let b₁ := (p.2.drop 1).headD false
      if bit then b₀ || b₁ else b₀ && b₁
    have hpost : ComputableInPolyTime (fun x : (List Bool × List Bool) × Bool => combine x.1 x.2)
        (encProd (encProd encBits encBits) encBool) encBool := by
      have hr : ComputableInPolyTime (fun x : (List Bool × List Bool) × Bool => x.1.2)
          (encProd (encProd encBits encBits) encBool) encBits := by fun_prop
      have hb₀ : ComputableInPolyTime (fun x : (List Bool × List Bool) × Bool => x.1.2.headD false)
          (encProd (encProd encBits encBits) encBool) encBool :=
        (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hr
      have hb₁ : ComputableInPolyTime
          (fun x : (List Bool × List Bool) × Bool => (x.1.2.drop 1).headD false)
          (encProd (encProd encBits encBits) encBool) encBool :=
        (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
          (ComputableInPolyTime.bitsDropWithInput hr (.const 1))
      exact (ComputableInPolyTime.snd _ _).ite
        (ComputableInPolyTime.bool_or.comp (hb₀.prod hb₁))
        (ComputableInPolyTime.bool_and.comp (hb₀.prod hb₁))
    exact hq.map_with (g := combine) hpost
  · rw [BoundedErrorAt, Polynomial.eval_C]
    simp only [noisyQuery, decide_eq_true_eq, ite_eq_left (show a ∈ A from ha)]
    decide
  · rw [BoundedErrorAt, Polynomial.eval_C]
    simp only [noisyQuery, decide_eq_true_eq, ite_eq_right (show a ∉ A from ha)]
    decide

example (A : Set (List Bool)) : A ∈ BQPWithOracle A encBits :=
  BPPWithOracle_subset_BQPWithOracle A encBits (mem_BPPWithOracle_via_noisyQuery A)

end CslibFrontierTests.OracleBQPClassical

namespace CslibFrontierTests.OracleBQPPathSum

open Cslib.Quantum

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
def hadamardQueryCodes : List (Option GateCode) :=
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
    ![false, false]]
  have hfn : List.ofFn (![false, false] : Fin 2 → Bool) = [false, false] := rfl
  rw [hfn, oracleAcceptGap_hadamardQueryCodes]
  norm_num [hadamardQueryCodes, oracleHadamardCount]

end CslibFrontierTests.OracleBQPPathSum

namespace CslibFrontierTests.OracleBQPReplayGates

open Cslib.Quantum GateCode

-- `moveInputCodes` moves bits `1 .. ℓ` to `xBase .. xBase + ℓ - 1` and zeroes `1 .. ℓ`.
example : moveInputCodes 3 2 =
    [(false, 3, [1]), (false, 4, [2]), (false, 1, [3]), (false, 2, [4])] := rfl

example : readBit (classicalRun (moveInputCodes 3 2) (inputState 5 [false, true, false])) 3 =
    true := by
  simpa using classicalRun_moveInputCodes (W := 5) (xBase := 3) (ℓ := 2)
    (by omega) (by omega) (x := [true, false]) rfl 3

example : readBit (classicalRun (moveInputCodes 3 2) (inputState 5 [false, true, false])) 1 =
    false := by
  simpa using classicalRun_moveInputCodes (W := 5) (xBase := 3) (ℓ := 2)
    (by omega) (by omega) (x := [true, false]) rfl 1

-- `classicalRun_moveBit` transfers a bit between distinct zeroed wires and clears the source.
example :
    classicalRun [(false, 3, [1]), (false, 1, [3])]
      (Function.update (fun _ : Fin 4 => false) ⟨1, by omega⟩ true) =
    Function.update (fun _ : Fin 4 => false) ⟨3, by omega⟩ true :=
  classicalRun_moveBit (by omega) (by omega) (by omega) rfl rfl true

-- `copyQueryCodes` XORs selected output wires into `0 .. Q - 1`.
example : copyQueryCodes 3 2 2 [1, 0] = [(false, 0, [4]), (false, 1, [3])] := rfl

example : readBit (classicalRun (copyQueryCodes 3 2 2 [1, 0])
    (fun i : Fin 6 => decide (i.val = 4))) 0 = true := by
  rw [readBit_classicalRun_copyQueryCodes (W := 6) (xBase := 3) (z := 2) (Q := 2)
    [1, 0] (by omega) (by omega)]
  rfl

-- Coherent `.query` on a computational basis ket flips response wire `Q` when `Q` starts `false`.
example : Circuit.eval
    (OracleCircuit.toCircuit 4 (languageOracleTable {[true]} 3 1) [.query])
    (ket ![true, true, false, false]) =
    ket (Function.update ![true, true, false, false] ⟨3, by omega⟩ true) := by
  have h := eval_query_ket_of_response_false (Q := 3) (W := 4) {[true]} (by omega)
    (Y := ![true, true, false, false]) rfl
  have hbit : languageOracleBit {[true]}
      (fun i : Fin 3 => readBit (![true, true, false, false] : Fin 4 → Bool) i.val) = true := by
    have hd : decodeQueryWord (List.ofFn
        (fun i : Fin 3 => readBit (![true, true, false, false] : Fin 4 → Bool) i.val)) =
        some [true] := rfl
    rw [languageOracleBit_eq_of_decodeQueryWord hd]
    simp
  simpa [hbit] using h

end CslibFrontierTests.OracleBQPReplayGates

namespace CslibFrontierTests.OracleBQPSearchBarrier

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

-- On a 0-query family, `sum_sq_languageAcceptProb_plant_sub_le` forces every single-word
-- perturbation `(p_y - p_∅)²` to vanish identically.
example (A₀ : Set (List Bool)) (x : List Bool) (y : Fin 2 → Bool) :
    let zeroQueryFamily : UniformOracleCircuitFamily :=
      { description := fun n ℓ =>
          { width := 2 * n + 1 + ℓ
            queryWidth := 0
            responseWidth := 0
            quantumInputWidth := 0
            outputWidth := 0
            instructions := [] }
        computableInPolyTime_description := by
          open scoped OracleInputSize OracleCircuitDescription in
          have _ : ComputableInPolyTime (fun _ : OracleInputSize => ([] : OracleCircuit))
              encOracleInputSize (encList encOracleGateCode) := .const []
          fun_prop
        wellFormed := fun _ _ => ⟨le_rfl, Nat.zero_le _, Nat.zero_le _, fun _ h => by simp at h⟩ }
    zeroQueryFamily.languageAcceptProb (insert (List.ofFn y) A₀) x =
      zeroQueryFamily.languageAcceptProb A₀ x := by
  intro zeroQueryFamily
  have hsum := sum_sq_languageAcceptProb_plant_sub_le zeroQueryFamily A₀ 2 x
  have hq0 : (zeroQueryFamily.description 0 x.length).instructions.queryCount = 0 := rfl
  rw [hq0, Nat.cast_zero, zero_pow two_ne_zero, mul_zero] at hsum
  have hle : (zeroQueryFamily.languageAcceptProb (insert (List.ofFn y) A₀) x -
      zeroQueryFamily.languageAcceptProb A₀ x) ^ 2 ≤ 0 :=
    (Finset.single_le_sum
      (f := fun y : Fin 2 → Bool =>
        (zeroQueryFamily.languageAcceptProb (insert (List.ofFn y) A₀) x -
          zeroQueryFamily.languageAcceptProb A₀ x) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y)).trans hsum
  have h0 : (zeroQueryFamily.languageAcceptProb (insert (List.ofFn y) A₀) x -
      zeroQueryFamily.languageAcceptProb A₀ x) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

-- Concrete positive/negative witnesses for `unaryLengthLanguage` and non-vacuous BBBV threshold
-- at `T = 1, n = 8` (`144 * 1^2 < 2^8`).
example :
    [true, true] ∈ unaryLengthLanguage {[false, true]} ∧
    [true, true] ∉ unaryLengthLanguage {[true]} ∧
    144 * 1 ^ 2 < 2 ^ 8 := by
  refine ⟨⟨fun b hb => by simpa using hb, [false, true], rfl, rfl⟩, ?_, by decide⟩
  rintro ⟨-, w, hw, hlen⟩
  rw [Set.mem_singleton_iff.mp hw] at hlen
  exact absurd hlen (by decide)

end CslibFrontierTests.OracleBQPSearchBarrier
