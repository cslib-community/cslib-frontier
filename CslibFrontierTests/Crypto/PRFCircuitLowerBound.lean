/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PseudorandomFunction.CircuitLowerBound
import CslibFrontier.Crypto.Negligible.Basic

set_option linter.privateModule false

/-!
# Tests for the `2n - 2` `B₂`-circuit lower bound on pseudorandom functions

This file exercises the critical-path API (`CslibFrontier/Computability/Circuit/CriticalPath.lean`
and
`CslibFrontier/Computability/Circuit/Boolean/CriticalPath.lean`) and the unconditional `2n - 2`
`B₂`-circuit lower bound for pseudorandom functions
(`CslibFrontier/Crypto/Computational/PseudorandomFunction/CircuitLowerBound.lean`):

1. **Tightness of Lemma 7.4 at `2n - 2`**: an explicit `2`-gate `NoDeadGates` `B₂` circuit on `2`
   inputs with no isolated variables and disjoint critical paths of size `2 = 2 * 2 - 2`.
2. **Concrete completeness of both distinguishers**:
   * `isolatedVarDistinguisher` accepts `x ↦ x 0` on `BitString 2` with probability `1`;
   * `criticalPathDistinguisher` accepts `x ↦ x 0 ^^ x 1` on `BitString 2` (computed by a `1`-gate
     `NoDeadGates` circuit without isolated variables whose critical paths intersect at gate `0`)
     with probability `1`.
3. **Refuting an insecure candidate via Theorem 7.5**: the one-time-pad XOR family
   `key, query ↦ List.zipWith xor key query` has `B₂`-complexity at most `1` on its first output
   bit for every key, so `PseudorandomFunction.eventually_exists_key_two_mul_sub_two_le_complexity`
   rules out `PseudorandomFunction xorFamily`.
4. **Unconditional non-vacuity**: `booleanPRF_uniform` verifies that
   `fun n => PMF.uniformOfFintype (BooleanFunction n)` satisfies `BooleanPRF` unconditionally
   (with no cryptographic assumption).
-/

namespace CslibFrontierTests.Crypto.PRFCircuitLowerBound

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability

/-! ### 1. Tightness of Lemma 7.4 (`2 * n - 2` gates at `n = 2`, `m = 1`) -/

/-- Binary AND operation in `fullSignature 2 Bool`. -/
def opAnd : (fullSignature 2 Bool).Op :=
  .fn fun v => v 0 && v 1

/-- Binary XOR operation in `fullSignature 2 Bool`. -/
def opXor : (fullSignature 2 Bool).Op :=
  .fn fun v => v 0 ^^ v 1

/-- Explicit `2`-gate `B₂` circuit on `2` inputs: gate `0` computes `x 0 && x 1`, gate `1`
computes `x 0 ^^ gate 0`, and output `0` reads `gate 1`. -/
abbrev tightCircuit : Circuit (fullSignature 2 Bool) 2 1 where
  program :=
    (Program.empty.gate ⟨opAnd, ![.input 0, .input 1]⟩).gate
      ⟨opXor, ![.input 0, .gate 0]⟩
  outputs := fun _ => .gate 1

example : tightCircuit.NoDeadGates := by decide
example : ¬ tightCircuit.HasIsolatedVar := by decide
example : tightCircuit.criticalPath 0 = [.input 0] := by decide
example : tightCircuit.criticalPath 1 = [.input 1, .gate 0, .gate 1] := by decide
example : Disjoint (tightCircuit.criticalPath 0).toFinset
    (tightCircuit.criticalPath 1).toFinset := by decide

/-- Lemma 7.4 is tight on `tightCircuit`: `2 * 2 - 2 * 1 = 2 = tightCircuit.size`. -/
theorem tightCircuit_attains_lower_bound :
    2 * 2 - 2 * 1 = tightCircuit.size ∧
      2 * 2 - 2 * 1 ≤ tightCircuit.size := by
  refine ⟨rfl, tightCircuit.two_mul_sub_two_mul_le_size (by decide) (by decide) (by decide) ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · decide
  · decide
  · exact absurd rfl hij

/-! ### 2. Concrete completeness of `isolatedVarDistinguisher` and `criticalPathDistinguisher` -/

/-- Two-input projection `x ↦ x 0`, leaving coordinate `1` isolated. -/
def proj0 (x : BitString 2) : Bool := x 0

/-- Wiring circuit on `2` inputs outputting `.input 0` (leaving `.input 1` isolated). -/
def proj0Circuit : Circuit (fullSignature 2 Bool) 2 1 :=
  Circuit.wiring (fullSignature 2 Bool) (fun _ => 0)

theorem proj0Circuit_hasIsolatedVar : proj0Circuit.HasIsolatedVar := by decide

theorem succProbability_isolatedVarDistinguisher_proj0 :
    Game.succProbability (evalBooleanOracle isolatedVarDistinguisher 2 proj0) = 1 := by
  refine succProbability_isolatedVarDistinguisher_of_hasIsolatedVar (by decide) ?_
    proj0Circuit_hasIsolatedVar
  rw [Circuit.computes_single_iff]
  intro x
  rfl

/-- Two-input parity `x ↦ x 0 ^^ x 1`. -/
def parity2 (x : BitString 2) : Bool := x 0 ^^ x 1

/-- Single-gate `NoDeadGates` `B₂` circuit computing `parity2`. -/
abbrev xorCircuit : Circuit (fullSignature 2 Bool) 2 1 where
  program := Program.empty.gate ⟨opXor, ![.input 0, .input 1]⟩
  outputs := fun _ => .gate 0

example : xorCircuit.NoDeadGates := by decide
example : ¬ xorCircuit.HasIsolatedVar := by decide
example : xorCircuit.criticalPath 0 = [.input 0, .gate 0] := by decide
example : xorCircuit.criticalPath 1 = [.input 1, .gate 0] := by decide

/-- On `xorCircuit`, `exists_bottleneck_of_not_disjoint_criticalPath` witnesses gate `0`
(`opXor`) with distinct input slots `tx ≠ ty` factoring `xorCircuit.eval fullInterpretation`. -/
private theorem xorCircuit_bottleneck_witness :
    ∃ (G : Fin xorCircuit.size)
        (tx ty : Fin ((fullSignature 2 Bool).Arity (xorCircuit.program.lines G).op)),
      (xorCircuit.program.lines G).op = opXor ∧ tx ≠ ty ∧
      ∃ f₁ f₂ f₃ : Bool → Bool, ∀ bx by_ : Bool,
        xorCircuit.eval fullInterpretation
          (Function.update (Function.update (fun _ => false) 0 bx) 1 by_) 0 =
          f₁ (fullInterpretation (xorCircuit.program.lines G).op
            fun t => if t = tx then f₂ bx else f₃ by_) := by
  obtain ⟨G, tx, ty, -, -, -, -, htxy, hbot⟩ :=
    xorCircuit.exists_bottleneck_of_not_disjoint_criticalPath
      (by decide) (by decide) (by decide : (0 : Fin 2) ≠ 1) (by decide)
  obtain ⟨f₁, f₂, f₃, hf⟩ := hbot fullInterpretation (fun _ => false)
  exact ⟨G, tx, ty, by fin_cases G; rfl, htxy, f₁, f₂, f₃, fun bx by_ => (hf bx by_).2⟩

/-- Single binary constant-`0` signature showing `NoDeadGates` cannot be dropped from the
gate-witnessed bottleneck theorem even over `ℕ`. -/
private abbrev constZeroSig : Signature where
  Op := Unit
  Arity _ := 2

/-- A `1`-gate fan-in-`2` circuit with intersecting critical paths whose only gate is dead
(outputs `.input 0`), falsifying the gate-witnessed bottleneck conclusion over `ℕ`. -/
private abbrev deadConstZeroCircuit : Circuit constZeroSig 2 1 where
  program := Program.empty.gate ⟨(), ![.input 0, .input 1]⟩
  outputs := fun _ => .input 0

example : ¬ deadConstZeroCircuit.NoDeadGates := by decide
example : ¬ Disjoint (deadConstZeroCircuit.criticalPath 0).toFinset
    (deadConstZeroCircuit.criticalPath 1).toFinset := by decide

private theorem deadConstZeroCircuit_not_bottleneck :
    ¬ ∃ (G : Fin deadConstZeroCircuit.size)
        (tx ty : Fin (constZeroSig.Arity (deadConstZeroCircuit.program.lines G).op)),
      Wire.gate G ∈ deadConstZeroCircuit.criticalPath 0 ∧
      Wire.gate G ∈ deadConstZeroCircuit.criticalPath 1 ∧
      tx ≠ ty ∧
      ∀ (ρ : Fin 2 → ℕ), ∃ f₁ f₂ f₃ : ℕ → ℕ, ∀ bx by_ : ℕ,
        deadConstZeroCircuit.eval (fun _ _ => (0 : ℕ))
          (Function.update (Function.update ρ 0 bx) 1 by_) 0 =
          f₁ ((fun _ _ => (0 : ℕ)) (deadConstZeroCircuit.program.lines G).op
            fun t => if t = tx then f₂ bx else f₃ by_) := by
  rintro ⟨G, tx, -, -, -, -, hbot⟩
  obtain ⟨f₁, f₂, f₃, hf⟩ := hbot (fun _ => 0)
  have h0 : (0 : ℕ) = f₁ 0 := by simpa [Circuit.eval, Program.trace] using hf 0 0
  have h1 : (1 : ℕ) = f₁ 0 := by simpa [Circuit.eval, Program.trace] using hf 1 0
  exact Nat.zero_ne_one (h0.trans h1.symm)

theorem succProbability_criticalPathDistinguisher_parity2 :
    Game.succProbability (evalBooleanOracle criticalPathDistinguisher 2 parity2) = 1 := by
  refine succProbability_criticalPathDistinguisher_of_not_disjoint_criticalPath
    (C := xorCircuit) (by decide) ?_ (by decide) ?_
  · rw [Circuit.computes_single_iff]
    intro x
    rfl
  · intro hpair
    have hd : Disjoint (xorCircuit.criticalPath 0).toFinset
        (xorCircuit.criticalPath 1).toFinset := hpair (by decide : (0 : Fin 2) ≠ 1)
    exact absurd hd (by decide)

/-! ### 3. Refuting one-time-pad XOR as a `PseudorandomFunction` via Theorem 7.5 -/

/-- Keyed bitwise XOR (`key, query ↦ List.zipWith xor key query`). -/
def xorFamily (key query : List Bool) : List Bool :=
  List.zipWith xor key query

/-- Every unary Boolean operation on `1` input is computed by a `1`-gate `B₂` circuit. -/
theorem complexity_unary_one_le_one (b : Bool) :
    complexity (fullInterpretation (k := 2)) (single fun y : BitString 1 => b ^^ y 0) ≤ 1 := by
  let c : Circuit (fullSignature 2 Bool) 1 1 :=
    { program := Program.empty.gate ⟨.fn fun v => b ^^ v 0, ![.input 0, .input 0]⟩
      outputs := fun _ => .gate 0 }
  have hc : c.Computes (fullInterpretation (k := 2)) (single fun y : BitString 1 => b ^^ y 0) := by
    rw [Circuit.computes_single_iff]
    intro y
    rfl
  exact complexity_le_of_computes c hc

/-- For `1 ≤ n` and any `key : BitString n`, the first-bit restriction of `xorFamily` has `B₂`
circuit complexity at most `1`. -/
theorem complexity_restriction_xorFamily_le_one {n : ℕ} (hn : 1 ≤ n) (key : BitString n) :
    complexity (fullInterpretation (k := 2))
      (single (KabanetsCai.restriction (xorFamily (List.ofFn key)) n n)) ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrestr : KabanetsCai.restriction (xorFamily (List.ofFn key)) (m + 1) (m + 1) =
      fun z : BitString (m + 1) => key 0 ^^ z 0 := by
    funext z
    simp [KabanetsCai.restriction, xorFamily, List.ofFn_succ]
  rw [hrestr]
  have hle := complexity_single_unary_le (I := fullInterpretation (k := 2))
    (fun bit => key 0 ^^ bit) (fun z : BitString (m + 1) => z 0)
  rw [complexity_single_proj, Nat.zero_add] at hle
  exact hle.trans (complexity_unary_one_le_one (key 0))

/-- Theorem 7.5 refutes `PseudorandomFunction xorFamily`: every key has `B₂`-circuit complexity
at most `1 < 2 * n - 2` for `n ≥ 3`. -/
theorem not_pseudorandomFunction_xorFamily : ¬ PseudorandomFunction xorFamily := by
  intro hprf
  have hev := hprf.eventually_exists_key_two_mul_sub_two_le_complexity.and
    (Filter.eventually_ge_atTop 3)
  obtain ⟨n, ⟨key, hlow⟩, hn3⟩ := hev.exists
  have hup := complexity_restriction_xorFamily_le_one (by omega : 1 ≤ n) key
  omega

/-! ### 4. Unconditional `BooleanPRF` instance -/

/-- Because `BooleanPRF` imposes no efficient sampling or evaluation condition, the uniform random
Boolean function ensemble satisfies it unconditionally. -/
private theorem booleanPRF_uniform :
    BooleanPRF (fun n => PMF.uniformOfFintype (BooleanFunction n)) := by
  intro adversary _
  simp only [booleanPRFRealGame, booleanPRFIdealGame, Game.advantage_self]
  exact negligible_zero

/-! ### 5. Concrete downstream distinguisher and helper witnesses -/

/-- Minimal distinguisher querying the all-zero `n`-bit string and returning its first bit. -/
private def zeroQueryAdv : OracleDistinguisher := fun n _ => do
  let r ← ProbOracleComp.query ((), List.replicate n false)
  pure (r.headD false)

/-- Concrete witnesses for `booleanOracle`, `insertBitAt`, `spliceOne`, `spliceTwo`,
`firstBitQuery`, and `firstBitDistinguisher`. -/
example :
    booleanOracle 2 proj0 [true, false] = [true] ∧
    booleanOracle 2 proj0 [] = [] ∧
    insertBitAt [false, true] 1 true = [false, true, true] ∧
    spliceOne 2 1 0 true = [false, true] ∧
    spliceTwo 3 0 2 1 true false = [true, true, false] ∧
    evalBooleanOracle zeroQueryAdv 2 proj0 = PMF.pure false ∧
    ProbComp.eval ((firstBitDistinguisher zeroQueryAdv 2 []).run fun req =>
      pure (if req.2.length = 2 then booleanOracle 2 (fun x => !x 0) req.2 ++ [false] else [])) =
        PMF.pure true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [evalBooleanOracle, ProbOracleComp.run, zeroQueryAdv, ProbComp.eval_pure,
      booleanOracle, proj0, BitString.ofList]
  · rw [← evalBooleanOracle_eq_run_firstBit zeroQueryAdv (f := fun x => !x 0)
      (fun q => if q.length = 2 then booleanOracle 2 (fun x => !x 0) q ++ [false] else [])
      (fun q => by simp [booleanOracle]; split_ifs <;> simp)]
    simp [evalBooleanOracle, ProbOracleComp.run, zeroQueryAdv, ProbComp.eval_pure,
      booleanOracle, BitString.ofList]

/-- Concrete accept/reject evaluation of `isolatedVarDistinguisher`, `isoQueries`, `rowEq2`,
and `checkIsoAnswers` on `proj0` (isolated coordinate `1`) versus `parity2` (non-isolated). -/
example :
    (isoQueries 2).length = 8 ∧
    rowEq2 [true, true] 0 = true ∧
    rowEq2 [true, false] 0 = false ∧
    evalBooleanOracle isolatedVarDistinguisher 2 proj0 = PMF.pure true ∧
    evalBooleanOracle isolatedVarDistinguisher 2 parity2 = PMF.pure false ∧
    checkIsoAnswers 2 [true, false, false, true, true, false, false, true] = false := by
  refine ⟨by decide, rfl, rfl, ?_, ?_, by decide⟩
  · rw [evalBooleanOracle_isolatedVarDistinguisher]
    rfl
  · rw [evalBooleanOracle_isolatedVarDistinguisher]
    rfl

/-- Concrete accept/reject evaluation of `criticalPathDistinguisher`, `critQueries`,
`isAnd4`, `isXor4`, `QuadBool`, `quadAt`, `rowNotAnd4`, `rowNotXor4`, and `checkCritAnswers`. -/
example :
    let and2 : BooleanFunction 2 := fun x => x 0 && x 1
    let q : QuadBool := quadAt 2 0 1 parity2 0
    q = (false, true, true, false) ∧
    (critQueries 2).length = 32 ∧
    isAnd4 false false false true = true ∧
    isXor4 false true true false = true ∧
    rowNotAnd4 [false, true, true, false] 0 = true ∧
    rowNotXor4 [false, true, true, false] 0 = false ∧
    evalBooleanOracle criticalPathDistinguisher 2 parity2 = PMF.pure true ∧
    evalBooleanOracle criticalPathDistinguisher 2 and2 = PMF.pure true ∧
    evalBooleanOracle criticalPathDistinguisher 1 (fun _ => false) = PMF.pure false ∧
    checkCritAnswers 2
      (List.replicate 8 false ++ [false, false, false, true, false, true, true, false]) =
        false := by
  refine ⟨rfl, by decide, rfl, rfl, rfl, rfl, ?_, ?_, ?_, by decide⟩
  · rw [evalBooleanOracle_criticalPathDistinguisher]
    rfl
  · rw [evalBooleanOracle_criticalPathDistinguisher]
    rfl
  · rw [evalBooleanOracle_criticalPathDistinguisher]
    rfl

end CslibFrontierTests.Crypto.PRFCircuitLowerBound
