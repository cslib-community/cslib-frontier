/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Oracle
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.OracleIteration
import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalCircuit
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Oracle
import CslibFrontier.Computability.Circuit.Boolean.Oracle.Selection
import CslibFrontier.Computability.Circuit.Boolean.PUniform
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Oracle circuit, mod-gate, selection, iteration, and P-uniform circuit tests

Boundary witnesses and non-vacuity checks for oracle circuits and inlining, adaptive oracle
iteration, local oracle-circuit classes, level-bounded oracle AC⁰[p] circuits (including the
two-gate majority counterexample when level-1 bound is zero), selection-round accumulation, and
P-uniform circuits.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleCircuits

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Turing.MultiTapeTM Asymptotics Filter Finset

/-! ### Oracle circuits and inlining -/

private def emptyQuery : Circuit oracleSignature 0 1 :=
  Circuit.oneGate (.query 0) Fin.elim0

example : emptyQuery.eval (oracleInterpretation (0 : Language Bool)) Fin.elim0 0 = false := by
  simp only [emptyQuery, Circuit.eval_oneGate, oracleInterpretation_query,
    Language.slice, List.ofFn_zero, decide_eq_false_iff_not]
  exact Set.notMem_empty _

example : emptyQuery.eval (oracleInterpretation (⊤ : Language Bool)) Fin.elim0 0 = true := by
  simp only [emptyQuery, Circuit.eval_oneGate, oracleInterpretation_query,
    Language.slice, List.ofFn_zero, decide_eq_true_eq]
  trivial

private def unaryQuery : Circuit oracleSignature 1 1 :=
  Circuit.oneGate (.query 1) id

private def adaptiveQuery : Circuit oracleSignature 1 1 :=
  unaryQuery.comp unaryQuery

example (A : Language Bool) (x : BitString 1) :
    adaptiveQuery.eval (oracleInterpretation A) x 0 =
      A.slice 1 (fun _ => A.slice 1 x) := by
  simp [adaptiveQuery, unaryQuery, Circuit.eval_comp, oracleInterpretation]

private def replacements : (q : ℕ) → Circuit signature q 1
  | 0 => Circuit.oneGate (.const false) Fin.elim0
  | _ + 1 => Circuit.wiring signature (fun _ => 0)

private def firstBitLanguage : Language Bool :=
  Language.ofSlices fun n x => (replacements n).eval interpretation x 0

private theorem replacements_correct (q : ℕ) :
    (replacements q).Computes interpretation (single (firstBitLanguage.slice q)) := by
  intro x
  simp only [firstBitLanguage, Language.slice_ofSlices]
  funext i
  exact congrArg ((replacements q).eval interpretation x) (Fin.eq_zero i)

example (x : BitString 1) :
    (inlineOracle adaptiveQuery replacements).eval interpretation x 0 = x 0 := by
  rw [eval_inlineOracle adaptiveQuery replacements_correct]
  simp [adaptiveQuery, unaryQuery, Circuit.eval_comp, oracleInterpretation,
    firstBitLanguage, replacements]

example : (inlineOracle adaptiveQuery replacements).size = 0 ∧
    (inlineOracle emptyQuery replacements).size = 1 := ⟨rfl, rfl⟩

/-! ### Adaptive oracle iteration -/

private def pushAnswer (b : Bool) (x : BitString 2) : BitString 2 := ![b, x 0]

private def xorTable (x : BitString 2) : Bool := x 0 ^^ x 1

example :
    MassProduction.oracleStep xorTable id pushAnswer ![true, false] = ![true, true] ∧
    (MassProduction.oracleStep xorTable id pushAnswer)^[2] ![true, false] = ![false, true] ∧
    (MassProduction.oracleStep xorTable id pushAnswer)^[3] ![false, false] = ![false, false] := by
  decide

/-! ### Local oracle-circuit classes -/

private def oneQuery : Circuit oracleSignature 2 1 := Circuit.oneGate (.query 2) ![0, 1]
private def oneAnd : Circuit oracleSignature 2 1 := Circuit.oneGate (.base .and) ![0, 1]

example : circuitModel.size oneQuery = 1 ∧ circuitModel.queryCount oneQuery = 1 := ⟨rfl, rfl⟩

example : circuitModel.adaptivity oneQuery = 1 := by simp [circuitModel, oneQuery]

example : oneQuery.QueryArityAtMost 2 ∧ ¬ oneQuery.QueryArityAtMost 1 ∧
    oneAnd.QueryArityAtMost 0 ∧ ¬ oneAnd.FanInAtMost 1 := by
  decide

-- Every language lies in `[1, m, 1]–Circuit[1]` using itself as oracle.
example (L : Language Bool) :
    LocalCircuitClass (fun _ => 1) (fun m => m) (fun _ => 1) (fun _ => 1) L {w | w ∉ L} := by
  refine ⟨L, fun m => ⟨Circuit.oneGate (.query m) id, le_rfl, ?_, ?_, ?_, fun x hx => ?_,
    fun x hx => ?_⟩⟩
  · exact (Circuit.cost_program_oneGate (σ := oracleSignature) (.query m) id
      OracleOp.queryWeight).le
  · exact (Circuit.queryArityAtMost_oneGate _ _ _).2 le_rfl
  · simp [circuitModel]
  · simpa [circuitModel] using hx
  · simp only [circuitModel, Circuit.eval_oneGate, oracleInterpretation_query]
    exact Bool.eq_false_iff.2 fun h => hx (Language.slice_eq_true_iff.1 h)

/-! ### Oracle AC⁰[p] circuits with level-by-level fan-in bounds -/

private def notQueryProgram : Program modOracleSignature 1 2 :=
  ((Program.empty : Program modOracleSignature 1 0).gate
    ⟨.base (.ac .not), fun _ => .input 0⟩).gate ⟨.query 1, fun _ => .gate 0⟩

private def negationFree : ModOracleOp → ℕ
  | .base (.ac op) => Unbounded.andOrCost op
  | _ => 1

example : ModOracleOp.IsLevelCost negationFree := by
  rintro ((op | m) | q) hnot -
  · cases op with
    | not => exact absurd rfl hnot
    | and m => exact le_rfl
    | or m => exact le_rfl
  all_goals exact le_rfl

example : ¬ ModOracleOp.IsLevelCost 0 := fun h =>
  Nat.not_succ_le_zero 0 (h (.base (.ac (.and 1))) (by simp) one_ne_zero)

-- With negations free the oracle gate sits on level 1; counting every gate puts it on level 2.
example : OracleFanInByLevel notQueryProgram negationFree fun i => if i = 1 then 1 else 0 := by
  intro k q h
  match k, h with
  | 0, h => cases h
  | 1, h =>
    cases h
    decide

example : ¬ OracleFanInByLevel notQueryProgram 1 fun i => if i = 1 then 1 else 0 := fun h =>
  absurd (h 1 1 rfl) (by decide)

private theorem constant_bounds_isLittleO (d k : ℕ) :
    (fun n : ℕ => (∏ _i ∈ Finset.Icc 1 d, (k : ℝ)) * Real.log n ^ d)
      =o[atTop] fun n : ℕ => Real.sqrt n := by
  simp only [prod_const]
  exact (((isLittleO_log_rpow_rpow_atTop (d : ℝ) one_half_pos).comp_tendsto
    tendsto_natCast_atTop_atTop).congr (fun _ => Real.rpow_natCast _ _)
      fun _ => (Real.sqrt_eq_rpow _).symm).const_mul_left _

private def conjQueryProgram (n : ℕ) : Program modOracleSignature (n + 1) 2 :=
  ((Program.empty : Program modOracleSignature (n + 1) 0).gate
    ⟨.base (.ac (.and 1)), fun _ => .input 0⟩).gate
      ⟨.query (n + 1),
        (Fin.cases (.gate 0) fun i => .input i.succ : Fin (n + 1) → Wire (n + 1) 1)⟩

-- The bounds `O n i ≥ 1` cannot be dropped: with bound `0` on level 1, two gates compute majority.
example (n : ℕ) : ∃ (A : Language Bool) (C : Circuit modOracleSignature (n + 1) 1),
    C.depth ≤ 2 ∧ C.size = 2 ∧
      OracleFanInByLevel C.program 1 (fun i => if i = 1 then 0 else n + 1) ∧
      C.Computes (modOracleInterpretation 2 A) (single (majority (n + 1))) := by
  refine ⟨.ofSlices fun m => majority m, ⟨conjQueryProgram n, fun _ => .gate 1⟩, ?_, rfl, ?_, ?_⟩
  · rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
    intro _
    change (conjQueryProgram n).depthsWith 1 (Fin.last 1) ≤ 2
    rw [conjQueryProgram, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    refine Nat.add_le_add_right (Finset.sup_le fun (a : Fin (n + 1)) _ => ?_) 1
    induction a using Fin.cases with
    | zero =>
      change ((Program.empty : Program modOracleSignature (n + 1) 0).gate
        ⟨.base (.ac (.and 1)), fun _ => .input 0⟩).depthsWith 1 (Fin.last 0) ≤ 1
      rw [Program.depthsWith_gate_last, Line.depthWith_eq_cost]
      · exact le_rfl
      · exact fun _ => rfl
    | succ i => exact Nat.zero_le _
  · intro k q h
    match k, h with
    | 0, h => cases h
    | 1, h =>
      cases h
      have h0 : 1 ≤ (conjQueryProgram n).depthsWith 1 0 :=
        (conjQueryProgram n).cost_le_depthsWith 1 0
      have h1 : (conjQueryProgram n).depthsWith 1 0 + 1 ≤ (conjQueryProgram n).depthsWith 1 1 :=
        (conjQueryProgram n).wireDepthsWith_lines_add_le 1 1 (0 : Fin (n + 1))
      change n + 1 ≤ if (conjQueryProgram n).depthsWith 1 1 = 1 then 0 else n + 1
      rw [ite_eq_right (by omega : (conjQueryProgram n).depthsWith 1 1 ≠ 1)]
  · intro x
    funext _
    have hargs (a : Fin (n + 1)) :
        ((Program.empty : Program modOracleSignature (n + 1) 0).gate
          ⟨.base (.ac (.and 1)), fun _ => .input 0⟩).trace
            (modOracleInterpretation 2 (.ofSlices fun m => majority m)) x
            ((Fin.cases (.gate 0) fun i => .input i.succ : Fin (n + 1) → Wire (n + 1) 1) a) =
          x a := by
      induction a using Fin.cases with
      | zero =>
        change decide (∀ _ : Fin 1, x 0 = true) = x 0
        simp
      | succ i => rfl
    change (Language.ofSlices fun m => majority m).slice (n + 1) _ = majority (n + 1) x
    rw [Language.slice_ofSlices]
    exact congrArg (majority (n + 1)) (funext hargs)

example (A : Language Bool) :
    ∀ᶠ n : ℕ in atTop, ∀ C : Circuit modOracleSignature n 1,
      C.depth ≤ 3 → C.size ≤ n ^ 2 + 2 → OracleFanInByLevel C.program 1 (fun _ => 5) →
      ¬ C.Computes (modOracleInterpretation 2 A) (single (majority n)) := by
  filter_upwards [Smolensky.eventually_not_computes_majority_of_oracleFanInByLevel (cost := 1)
    (fun _ _ _ => le_rfl) 3 2 (fun _ _ => 5) (fun _ _ _ => by decide)
    (constant_bounds_isLittleO 3 5)] with n h C hdepth
  exact h A C (C.depthWith_one.trans_le hdepth)

/-! ### Selection rounds of oracle gates -/

private def bitsOf (n : ℕ) (y : Fin (2 ^ n)) : Fin n → Bool := fun b => y.val.testBit b

private def pairSrc (n E : ℕ) (y : Fin (2 ^ n)) : Fin (n + 1) → Source (2 ^ n + E) :=
  Fin.lastCases (.inl (Fin.castAdd E y)) fun b => .inr (bitsOf n y b)

private def querySrc (n E : ℕ) (y : Fin (2 ^ n)) : Fin (n + 1 + E) → Source (2 ^ n + E) :=
  Fin.append (pairSrc n E y) fun e => .inl (Fin.natAdd (2 ^ n) e)

private def toyRound (n E : ℕ) : Circuit oracleSignature (2 ^ n + E) (2 ^ n + E + (n + 1)) :=
  selectionRound (querySrc n E) (pairSrc n E) (pairSrc n E ⟨0, Nat.two_pow_pos n⟩)

private theorem val_pairSrc (n E : ℕ) (y : Fin (2 ^ n)) (x : BitString (2 ^ n + E)) :
    substitute (pairSrc n E y) x = Fin.lastCases (x (Fin.castAdd E y)) (bitsOf n y) := by
  funext b
  induction b using Fin.lastCases <;> simp [pairSrc, substitute]

private theorem toyRound_pair (n E : ℕ) (O : Language Bool) (x : BitString (2 ^ n + E)) :
    ∃ y : Fin (2 ^ n),
      selectedWord O (querySrc n E) (pairSrc n E) (pairSrc n E ⟨0, Nat.two_pow_pos n⟩) x =
        Fin.lastCases (x (Fin.castAdd E y)) (bitsOf n y) :=
  selectedWord_prop
    (P := fun v => ∃ y : Fin (2 ^ n), v = Fin.lastCases (x (Fin.castAdd E y)) (bitsOf n y))
    O _ _ _ x ⟨_, val_pairSrc n E _ x⟩ fun y _ => ⟨y, val_pairSrc n E y x⟩

private def toyChain (n R : ℕ) : Circuit oracleSignature (2 ^ n) (2 ^ n + (n + 1) * R) :=
  Circuit.accumulate (fun r => toyRound n ((n + 1) * r)) R

private theorem eval_toyRound (n : ℕ) (O : Language Bool) (r : ℕ)
    (y : BitString (2 ^ n + (n + 1) * r)) :
    (toyRound n ((n + 1) * r)).eval (oracleInterpretation O) y =
      Fin.append y (selectedWord O (querySrc n _) (pairSrc n _)
        (pairSrc n _ ⟨0, Nat.two_pow_pos n⟩) y) :=
  eval_selectionRound _ _ _ O y

example (n R : ℕ) (O : Language Bool) (T : BitString (2 ^ n)) {r : ℕ} (hr : r < R) :
    ∃ y : Fin (2 ^ n), ∀ b : Fin (n + 1),
      (toyChain n R).eval (oracleInterpretation O) T
          ⟨2 ^ n + (n + 1) * r + b, by
            have := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt hr)
            rw [Nat.mul_succ] at this
            omega⟩ =
        Fin.lastCases (T y) (bitsOf n y) b := by
  obtain ⟨y, hy⟩ := toyRound_pair n _ O ((toyChain n r).eval (oracleInterpretation O) T)
  refine ⟨y, fun b => ?_⟩
  rw [toyChain, Circuit.eval_accumulate_block (eval_toyRound n O) T hr b, ← toyChain, hy]
  have hT := Circuit.eval_accumulate_input (eval_toyRound n O) T r y
  rw [← toyChain] at hT
  exact congrFun (congrArg (fun t => Fin.lastCases (motive := fun _ => Bool) t (bitsOf n y)) hT) b

example (n R : ℕ) :
    (toyChain n R).program.cost OracleOp.queryWeight = R * 2 ^ n ∧
    (toyChain n R).depthWith OracleOp.queryWeight ≤ R ∧
    (toyChain n R).size ≤ R * (2 ^ n * (3 * n + 7)) ∧
    (toyChain n R).FanInAtMost (max (n + 1 + (n + 1) * R) 2) := by
  refine ⟨by simp [toyChain, Circuit.cost_program_accumulate, toyRound],
    by simpa [toyChain, toyRound] using
      Circuit.depthWith_accumulate_le _ _ (fun r _ => depthWith_selectionRound_le _ _ _), ?_,
    Circuit.fanInAtMost_accumulate _ fun _ hr => (fanInAtMost_selectionRound _ _ _).mono <|
      max_le_max (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr.le) _) le_rfl⟩
  simp only [toyChain, Circuit.size_accumulate, toyRound, size_selectionRound, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  refine Nat.mul_le_mul_left R ?_
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  nlinarith

/-! ### P-uniform circuit non-vacuity -/

private def trueGate (n : ℕ) : Circuit signature n 1 :=
  Circuit.oneGate (σ := signature) (Op.const true) Fin.elim0

example : (Set.univ : Language Bool) ∈ PUniformSIZE fun _ => 1 := by
  have hp : PUniform trueGate :=
    Circuit.computableCircuitCode_of_computableInPolyTime
      (Circuit.computableInPolyTime_code_oneGate (σ := signature) (encOp := encOp)
        (Op.const true) ComputableInPolyTime.unary_to_binary fun j => Fin.elim0 j)
  exact ⟨trueGate, hp, Eventually.of_forall fun n =>
    ⟨le_of_eq (by simp [trueGate]), fun x => ⟨fun _ => trivial, fun _ => rfl⟩⟩⟩

end CslibFrontierTests.OracleCircuits
