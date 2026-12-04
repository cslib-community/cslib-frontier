/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Oracle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tests: oracle AC⁰[p] circuits with fan-in bounds level by level

A negation followed by an oracle gate separates the two readings of levels: with negations free
the oracle gate is on level one, and if every gate counts it is on level two. The cost `0` is not
a level cost. Lemma 41 gives, at polynomial size, degree `O(log n) ^ d · ∏ O i` and error below a
quarter. In the lower bound for majority the level bounds must be at least one, since two gates
compute majority with the bound `0` on level one, and constant level bounds satisfy its
hypotheses.
-/

namespace CslibFrontierTests.OracleModGates

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Asymptotics Filter Finset

/-- A negation followed by an oracle gate on one argument. -/
private def notQueryProgram : Program modOracleSignature 1 2 :=
  ((Program.empty : Program modOracleSignature 1 0).gate
    ⟨.base (.ac .not), fun _ => .input 0⟩).gate ⟨.query 1, fun _ => .gate 0⟩

/-- The circuit of `notQueryProgram`, with the oracle gate as output. -/
private def notQuery : Circuit modOracleSignature 1 1 :=
  ⟨notQueryProgram, fun _ => .gate 1⟩

example (A : Language Bool) (x : Fin 1 → Bool) :
    notQuery.eval (modOracleInterpretation 2 A) x 0 = A.slice 1 (fun _ => !x 0) :=
  rfl

/-- The levels with negations free: negations cost nothing and every other gate one level. -/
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

/-- Charging nothing is not a level cost: a conjunction of one argument must cost a level. -/
example : ¬ ModOracleOp.IsLevelCost 0 := fun h =>
  Nat.not_succ_le_zero 0 (h (.base (.ac (.and 1))) (by simp) one_ne_zero)

/-- With negations free the oracle gate is on level one. -/
example : OracleFanInByLevel notQueryProgram negationFree fun i => if i = 1 then 1 else 0 := by
  intro k q h
  match k, h with
  | 0, h => cases h
  | 1, h =>
    cases h
    decide

/-- If every gate counts it is on level two, and the same bounds fail. -/
example : ¬ OracleFanInByLevel notQueryProgram 1 fun i => if i = 1 then 1 else 0 := fun h =>
  absurd (h 1 1 rfl) (by decide)

/-- Lemma 41 in the source's form: at polynomial size and for level bounds at least one, the
degree is `O(log n) ^ d · ∏ O i` and the error is below a quarter. Here every gate counts. -/
example {n c d : ℕ} (A : Language Bool) (O : ℕ → ℕ) (hO : ∀ i ∈ Finset.Icc 1 d, 1 ≤ O i)
    (C : Circuit modOracleSignature n 1) (hdepth : C.depth ≤ d) (hsize : C.size ≤ n ^ c + c)
    (hfan : OracleFanInByLevel C.program 1 O) :
    ∃ Q ∈ lowDegree (ZMod 2) (Fin n)
        ((Nat.log 2 (n ^ c + c) + 3) ^ d * ∏ i ∈ Finset.Icc 1 d, O i),
      4 * #{x | Q x ≠ bitVal (ZMod 2) (C.eval (modOracleInterpretation 2 A) x 0)} < 2 ^ n := by
  set ℓ := Nat.log 2 (n ^ c + c) + 3 with hℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨Q, hQ, herr⟩ := Smolensky.exists_lowDegree_approx_modOracle hℓ1 A (cost := 1)
    (fun _ _ _ => le_rfl) O C hfan
  refine ⟨Q, lowDegree_mono ?_ hQ, ?_⟩
  · rw [C.depthWith_one]
    refine (prod_le_prod_of_subset_of_one_le (Icc_subset_Icc_right hdepth)
      fun _ _ _ => hℓ1.trans (le_max_left _ _)).trans ?_
    refine (prod_le_prod fun i hi => max_le (Nat.le_mul_of_pos_right _ (hO i hi))
      (Nat.le_mul_of_pos_left _ hℓ1)).trans_eq ?_
    rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  · have hlt : 4 * C.size < 2 ^ ℓ := by
      have h := Nat.lt_pow_succ_log_self Nat.one_lt_two (n ^ c + c)
      have h2 : 2 ^ ℓ = 4 * 2 ^ (Nat.log 2 (n ^ c + c)).succ := by
        rw [hℓ, Nat.succ_eq_add_one, pow_add, pow_add]
        ring
      omega
    by_contra hcon
    have h1 := (Nat.mul_le_mul_right (2 ^ ℓ) (Nat.not_lt.1 hcon)).trans
      ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left 4 herr))
    have h2 := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos n)
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ ℓ)] at h2
    exact absurd (h1.trans_lt h2) (lt_irrefl _)

/-- Constant level bounds satisfy the product condition at every depth. -/
private theorem constant_bounds_isLittleO (d k : ℕ) :
    (fun n : ℕ => (∏ _i ∈ Finset.Icc 1 d, (k : ℝ)) * Real.log n ^ d)
      =o[atTop] fun n : ℕ => Real.sqrt n := by
  simp only [prod_const]
  exact (((isLittleO_log_rpow_rpow_atTop (d : ℝ) one_half_pos).comp_tendsto
    tendsto_natCast_atTop_atTop).congr (fun _ => Real.rpow_natCast _ _)
      fun _ => (Real.sqrt_eq_rpow _).symm).const_mul_left _

/-- A conjunction of the first of `n + 1` bits, then an oracle gate on its value and on the other
`n` bits. -/
private def conjQueryProgram (n : ℕ) : Program modOracleSignature (n + 1) 2 :=
  ((Program.empty : Program modOracleSignature (n + 1) 0).gate
    ⟨.base (.ac (.and 1)), fun _ => .input 0⟩).gate
      ⟨.query (n + 1),
        (Fin.cases (.gate 0) fun i => .input i.succ : Fin (n + 1) → Wire (n + 1) 1)⟩

/-- The bounds `O n i ≥ 1` of the lower bound cannot be dropped: with the bound `0` on level one
the product of the bounds vanishes, and a circuit with two gates and depth two, whose oracle gate
on level two reads every input, computes majority. -/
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

/-- Polynomial size circuits of depth three, every gate counted, with oracle gates of fan-in at
most five do not compute majority at large lengths, whatever the oracle. -/
example (A : Language Bool) :
    ∀ᶠ n : ℕ in atTop, ∀ C : Circuit modOracleSignature n 1,
      C.depth ≤ 3 → C.size ≤ n ^ 2 + 2 → OracleFanInByLevel C.program 1 (fun _ => 5) →
      ¬ C.Computes (modOracleInterpretation 2 A) (single (majority n)) := by
  filter_upwards [Smolensky.eventually_not_computes_majority_of_oracleFanInByLevel (cost := 1)
    (fun _ _ _ => le_rfl) 3 2 (fun _ _ => 5) (fun _ _ _ => by decide)
    (constant_bounds_isLittleO 3 5)] with n h C hdepth
  exact h A C (C.depthWith_one.trans_le hdepth)

end CslibFrontierTests.OracleModGates
