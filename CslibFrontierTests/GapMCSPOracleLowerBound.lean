/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Circuit.Boolean.Oracle.ModGates
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.MCSP.OracleACLowerBound

/-!
# Tests for the `GapMCSP` lower bound against circuits with oracle gates

Theorem 52 (`Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size`) needs its condition on
the fan-in of the oracle gates: a single oracle gate reading all `2 ^ n` bits of the truth table
solves `GapMCSP[n ^ c, n ^ (2 c)]`, and one gate is not more than `2 ^ (n ^ 2) / 8`.
-/

namespace Cslib.GapMCSP.Tests.OracleACLowerBound

open Cslib.Circuits Cslib.Circuits.Boolean Filter Finset

/-- One oracle gate reading all `2 ^ n` input bits. -/
private def oneQuery (n : ℕ) : Circuit modOracleSignature (2 ^ n) 1 :=
  ⟨.gate .empty ⟨.query (2 ^ n), fun i => .input i⟩, fun _ => .gate 0⟩

-- With a suitable oracle, the single gate solves the promise problem.
example (c n : ℕ) (hn : 1 ≤ n) :
    (∀ T, List.ofFn T ∈ yesSet (· ^ c) →
        (oneQuery n).eval (modOracleInterpretation 1 (yesSet (· ^ c))) T 0 = true) ∧
      ∀ T, List.ofFn T ∈ noSet (· ^ (2 * c)) →
        (oneQuery n).eval (modOracleInterpretation 1 (yesSet (· ^ c))) T 0 = false := by
  have heval (T : Fin (2 ^ n) → Bool) :
      (oneQuery n).eval (modOracleInterpretation 1 (yesSet (· ^ c))) T 0 =
        (yesSet (· ^ c)).slice (2 ^ n) T := rfl
  refine ⟨fun T hT => ?_, fun T hT => ?_⟩
  · rw [heval, slice_yesSet_eq_true_iff]
    exact ofFn_mem_yesSet_iff.1 hT
  · rw [heval, Bool.eq_false_iff, Ne, slice_yesSet_eq_true_iff, not_le]
    have h := ofFn_mem_noSet_iff.1 hT
    exact (Nat.pow_le_pow_right hn (by omega : c ≤ 2 * c)).trans_lt h

-- It has depth one, respects the bound `2 ^ n` on the fan-in, and is too small for the conclusion
-- of Theorem 52.
example (n : ℕ) (hn : 2 ≤ n) :
    (oneQuery n).depthWith (fun _ => 1) ≤ 1 ∧
      OracleFanInByLevel (oneQuery n).program (fun _ => 1) (fun _ => 2 ^ n) ∧
      ¬2 ^ n ^ 2 < 8 * (oneQuery n).size := by
  refine ⟨(Circuit.depthWith_le_iff _ _).2 fun _ => ?_, fun (k : Fin 1) q h => ?_, ?_⟩
  · change (Program.empty.gate _).depthsWith (fun _ => 1) (Fin.last 0) ≤ 1
    rw [Program.depthsWith_gate_last, Line.depthWith_eq_cost]
    exact fun _ => rfl
  · obtain rfl := Subsingleton.elim k 0
    have h' : ModOracleOp.query (2 ^ n) = .query q := h
    exact (ModOracleOp.query.inj h').ge
  · have h : 2 ^ 2 ^ 2 ≤ 2 ^ n ^ 2 := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left hn 2)
    change ¬2 ^ n ^ 2 < 8 * 1
    omega

-- The fan-in bound `2 ^ n` on the one level does not meet the condition of Theorem 52.
example : ¬∀ k, ∀ᶠ n in atTop, (∏ _i ∈ Icc 1 1, 2 ^ n) * n ^ k ≤ 2 ^ n := by
  intro h
  obtain ⟨n, h1, h2⟩ := ((h 1).and (eventually_ge_atTop 2)).exists
  simp only [Icc_self, prod_singleton, pow_one] at h1
  have := Nat.mul_le_mul_left (2 ^ n) h2
  have := Nat.two_pow_pos n
  omega

end Cslib.GapMCSP.Tests.OracleACLowerBound
