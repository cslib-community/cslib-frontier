/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of dynamic-round AM/IP and oracle-PPT IP)

import CslibFrontier.Computability.Complexity.Classes.IP.Games.Oracle
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Dynamic-round AM/IP and oracle-PPT IP concrete checks

Exercises `GameShape.mergeProver`, `GameShape.evalRat_insert_zero`, a one-query `FunctionOracleComp`
budget, and `headBitLang` membership in `AMPolyRounds`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.IPPolyOracleRounds

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

private def headBitLang : Set (List Bool) :=
  {w : List Bool | w.headD false = true}

example : [true] ∈ headBitLang ∧ [false] ∉ headBitLang :=
  ⟨rfl, Bool.false_ne_true⟩

example :
    ProbOracleComp.IsQueryBounded
      ((do
        let y ← ProbOracleComp.query ((), [true])
        pure (y.headD false)) : FunctionOracleComp Unit Bool) 1 := by
  dsimp only [ProbOracleComp.IsQueryBounded]
  exact (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query ((), [true]))
    fun _ => .pure _ 0).mono (le_of_eq (Nat.add_zero 1))

private theorem value_matchBit_eq_one :
    GameShape.evalRat true [(.verifier, 1), (.prover, 1)]
      (fun t => if t.getD 0 false = t.getD 1 false then 1 else 0) = 1 := by
  rw [GameShape.evalRat_verifier]
  have hterm : ∀ r : Fin 1 → Bool, GameShape.evalRat true [(.prover, 1)]
      (fun t => if (List.ofFn r ++ t).getD 0 false = (List.ofFn r ++ t).getD 1 false
        then (1 : ℚ) else 0) = 1 := fun r => by
    rw [GameShape.evalRat_prover_true]
    refine le_antisymm (Finset.sup'_le _ _ fun y _ => ?_) ?_
    · simp only [GameShape.evalRat_nil, List.append_nil]
      split_ifs <;> norm_num
    · have hr : (List.ofFn r ++ List.ofFn r).getD 0 false =
          (List.ofFn r ++ List.ofFn r).getD 1 false := by
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.cons_append, List.nil_append,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
      refine le_trans ?_ (Finset.le_sup' (f := fun y : Fin 1 → Bool =>
          GameShape.evalRat true [] fun t => if (List.ofFn r ++ (List.ofFn y ++ t)).getD 0 false =
            (List.ofFn r ++ (List.ofFn y ++ t)).getD 1 false then (1 : ℚ) else 0)
        (Finset.mem_univ r))
      simp only [GameShape.evalRat_nil, List.append_nil, hr, reduceIte, le_refl]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, pow_one, nsmul_eq_mul, mul_one]
  norm_num

example :
    GameShape.mergeProver [(.verifier, 1), (.prover, 2), (.prover, 3), (.verifier, 1)] =
      [(.verifier, 1), (.prover, 5), (.verifier, 1)] ∧
    GameShape.verifierBits ([(.verifier, 1), (.prover, 1)] ++ [(.verifier, 0)]) = 1 ∧
    GameShape.evalRat true ([(.verifier, 1), (.prover, 1)] ++ [(.verifier, 0)])
        (fun t => if t.getD 0 false = t.getD 1 false then 1 else 0) = 1 :=
  ⟨rfl, rfl, by
    rw [show ([(.verifier, 1), (.prover, 1)] : GameShape) ++ [(.verifier, 0)] =
        [(.verifier, 1), (.prover, 1)] ++ (.verifier, 0) :: [] from rfl,
      GameShape.evalRat_insert_zero, List.append_nil]
    exact value_matchBit_eq_one⟩

example :
    ∃ k : ℕ → ℕ, ComputableInPolyTime k encUnary encUnary ∧
      headBitLang ∈ AMPolyRounds encBits k :=
  IP_subset_AMPolyRounds (BPP_subset_IP encBits
    (P_subset_BPP ⟨fun w => w.headD false, by fun_prop, fun _ => Iff.rfl⟩))

end CslibFrontierTests.IPPolyOracleRounds
