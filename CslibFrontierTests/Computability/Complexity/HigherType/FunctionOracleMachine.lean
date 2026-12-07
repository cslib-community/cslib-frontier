/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.HigherType.FunctionOracleMachine

/-! # Tests for deterministic function-oracle machines -/

public section

namespace CslibFrontierTests.Computability.Complexity.HigherType.FunctionOracleMachine

open Turing Turing.MultiTapeTM Cslib.Complexity.HigherType

/-- Smoke test for Cobham's smash operation on concrete inputs (`3.size = 2`, `5.size = 3`). -/
example : smash 3 5 = 64 ∧ (smash 3 5).size = 7 :=
  ⟨by decide, by rw [size_smash]; decide⟩

/-- Concrete two-stage state `Bool × ℕ`: `(false, v)` queries the oracle on `v` and transitions to
`(true, f v)`, after which `(true, w)` halts with `w`. -/
def singleQueryMachine : FunctionOracleMachine (Bool × ℕ) where
  encState := encProd encBool encNat
  init x := (false, x)
  step s := if s.1 then .halt s.2 else .query s.2 (true, 0)
  resume _ ans := (true, ans)
  init_poly := (ComputableInPolyTime.const false).prod ComputableInPolyTime.id'
  step_poly :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.fst encBool encNat)
      (computableInPolyTime_oracleAction_halt (ComputableInPolyTime.snd encBool encNat))
      (computableInPolyTime_oracleAction_query
        (ComputableInPolyTime.snd encBool encNat)
        ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.const 0)))
  resume_poly :=
    (ComputableInPolyTime.const true).prod
      (ComputableInPolyTime.snd (encProd encBool encNat) encNat)

/-- Second-order polynomial cost bound `4 · |f|(|x|) + 5 · |x| + 20` for `singleQueryMachine`. -/
def singleQueryBound : SecondOrderPoly :=
  .add (.add (.mul (.const 4) (.apply .var)) (.mul (.const 5) .var)) (.const 20)

/-- `singleQueryMachine` computes oracle application `(f, x) ↦ f x` within `singleQueryBound`. -/
theorem singleQueryMachine_computesInCost :
    singleQueryMachine.ComputesInCost (fun f x => f x) singleQueryBound := by
  intro f x
  refine ⟨2, ?_, ?_⟩
  · simp [FunctionOracleMachine.run, FunctionOracleMachine.runFrom,
      FunctionOracleMachine.initialRunState, FunctionOracleMachine.stepRunState,
      singleQueryMachine]
  · have hf : (f x).size ≤ oracleLength f x.size := size_apply_le_oracleLength f le_rfl
    have hbool : ∀ b : Bool, (encBool b).length = 1 := by decide
    simp only [FunctionOracleMachine.run, FunctionOracleMachine.runFrom, Function.iterate_succ,
      Function.iterate_zero, Function.id_def, Function.comp_apply,
      FunctionOracleMachine.initialRunState, FunctionOracleMachine.stepRunState,
      singleQueryMachine, ↓reduceIte, Bool.false_eq_true, length_encProd, hbool, encNat_apply,
      Nat.size_eq_bits_len, Nat.size_zero, singleQueryBound, SecondOrderPoly.eval]
    omega

/-- Concrete execution check: `singleQueryMachine` halts in 2 steps with query list `[5]` and
output `26` on `n ↦ n * n + 1`. -/
example :
    let f : ℕ → ℕ := fun n => n * n + 1
    (singleQueryMachine.run f 2 5).current = .inr 26 ∧
      (singleQueryMachine.run f 2 5).steps = 2 ∧
      (singleQueryMachine.run f 2 5).queries = [5] := by
  intro f
  have h1 : singleQueryMachine.run f 1 5 =
      singleQueryMachine.stepRunState f (singleQueryMachine.initialRunState 5) := rfl
  have h2 : singleQueryMachine.run f 2 5 =
      singleQueryMachine.stepRunState f (singleQueryMachine.run f 1 5) := rfl
  have hcur1 : (singleQueryMachine.run f 1 5).current = .inl (true, 26) := by
    rw [h1, singleQueryMachine.stepRunState_query f rfl rfl]; rfl
  have hcur2 : (singleQueryMachine.run f 2 5).current = .inr 26 := by
    rw [h2, singleQueryMachine.stepRunState_halt f hcur1 rfl]
  have hsteps : (singleQueryMachine.run f 2 5).steps = 2 := by
    rw [h2, singleQueryMachine.stepRunState_halt f hcur1 rfl,
      h1, singleQueryMachine.stepRunState_query f rfl rfl]; rfl
  have hq : (singleQueryMachine.run f 2 5).queries = [5] := by
    rw [h2, singleQueryMachine.stepRunState_halt f hcur1 rfl,
      h1, singleQueryMachine.stepRunState_query f rfl rfl]; rfl
  exact ⟨hcur2, hsteps, hq⟩

/-- Dynamic bound and multi-tape Turing time equivalence instantiate cleanly on
`singleQueryMachine`. -/
theorem singleQueryMachine_turingTime :
    (∃ c d : ℕ, ∀ f x fuel,
      let rs := singleQueryMachine.run f fuel x
      let maxAns := rs.queries.foldl (fun acc q => max acc (f q).size) 0
      rs.cost ≤ c * (max maxAns x.size + 1) ^ d) ∧
    (∃ Q : SecondOrderPoly, ∀ f x,
      let B := singleQueryBound.eval (oracleLength f) x.size
      x.size + singleQueryMachine.turingCostFrom id id f B
          (singleQueryMachine.initialRunState x) ≤
        Q.eval (oracleLength f) x.size) :=
  ⟨singleQueryMachine_computesInCost.dynamic_bound, by
    obtain ⟨Q, hQ⟩ := singleQueryMachine_computesInCost.exists_turingTime_secondOrderPoly
      (tInit := fun n => n) (tStep := id) (tResume := id)
      Cslib.PolynomiallyBounded.id Cslib.PolynomiallyBounded.id Cslib.PolynomiallyBounded.id
    exact ⟨Q, hQ⟩⟩

end CslibFrontierTests.Computability.Complexity.HigherType.FunctionOracleMachine
