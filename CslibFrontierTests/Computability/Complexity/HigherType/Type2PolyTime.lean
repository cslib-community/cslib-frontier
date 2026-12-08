/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.HigherType.Type2PolyTime

/-! # Tests for type-2 polynomial-time computability and functional composition -/

namespace CslibFrontierTests.Computability.Complexity.HigherType.Type2PolyTime

open Cslib.Complexity.HigherType

-- Every fixed iterate `f^[k] x` is in `Type2PolyTime` (contrast with `not_type2PolyTime_iterOracle`
-- for `f^[x.size] x`), and type-2 oracle substitution composes `Φ(f, x) = f (f x)` with
-- `Ψ(f, y) = Nat.pair (f y) y`.
example (k : ℕ) : Type2PolyTime (fun f x => f^[k] x) := by
  induction k with
  | zero => exact Type2PolyTime.id
  | succ k ih =>
    exact (Type2PolyTime.oracleApply.comp ih).congr fun f x =>
      (Function.iterate_succ_apply' f k x).symm

example : Type2PolyTime (fun f x =>
    let g := fun y => Nat.pair (f y) y
    g (g x)) :=
  (Type2PolyTime.oracleApply.comp Type2PolyTime.oracleApply).compOracle
    (Type2PolyTime.oracleApply.pair Type2PolyTime.id)

-- Boolean-oracle collapse yields a uniform ordinary polynomial bound on cost and queries.
example :
    ∃ (State : Type) (M : FunctionOracleMachine State) (q : Polynomial ℕ),
      ∀ (ω : ℕ → Bool) (x : ℕ),
        let f := fun n => (ω n).toNat
        let B := q.eval x.size
        (M.run f B x).current = .inr (f (f x)) ∧
          (M.run f B x).cost ≤ B ∧
          (M.run f B x).queries.length ≤ B := by
  obtain ⟨State, M, q, hq⟩ :=
    (Type2PolyTime.oracleApply.comp Type2PolyTime.oracleApply).collapse_boolOracle
  exact ⟨State, M, q, fun ω x =>
    ⟨(hq ω x).1, (hq ω x).2.1, (hq ω x).2.2.2⟩⟩

-- Forward first-order equivalence derives polynomial-time computability of `x ↦ Nat.pair x x`
-- from type-2 closure, and `iterOracle` evaluates concretely while lying outside `Type2PolyTime`.
example :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x : ℕ => Nat.pair x x)
      Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat :=
  type2PolyTime_constOracle_iff_computableInPolyTime.mp
    (Type2PolyTime.id.pair Type2PolyTime.id)

example : iterOracle (· + 1) 5 = 8 ∧ ¬ Type2PolyTime iterOracle :=
  ⟨by decide, not_type2PolyTime_iterOracle⟩

end CslibFrontierTests.Computability.Complexity.HigherType.Type2PolyTime
