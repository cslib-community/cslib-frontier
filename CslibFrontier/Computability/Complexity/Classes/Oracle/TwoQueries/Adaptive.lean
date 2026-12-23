/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Two adaptive requests

`Cslib.Complexity.ComputableInPolyTimeWithOracleQueries.prod` composes programs whose requests do
not depend on earlier answers. A computation with two requests, the second of which may depend
on the answer to the first, needs an adaptive composition. It is the shape of the functions in
`P^{NP[2]}`: ask `req₁ a`, then ask `req₂ (a, c₁)` for the answer `c₁`, and combine everything
with a polynomial-time function.

## Main results

* `Cslib.Complexity.TwoQueries.computableInPolyTimeWithOracleQueries_query_query`: two adaptive
  requests make a function computable in polynomial time with two requests.
-/

public section

namespace Cslib.Complexity.TwoQueries

open Probability Turing.MultiTapeTM

variable {α : Type}

open Classical in
/-- **Two adaptive requests.** Asking the polynomial-time word `req₁ a`, then the polynomial-time
word `req₂ (a, c₁)` for the answer `c₁`, and combining the two answers with the input by a
polynomial-time function computes a function with two requests. -/
theorem computableInPolyTimeWithOracleQueries_query_query {input : α ↪ List Bool}
    {req₁ : α → List Bool} {req₂ : α × Bool → List Bool} {post : (α × Bool) × Bool → Bool}
    (h₁ : ComputableInPolyTime req₁ input encBits)
    (h₂ : ComputableInPolyTime req₂ (encProd input encBool) encBits)
    (hp : ComputableInPolyTime post (encProd (encProd input encBool) encBool) encBool)
    (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracleQueries A (fun _ => 2)
      (fun a => post ((a, decide (req₁ a ∈ A)), decide (req₂ (a, decide (req₁ a ∈ A)) ∈ A)))
      input encBool := by
  refine ⟨fun a => do
    let c₁ ← queryBit (req₁ a)
    (fun c₂ => post ((a, c₁), c₂)) <$> queryBit (req₂ (a, c₁)), ?_, fun a => ⟨?_, ?_⟩⟩
  · simp only [OracleComp.interpret_bind, OracleComp.interpret_map]
    exact IsOraclePPTOn.bind_with (isOraclePPTOn_queryBit h₁)
      ((isOraclePPTOn_queryBit (req := req₂) h₂).map_with (f := fun p c₂ => post (p, c₂)) hp)
  · simp only [OracleComp.interpret_bind, OracleComp.interpret_map, interpret_queryBit]
    rfl
  · simp only [OracleComp.queriesWith_bind, OracleComp.queriesWith_map, queriesWith_queryBit]
    simp

end Cslib.Complexity.TwoQueries
