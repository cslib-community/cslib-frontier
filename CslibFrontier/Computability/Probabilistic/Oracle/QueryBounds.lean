/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.EncLen

/-!
# Computable polynomial external query schedules

This module derives unary polynomial-time computable, polynomially bounded external query schedules
for uniform strict oracle-PPT programs (`IsOraclePPTOn` and parameterized `IsOraclePPT`), keeping
the unary polynomial-time arithmetic dependencies downstream of `Probabilistic.Oracle.Parameter`.

## Main results

* `Cslib.Probability.IsOraclePPTOn.exists_computable_queryBound`: extract a unary polynomial-time
  computable, polynomially bounded schedule `Q : ℕ → ℕ` from an `IsOraclePPTOn` certificate and a
  polynomially bounded input-length cap `maxLen`.
* `Cslib.Probability.IsOraclePPT.exists_computable_queryBound`: specialization to parameterized
  `IsOraclePPT` programs indexed by `n + aux.length`.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Any uniform strict oracle-PPT program admits a unary polynomial-time computable, polynomially
bounded query-count schedule `Q : ℕ → ℕ` upper-bounding `(program a).IsQueryBounded (Q (idx a))`
and all external request lengths whenever `(input a).length ≤ maxLen (idx a)` for a polynomially
bounded input-length cap `maxLen`. -/
theorem IsOraclePPTOn.exists_computable_queryBound {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Operation β} (h : IsOraclePPTOn input output program)
    (idx : α → ℕ) {maxLen : ℕ → ℕ} (hmaxLen : PolynomiallyBounded maxLen) :
    ∃ Q : ℕ → ℕ, ComputableInPolyTime Q encUnary encUnary ∧ PolynomiallyBounded Q ∧
      ∀ a, (input a).length ≤ maxLen (idx a) →
        (program a).IsQueryBounded (Q (idx a)) ∧
          (program a).QueriesSatisfy fun request => request.2.length ≤ Q (idx a) := by
  obtain ⟨cL, dL, hL⟩ := polynomiallyBounded_iff_le.mp hmaxLen
  obtain ⟨cD, dD, hbounds⟩ := h.query_bounds
  let Q : ℕ → ℕ := fun n => cD * (cL * (n + 1) ^ dL + 1) ^ dD
  refine ⟨Q, by dsimp only [Q]; fun_prop, by dsimp only [Q]; fun_prop, fun a ha => ?_⟩
  have hpoly : cD * ((input a).length + 1) ^ dD ≤ Q (idx a) :=
    Nat.mul_le_mul_left cD (Nat.pow_le_pow_left
      (Nat.add_le_add_right (ha.trans (hL (idx a))) 1) dD)
  exact ⟨(hbounds a).1.mono hpoly, (hbounds a).2.mono fun _ hreq => hreq.trans hpoly⟩

/-- Extract an explicit unary polynomial-time computable, polynomially bounded schedule `Q : ℕ → ℕ`
bounding both external query counts and request lengths of an `IsOraclePPT` program at
`n + aux.length`. -/
theorem IsOraclePPT.exists_computable_queryBound {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool} {program : ℕ → List Bool → FunctionOracleComp Operation β}
    (h : IsOraclePPT output program) :
    ∃ Q : ℕ → ℕ, ComputableInPolyTime Q encUnary encUnary ∧ PolynomiallyBounded Q ∧
      ∀ n aux, (program n aux).IsQueryBounded (Q (n + aux.length)) ∧
        (program n aux).QueriesSatisfy fun request =>
          request.2.length ≤ Q (n + aux.length) := by
  obtain ⟨Q, hcomp, hpoly, hbounds⟩ :=
    h.on.exists_computable_queryBound (fun p : ℕ × List Bool => p.1 + p.2.length)
      (maxLen := fun k => 2 * k + 1) (by fun_prop)
  refine ⟨Q, hcomp, hpoly, fun n aux => hbounds (n, aux) ?_⟩
  enc_len

end Cslib.Probability
