/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-!
# Polynomial external query budgets

An oracle PPT certificate implies polynomial bounds on the number and encoded length of external
requests, as structural budgets of the program (`ProbOracleComp.IsQueryBounded`,
`ProbOracleComp.QueriesSatisfy`). The derivation instruments the shared oracle state with a
transcript and uses the certificate's equality of the full final-state distribution; the
budgets then follow because they are exactly the bounds that every logged execution respects. It
does not assume a separate query bound or restrict oracle reply sizes. Private randomness is
independent and is not logged.

## Main results

* `Cslib.Probability.IsOraclePPTOn.query_bounds`: one polynomial bounds calls and request lengths
  uniformly over all inputs and shared stateful oracles.
* `Cslib.Probability.IsOraclePPTOn.exists_computable_queryBound`: extract a unary polynomial-time
  computable, polynomially bounded schedule `Q : ℕ → ℕ` from an `IsOraclePPTOn` certificate and a
  polynomially bounded input-length cap `maxLen`.

## References

Adapted from Computability/Probabilistic/QueryBounds.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the current word-oracle realization contract.
-/

public section

namespace Cslib.Probability

/-- Instrumenting the private state transfers the machine clock's query bounds to the program.
The same machine polynomial bounds the number of external queries and the length of each request.
The certificate is an equality of executions, so the bounds pass through every logged execution. -/
theorem IsOraclePPTOn.query_bounds {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordOracleComp Operation β} (h : IsOraclePPTOn input output program) :
    ∃ c d : ℕ, ∀ a, (program a).IsQueryBounded (c * ((input a).length + 1) ^ d) ∧
      (program a).QueriesSatisfy fun request =>
        request.2.length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨_, k, Control, _, machine, c, d, h⟩ := h
  refine ⟨c, d, fun a => ?_⟩
  obtain ⟨hcalls, hsize⟩ :=
    machine.query_bounds_runOracle (c * ((input a).length + 1) ^ d) (input a)
  have hrun (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool))
      (s s' : State) (result : List Bool)
      (transcript : OracleComp.Transcript (fun _ : Operation × List Bool => List Bool))
      (hmem : (result, s', transcript) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (output <$> program a) (s, [])).support) :
      transcript.length ≤ c * ((input a).length + 1) ^ d ∧
        ∀ entry ∈ transcript, entry.1.2.length ≤ c * ((input a).length + 1) ^ d := by
    rw [h a (State × OracleComp.Transcript (fun _ : Operation × List Bool => List Bool))
      (OracleComp.withTranscript oracle) (s, [])] at hmem
    exact ⟨hcalls.length_transcript_le oracle hmem, hsize.forall_mem_transcript oracle hmem⟩
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mp
      (ProbOracleComp.isQueryBounded_of_length_transcript_le fun State oracle s s' result
        transcript hmem => (hrun State oracle s s' result transcript hmem).1),
    (OracleComp.queriesSatisfy_map_iff _ _).mp
      (ProbOracleComp.queriesSatisfy_of_forall_mem_transcript fun State oracle s s' result
        transcript hmem => (hrun State oracle s s' result transcript hmem).2)⟩

/-- Any uniform strict oracle-PPT program admits a unary polynomial-time computable, polynomially
bounded query-count schedule `Q : ℕ → ℕ` upper-bounding `(program a).IsQueryBounded (Q (idx a))`
and all external request lengths whenever `(input a).length ≤ maxLen (idx a)` for a polynomially
bounded input-length cap `maxLen`. -/
theorem IsOraclePPTOn.exists_computable_queryBound {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordOracleComp Operation β} (h : IsOraclePPTOn input output program)
    (idx : α → ℕ) {maxLen : ℕ → ℕ} (hmaxLen : PolynomiallyBounded maxLen) :
    ∃ Q : ℕ → ℕ,
      Turing.MultiTapeTM.ComputableInPolyTime Q Turing.MultiTapeTM.encUnary
          Turing.MultiTapeTM.encUnary ∧
        PolynomiallyBounded Q ∧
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

end Cslib.Probability
