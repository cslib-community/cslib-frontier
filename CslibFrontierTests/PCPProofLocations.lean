/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.PCP.ProofLocations
import CslibFrontier.Computability.DecisionTree.Leaves

/-! Checked instances of the effective-length bounds of Goldreich, Exercise 9.15: an adaptive
verifier with `r = 1` coin and `q = 2` queries, whose second query depends on its coin and on the
first answer, examines six distinct locations: it attains `2 ^ r * (2 ^ q - 1) = 6`, within the
bound `2 ^ (q + r) = 8`. The non-adaptive bound applies to every `IsPCPVerifier`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPProofLocations

open Cslib Cslib.Complexity Cslib.DecisionTree

/-- On coin `ρ`, query location `ρ`; then query location `2 + 2 ρ + b` after the answer `b`. -/
def adaptive (ρ : BitString 1) : DecisionTree ℕ Bool :=
  let c := (ρ 0).toNat
  node c (node (2 + 2 * c) (leaf false) (leaf true)) (node (3 + 2 * c) (leaf false) (leaf true))

example (ρ : BitString 1) : (adaptive ρ).depth ≤ 2 := by
  cases h : ρ 0 <;> simp [adaptive, h]

/-- The two trees examine six distinct locations `0, …, 5`, three each (`2 ^ 2 - 1`), which
attains `2 ^ r * (2 ^ q - 1) = 6`; the bound `2 ^ (q + r)` is `8`. -/
example : (Finset.univ.biUnion fun ρ => (adaptive ρ).allQueries).card = 6 := by
  decide

example : (Finset.univ.biUnion fun ρ => (adaptive ρ).allQueries).card ≤ 2 ^ (2 + 1) :=
  card_biUnion_allQueries_le adaptive fun ρ => by cases h : ρ 0 <;> simp [adaptive, h]

/-- The locations queried on a proof are among those at the internal nodes. -/
example (ρ : BitString 1) (π : ℕ → Bool) : (adaptive ρ).queries π ⊆ (adaptive ρ).allQueries :=
  queries_subset_allQueries _ _

/-- The non-adaptive bound for an arbitrary verifier with its own bounds `r` and `q`. -/
example {α : Type} {enc : α ↪ List Bool} {r q : ℕ → ℕ} {V : PCPVerifier α} {A : Set α}
    (h : IsPCPVerifier enc r q V A) (a : α) :
    (V.queryTable a).toFinset.card ≤ 2 ^ r (enc a).length * q (enc a).length :=
  h.card_toFinset_queryTable_le a

/-- Adaptive `FunctionOracleComp Unit Bool` verifier with `r = 1` fair coin and `q = 2` adaptive
queries: flips a coin `c`, queries `[c == 1]`, then adaptively queries `[c == 1, reply₁, true]`
depending on both the coin and the first proof reply. -/
def adaptiveWordVerifier (_ : Bool) : Probability.FunctionOracleComp Unit Bool := do
  let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let r₁ ← ProbOracleComp.query ((), [c == 1])
  let r₂ ← ProbOracleComp.query ((), [c == 1, r₁.headD false, true])
  pure (r₂.headD false)

private theorem adaptiveWordVerifier_coins (a : Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) (adaptiveWordVerifier a) 1 := by
  unfold adaptiveWordVerifier
  rw [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute_query]
  change OracleComp.IsCostBounded _ _ (1 + (0 + (0 + 0)))
  refine (OracleComp.IsCostBounded.query (Sum.inl 1)).bind fun c => ?_
  refine (OracleComp.IsCostBounded.query (Sum.inr ((), [c == 1]))).bind fun r₁ => ?_
  refine (OracleComp.IsCostBounded.query (Sum.inr ((), [c == 1, r₁.headD false, true]))).bind
    fun r₂ => ?_
  exact .pure _ 0

private theorem adaptiveWordVerifier_binary (a : Bool) :
    OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) (adaptiveWordVerifier a) := by
  unfold adaptiveWordVerifier
  rw [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute_query]
  refine (OracleComp.QueriesSatisfy.query (p := Sum.elim (· = 1) (fun _ => True))
    (q := Sum.inl 1) rfl).bind fun c => ?_
  refine (OracleComp.QueriesSatisfy.query (p := Sum.elim (· = 1) (fun _ => True))
    (q := Sum.inr ((), [c == 1])) trivial).bind fun r₁ => ?_
  refine (OracleComp.QueriesSatisfy.query (p := Sum.elim (· = 1) (fun _ => True))
    (q := Sum.inr ((), [c == 1, r₁.headD false, true])) trivial).bind fun r₂ => ?_
  exact OracleComp.QueriesSatisfy.pure _

private theorem adaptiveWordVerifier_queries (a : Bool) :
    (adaptiveWordVerifier a).IsQueryBounded 2 := by
  unfold adaptiveWordVerifier
  change OracleComp.IsCostBounded _ _ (0 + (1 + (1 + 0)))
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun c => ?_
  refine (ProbOracleComp.IsQueryBounded.query ((), [c == 1])).bind fun r₁ => ?_
  refine (ProbOracleComp.IsQueryBounded.query ((), [c == 1, r₁.headD false, true])).bind fun r₂ =>
    ?_
  exact .pure _ 0

/-- Checked instance & sharpness witness for `exists_proofLocations_adaptive` (#12331): on
`adaptiveWordVerifier` (`r = 1`, `q = 2`), the covering set `S` has size at most
`(2 ^ 2 - 1) * 2 ^ 1 = 6 ≤ 2 ^ (2 + 1) = 8`, and every one of the 6 distinct proof locations
appears on a supported run against a suitable proof, so `S.card = 6` exactly. -/
example :
    ∃ S : Finset (List Bool),
      S.card = 6 ∧ S.card ≤ 2 ^ (2 + 1) ∧
      (∀ π₁ π₂ : List Bool → Bool, (∀ addr ∈ S, π₁ addr = π₂ addr) →
        acceptProb (adaptiveWordVerifier true) (Prover.ofProof π₁) =
          acceptProb (adaptiveWordVerifier true) (Prover.ofProof π₂)) := by
  obtain ⟨S, hcard, hlog, hacc⟩ :=
    exists_proofLocations_adaptive (enc := Turing.MultiTapeTM.encBool)
      (r := fun _ => 1) (q := fun _ => 2) adaptiveWordVerifier true
      (adaptiveWordVerifier_coins true) (adaptiveWordVerifier_binary true)
      (adaptiveWordVerifier_queries true)
  have hmem (c : Fin 2) (b : Bool) :
      [c == 1] ∈ S ∧ [c == 1, b, true] ∈ S := by
    let π : List Bool → Bool := fun _ => b
    have hsupp :
        (b, (), [⟨((), [c == 1, b, true]), [b]⟩, ⟨((), [c == 1]), [b]⟩]) ∈
          (ProbOracleComp.runWith (OracleComp.withTranscript (Prover.ofProof π).respond)
            (adaptiveWordVerifier true) ((), [])).support := by
      simp only [adaptiveWordVerifier, ProbOracleComp.sample, ProbComp.unifFin,
        OracleComp.substitute_query, ProbOracleComp.query, ProbOracleComp.runWith,
        OracleComp.runWith_bind, OracleComp.runWith_query, OracleComp.runWith_pure,
        OracleComp.sumHandler, OracleComp.withTranscript, Prover.ofProof, π, PMF.pure_map,
        PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, List.headD_cons]
      refine ⟨(c, (), []), ?_, rfl⟩
      simp [ProbComp.unifOracle]
    have hall := hlog π b _ hsupp
    exact ⟨hall [c == 1] [b] (by simp), hall [c == 1, b, true] [b] (by simp)⟩
  have hsub :
      ({[false], [true], [false, false, true], [false, true, true],
        [true, false, true], [true, true, true]} : Finset (List Bool)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hmem 0 false).1
    · exact (hmem 1 false).1
    · exact (hmem 0 false).2
    · exact (hmem 0 true).2
    · exact (hmem 1 false).2
    · exact (hmem 1 true).2
  have hge : 6 ≤ S.card := by
    have h6 : ({[false], [true], [false, false, true], [false, true, true],
        [true, false, true], [true, true, true]} : Finset (List Bool)).card = 6 := by decide
    exact h6 ▸ Finset.card_le_card hsub
  have hle6 : S.card ≤ 6 := by simpa using hcard
  exact ⟨S, by omega, by omega, hacc⟩

/-- Boundary witness (`q = 0`): a verifier making zero oracle queries (`pure true`) has an empty
proof-location cover (`S = ∅`, `(2 ^ 0 - 1) * 2 ^ 1 = 0`). -/
example :
    ∃ S : Finset (List Bool), S = ∅ ∧
      (∀ π₁ π₂ : List Bool → Bool, (∀ addr ∈ S, π₁ addr = π₂ addr) →
        acceptProb (pure true : Probability.FunctionOracleComp Unit Bool) (Prover.ofProof π₁) =
          acceptProb (pure true : Probability.FunctionOracleComp Unit Bool)
              (Prover.ofProof π₂)) := by
  obtain ⟨S, hcard, _, hacc⟩ := exists_proofLocations_adaptive (enc := Turing.MultiTapeTM.encBool)
    (r := fun _ => 1) (q := fun _ => 0) (fun _ => pure true) true
    (.pure true 1) (OracleComp.QueriesSatisfy.pure true) (.pure true 0)
  exact ⟨S, Finset.card_eq_zero.mp (by simpa using hcard), hacc⟩

end CslibFrontierTests.PCPProofLocations
