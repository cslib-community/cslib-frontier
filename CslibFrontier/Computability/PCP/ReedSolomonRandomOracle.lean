/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonQueryPlan
public import CslibFrontier.Computability.PCP.ReedSolomonRandomCheck
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum

/-!
# Randomized additive Reed–Solomon oracle verification

The verifier samples the recursive row and column choices before requesting
any values. It then runs the fixed-path oracle check. Its acceptance law
agrees with the distribution-level verifier of [BenSassonSudan2008], Definition
6.7. It draws only fair bits and uses at most 64 external field-value queries.
The encoded verifier, running time, proof size, and soundness are tracked
in #10719.
-/

public section

namespace Cslib.PCP

open Code Module OracleComp

variable {F : Type} [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]

/-- Sample the complete path using private randomness and read only its planned addresses. -/
@[expose] noncomputable def reedSolomonRandomOracleCheck (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) :
    ProbOracleComp (fun _ : L ⊕ AdditiveReedSolomonProofAddress bases L => F) Bool := do
  let path ← ProbOracleComp.sample (AdditiveReedSolomonPath.sampler bases L)
  liftRight path.queryPlan.oracleCheck

/-- For any samples and replies, the randomized verifier makes at most 64 external
field-value queries. -/
theorem isQueryBounded_reedSolomonRandomOracleCheck (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) :
    (reedSolomonRandomOracleCheck bases L).IsQueryBounded 64 := by
  unfold reedSolomonRandomOracleCheck
  change IsCostBounded _ _ (0 + 64)
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun path => ?_
  exact path.queryPlan.isQueryBounded_oracleCheck.liftRight fun _ => le_rfl

/-- The verifier's private sampling requests are binary. External field-value queries
are unrestricted by this predicate. -/
theorem queriesSatisfy_reedSolomonRandomOracleCheck (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) :
    QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) (reedSolomonRandomOracleCheck bases L) := by
  classical
  unfold reedSolomonRandomOracleCheck QueriesSatisfy
  rw [ProbOracleComp.sample_eq_liftLeft]
  change IsCostBounded _ _ (0 + 0)
  refine ((AdditiveReedSolomonPath.queriesSatisfy_sampler bases L).liftLeft
    (fun q => by by_cases h : q = 1 <;> simp [h])).bind fun path => ?_
  exact IsCostBounded.liftRight_of_cost_inr_eq_zero
    (fun _ => by rw [Sum.elim_inr, ite_eq_left True.intro]) path.queryPlan.oracleCheck

/-- The total number of fair-bit draws and external field-value queries is bounded
on every execution. -/
theorem isQueryBounded_reedSolomonRandomOracleCheck_total (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) :
    OracleComp.IsQueryBounded (reedSolomonRandomOracleCheck bases L)
      (finrank (ZMod 2) L + 4 * Nat.clog 2 (finrank (ZMod 2) L - 5) + 64) := by
  unfold reedSolomonRandomOracleCheck
  rw [ProbOracleComp.sample_eq_liftLeft]
  refine ((AdditiveReedSolomonPath.isQueryBounded_sampler bases L).liftLeft
    (fun _ => le_rfl)).bind fun path => ?_
  exact path.queryPlan.isQueryBounded_oracleCheck.liftRight fun _ => le_rfl

/-- With the original word and proof tree as deterministic external oracles, the program
has the same Boolean outcome law as the semantic randomized check. -/
theorem evalWith_reedSolomonRandomOracleCheck {bases : ReedSolomonBases F}
    {L : Submodule (ZMod 2) F} (tree : AdditiveReedSolomonProofTree bases L) (word : L → F) :
    evalWith (sumHandler ProbComp.unifOracle (fun q => PMF.pure (Sum.elim word tree.read q)))
      (reedSolomonRandomOracleCheck bases L) = tree.randomCheck word := by
  classical
  unfold reedSolomonRandomOracleCheck AdditiveReedSolomonProofTree.randomCheck
  rw [evalWith_bind, ProbOracleComp.evalWith_sumHandler_unifOracle_sample]
  simp only [evalWith_sumHandler_liftRight, evalWith_pure_oracle]
  change (AdditiveReedSolomonPath.sample bases L).bind _ = _
  rw [PMF.map]
  congr 1
  funext path
  congr 1
  exact Bool.eq_iff_iff.mpr ((path.evalPure_queryPlan_oracleCheck tree word).trans
    (iff_of_eq decide_eq_true_eq).symm)

/-- Every codeword has an honest proof for which the randomized oracle verifier accepts
with probability one. -/
theorem exists_evalWith_reedSolomonRandomOracleCheck_eq_pure_true
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) {word : L → F}
    (hword : word ∈ reedSolomon Subtype.val (Nat.card L / 8)) :
    ∃ tree : AdditiveReedSolomonProofTree bases L,
      evalWith (sumHandler ProbComp.unifOracle (fun q => PMF.pure (Sum.elim word tree.read q)))
        (reedSolomonRandomOracleCheck bases L) = PMF.pure true := by
  obtain ⟨tree, ht⟩ :=
    AdditiveReedSolomonProofTree.exists_randomCheck_eq_pure_true_of_mem_reedSolomon bases L hword
  exact ⟨tree, (evalWith_reedSolomonRandomOracleCheck tree word).trans ht⟩

end Cslib.PCP
