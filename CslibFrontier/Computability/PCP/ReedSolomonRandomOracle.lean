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
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import Mathlib.Data.Finset.Preimage

/-!
# Randomized additive Reed–Solomon oracle verification

The verifier samples the recursive row and column choices before requesting
any values. It then runs the fixed-path oracle check. Its acceptance law
agrees with the distribution-level verifier of [BenSassonSudan2008], Definition
6.7. It draws only fair bits and uses at most 64 external field-value queries.
The proof-address bound counts field-value cells accessible across all coin
outcomes. The encoded verifier, its running time, and soundness are tracked in
#10719.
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

/-- Charge private sampling requests by index and give external queries zero cost. -/
theorem isCostBounded_reedSolomonRandomOracleCheck_coins (cost : ℕ → ℕ)
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) :
    IsCostBounded (Sum.elim cost (fun _ => 0)) (reedSolomonRandomOracleCheck bases L)
      ((finrank (ZMod 2) L + 4 * Nat.clog 2 (finrank (ZMod 2) L - 5)) * cost 1) := by
  unfold reedSolomonRandomOracleCheck
  rw [ProbOracleComp.sample_eq_liftLeft]
  change IsCostBounded _ _ (_ + 0)
  refine IsCostBounded.bind ?_ ?_
  · exact (AdditiveReedSolomonPath.isCostBounded_sampler cost bases L).liftLeft fun _ => le_rfl
  · intro path
    exact IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl) path.queryPlan.oracleCheck

/-- The verifier's private sampling requests are binary. External field-value queries
are unrestricted by this predicate. -/
theorem queriesSatisfy_reedSolomonRandomOracleCheck (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) :
    QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) (reedSolomonRandomOracleCheck bases L) := by
  classical
  let cost (q : ℕ) := if q = 1 then 0 else 1
  have hzero : cost 1 = 0 := by simp [cost]
  have h := isCostBounded_reedSolomonRandomOracleCheck_coins cost bases L
  rw [hzero, Nat.mul_zero] at h
  refine h.of_le fun q => ?_
  cases q with
  | inl q => by_cases hq : q = 1 <;> simp [cost, hq]
  | inr q => simp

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

/-- The proof-size step of [BenSassonSudan2008], Proposition 6.9. At input dimension
`k`, the verifier accesses at most `64 * 2 ^ (k + 4 * clog₂ (k - 5))` proof
cells, measured in field elements. The same finite set covers every execution,
and queries to the input word are unrestricted by this certificate. -/
theorem exists_proofAddresses_reedSolomonRandomOracleCheck (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) :
    ∃ cells : Finset (AdditiveReedSolomonProofAddress bases L),
      cells.card ≤ 64 * 2 ^ (finrank (ZMod 2) L + 4 * Nat.clog 2 (finrank (ZMod 2) L - 5)) ∧
      QueriesSatisfy (Sum.elim (fun _ => True) (Sum.elim (fun _ => True) (· ∈ cells)))
        (reedSolomonRandomOracleCheck bases L) := by
  classical
  obtain ⟨paths, hpaths, hcount⟩ := ProbComp.exists_finset_support_of_binary_queries
    (AdditiveReedSolomonPath.isQueryBounded_sampler bases L)
    (AdditiveReedSolomonPath.queriesSatisfy_sampler bases L)
  let addresses := paths.biUnion fun path => path.queryPlan.addresses
  let cells := addresses.preimage Sum.inr Sum.inr_injective.injOn
  refine ⟨cells, ?_, ?_⟩
  · calc
      cells.card ≤ addresses.card := Finset.card_le_card_of_injOn Sum.inr
        (fun _ h => Finset.mem_preimage.mp h) Sum.inr_injective.injOn
      _ ≤ ∑ path ∈ paths, path.queryPlan.addresses.card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ paths, 64 := Finset.sum_le_sum fun path _ => path.queryPlan.card_addresses_le
      _ ≤ _ := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm paths.card]
        exact Nat.mul_le_mul_left _ hcount
  · unfold reedSolomonRandomOracleCheck
    rw [ProbOracleComp.sample_eq_liftLeft]
    let check (path : AdditiveReedSolomonPath bases L) :=
      if path ∈ paths then liftRight (spec₁ := unifSpec) path.queryPlan.oracleCheck else pure false
    rw [show (liftLeft (spec₂ := fun _ : L ⊕ AdditiveReedSolomonProofAddress bases L => F)
        (AdditiveReedSolomonPath.sampler bases L) >>= fun path =>
          liftRight path.queryPlan.oracleCheck) = _ >>= check from
      bind_congr_on_support fun path hp => by
        rw [support_liftLeft, ← hpaths] at hp
        exact (ite_eq_left hp).symm]
    change IsCostBounded _ _ (0 + 0)
    refine (IsCostBounded.liftLeft_of_cost_inl_eq_zero
      (fun _ => by rw [Sum.elim_inl, ite_eq_left True.intro]) _).bind fun path => ?_
    by_cases hp : path ∈ paths
    · rw [show check path = _ from ite_eq_left hp]
      have hplan : QueriesSatisfy (Sum.elim (fun _ => True) (· ∈ cells))
          path.queryPlan.oracleCheck := path.queryPlan.queriesSatisfy_oracleCheck.mono (by
        intro a ha
        cases a with
        | inl _ => trivial
        | inr a => exact Finset.mem_preimage.mpr (Finset.mem_biUnion.mpr ⟨path, hp, ha⟩))
      exact IsCostBounded.liftRight hplan fun a => by
        simp only [Sum.elim_inr]
        split <;> rename_i h <;> simp [h]
    · rw [show check path = _ from ite_eq_right hp]
      exact .pure _ _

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

/-- With deterministic replies from any proof tree, certain acceptance of the randomized oracle
verifier implies that the input is a Reed–Solomon codeword. -/
theorem mem_reedSolomon_of_evalWith_reedSolomonRandomOracleCheck_eq_pure_true
    {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F}
    (tree : AdditiveReedSolomonProofTree bases L) {word : L → F}
    (h : evalWith (sumHandler ProbComp.unifOracle (fun q => PMF.pure (Sum.elim word tree.read q)))
      (reedSolomonRandomOracleCheck bases L) = PMF.pure true) :
    word ∈ reedSolomon Subtype.val (Nat.card L / 8) := by
  rw [evalWith_reedSolomonRandomOracleCheck, tree.randomCheck_eq_pure_true_iff] at h
  exact tree.mem_reedSolomon_of_allLeavesAccept h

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
