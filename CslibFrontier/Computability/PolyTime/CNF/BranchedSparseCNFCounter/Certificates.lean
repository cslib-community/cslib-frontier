/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.CountingSparsification
public import CslibFrontier.Computability.Complexity.FineGrained.GeneralCNFBranchSchedule
public import CslibFrontier.Computability.Complexity.FineGrained.SparseBranchAsymptotics
public import CslibFrontier.Computability.Complexity.FineGrained.SparseCountingScale
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter
public import CslibFrontier.Computability.PolyTime.CNF.SparseCNFLeafCounter
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.CNF.DeclaredInput
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingParametersPolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Proposition 6.4 leaf parameters, total counters, and uniform native certificates

This module defines the Proposition 6.4 / Section 6.3 leaf schedule (`leafSearchDivisor`,
`leafThresholdBase`, `leafOccBound`, `leafDensityRatio`), the total heavy-branched sparse `k`-CNF
counters (`branchedPolyCounter`, `branchedSparseCNFDeclaredCounter`,
`branchedSparseCNFLeafCounter`), and their uniform `NativeCertificate` witnesses with global
`PolyBounded` workspace and time-decomposition bounds, following
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] (§5.5, §6.3–6.4).

## Main definitions

* `Cslib.Complexity.BranchedSparseCNFCounter.leafSearchDivisor`,
  `Cslib.Complexity.BranchedSparseCNFCounter.leafThresholdBase`,
  `Cslib.Complexity.BranchedSparseCNFCounter.leafOccBound`,
  `Cslib.Complexity.BranchedSparseCNFCounter.leafDensityRatio`: Proposition 6.4 leaf parameters.
* `Cslib.Complexity.BranchedSparseCNFCounter.branchedPolyCounter`,
  `Cslib.Complexity.BranchedSparseCNFCounter.branchedSparseCNFDeclaredCounter`,
  `Cslib.Complexity.BranchedSparseCNFCounter.branchedSparseCNFLeafCounter`: total leaf counters.
* `Cslib.Complexity.BranchedSparseCNFCounter.encLeafInput`: encoding of `((c, N), ψ)` with `N` in
  unary.
* `Cslib.Complexity.BranchedSparseCNFCounter.branchedPolyCertificate`,
  `Cslib.Complexity.BranchedSparseCNFCounter.branchedSparseCNFDeclaredCertificate`,
  `Cslib.Complexity.BranchedSparseCNFCounter.branchedSparseCNFLeafCertificate`: uniform native
  certificates.

## Main results

* `Cslib.Complexity.BranchedSparseCNFCounter.leafOccBound_eq_sum`,
  `Cslib.Complexity.BranchedSparseCNFCounter.leafOccBound_eq_occBound`,
  `Cslib.Complexity.BranchedSparseCNFCounter.leafDensityRatio_eq_prop64LeafClauseRatio`,
  `Cslib.Complexity.BranchedSparseCNFCounter.exists_leafDensityRatio_le_mul_clog_pow`,
  `Cslib.Complexity.BranchedSparseCNFCounter.leafDensityRatio_three_le`,
  `Cslib.Complexity.BranchedSparseCNFCounter.computableInPolyTime_leafDensityRatio`:
  parameter specs, polylogarithmic bounds, and unary polynomial-time certificate.
* `Cslib.Complexity.BranchedSparseCNFCounter.polyBounded_branchedPolyCertificate_space`,
  `polyBounded_branchedSparseCNFDeclaredCertificate_space`,
  `polyBounded_branchedSparseCNFLeafCertificate_space`:
  global polynomial workspace bounds.
* `Cslib.Complexity.BranchedSparseCNFCounter.exists_branchedPolyCertificate_time_le`,
  `Cslib.Complexity.BranchedSparseCNFCounter.exists_branchedSparseCNFDeclaredCertificate_time_le`,
  `Cslib.Complexity.BranchedSparseCNFCounter.exists_branchedSparseCNFLeafCertificate_time_le`:
  certificate time-decomposition bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.5 (pp. 38–39),
  §6.3 (eq. (6.4), p. 43), §6.4 (Proposition 6.4, pp. 43–44).
-/

public section

namespace Cslib.Complexity.BranchedSparseCNFCounter

open Finset Cslib.BitString Cslib.Complexity.SparseCNFLeafCounter
open Cslib.Complexity.SubexponentialSAT Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
open Cslib.GenericRAM Cslib.GenericRAM.ExhaustiveCountFallback
open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.ClauseSet.Sparsification
open Turing.MultiTapeTM

private abbrev encLeafCtx := encProd encUnit encUnary

/-! ### 1. Proposition 6.4 / Section 6.3 Leaf Parameters and Total Counters -/

/-- Sparsification search divisor `max 1 ⌊√⌈log₂ N⌉ / ⌈log₂ ⌈log₂ N⌉⌉²⌋` (§6.4, Proposition 6.4). -/
@[expose] def leafSearchDivisor (N : ℕ) : ℕ := max 1 (ReplacementParams.numGroups N)

/-- Appendix A.3 dyadic threshold base `countingThresholdBase (max 2 k) (leafSearchDivisor N)`. -/
@[expose] def leafThresholdBase (k N : ℕ) : ℕ :=
  countingThresholdBase (max 2 k) (leafSearchDivisor N)

/-- Sparse leaf clause-density sum `2 * ∑_{j < max 2 k} (leafThresholdBase k N) ^ j` (§6.4). -/
@[expose] def leafOccBound (k N : ℕ) : ℕ :=
  2 * ((List.range (max 2 k)).map (leafThresholdBase k N ^ ·)).sum

/-- Promised sparse leaf clause-to-variable ratio `leafOccBound k N + 1` (§6.3–6.4). -/
@[expose] def leafDensityRatio (k N : ℕ) : ℕ := leafOccBound k N + 1

/-- Heavy-branched sparse `𝔽₂` polynomial-system zero counter at `mkPaperSparseInput y.1 k y.2`. -/
@[expose] def branchedPolyCounter (k N₀_top N₀_branch : ℕ) (branchEval : BranchEvalInput → ℕ)
    (y : ℕ × List (List (List ℕ))) : ℕ :=
  countSparsePolySystem N₀_top N₀_branch branchEval (mkPaperSparseInput y.1 k y.2)

/-- **Total declared-range sparse `k`-CNF leaf model counter** (§6.3–6.4): dispatches valid dense
formulas (`leafDensityRatio k N * N < ψ.length`, including `[[]]` at `N = 0`) to
`countCNFExhaustive` and sparse formulas (`ψ.length ≤ leafDensityRatio k N * N`) to
`sparseCNFDeclaredCounter` backed by `branchedPolyCounter`. -/
@[expose] def branchedSparseCNFDeclaredCounter (k N₀_leaf N₀_top N₀_branch : ℕ)
    (branchEval : BranchEvalInput → ℕ) (x : (Unit × ℕ) × CNF ℕ) : ℕ :=
  let ((_, N), ψ) := x; let B := leafDensityRatio k N
  if validDeclaredInput k N ψ && decide (B * N < ψ.length) then countCNFExhaustive (N, ψ)
  else sparseCNFDeclaredCounter Prod.snd (fun p : Unit × ℕ => leafDensityRatio k p.2)
    k (max 1 N₀_leaf) (branchedPolyCounter k N₀_top N₀_branch branchEval) x

/-- **Total normalized occurring-support sparse `k`-CNF leaf model counter** (§6.3–6.4). -/
@[expose] def branchedSparseCNFLeafCounter (k N₀_leaf N₀_top N₀_branch : ℕ)
    (branchEval : BranchEvalInput → ℕ) (x : (Unit × ℕ) × CNF ℕ) : ℕ :=
  normalizeDeclaredLeaf Prod.snd
    (branchedSparseCNFDeclaredCounter k N₀_leaf N₀_top N₀_branch branchEval) x

/-! ### 2. Leaf Parameter Bounds & Unary `ComputableInPolyTime` Certificate -/

/-- `leafOccBound k N` equals `2 * ∑ j ∈ Finset.range (max 2 k), leafThresholdBase k N ^ j`. -/
theorem leafOccBound_eq_sum (k N : ℕ) :
    leafOccBound k N = 2 * ∑ j ∈ Finset.range (max 2 k), leafThresholdBase k N ^ j := by
  unfold leafOccBound; congr 1

/-- `leafOccBound k N` agrees with `CountingSparsify.occBound (max 2 k) (leafThresholdBase k N)`. -/
theorem leafOccBound_eq_occBound (k N : ℕ) :
    leafOccBound k N = CountingSparsify.occBound (max 2 k) (leafThresholdBase k N) := by
  rw [leafOccBound_eq_sum]; rfl

/-- When `1 ≤ ReplacementParams.numGroups N`, `leafDensityRatio` equals `prop64LeafClauseRatio`. -/
theorem leafDensityRatio_eq_prop64LeafClauseRatio {k N : ℕ}
    (hs : 1 ≤ ReplacementParams.numGroups N) :
    leafDensityRatio k N = CNF.prop64LeafClauseRatio (max 2 k) N := by
  simp only [leafDensityRatio, leafOccBound_eq_sum, leafThresholdBase, leafSearchDivisor,
    max_eq_right hs, CNF.prop64LeafClauseRatio, CNF.prop64ThresholdBase]

/-- For `1 ≤ N`, `leafOccBound k N * N + 1 ≤ leafDensityRatio k N * N`. -/
theorem leafOccBound_mul_succ_le_leafDensityRatio_mul {k N : ℕ} (hN : 1 ≤ N) :
    leafOccBound k N * N + 1 ≤ leafDensityRatio k N * N :=
  (Nat.add_le_add_left hN _).trans_eq (by unfold leafDensityRatio; ring)

/-- **Polylogarithmic leaf clause-density bound (§6.4, Proposition 6.4, p. 44)**:
`∃ C_B, ∀ N ≥ 2, leafDensityRatio k N ≤ C_B * (Nat.clog 2 N) ^ (2 * (max 2 k - 1))`. -/
theorem exists_leafDensityRatio_le_mul_clog_pow (k : ℕ) :
    ∃ C_B : ℕ, ∀ N : ℕ, 2 ≤ N →
      leafDensityRatio k N ≤ C_B * (Nat.clog 2 N) ^ (2 * (max 2 k - 1)) := by
  obtain ⟨C₀, _, hC₀⟩ := CNF.exists_prop64LeafClauseRatio_le_mul_clog_pow (le_max_left 2 k)
  let B₁ := 2 * (∑ j ∈ Finset.range (max 2 k), countingThresholdBase (max 2 k) 1 ^ j) + 1
  refine ⟨max C₀ B₁, fun N hN => ?_⟩
  rcases Nat.eq_zero_or_pos (ReplacementParams.numGroups N) with hs0 | hs_pos
  · simp only [leafDensityRatio, leafOccBound_eq_sum, leafThresholdBase, leafSearchDivisor,
      hs0, max_eq_left (Nat.zero_le 1)]
    exact (le_max_right C₀ B₁).trans (Nat.le_mul_of_pos_right _
      (Nat.one_le_pow _ _ ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 0 < N))))
  · rw [leafDensityRatio_eq_prop64LeafClauseRatio hs_pos]
    exact (hC₀ N hN).trans (Nat.mul_le_mul_right _ (le_max_left C₀ B₁))

/-- Width 3: `leafDensityRatio 3 N` is `O((log N)^2)`. The uniform theorem has degree
`2 * (max 2 3 - 1) = 4`. One or more groups use `CNF.prop64LeafClauseRatio_three_le`, whose
degree 2 comes from `CNF.prop64ThresholdBase 3 N ≤ 256 * ⌈log₂ N⌉`. Zero groups clamp the
schedule to `countingThresholdBase 3 1`, and that constant is at least `2 ^ 19`. -/
theorem leafDensityRatio_three_le {N : ℕ} (hN : 2 ≤ N) :
    leafDensityRatio 3 N ≤
      (2 * (∑ j ∈ Finset.range 3, countingThresholdBase 3 1 ^ j) + 1) * (Nat.clog 2 N) ^ 2 := by
  set lam := Nat.clog 2 N
  set C := 2 * (∑ j ∈ Finset.range 3, countingThresholdBase 3 1 ^ j) + 1
  have hlam : 1 ≤ lam := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
  have hC : 2 ^ 19 ≤ C := by
    have h512 : countingThresholdBase 3 1 = 512 :=
      countingThresholdBase_eq_two_pow (m := 9) (by decide) (by decide) (by decide) (by decide)
    dsimp only [C]
    rw [h512]
    decide
  rcases Nat.eq_zero_or_pos (ReplacementParams.numGroups N) with hs0 | hs
  · simp only [leafDensityRatio, leafOccBound_eq_sum, leafThresholdBase, leafSearchDivisor, hs0,
      max_eq_left (Nat.zero_le 1)]
    exact Nat.le_mul_of_pos_right C (Nat.one_le_pow 2 lam hlam)
  · rw [leafDensityRatio_eq_prop64LeafClauseRatio hs]
    simp only [max_eq_right (by decide : (2 : ℕ) ≤ 3)]
    exact (CNF.prop64LeafClauseRatio_three_le hN).trans (Nat.mul_le_mul_right _ hC)

private theorem computableInPolyTime_leafDensityRatio_binary (k : ℕ) :
    ComputableInPolyTime (leafDensityRatio k) encNat encNat := by
  have hmax1 : ComputableInPolyTime (fun x : ℕ => max 1 x) encNat encNat :=
    ((ComputableInPolyTime.binary_lt' .id' (.const 1)).ite (.const 1) .id').of_enc_eq fun x =>
      congrArg encNat (by
        split_ifs with hx <;> simp only [decide_eq_true_eq] at hx <;> omega)
  have hM := (computableInPolyTime_countingThresholdBase (max 2 k)).comp'
    (hmax1.comp' ParameterCheck.computableInPolyTime_numGroups)
  have hgeom (n : ℕ) :
      ComputableInPolyTime (fun M : ℕ => ∑ j ∈ Finset.range n, M ^ j) encNat encNat := by
    induction n with
    | zero => exact (ComputableInPolyTime.const 0).of_enc_eq fun _ => rfl
    | succ n ih =>
      exact (by polytime : ComputableInPolyTime
        (fun M : ℕ => M * (∑ j ∈ Finset.range n, M ^ j) + 1) encNat encNat).of_enc_eq fun M =>
        congrArg encNat (by
          rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; simp only [pow_succ'])
  exact ((by polytime : ComputableInPolyTime (fun x : ℕ => 2 * x + 1) encNat encNat).comp'
    ((hgeom (max 2 k)).comp' hM)).of_enc_eq
    fun N => congrArg encNat (congrArg (· + 1) (leafOccBound_eq_sum k N).symm)

private theorem exists_leafDensityRatio_le_poly (k : ℕ) :
    ∃ C_u d_u : ℕ, ∀ N : ℕ, leafDensityRatio k N ≤ C_u * (N + 1) ^ d_u := by
  obtain ⟨C_B, hCB⟩ := exists_leafDensityRatio_le_mul_clog_pow k
  set d_u := 2 * (max 2 k - 1)
  set C_u := max C_B (max (leafDensityRatio k 0) (leafDensityRatio k 1))
  refine ⟨C_u, d_u, fun N => ?_⟩
  rcases N with _ | _ | N'
  · exact ((le_max_left _ _).trans (le_max_right C_B _)).trans_eq
      (by rw [Nat.zero_add, one_pow, mul_one])
  · exact ((le_max_right (leafDensityRatio k 0) _).trans (le_max_right C_B _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow d_u 2 Nat.zero_lt_two))
  · have hclog_le : Nat.clog 2 (N' + 2) ≤ N' + 2 + 1 :=
      ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (N' + 2).lt_two_pow_self.le).trans (by omega)
    exact (hCB (N' + 2) (by omega)).trans
      (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left hclog_le d_u))

/-- **Unary `ComputableInPolyTime` certificate for `leafDensityRatio`** on `(Unit × ℕ)`
(`encProd encUnit encUnary → encUnary`), clamping the binary `countingThresholdBase` schedule by its
polynomial unary upper bound via `ComputableInPolyTime.binary_min_unary'`. -/
theorem computableInPolyTime_leafDensityRatio (k : ℕ) :
    ComputableInPolyTime (fun p : Unit × ℕ => leafDensityRatio k p.2)
      (encProd encUnit encUnary) encUnary := by
  obtain ⟨C_u, d_u, hCu⟩ := exists_leafDensityRatio_le_poly k
  have := computableInPolyTime_leafDensityRatio_binary k
  exact (ComputableInPolyTime.binary_min_unary'
    (by polytime : ComputableInPolyTime (fun p : Unit × ℕ => C_u * (p.2 + 1) ^ d_u) _ encUnary)
    (by polytime)).of_enc_eq fun p => congrArg encUnary (Nat.min_eq_right (hCu p.2)).symm

/-! ### 3. Uniform Native Certificates, Workspace Bounds & Time Decompositions -/

/-- Inputs `((c, N), ψ)` of the leaf counters: a unit context `c` and the declared variable count
`N` in unary, then the formula `ψ` encoded by `encCNF`. The pair `(c, N)` is framed, and inside it
the empty encoding of `c` is framed before the unary `N`. -/
abbrev encLeafInput : (Unit × ℕ) × CNF ℕ ↪ List Bool :=
  encProd (encProd encUnit encUnary) encCNF

private theorem computableInPolyTime_mkPaperInputConst (k : ℕ) :
    ComputableInPolyTime (fun y : ℕ × List (List (List ℕ)) => mkPaperSparseInput y.1 k y.2)
      (encProd encUnary encSparseSystem) encSparseSystemInput := by
  refine computableInPolyTime_mkPaperSparseInput.comp'
    (g := fun y : ℕ × List (List (List ℕ)) => ((y.1, k), y.2)) ?_
  polytime

/-- **Native resource certificate for `branchedPolyCounter` (§5.5).** -/
noncomputable def branchedPolyCertificate (k N₀_top N₀_branch : ℕ)
    {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    NativeCertificate (branchedPolyCounter k N₀_top N₀_branch branchEval)
      (encProd encUnary encSparseSystem) encNat :=
  ((sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).comp
    (NativeCertificate.ofPolyTime (computableInPolyTime_mkPaperInputConst k))).congr fun _ => rfl

/-- Polynomial workspace preservation for `branchedPolyCertificate`. -/
theorem polyBounded_branchedPolyCertificate_space (k N₀_top N₀_branch : ℕ)
    {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs_br : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun y => (encProd encUnary encSparseSystem y).length)
      (branchedPolyCertificate k N₀_top N₀_branch cBranch hbound).space := by
  unfold branchedPolyCertificate
  growth_poly [NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_mkPaperInputConst k),
    computableInPolyTime_mkPaperInputConst k,
    polyBounded_sparsePolyCounterCertificate_space N₀_top N₀_branch cBranch hbound hs_br]

/-- Polynomial preprocessing time and input-length bounds for `branchedPolyCertificate`. -/
theorem exists_branchedPolyCertificate_time_le (k N₀_top N₀_branch : ℕ)
    {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    ∃ C_mk d_mk C_ml d_ml C_bl d_bl : ℕ,
      ∀ y : ℕ × List (List (List ℕ)),
        let inp := mkPaperSparseInput y.1 k y.2
        let Ly := (encProd encUnary encSparseSystem y).length
        (branchedPolyCertificate k N₀_top N₀_branch cBranch hbound).time y ≤
          C_mk * (Ly + 1) ^ d_mk +
            (sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time inp ∧
        (encSparseSystemInput inp).length ≤ C_ml * (Ly + 1) ^ d_ml ∧
        (HeavyBranchFold.encBranchInput (toBranchInput inp)).length ≤
          C_bl * (Ly + 1) ^ d_bl := by
  have hmk := computableInPolyTime_mkPaperInputConst k
  obtain ⟨C_mk, d_mk, hMkT⟩ := (NativeCertificate.ofPolyTime_isPolynomial hmk).1.exists_le
  obtain ⟨C_ml, d_ml, hMkLen⟩ := hmk.polyBounded_length.exists_le
  obtain ⟨C_bl, d_bl, hBrLen⟩ :=
    (computableInPolyTime_toBranchInput.polyBounded_length.comp hmk.polyBounded_length).exists_le
  refine ⟨C_mk, d_mk, C_ml, d_ml, C_bl, d_bl, fun y => ⟨?_, hMkLen y, hBrLen y⟩⟩
  exact Nat.add_le_add_right (hMkT y) _

private def denseFallbackGuard (k : ℕ) (x : (Unit × ℕ) × CNF ℕ) : Bool :=
  validDeclaredInput k x.1.2 x.2 && decide (leafDensityRatio k x.1.2 * x.1.2 < x.2.length)

private theorem computableInPolyTime_denseFallbackGuard (k : ℕ) :
    ComputableInPolyTime (denseFallbackGuard k) encLeafInput encBool := by
  have := (computableInPolyTime_leafDensityRatio k).comp' (.fst encLeafCtx encCNF)
  have := computableInPolyTime_validDeclaredInput k (ComputableInPolyTime.snd encUnit encUnary)
  have := SAT.computableInPolyTime_length (.snd encLeafCtx encCNF)
  unfold denseFallbackGuard
  exact ComputableInPolyTime.bool_and' (by polytime)
    (ComputableInPolyTime.binary_lt' (by polytime) (by polytime))

private theorem computableInPolyTime_leafExhProj :
    ComputableInPolyTime (fun x : (Unit × ℕ) × CNF ℕ => (x.1.2, x.2))
      encLeafInput (encProd encUnary encCNF) := by
  polytime [encLeafInput]

/-- **Uniform `NativeCertificate` for `branchedSparseCNFDeclaredCounter`** (§6.3–6.4). -/
noncomputable def branchedSparseCNFDeclaredCertificate (k N₀_leaf N₀_top N₀_branch : ℕ)
    {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    NativeCertificate (branchedSparseCNFDeclaredCounter k N₀_leaf N₀_top N₀_branch branchEval)
      encLeafInput encNat :=
  guardedTargetOfPolyTime (computableInPolyTime_denseFallbackGuard k)
    (countCNFExhaustiveCertificate.comp
      (NativeCertificate.ofPolyTime computableInPolyTime_leafExhProj))
    (sparseCNFDeclaredCertificate k (max 1 N₀_leaf) (ComputableInPolyTime.snd encUnit encUnary)
      (computableInPolyTime_leafDensityRatio k)
      (branchedPolyCertificate k N₀_top N₀_branch cBranch hbound))
    (fun x h => by
      simp only [Function.comp_apply, branchedSparseCNFDeclaredCounter, denseFallbackGuard] at h ⊢
      simp only [h, ↓reduceIte])
    (fun x h => by
      simp only [branchedSparseCNFDeclaredCounter, denseFallbackGuard] at h ⊢
      simp only [h, Bool.false_eq_true, ↓reduceIte])

/-- **Uniform `NativeCertificate` for `branchedSparseCNFLeafCounter`** (§6.3–6.4). -/
noncomputable def branchedSparseCNFLeafCertificate (k N₀_leaf N₀_top N₀_branch : ℕ)
    {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    NativeCertificate (branchedSparseCNFLeafCounter k N₀_leaf N₀_top N₀_branch branchEval)
      encLeafInput encNat :=
  (normalizeDeclaredLeafCertificate (ComputableInPolyTime.snd encUnit encUnary)
    (branchedSparseCNFDeclaredCertificate k N₀_leaf N₀_top N₀_branch cBranch hbound)).congr
    fun _ => rfl

/-- **Global `PolyBounded` workspace for `branchedSparseCNFDeclaredCertificate`.** -/
theorem polyBounded_branchedSparseCNFDeclaredCertificate_space (k N₀_leaf N₀_top N₀_branch : ℕ)
    {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs_br : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun x : (Unit × ℕ) × CNF ℕ => (encLeafInput x).length)
      (branchedSparseCNFDeclaredCertificate k N₀_leaf N₀_top N₀_branch cBranch hbound).space := by
  unfold branchedSparseCNFDeclaredCertificate
  exact polyBounded_branch_space _ _ _
    (NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_denseFallbackGuard k)).2
    (by growth_poly [NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_leafExhProj,
      computableInPolyTime_leafExhProj, polyBounded_countCNFExhaustive_space])
    (polyBounded_sparseCNFDeclaredCertificate_space k (max 1 N₀_leaf)
      (ComputableInPolyTime.snd encUnit encUnary) (computableInPolyTime_leafDensityRatio k)
      (branchedPolyCertificate k N₀_top N₀_branch cBranch hbound)
      (polyBounded_branchedPolyCertificate_space k N₀_top N₀_branch cBranch hbound hs_br))

/-- **Global `PolyBounded` workspace for `branchedSparseCNFLeafCertificate`.** -/
theorem polyBounded_branchedSparseCNFLeafCertificate_space (k N₀_leaf N₀_top N₀_branch : ℕ)
    {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs_br : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    PolyBounded (fun x : (Unit × ℕ) × CNF ℕ => (encLeafInput x).length)
      (branchedSparseCNFLeafCertificate k N₀_leaf N₀_top N₀_branch cBranch hbound).space :=
  polyBounded_normalizeDeclaredLeafCertificate_space
    (ComputableInPolyTime.snd encUnit encUnary) _
    (polyBounded_branchedSparseCNFDeclaredCertificate_space k N₀_leaf N₀_top N₀_branch
      cBranch hbound hs_br)

/-- Time decomposition of `branchedSparseCNFDeclaredCertificate`: polynomial guard overhead plus
either the dense exhaustive fallback or `sparseCNFDeclaredCertificate`. -/
theorem exists_branchedSparseCNFDeclaredCertificate_time_le
    (k N₀_leaf N₀_top N₀_branch : ℕ) {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n') :
    ∃ C_dg d_dg C_ex0 d_ex0 : ℕ,
      ∀ x : (Unit × ℕ) × CNF ℕ,
        let ((_, N), ψ) := x
        let L := (encLeafInput x).length
        (branchedSparseCNFDeclaredCertificate k N₀_leaf N₀_top N₀_branch
            cBranch hbound).time x ≤
          C_dg * (L + 1) ^ d_dg +
            if validDeclaredInput k N ψ &&
                decide (leafDensityRatio k N * N < ψ.length) then
              (2 ^ N + 1) * (C_ex0 * (L + 1) ^ d_ex0)
            else
              (sparseCNFDeclaredCertificate k (max 1 N₀_leaf)
                (ComputableInPolyTime.snd encUnit encUnary)
                (computableInPolyTime_leafDensityRatio k)
                (branchedPolyCertificate k N₀_top N₀_branch cBranch hbound)).time x := by
  let cExh := NativeCertificate.ofPolyTime computableInPolyTime_leafExhProj
  obtain ⟨C_dg, d_dg, hDg⟩ := (NativeCertificate.ofPolyTime_isPolynomial
    (computableInPolyTime_denseFallbackGuard k)).1.exists_le
  obtain ⟨P_ex, Q_ex, hP_ex, hQ_ex, hExhT⟩ := exists_countCNFExhaustive_time_le
  obtain ⟨C_ex0, d_ex0, hEx0⟩ := (by
    growth_poly [NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_leafExhProj,
      computableInPolyTime_leafExhProj] : PolyBounded (fun x => (encLeafInput x).length) fun x =>
    cExh.time x + (P_ex (x.1.2, x.2) + Q_ex (x.1.2, x.2))).exists_le
  refine ⟨C_dg, d_dg, C_ex0, d_ex0, fun x => ?_⟩
  unfold branchedSparseCNFDeclaredCertificate guardedTargetOfPolyTime
  rw [guardedTargetCertificate_time]
  refine Nat.add_le_add (hDg x) ?_
  unfold denseFallbackGuard; split_ifs
  · rw [NativeCertificate.comp_time]
    have hex := hExhT (x.1.2, x.2)
    have h0 := hEx0 x
    dsimp only [cExh] at hex h0 ⊢
    have hle := Nat.le_mul_of_pos_left
      ((NativeCertificate.ofPolyTime computableInPolyTime_leafExhProj).time x +
        Q_ex (x.1.2, x.2)) (Nat.succ_pos (2 ^ x.1.2))
    rw [Nat.succ_eq_add_one, Nat.mul_add] at hle
    have h1 : (2 ^ x.1.2 + 1) * P_ex (x.1.2, x.2) + Q_ex (x.1.2, x.2) +
        (NativeCertificate.ofPolyTime computableInPolyTime_leafExhProj).time x ≤
        (2 ^ x.1.2 + 1) * ((NativeCertificate.ofPolyTime computableInPolyTime_leafExhProj).time x +
          (P_ex (x.1.2, x.2) + Q_ex (x.1.2, x.2))) := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    exact (by omega : _ ≤ (2 ^ x.1.2 + 1) * P_ex (x.1.2, x.2) + Q_ex (x.1.2, x.2) +
        (NativeCertificate.ofPolyTime computableInPolyTime_leafExhProj).time x).trans
      (h1.trans (Nat.mul_le_mul_left _ h0))
  · exact le_rfl

/-- Additive polynomial-time overhead of `branchedSparseCNFLeafCertificate` over
`branchedSparseCNFDeclaredCertificate`. -/
theorem exists_branchedSparseCNFLeafCertificate_time_le
    (k N₀_leaf N₀_top N₀_branch : ℕ) {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs_br : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space) :
    ∃ C_nm d_nm : ℕ, ∀ x : (Unit × ℕ) × CNF ℕ,
      (branchedSparseCNFLeafCertificate k N₀_leaf N₀_top N₀_branch cBranch hbound).time x ≤
        (branchedSparseCNFDeclaredCertificate k N₀_leaf N₀_top N₀_branch cBranch hbound).time x +
          C_nm * ((encLeafInput x).length + 1) ^ d_nm := by
  obtain ⟨pNorm, hpNorm, _, hNormT⟩ := exists_normalizeDeclaredLeafCertificate_bounds
    (ComputableInPolyTime.snd encUnit encUnary)
    (branchedSparseCNFDeclaredCertificate k N₀_leaf N₀_top N₀_branch cBranch hbound)
    (polyBounded_branchedSparseCNFDeclaredCertificate_space k N₀_leaf N₀_top N₀_branch
      cBranch hbound hs_br)
  obtain ⟨C_nm, d_nm, hNm⟩ := (PolyBounded.of_polynomiallyBounded (·) hpNorm).exists_le
  exact ⟨C_nm, d_nm, fun x =>
    (hNormT x).trans (Nat.add_le_add_left (hNm (encLeafInput x).length) _)⟩

end Cslib.Complexity.BranchedSparseCNFCounter
