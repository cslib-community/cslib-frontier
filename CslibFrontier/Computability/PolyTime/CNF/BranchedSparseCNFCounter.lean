/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.SparseCountingScale
public import CslibFrontier.Computability.PolyTime.CNF.BranchedSparseCNFCounter.Certificates
public import CslibFrontier.Computability.PolyTime.CNF.BranchedSparseCNFCounter.PolySystemTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy-branched sparse `k`-CNF leaf model counter (`BranchedSparseCNFCounter`)

Connects the heavy-branched sparse `𝔽₂` polynomial-system zero counter `countSparsePolySystem`
(§5.5, Theorem 2.2, pp. 38–39) to `sparseCNFDeclaredCounter` / `normalizeDeclaredLeaf` (§6.3, p. 43)
at the Proposition 6.4 leaf schedule (§6.4, pp. 43–44) of [OpenAI, *The Exponential Time Hypothesis
is False*][OpenAI2026ETH], parameterized solely over `branchEval : BranchEvalInput → ℕ`.

This umbrella module re-exports the two submodules and establishes unconditional output caps,
semantic exactness across all width-`≤ k` formulas, and the end-to-end fast-regime
`2 ^ {O_k(interpolationScale N)}` runtime envelopes:

* `CslibFrontier.Computability.PolyTime.CNF.BranchedSparseCNFCounter.Certificates`: Proposition 6.4
  leaf parameters (`leafSearchDivisor`, `leafThresholdBase`, `leafOccBound`, `leafDensityRatio`),
  total leaf counters (`branchedPolyCounter`, `branchedSparseCNFDeclaredCounter`,
  `branchedSparseCNFLeafCounter`), encoding `encLeafInput`, and uniform native certificates with
  global `PolyBounded` workspace.
* `CslibFrontier.Computability.PolyTime.CNF.BranchedSparseCNFCounter.PolySystemTime`:
  `BranchPolylogTimeBound`, subexponential arithmetic helpers, and
  `polySys_time_bound_of_branchPolylog`.

## Main results

* `Cslib.Complexity.BranchedSparseCNFCounter.branchedSparseCNFDeclaredCounter_le_two_pow`,
  `Cslib.Complexity.BranchedSparseCNFCounter.branchedSparseCNFLeafCounter_le_two_pow_numVars`:
  unconditional declared-range and occurring-support output caps.
* `Cslib.Complexity.BranchedSparseCNFCounter.branchedPolyCounter_eq_commonZeroCount`,
  `Cslib.Complexity.BranchedSparseCNFCounter.branchedSparseCNFDeclaredCounter_eq_modelCountOn`,
  `Cslib.Complexity.BranchedSparseCNFCounter.branchedSparseCNFLeafCounter_eq_modelCount`:
  exactness across all width-`≤ k` supported CNFs without a density restriction.
* `Cslib.Complexity.BranchedSparseCNFCounter.exists_threshold_branchedSparseCNF_time_bound`,
  `Cslib.Complexity.BranchedSparseCNFCounter.exists_branchedSparseCNF_time_bound`:
  fast-regime `2 ^ {O_k(interpolationScale N)}` runtime envelopes for both leaf certificates.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.4 (Proposition 5.3,
  pp. 37–38), §5.5 (Theorem 2.2, pp. 38–39), §6.3 (eq. (6.4), p. 43), §6.4 (Proposition 6.4,
  pp. 43–44).
-/

public section

namespace Cslib.Complexity.BranchedSparseCNFCounter

open Finset Cslib.BitString Cslib.Complexity.SparseCNFLeafCounter
open Cslib.Complexity.SubexponentialSAT Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
open Cslib.GenericRAM Cslib.GenericRAM.ExhaustiveCountFallback
open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.ClauseSet.Sparsification
open Turing.MultiTapeTM

/-! ### 1. Unconditional Output Caps & Semantic Exactness Across All Width-`≤ k` CNFs -/

/-- **Unconditional declared-range output cap**: `branchedSparseCNFDeclaredCounter ≤ 2 ^ x.1.2`. -/
theorem branchedSparseCNFDeclaredCounter_le_two_pow (k N₀_leaf N₀_top N₀_branch : ℕ)
    (branchEval : BranchEvalInput → ℕ) (x : (Unit × ℕ) × CNF ℕ) :
    let ((_, N), _) := x
    branchedSparseCNFDeclaredCounter k N₀_leaf N₀_top N₀_branch branchEval x ≤ 2 ^ N := by
  unfold branchedSparseCNFDeclaredCounter; dsimp only; split_ifs
  · rw [countCNFExhaustive_eq_modelCountOn_range]
    simpa only [Finset.card_range] using CNF.modelCountOn_le_two_pow_card x.2 (Finset.range x.1.2)
  · exact sparseCNFDeclaredCounter_le_two_pow Prod.snd _ k (max 1 N₀_leaf) _ x

/-- **Unconditional occurring-support output cap**:
`branchedSparseCNFLeafCounter ≤ 2 ^ x.2.numVars`. -/
theorem branchedSparseCNFLeafCounter_le_two_pow_numVars (k N₀_leaf N₀_top N₀_branch : ℕ)
    (branchEval : BranchEvalInput → ℕ) (x : (Unit × ℕ) × CNF ℕ) :
    branchedSparseCNFLeafCounter k N₀_leaf N₀_top N₀_branch branchEval x ≤ 2 ^ x.2.numVars := by
  rcases x with ⟨p, ψ⟩
  by_cases hv : validDeclaredInput k p.2 ψ = true
  · exact normalizeDeclaredLeaf_le_two_pow_numVars (validDeclaredInput_eq_true_iff.mp hv).2
      (branchedSparseCNFDeclaredCounter_le_two_pow k N₀_leaf N₀_top N₀_branch branchEval (p, ψ))
  · simp only [branchedSparseCNFLeafCounter, normalizeDeclaredLeaf, Bool.eq_false_iff.mpr hv,
      branchedSparseCNFDeclaredCounter, sparseCNFDeclaredCounter, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftRight, Nat.zero_le]

/-- **Semantic bridge for `branchedPolyCounter` (§5.5 & §6.3)**: under exact feasible branch
evaluation, `branchedPolyCounter` equals `commonZeroCount` on `IsCompiledSparseSystem`. -/
theorem branchedPolyCounter_eq_commonZeroCount {k N₀_top N₀_branch N maxEqs maxTerms : ℕ}
    {branchEval : BranchEvalInput → ℕ}
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    {sys : List (List (List ℕ))} (hsys : IsCompiledSparseSystem k N maxEqs maxTerms sys) :
    branchedPolyCounter k N₀_top N₀_branch branchEval (N, sys) =
      commonZeroCount (Finset.univ : Finset (Fin sys.length))
        (fun i : Fin sys.length => equationToFinset N sys[i]) :=
  countSparsePolySystem_eq_commonZeroCount hbranch (mkPaperSparseInput N k sys)
    (fun eq heq => (hsys.2 eq heq).1) (fun eq heq m hm v hv => ((hsys.2 eq heq).2.2 m hm).2 v hv)

/-- **Exactness of `branchedSparseCNFDeclaredCounter` without a density restriction**
(§5.5, §6.3, §6.4), assuming exact feasible-branch evaluation, on all width-`≤ k` formulas `ψ`
with `ψ.vars.toFinset ⊆ Finset.range N`. -/
theorem branchedSparseCNFDeclaredCounter_eq_modelCountOn {k N₀_leaf N₀_top N₀_branch : ℕ}
    {branchEval : BranchEvalInput → ℕ}
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    (c : Unit) (N : ℕ) (ψ : CNF ℕ) (hw : ∀ cl ∈ ψ, cl.length ≤ k)
    (hsub : ψ.vars.toFinset ⊆ Finset.range N) :
    branchedSparseCNFDeclaredCounter k N₀_leaf N₀_top N₀_branch branchEval ((c, N), ψ) =
      ψ.modelCountOn (Finset.range N) := by
  have hv : validDeclaredInput k N ψ = true := validDeclaredInput_eq_true_iff.mpr ⟨hw, hsub⟩
  unfold branchedSparseCNFDeclaredCounter; dsimp only
  simp only [hv, Bool.true_and, decide_eq_true_eq]
  split_ifs with hgt
  · exact countCNFExhaustive_eq_modelCountOn_range N ψ
  · exact sparseCNFDeclaredCounter_eq_modelCountOn hw hsub (Or.inl (Nat.le_of_not_lt hgt))
      fun _ _ hsys => branchedPolyCounter_eq_commonZeroCount hbranch hsys

/-- **Exactness of `branchedSparseCNFLeafCounter` without a density restriction**
(§5.5, §6.3, §6.4), assuming exact feasible-branch evaluation, on all width-`≤ k` formulas `ψ`
with `ψ.vars.toFinset ⊆ Finset.range N`. -/
theorem branchedSparseCNFLeafCounter_eq_modelCount {k N₀_leaf N₀_top N₀_branch : ℕ}
    {branchEval : BranchEvalInput → ℕ}
    (hbranch : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) = HeavyBranchFold.rootCount n' eqs')
    (c : Unit) (N : ℕ) (ψ : CNF ℕ) (hw : ∀ cl ∈ ψ, cl.length ≤ k)
    (hsub : ψ.vars.toFinset ⊆ Finset.range N) :
    branchedSparseCNFLeafCounter k N₀_leaf N₀_top N₀_branch branchEval ((c, N), ψ) =
      ψ.modelCount :=
  normalizeDeclaredLeaf_eq_modelCount hsub
    (branchedSparseCNFDeclaredCounter_eq_modelCountOn hbranch c N ψ hw hsub)

/-- Concrete instantiation of `branchedSparseCNFDeclaredCounter_eq_modelCountOn` with
`countSystemExhaustive`. -/
theorem branchedSparseCNFDeclaredCounter_exhaustive_eq_modelCountOn
    (k N₀_leaf N₀_top N₀_branch : ℕ) (c : Unit) (N : ℕ) (ψ : CNF ℕ)
    (hw : ∀ cl ∈ ψ, cl.length ≤ k) (hsub : ψ.vars.toFinset ⊆ Finset.range N) :
    branchedSparseCNFDeclaredCounter k N₀_leaf N₀_top N₀_branch
        (fun inp => countSystemExhaustive (inp.numVars, inp.equations)) ((c, N), ψ) =
      ψ.modelCountOn (Finset.range N) :=
  branchedSparseCNFDeclaredCounter_eq_modelCountOn
    (fun n' eqs' _ => countSystemExhaustive_eq_rootCount n' eqs') c N ψ hw hsub

/-- Concrete instantiation of `branchedSparseCNFLeafCounter_eq_modelCount` with
`countSystemExhaustive`. -/
theorem branchedSparseCNFLeafCounter_exhaustive_eq_modelCount
    (k N₀_leaf N₀_top N₀_branch : ℕ) (c : Unit) (N : ℕ) (ψ : CNF ℕ)
    (hw : ∀ cl ∈ ψ, cl.length ≤ k) (hsub : ψ.vars.toFinset ⊆ Finset.range N) :
    branchedSparseCNFLeafCounter k N₀_leaf N₀_top N₀_branch
        (fun inp => countSystemExhaustive (inp.numVars, inp.equations)) ((c, N), ψ) =
      ψ.modelCount :=
  branchedSparseCNFLeafCounter_eq_modelCount
    (fun n' eqs' _ => countSystemExhaustive_eq_rootCount n' eqs') c N ψ hw hsub

/-! ### 2. Fast-Regime `2 ^ {O_k(interpolationScale N)}` Runtime Envelopes (§5.5, §6.3, §6.4) -/

private theorem add_log_add_two_le_mul_clog_pow {C_B β_B N m B : ℕ}
    (hN2 : 2 ≤ N) (hmB : m ≤ B * N) (hB : B ≤ C_B * Nat.clog 2 N ^ β_B) :
    B + Nat.log 2 (m + 2) + 1 ≤
      (C_B + CNF.initialRowWeightCoeff (C_B + 1) β_B) * Nat.clog 2 N ^ (2 * β_B + 3) := by
  set lam := Nat.clog 2 N
  have hlam1 : 1 ≤ lam := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 0 < N)
  have hm2_le : m + 2 ≤ (B + 1) * N := by rw [Nat.add_one_mul]; exact Nat.add_le_add hmB hN2
  have hB1_le : B + 1 ≤ (C_B + 1) * lam ^ β_B := by
    rw [Nat.add_one_mul]; exact Nat.add_le_add hB (Nat.one_le_pow β_B lam hlam1)
  have hlog_m2 : Nat.log 2 (m + 2) + 1 ≤
      CNF.initialRowWeightCoeff (C_B + 1) β_B * lam ^ (2 * β_B + 3) := by
    refine le_trans ?_ (CNF.initialRowWeightBound_le_mul_pow_clog hN2 hm2_le hB1_le)
    unfold initialRowWeightBound
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hB' : B ≤ C_B * lam ^ (2 * β_B + 3) :=
    hB.trans (Nat.mul_le_mul_left C_B (Nat.pow_le_pow_right hlam1 (by omega)))
  rw [Nat.add_assoc]; exact (Nat.add_le_add hB' hlog_m2).trans_eq (Nat.add_mul _ _ _).symm

private theorem two_pow_le_mul_two_pow_interpolationScale {C_i d_i N_init N q_val : ℕ}
    (hinit : q_val ≤ C_i * Nat.clog 2 N ^ d_i)
    (hNinit : ∀ n, N_init ≤ n →
      (2 : ℝ) ^ ((C_i : ℝ) * (Nat.clog 2 n : ℝ) ^ d_i) ≤ (2 : ℝ) ^ (1 * interpolationScale n)) :
    ((2 ^ q_val : ℕ) : ℝ) ≤
      ((2 ^ (C_i * Nat.clog 2 N_init ^ d_i) : ℕ) : ℝ) * (2 : ℝ) ^ (1 * interpolationScale N) := by
  have hrho_nn : 0 ≤ interpolationScale N := interpolationScale_nonneg N
  by_cases hNi : N_init ≤ N
  · have h1 : ((2 ^ q_val : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((C_i : ℝ) * (Nat.clog 2 N : ℝ) ^ d_i) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hinit)
    exact (h1.trans (hNinit N hNi)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.one_le_two_pow))
  · have he_le : q_val ≤ C_i * Nat.clog 2 N_init ^ d_i :=
      hinit.trans (Nat.mul_le_mul_left C_i
        (Nat.pow_le_pow_left (Nat.clog_mono_right 2 (by omega)) d_i))
    have h1 : ((2 ^ q_val : ℕ) : ℝ) ≤ ((2 ^ (C_i * Nat.clog 2 N_init ^ d_i) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right Nat.zero_lt_two he_le)
    exact h1.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow one_le_two (mul_nonneg zero_le_one hrho_nn)))

private theorem initTests_time_le_subexp {C_B β_B C_qi d_qi N_init N m B L d_t A_t q_val : ℕ}
    (hN2 : 2 ≤ N) (hmB : m ≤ B * N) (hB : B ≤ C_B * Nat.clog 2 N ^ β_B) (hA : 1 ≤ A_t)
    (hQi : q_val ≤ C_qi * (B + Nat.log 2 (m + 2) + 1) ^ d_qi)
    (hNinit : ∀ n, N_init ≤ n →
      (2 : ℝ) ^ (((C_qi * (C_B + CNF.initialRowWeightCoeff (C_B + 1) β_B) ^ d_qi : ℕ) : ℝ) *
        (Nat.clog 2 n : ℝ) ^ ((2 * β_B + 3) * d_qi)) ≤ (2 : ℝ) ^ (1 * interpolationScale n)) :
    ((2 ^ q_val : ℕ) : ℝ) ≤
      ((2 ^ (C_qi * (C_B + CNF.initialRowWeightCoeff (C_B + 1) β_B) ^ d_qi *
        Nat.clog 2 N_init ^ ((2 * β_B + 3) * d_qi)) : ℕ) : ℝ) *
        (L + 1 : ℝ) ^ d_t * (2 : ℝ) ^ ((A_t : ℝ) * interpolationScale N) := by
  have hinit : q_val ≤ C_qi * (C_B + CNF.initialRowWeightCoeff (C_B + 1) β_B) ^ d_qi *
      Nat.clog 2 N ^ ((2 * β_B + 3) * d_qi) :=
    hQi.trans ((Nat.mul_le_mul_left C_qi (Nat.pow_le_pow_left
      (add_log_add_two_le_mul_clog_pow hN2 hmB hB) d_qi)).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_assoc]))
  have hbase := (two_pow_le_mul_two_pow_interpolationScale hinit hNinit).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hA : (1 : ℝ) ≤ (A_t : ℝ))
        (interpolationScale_nonneg N)))
      (by positivity))
  have h1_dt : (1 : ℝ) ≤ (L + 1 : ℝ) ^ d_t := one_le_pow₀ (by exact_mod_cast Nat.succ_pos L)
  exact (hbase.trans (mul_le_mul_of_nonneg_left ((one_mul _).symm.le.trans
    (mul_le_mul_of_nonneg_right h1_dt (by positivity))) (by positivity))).trans_eq (by ring)

private theorem greedy_query_overhead_le {C_B β_B N m B : ℕ}
    (hm1 : 1 ≤ m) (hmB : m ≤ B * N) (hB : B ≤ C_B * Nat.clog 2 N ^ β_B)
    (hNq : ∀ m' B' P' : ℕ, m' ≤ B' * N → B' ≤ C_B * Nat.clog 2 N ^ β_B →
      P' ≤ 20000 * B' ^ 2 * Nat.clog 2 (2 * m' + 4) ^ 2 →
      3 * (N : ℝ) * (2 * (m' : ℝ) + 2) ^ P' + 1 ≤ (2 : ℝ) ^ (1 * interpolationScale N)) :
    (((3 * N + 1) * (candidateTupleCount m (greedyRowListLength B m) + 1) : ℕ) : ℝ) ≤
      3 * (2 : ℝ) ^ (1 * interpolationScale N) := by
  have hN1 : 1 ≤ N := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le Nat.zero_lt_one (hm1.trans hmB))
  set P := greedyRowListLength B m
  have hlt_clog : Nat.log 2 m < Nat.clog 2 (2 * m + 4) := by
    rw [Nat.lt_clog_iff_pow_lt Nat.one_lt_two]
    have := Nat.pow_log_le_self 2 (by omega : m ≠ 0); omega
  have hP_le : P ≤ 20000 * B ^ 2 * Nat.clog 2 (2 * m + 4) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hcand_le : candidateTupleCount m P ≤ (2 * m + 2) ^ P := Nat.pow_le_pow_left (by omega) P
  have hp_pos : 1 ≤ (2 * m + 2) ^ P := Nat.one_le_pow P _ (by omega)
  have hnat : (3 * N + 1) * (candidateTupleCount m P + 1) ≤ 3 * (3 * N * (2 * m + 2) ^ P + 1) :=
    (Nat.mul_le_mul (by omega : 3 * N + 1 ≤ 4 * N)
      (by omega : candidateTupleCount m P + 1 ≤ 2 * (2 * m + 2) ^ P)).trans
      (calc (4 * N) * (2 * (2 * m + 2) ^ P) = 8 * (N * (2 * m + 2) ^ P) := by ring
        _ ≤ 9 * (N * (2 * m + 2) ^ P) + 3 := by omega
        _ = 3 * (3 * N * (2 * m + 2) ^ P + 1) := by ring)
  exact (by exact_mod_cast hnat : _ ≤ 3 * (3 * (N : ℝ) * (2 * (m : ℝ) + 2) ^ P + 1)).trans
    (mul_le_mul_of_nonneg_left (hNq m B P hmB hB hP_le) zero_le_three)

/-- **Threshold-parametric fast-regime `2 ^ {O_k(interpolationScale N)}` runtime bound
(§5.5, §6.3 eq. (6.4), §6.4 Proposition 6.4)**: above `N_min ≥ 16384`, both leaf certificates run
in `C_t * (|enc x| + 1) ^ d_t * 2 ^ (A_t * interpolationScale x.1.2)` steps on
`x.2.length ≤ leafOccBound k x.1.2 * x.1.2 + 1` (for all `N : ℕ`, including `N = 0`). -/
theorem exists_threshold_branchedSparseCNF_time_bound (k N₀_top N₀_branch : ℕ)
    {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs_br : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space)
    (hbr_time : BranchPolylogTimeBound N₀_branch cBranch) :
    ∃ N_min : ℕ, 16384 ≤ N_min ∧ ∀ N₀_leaf : ℕ, N_min ≤ N₀_leaf →
      ∃ C_t d_t A_t : ℕ, 1 ≤ A_t ∧
        ∀ x : (Unit × ℕ) × CNF ℕ,
          let ((_, N), ψ) := x
          ψ.length ≤ leafOccBound k N * N + 1 →
            ((branchedSparseCNFDeclaredCertificate k N₀_leaf N₀_top N₀_branch
                cBranch hbound).time x : ℝ) ≤
              (C_t : ℝ) * ((encLeafInput x).length + 1 : ℝ) ^ d_t *
                (2 : ℝ) ^ ((A_t : ℝ) * interpolationScale N) ∧
            ((branchedSparseCNFLeafCertificate k N₀_leaf N₀_top N₀_branch
                cBranch hbound).time x : ℝ) ≤
              (C_t : ℝ) * ((encLeafInput x).length + 1 : ℝ) ^ d_t *
                (2 : ℝ) ^ ((A_t : ℝ) * interpolationScale N) := by
  obtain ⟨N_sys, C_sys, d_sys, A_sys, hNsys16, hSysT⟩ :=
    polySys_time_bound_of_branchPolylog k N₀_top N₀_branch cBranch hbound hbr_time
  obtain ⟨C_B, hCB⟩ := exists_leafDensityRatio_le_mul_clog_pow k
  set β_B := 2 * (max 2 k - 1)
  obtain ⟨N_q, hNq⟩ := Filter.eventually_atTop.mp
    (SparseCountingScale.eventually_query_overhead_poly_le C_B β_B 20000 2 2 one_pos)
  set N_min := max N_sys N_q
  refine ⟨N_min, hNsys16.trans (le_max_left _ _), fun N₀_leaf hN₀ => ?_⟩
  obtain ⟨poly, qInit, polySys, hpoly, hqInit, hpolySys, _, hInnerDeclT⟩ :=
    exists_sparseCNFDeclaredCertificate_bounds k (max 1 N₀_leaf)
      (ComputableInPolyTime.snd encUnit encUnary) (computableInPolyTime_leafDensityRatio k)
      (branchedPolyCertificate k N₀_top N₀_branch cBranch hbound)
      (polyBounded_branchedPolyCertificate_space k N₀_top N₀_branch cBranch hbound hs_br)
  obtain ⟨C_dg, d_dg, C_ex0, d_ex0, hDeclT⟩ :=
    exists_branchedSparseCNFDeclaredCertificate_time_le k N₀_leaf N₀_top N₀_branch cBranch hbound
  obtain ⟨C_nm, d_nm, hLeafT⟩ := exists_branchedSparseCNFLeafCertificate_time_le
    k N₀_leaf N₀_top N₀_branch cBranch hbound hs_br
  obtain ⟨C_pol, d_pol, hPol⟩ := (PolyBounded.of_polynomiallyBounded (·) hpoly).exists_le
  obtain ⟨C_qi, d_qi, hQi⟩ := (PolyBounded.of_polynomiallyBounded (·) hqInit).exists_le
  obtain ⟨C_ps, d_ps, hPs⟩ := (PolyBounded.of_polynomiallyBounded (·) hpolySys).exists_le
  set C_i := C_qi * (C_B + CNF.initialRowWeightCoeff (C_B + 1) β_B) ^ d_qi
  set d_i := (2 * β_B + 3) * d_qi
  obtain ⟨N_init, hNinit⟩ := Filter.eventually_atTop.mp
    (SparseCountingScale.eventually_two_pow_clog_pow_le (C_i : ℝ) d_i one_pos)
  set PowE := 2 ^ (C_i * Nat.clog 2 N_init ^ d_i)
  set C_R0 := C_sys * (C_ps + 1) ^ d_sys
  set d_R0 := d_ps * d_sys
  let R (x : (Unit × ℕ) × CNF ℕ) : ℕ :=
    ⌈((C_R0 : ℕ) : ℝ) * ((encLeafInput x).length + 1 : ℝ) ^ d_R0 *
      (2 : ℝ) ^ ((A_sys : ℝ) * interpolationScale x.1.2)⌉₊
  have hValidR : ValidPolyTimeBound (encProd encUnit encUnary) Prod.snd
      (fun p : Unit × ℕ => leafDensityRatio k p.2) k (max 1 N₀_leaf)
      (branchedPolyCertificate k N₀_top N₀_branch cBranch hbound) polySys R := by
    intro x hfast sys hsys hlen
    obtain ⟨_, _, _, hge, hmB⟩ := entersSparseFastPath_eq_true_iff.mp hfast
    have ht := hSysT ((le_max_left _ _).trans (hN₀.trans ((le_max_right 1 N₀_leaf).trans hge)))
      hmB hsys
    have hp :
        (C_sys : ℝ) * ((encProd encUnary encSparseSystem (x.1.2, sys)).length + 1 : ℝ) ^ d_sys ≤
          (C_R0 : ℝ) * ((encLeafInput x).length + 1 : ℝ) ^ d_R0 := by
      dsimp only [C_R0, d_R0]
      exact_mod_cast comp_nat_poly_le (add_one_le_succ_mul_pow (hlen.trans (hPs _))) le_rfl
    exact Nat.cast_le.mp ((ht.trans (mul_le_mul_of_nonneg_right hp (by positivity))).trans
      (Nat.le_ceil _))
  set A_t := A_sys + 1
  set d_t := max (max d_dg d_ex0) (max d_pol (max d_R0 d_nm))
  set C_decl := C_dg + 2 * C_ex0 + 2 * (C_pol + PowE + 3 * (C_pol + C_R0 + 1) + 1)
  refine ⟨C_decl + C_nm, d_t, A_t, Nat.succ_pos _, fun x hlen_x => ?_⟩
  set L := (encLeafInput x).length
  set N := x.1.2
  have hrho_nn : 0 ≤ interpolationScale N := interpolationScale_nonneg N
  have hd_pol : d_pol ≤ d_t := (le_max_left _ _).trans (le_max_right _ _)
  have hdg_r := nat_poly_le_subexp (t := C_dg * (L + 1) ^ d_dg) le_rfl
    ((le_max_left _ _).trans (le_max_left _ _) : d_dg ≤ d_t) (Nat.cast_nonneg A_t) hrho_nn
  have hdecl_bound :
      ((branchedSparseCNFDeclaredCertificate k N₀_leaf N₀_top N₀_branch
          cBranch hbound).time x : ℝ) ≤
        (C_decl : ℝ) * (L + 1 : ℝ) ^ d_t * (2 : ℝ) ^ ((A_t : ℝ) * interpolationScale N) := by
    refine ((Nat.cast_le.mpr (hDeclT x)).trans_eq (Nat.cast_add _ _)).trans ?_
    split_ifs with hd
    · have hgt_dense : leafDensityRatio k N * N < x.2.length :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp hd).2
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos fun hpos =>
        (leafOccBound_mul_succ_le_leafDensityRatio_mul hpos).not_gt (hgt_dense.trans_le hlen_x)
      have hex_nat : (2 ^ N + 1) * (C_ex0 * (L + 1) ^ d_ex0) ≤ (2 * C_ex0) * (L + 1) ^ d_ex0 := by
        simp only [hN0, pow_zero, Nat.reduceAdd, mul_assoc, le_rfl]
      exact subexp_add_le hdg_r
        (nat_poly_le_subexp hex_nat ((le_max_right _ _).trans (le_max_left _ _))
          (Nat.cast_nonneg A_t) hrho_nn)
        (Nat.le_add_right _ _)
    · have hinner_t := hInnerDeclT R hValidR x
      dsimp only [sparseCNFTimeBound] at hinner_t
      cases hfast : entersSparseFastPath k (max 1 N₀_leaf) x.1.2 (leafDensityRatio k x.1.2) x.2
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hinner_t
        have hpol_r := nat_poly_le_subexp
          (hinner_t.trans ((Nat.mul_le_mul_left 2 (add_one_le_succ_mul_pow (hPol L))).trans_eq
            (Nat.mul_assoc 2 _ _).symm)) hd_pol (Nat.cast_nonneg A_t) hrho_nn
        exact subexp_add_le hdg_r hpol_r
          (Nat.add_le_add (Nat.le_add_right _ _)
            (Nat.mul_le_mul_left 2
              (Nat.add_le_add ((Nat.le_add_right C_pol PowE).trans (Nat.le_add_right _ _)) le_rfl)))
      · simp only [hfast, ↓reduceIte] at hinner_t
        obtain ⟨_, he, _, hge, hmB⟩ := entersSparseFastPath_eq_true_iff.mp hfast
        have hN_min : N_min ≤ N := hN₀.trans ((le_max_right 1 N₀_leaf).trans hge)
        have hN2 : 2 ≤ N := ((by decide : 2 ≤ 16384).trans (hNsys16.trans (le_max_left _ _))).trans
          hN_min
        have hm1 : 1 ≤ x.2.length := List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp he)
        have hpol_At := nat_poly_le_subexp (hPol L) hd_pol (Nat.cast_nonneg A_t) hrho_nn
        have hqinit_r := initTests_time_le_subexp (L := L) (d_t := d_t) (A_t := A_t)
          hN2 hmB (hCB N hN2) (Nat.succ_pos A_sys) (hQi _) hNinit
        have hprod_r := subexp_mul_rpow (A := (A_t : ℝ))
          (greedy_query_overhead_le hm1 hmB (hCB N hN2) (hNq N ((le_max_right _ _).trans hN_min)))
          (add_ceil_subexp_le (C₂ := C_R0) (hPol L) hd_pol
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
            (Nat.cast_nonneg A_sys) hrho_nn)
          (by simp only [A_t, Nat.cast_add, Nat.cast_one, add_comm]) (by positivity)
        have hsum_r : _ ≤ ((C_pol + PowE + 3 * (C_pol + C_R0 + 1) + 1 : ℕ) : ℝ) *
            (L + 1 : ℝ) ^ d_t * (2 : ℝ) ^ ((A_t : ℝ) * interpolationScale N) :=
          subexp_add_le
            (subexp_add_le (subexp_add_le (C := C_pol + PowE) hpol_At hqinit_r le_rfl)
              (C := C_pol + PowE + 3 * (C_pol + C_R0 + 1)) hprod_r le_rfl)
            (nat_poly_le_subexp (t := 1) (C := 1) (d := 0) (by simp) (Nat.zero_le d_t)
              (Nat.cast_nonneg A_t) hrho_nn)
            le_rfl
        refine subexp_add_le hdg_r (C₂ := 2 * (C_pol + PowE + 3 * (C_pol + C_R0 + 1) + 1))
          ((Nat.cast_le.mpr hinner_t).trans ?_)
          (Nat.add_le_add_right (Nat.le_add_right _ _) _)
        conv_lhs =>
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        exact (mul_le_mul_of_nonneg_left hsum_r zero_le_two).trans_eq
          (by rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, ← mul_assoc])
  refine ⟨hdecl_bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity))
    (by positivity)), ?_⟩
  exact (Nat.cast_le.mpr (hLeafT x)).trans
    ((Nat.cast_add _ _).le.trans (subexp_add_le hdecl_bound
      (nat_poly_le_subexp le_rfl ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))) (Nat.cast_nonneg A_t) hrho_nn) le_rfl))

/-- **Existential fast-regime `2 ^ {O_k(interpolationScale N)}` runtime bound
(§5.5, §6.3 eq. (6.4), §6.4 Proposition 6.4)**:
under `BranchPolylogTimeBound N₀_branch cBranch` and polynomial branch workspace `hs_br`, there
exist `N₀_leaf N₀_top C_t d_t A_t : ℕ` (`1 ≤ A_t`) bounding both leaf certificates across all
`x = ((c, N), ψ)` satisfying `ψ.length ≤ leafOccBound k N * N + 1` (including `N = 0`). -/
theorem exists_branchedSparseCNF_time_bound (k N₀_branch : ℕ)
    {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hs_br : PolyBounded (fun x => (encBranchEvalInput x).length) cBranch.space)
    (hbr_time : BranchPolylogTimeBound N₀_branch cBranch) :
    ∃ N₀_leaf N₀_top C_t d_t A_t : ℕ, 1 ≤ A_t ∧
      ∀ x : (Unit × ℕ) × CNF ℕ,
        let ((_, N), ψ) := x
        ψ.length ≤ leafOccBound k N * N + 1 →
          ((branchedSparseCNFDeclaredCertificate k N₀_leaf N₀_top N₀_branch
              cBranch hbound).time x : ℝ) ≤
            (C_t : ℝ) * ((encLeafInput x).length + 1 : ℝ) ^ d_t *
              (2 : ℝ) ^ ((A_t : ℝ) * interpolationScale N) ∧
          ((branchedSparseCNFLeafCertificate k N₀_leaf N₀_top N₀_branch
              cBranch hbound).time x : ℝ) ≤
            (C_t : ℝ) * ((encLeafInput x).length + 1 : ℝ) ^ d_t *
              (2 : ℝ) ^ ((A_t : ℝ) * interpolationScale N) := by
  obtain ⟨N_min, _, hBound⟩ :=
    exists_threshold_branchedSparseCNF_time_bound k 0 N₀_branch cBranch hbound hs_br hbr_time
  exact ⟨N_min, 0, hBound N_min le_rfl⟩

end Cslib.Complexity.BranchedSparseCNFCounter
