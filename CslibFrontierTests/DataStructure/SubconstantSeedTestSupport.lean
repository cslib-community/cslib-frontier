/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.SeedTruncExec
public import CslibFrontierTests.SubconstantParams
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.Option

/-!
# Shared Test Fixtures for Subconstant-Redundancy Seed Samplers

Shared `canonicalSchedule sublinearRegime` fixtures and fuel-threshold helpers reused across the
`SeedTruncExec` and `RehashExec` test suites.
-/

public section

namespace CslibFrontierTests.DataStructure.SubconstantSeedTestSupport

open scoped ENNReal
open Cslib
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.OracleComp
open Cslib.Probability
open CslibFrontierTests.SubconstantParams
open Finset

/-- Canonical sublinear-regime schedule shared across seed-sampler test suites. -/
abbrev canonP : TreeSchedule := canonicalSchedule sublinearRegime

/-- Positive depth of `canonP`. -/
theorem zero_lt_depth : 0 < canonP.depth :=
  Nat.lt_of_lt_of_le Nat.zero_lt_two canonP.two_le_depth

/-- Depth of `canonP` exceeds `1`. -/
theorem one_lt_depth : 1 < canonP.depth :=
  Nat.lt_of_lt_of_le (by decide) canonP.two_le_depth

/-- Depth of `canonP` is at least `1`. -/
theorem one_le_depth : 1 ≤ canonP.depth := one_lt_depth.le

/-- Initial padded domain of `canonP.initPaddedDict`. -/
@[expose] def rootSetHi : Finset (Fin canonP.paddedUniv) :=
  canonP.paddedDom canonP.initPaddedDict

/-- `rootSetHi` satisfies the root occupancy window of `canonP`. -/
theorem rootBounds_rootSetHi :
    canonP.nLow 0 ≤ #rootSetHi ∧ #rootSetHi ≤ canonP.nHigh 0 :=
  ⟨canonP.matchesExternal_initPaddedDict.card_lo, canonP.matchesExternal_initPaddedDict.card_hi⟩

/-- Choosing fuel `N + 1` makes the `N * 2⁻¹ ^ (N + 1)` union bound strictly less than `1`. -/
theorem mul_inv_two_pow_lt_one (N : ℕ) :
    (N : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (N + 1) < 1 := by
  have hlt : N < 2 ^ (N + 1) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self N))
  have h2ne0 : (2 : ℝ≥0∞) ^ (N + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2net : (2 : ℝ≥0∞) ^ (N + 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.div_lt_iff (Or.inl h2ne0) (Or.inl h2net), one_mul]
  exact_mod_cast hlt

/-- Any optional seed sampler with `evalWith ... none < 1` has a supported `some` output. -/
theorem exists_some_of_evalWith_none_lt_one
    (p : OracleComp canonP.seedDrawSpec (Option canonP.SeedAssignment))
    (hnone : OracleComp.evalWith canonP.seedDrawLaw p none < 1) :
    ∃ s : canonP.SeedAssignment, some s ∈ p.support := by
  by_contra hno
  have hall0 : ∀ s : canonP.SeedAssignment,
      OracleComp.evalWith canonP.seedDrawLaw p (some s) = 0 := fun s => by
    by_contra hne
    exact hno ⟨s, OracleComp.mem_support_of_mem_support_evalWith
      ((PMF.mem_support_iff _ _).mpr hne)⟩
  have hsum := PMF.tsum_coe (OracleComp.evalWith canonP.seedDrawLaw p)
  rw [tsum_option_eq] at hsum
  simp only [hall0, tsum_zero, add_zero] at hsum
  exact hnone.ne hsum

end CslibFrontierTests.DataStructure.SubconstantSeedTestSupport
