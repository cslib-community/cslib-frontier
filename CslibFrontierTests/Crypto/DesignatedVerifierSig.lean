/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.DesignatedVerifierSig

/-!
# Tests for designated-verifier signatures

Executable `decide` / `decide +kernel` checks, exact `PMF` instantiations, and negative boundary
witnesses for `Cslib.Crypto.Protocols.DesignatedVerifierSig` over `ZMod 7`, `ZMod 11`, and
`ZMod 7 × ZMod 7` (all fixtures hoisted to `@[expose] def` in lowerCamelCase with zero `let`
bindings in theorem types):

1. Completeness of both `sign` and `simSign` over `ZMod 7` (`g = 1`) and `ZMod 11` (`g = 2`),
   including `commitOfSig` recovery and exact `signDist = simSignDist` `PMF` equality with point
   mass `(343 : ℝ≥0∞)⁻¹`.
2. Two-fork extraction recovering `skS` on branch 1 and `skV` on branch 2 over `ZMod 7`.
3. Negative boundary witnesses: tampered `s₂` failing `verify`, mismatched `c₁ + c₂ ≠ H(...)`,
   degenerate `g = 0` breaking exact secret-key extraction, and non-subgroup
   `pkV = (0, 1) ∉ ⟨(1, 0)⟩` in `ZMod 7 × ZMod 7` (where `sign` still produces valid signatures
   with `R₂ ∉ ⟨(1, 0)⟩`, while no `skV : ZMod 7` satisfies `skV • (1, 0) = (0, 1)`).
-/

public section

namespace CslibFrontierTests.Crypto.DesignatedVerifierSig

open Cslib.Crypto.Protocols.DesignatedVerifierSig
open scoped ENNReal

/-- Challenge hash on `ZMod 7`. -/
@[expose] def hash7 (pkS pkV R₁ R₂ : ZMod 7) (m : Fin 2) : ZMod 7 :=
  pkS + 2 * pkV + 3 * R₁ + 4 * R₂ + (m.val : ZMod 7) + 1

/-- Challenge hash on `ZMod 11`. -/
@[expose] def hash11 (pkS pkV R₁ R₂ : ZMod 11) (m : Fin 2) : ZMod 11 :=
  2 * pkS + pkV + 5 * R₁ + 3 * R₂ + (m.val : ZMod 11) + 2

/-- Challenge hash on `ZMod 7 × ZMod 7` reading both coordinates via pattern matching. -/
@[expose] def hashProd7 :
    (ZMod 7 × ZMod 7) → (ZMod 7 × ZMod 7) → (ZMod 7 × ZMod 7) → (ZMod 7 × ZMod 7) →
      Fin 2 → ZMod 7
  | (a₁, a₂), (b₁, b₂), (r₁, r₂), (t₁, t₂), m =>
    a₁ + a₂ + b₁ + 2 * b₂ + r₁ + 3 * r₂ + t₁ + 4 * t₂ + (m.val : ZMod 7)

/-- Sample randomness over `ZMod 7`. -/
@[expose] def rand7 : Rand 7 :=
  ⟨2, 4, 5⟩

/-- Sample randomness over `ZMod 11`. -/
@[expose] def rand11 : Rand 11 :=
  ⟨6, 3, 9⟩

/-- Real signature over `ZMod 7` (`g = 1, skS = 3, pkV = 5, m = 0`). -/
@[expose] def realSig7 : DVSSig 7 :=
  sign (1 : ZMod 7) hash7 3 5 0 rand7

/-- Verifier-simulated signature over `ZMod 7` (`g = 1, pkS = 3, skV = 5, m = 0`). -/
@[expose] def simSig7 : DVSSig 7 :=
  simSign (1 : ZMod 7) hash7 3 5 0 rand7

/-- Real signature over `ZMod 11` (`g = 2, skS = 4, pkV = 6 • 2 = 1, m = 1`). -/
@[expose] def realSig11 : DVSSig 11 :=
  sign (2 : ZMod 11) hash11 4 ((6 : ZMod 11) • (2 : ZMod 11)) 1 rand11

/-- Verifier-simulated signature over `ZMod 11` (`g = 2, pkS = 4 • 2 = 8, skV = 6, m = 1`). -/
@[expose] def simSig11 : DVSSig 11 :=
  simSign (2 : ZMod 11) hash11 ((4 : ZMod 11) • (2 : ZMod 11)) 6 1 rand11

/-- Fork transcript sharing `commitOfSig` with `realSig7` (`R₁ = 2, R₂ = 6`) on branch 1
(`c₁' = realSig7.c₁ + 1`, `s₁' = 2 + c₁' * 3`, branch 2 unchanged). -/
@[expose] def forkBranch1Sig7 : DVSSig 7 :=
  ⟨realSig7.c₁ + 1, 2 + (realSig7.c₁ + 1) * 3, realSig7.c₂, realSig7.s₂⟩

/-- Fork transcript sharing `commitOfSig` with `simSig7` (`R₁ = 0, R₂ = 2`) on branch 2
(`c₂' = simSig7.c₂ + 2`, `s₂' = 2 + c₂' * 5`, branch 1 unchanged). -/
@[expose] def forkBranch2Sig7 : DVSSig 7 :=
  ⟨simSig7.c₁, simSig7.s₁, simSig7.c₂ + 2, 2 + (simSig7.c₂ + 2) * 5⟩

/-- Real signature in `ZMod 7 × ZMod 7` with `g = (1, 0)`, `skS = 3`, and non-subgroup
`pkV = (0, 1) ∉ ⟨(1, 0)⟩`. -/
@[expose] def prodSig7 : DVSSig 7 :=
  sign ((1 : ZMod 7), (0 : ZMod 7)) hashProd7 3 ((0 : ZMod 7), (1 : ZMod 7)) 0 rand7

/-- Completeness of both `sign` and `simSign` over `ZMod 7` and `ZMod 11`, plus `commitOfSig`
recovery checks. -/
theorem completeness_decide :
    verify (1 : ZMod 7) hash7 3 5 0 realSig7 ∧
    verify (1 : ZMod 7) hash7 3 5 0 simSig7 ∧
    simSign (1 : ZMod 7) hash7 3 5 0 ⟨5 - 4 * 5, realSig7.c₁, realSig7.s₁⟩ = realSig7 ∧
    commitOfSig (1 : ZMod 7) 3 5 realSig7 = ⟨2, 5 - 4 * 5⟩ ∧
    commitOfSig (1 : ZMod 7) 3 5 simSig7 = ⟨5 - 4 * 3, 2⟩ ∧
    verify (2 : ZMod 11) hash11 ((4 : ZMod 11) • (2 : ZMod 11)) ((6 : ZMod 11) • (2 : ZMod 11))
      1 realSig11 ∧
    verify (2 : ZMod 11) hash11 ((4 : ZMod 11) • (2 : ZMod 11)) ((6 : ZMod 11) • (2 : ZMod 11))
      1 simSig11 := by
  decide

/-- Two-fork extraction checks over `ZMod 7`: branch 1 recovers `skS = 3` and branch 2 recovers
`skV = 5`. -/
theorem fork_extraction_decide :
    commitOfSig (1 : ZMod 7) 3 5 realSig7 = commitOfSig (1 : ZMod 7) 3 5 forkBranch1Sig7 ∧
    realSig7.c₁ + realSig7.c₂ ≠ forkBranch1Sig7.c₁ + forkBranch1Sig7.c₂ ∧
    (realSig7.s₁ - forkBranch1Sig7.s₁) * (realSig7.c₁ - forkBranch1Sig7.c₁)⁻¹ = (3 : ZMod 7) ∧
    commitOfSig (1 : ZMod 7) 3 5 simSig7 = commitOfSig (1 : ZMod 7) 3 5 forkBranch2Sig7 ∧
    simSig7.c₁ + simSig7.c₂ ≠ forkBranch2Sig7.c₁ + forkBranch2Sig7.c₂ ∧
    (simSig7.s₂ - forkBranch2Sig7.s₂) * (simSig7.c₂ - forkBranch2Sig7.c₂)⁻¹ = (5 : ZMod 7) := by
  decide +kernel

/-- Negative boundary witnesses: tampered `s₂`, mismatched `c₁ + c₂`, degenerate `g = 0` breaking
exact secret-key extraction, and non-subgroup `pkV = (0, 1) ∉ ⟨(1, 0)⟩` in `ZMod 7 × ZMod 7`. -/
theorem negative_boundaries_decide :
    ¬ verify (1 : ZMod 7) hash7 3 5 0 ⟨realSig7.c₁, realSig7.s₁, realSig7.c₂, realSig7.s₂ + 1⟩ ∧
    ¬ verify (1 : ZMod 7) hash7 3 5 0 ⟨realSig7.c₁ + 1, realSig7.s₁, realSig7.c₂, realSig7.s₂⟩ ∧
    commitOfSig (q := 7) (0 : ZMod 7) ((3 : ZMod 7) • (0 : ZMod 7)) ((5 : ZMod 7) • (0 : ZMod 7))
        ⟨0, 0, 0, 0⟩ =
      commitOfSig (q := 7) (0 : ZMod 7) ((3 : ZMod 7) • (0 : ZMod 7)) ((5 : ZMod 7) • (0 : ZMod 7))
        ⟨1, 0, 0, 0⟩ ∧
    ((0 : ZMod 7) - 0) * ((0 : ZMod 7) - 1)⁻¹ ≠ (3 : ZMod 7) ∧
    (∀ skV : ZMod 7, skV • ((1 : ZMod 7), (0 : ZMod 7)) ≠ ((0 : ZMod 7), (1 : ZMod 7))) ∧
    verify ((1 : ZMod 7), (0 : ZMod 7)) hashProd7
      ((3 : ZMod 7) • ((1 : ZMod 7), (0 : ZMod 7))) ((0 : ZMod 7), (1 : ZMod 7)) 0 prodSig7 ∧
    (∀ k : ZMod 7,
      k • ((1 : ZMod 7), (0 : ZMod 7)) ≠
        (commitOfSig ((1 : ZMod 7), (0 : ZMod 7))
          ((3 : ZMod 7) • ((1 : ZMod 7), (0 : ZMod 7)))
          ((0 : ZMod 7), (1 : ZMod 7)) prodSig7).R₂) := by
  decide +kernel

/-- Local primality witness for `7`. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Exact `PMF` non-transferability (`signDist = simSignDist`), exact point mass `343⁻¹`, and
direct instantiation of `extract_eq_sk_of_fork` over `ZMod 7`. -/
theorem pmf_nontransferability_and_extract_zmod7 :
    signDist (1 : ZMod 7) hash7 3 ((5 : ZMod 7) • (1 : ZMod 7)) 0 =
      simSignDist (1 : ZMod 7) hash7 ((3 : ZMod 7) • (1 : ZMod 7)) 5 0 ∧
    signDist (1 : ZMod 7) hash7 3 ((5 : ZMod 7) • (1 : ZMod 7)) 0 realSig7 = (343 : ℝ≥0∞)⁻¹ ∧
    simSignDist (1 : ZMod 7) hash7 ((3 : ZMod 7) • (1 : ZMod 7)) 5 0 realSig7 = (343 : ℝ≥0∞)⁻¹ ∧
    ((realSig7.c₁ ≠ forkBranch1Sig7.c₁ ∧
        (realSig7.s₁ - forkBranch1Sig7.s₁) * (realSig7.c₁ - forkBranch1Sig7.c₁)⁻¹ = 3) ∨
      (realSig7.c₂ ≠ forkBranch1Sig7.c₂ ∧
        (realSig7.s₂ - forkBranch1Sig7.s₂) * (realSig7.c₂ - forkBranch1Sig7.c₂)⁻¹ = 5)) := by
  have heq := signDist_eq_simSignDist (1 : ZMod 7) hash7 3 5 0
  have hmass :
      signDist (1 : ZMod 7) hash7 3 ((5 : ZMod 7) • (1 : ZMod 7)) 0 realSig7 = (343 : ℝ≥0∞)⁻¹ := by
    have h := signDist_apply_sign (1 : ZMod 7) hash7 3 ((5 : ZMod 7) • (1 : ZMod 7)) 0 rand7
    have hpow : (((7 : ℕ) : ℝ≥0∞) ^ 3) = 343 := by norm_num
    rw [hpow] at h
    simpa only [realSig7, smul_eq_mul, mul_one] using h
  refine ⟨heq, hmass, ?_, ?_⟩
  · rwa [← heq]
  · exact extract_eq_sk_of_fork (g := (1 : ZMod 7)) (by decide) (by decide) (by decide)

end CslibFrontierTests.Crypto.DesignatedVerifierSig
