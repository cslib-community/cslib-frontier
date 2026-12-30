/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.FieldTheory.Finite.SelfDualNormalBasis
import CslibFrontier.Foundations.FieldTheory.Finite.TrinomialSelfDualBasis

/-!
# Collected results: binary self-dual normal bases and explicit trinomial generators

Registers:
1. The binary (`q = 2`) specialization of Lempel and Weinberger's characterization of finite fields
   admitting a self-dual (self-complementary) normal basis ([LempelWeinberger1988]).
2. The independent explicit closed-form self-dual normal basis construction for
   `Cslib.TrinomialField t` (`original := true`, `sources := []`).

## References

* [A. Lempel, M. J. Weinberger,
  *Self-Complementary Normal Bases in Finite Fields*][LempelWeinberger1988]
* Uses `CslibFrontierResults.Registry` authored by Christian Reitwiessner and Samuel Schlesinger.
-/

register_result "lempel-weinberger-binary-self-dual-normal-basis" where
  title := "Lempel-Weinberger characterization of self-dual normal bases over GF(2)"
  topic := "coding theory"
  sources := [
    { paper := LempelWeinberger1988, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.exists_isSelfDualNormalElem_iff
  ]
  corollaries := [
    Cslib.exists_isSelfDualNormalElem_of_odd,
    Cslib.exists_isSelfDualNormalElem_of_two_mul_odd,
    Cslib.not_exists_isSelfDualNormalElem_of_four_dvd
  ]
  review := .recorded
  reviewNote := "Bibliographic metadata and SIAM abstract verified (SIAM J. Discrete Math. 1(2), \
    pp. 193-198, 1988, doi:10.1137/0401021), which states that GF(q^n) over GF(q) has a \
    self-complementary normal basis iff n is odd or (n = 2 mod 4 and q is even); full paper PDF \
    is paywalled on epubs.siam.org so internal printed theorem and section numbers remain \
    unverified. Awaiting separate-context non-author review (not human review)."
  scope := "Binary (q = 2) specialization of Lempel and Weinberger (1988): for any finite binary \
    field F (Field F, Finite F, Algebra (ZMod 2) F), there exists β : F with \
    IsSelfDualNormalElem F β iff ¬ 4 ∣ Module.finrank (ZMod 2) F. In LempelWeinberger1988, the \
    general criterion for GF(q^n)/GF(q) is that n is odd or (n = 2 mod 4 and q is even), which \
    at q = 2 simplifies identically to ¬ 4 ∣ n. General prime-power base fields q > 2 and \
    algorithmic construction complexity are out of scope. IsSelfDualNormalElem F β requires \
    FiniteDimensional (ZMod 2) F together with trace-orthonormality Tr(β^(2^i) * β^(2^j)) = \
    δ_{i,j} on Fin (Module.finrank (ZMod 2) F), ruling out infinite-dimensional extensions."

register_result "trinomial-field-explicit-self-dual-normal-basis" where
  title := "Explicit closed-form self-dual normal basis for binary cyclotomic trinomial fields"
  topic := "coding theory"
  original := true
  sources := []
  theorems := [
    Cslib.TrinomialField.isSelfDualNormalElem_selfDualNormalGen,
    Cslib.TrinomialField.isSelfDualBasis_selfDualNormalBasis,
    Cslib.TrinomialField.val_equivFin_selfDualNormalGen
  ]
  corollaries := [
    Cslib.TrinomialField.selfDualNormalGenCode_lt
  ]
  review := .recorded
  reviewNote := "Independent library-original construction (original := true, sources := []); no \
    specific numbered theorem endpoint in LempelWeinberger1988 is claimed. Awaiting \
    separate-context non-author review (not human review)."
  scope := "Explicit closed-form self-dual normal generator selfDualNormalGen t = α^(3^t) + \
    ∑ s < t, (α^(3^t - 3^s) + α^(3^t + 3^s)) for every binary cyclotomic trinomial field \
    TrinomialField t = AdjoinRoot (X^(2*3^t) + X^(3^t) + 1) of degree 2 * 3^t over ZMod 2, \
    together with its sparse (2*t + 1)-bit power-basis coordinate code selfDualNormalGenCode t \
    under equivFin t. Independent construction with no claimed endpoint in LempelWeinberger1988."
