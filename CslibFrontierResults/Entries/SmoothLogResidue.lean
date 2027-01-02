/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.AlgebraicGeometry.SmoothLogResidue

/-!
# Collected results: Algebraic Hartogs for Noetherian normal domains
-/

register_result "stacks-031t-normal-domain-height-one-intersection" where
  title := "Height-1 associated primes and codimension-1 intersection for Noetherian normal \
    domains"
  topic := "algebraic geometry"
  sources := [
    { paper := StacksProject,
      theorem := "Lemma 10.157.6 (Tag 031T), part (1) (height conclusion) and part (2)",
      locator := "Algebra, Section 10.157, Tag 031T (https://stacks.math.columbia.edu/tag/031T)" }
  ]
  theorems := [
    Cslib.ForMathlib.KaehlerForms.height_eq_one_of_isAssociatedPrime_quotient_span,
    Cslib.ForMathlib.KaehlerForms.bot_eq_iInf_height_one_localization
  ]
  review := .recorded
  scope := "For any Noetherian integrally closed domain A ([CommRing A] [IsDomain A] \
    [IsNoetherianRing A] [IsIntegrallyClosed A]), height_eq_one_of_isAssociatedPrime_quotient_span \
    proves the height conclusion of Stacks Project Lemma 10.157.6 (Tag 031T) part (1): every \
    associated prime p of A ⧸ Ideal.span {b} for nonzero b : A satisfies p.height = 1. For any \
    fraction field K of A ([Field K] [Algebra A K] [IsFractionRing A K]), \
    bot_eq_iInf_height_one_localization proves part (2): the embedded copy (⊥ : Subalgebra A K) \
    of A equals the infimum of the localized A-subalgebras Localization.subalgebra K p.primeCompl \
    (Ideal.primeCompl_le_nonZeroDivisors p) over all prime ideals p : Ideal A with p.height = 1 \
    (using the elementwise form algebraic_hartogs). Does not state the no-embedded-primes clause \
    of part (1) as a separate predicate and does not formalize part (3) of Lemma 10.157.6 \
    (associated primes of R / (R ∩ xR) for nonzero x ∈ K). The free and locally free \
    differential-form regularity lemmas in SmoothLogResidue.lean are derived applications of this \
    codimension-one intersection result rather than direct formalizations of the scheme-level \
    reflexive-sheaf equivalence in Stacks Project Tag 0AY6."
