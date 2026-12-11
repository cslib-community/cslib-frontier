/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.InvPol
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Reduction

/-!
# Finite-domain CSP Inv–Pol and algebraic reductions
-/

register_result "finite-domain-inv-pol" where
  title := "Finite-domain Inv–Pol: nonempty relations invariant under all positive-arity \
    polymorphisms are primitive-positive definable with equality"
  topic := "complexity theory"
  sources := [
    { paper := Chen2006CSP,
      theorem := "Theorem 3.13 and Exercise 3.14",
      locator := "arXiv v1, pp. 9–10 (Definition 3.7 on p. 8)" },
    { paper := Bodirsky2026,
      theorem := "Theorem 22.5",
      locator := "arXiv v3 HTML, Section 21.2" }
  ]
  theorems := [Cslib.Complexity.FinCSP.exists_ppDefEq_of_polymorphisms]
  scope := "Converse direction Inv(Pol(Γ)) ⊆ ⟨Γ⟩_pp for any finite domain D and any (possibly \
    infinite) constraint language (arity, sem), including nullary and empty language relations \
    and target arity n = 0. Assumes R.Nonempty because PPDefEq models finite conjunctions of \
    atomic constraints and free-variable equalities without a falsity constant ⊥ (matching \
    Chen2006CSP Definition 3.7, whereas Bodirsky2026 Theorem 22.5 treats R = ∅ via ⊥)."

register_result "finite-domain-csp-polymorphism-reduction" where
  title := "Polymorphism inclusion implies polynomial-time reduction between finite-domain CSPs"
  topic := "complexity theory"
  sources := [
    { paper := Chen2006CSP,
      theorem := "Theorem 3.15 and Proposition 3.9",
      locator := "arXiv v1, pp. 8 and 11" },
    { paper := Bodirsky2026,
      theorem := "Corollary 22.6 and Lemma 17.2",
      locator := "arXiv v3 HTML, Section 21.2 (Corollary 22.6) and Section 15.3 (Lemma 17.2)" }
  ]
  theorems := [
    Cslib.Complexity.FinCSP.polyTimeReducible_of_ppDefEq,
    Cslib.Complexity.FinCSP.polyTimeReducible_of_polymorphisms,
    Cslib.Complexity.FinCSP.polyTimeReducible_of_polymorphisms_all_arities
  ]
  scope := "Fixed finite source alphabet Src, finite domain D (empty D handled directly since \
    ExactCSPSAT is empty), and nonempty target alphabet Rel (supplying the malformed-arity reject \
    instance CSP.malformedReject for exact-arity rejection; when Rel is empty and D is nonempty, \
    ExactCSPSAT is Set.univ). polyTimeReducible_of_ppDefEq reduces directly from fixed PPDefEq \
    gadgets (over arbitrary D); polyTimeReducible_of_polymorphisms assumes positive-arity \
    polymorphism inclusion (k > 0) and nonempty source relations; \
    polyTimeReducible_of_polymorphisms_all_arities drops nonemptiness by assuming inclusion for \
    all arities k ≥ 0 (including nullary operations). Proves native multi-tape Turing machine \
    PolyTimeReducible under encCSP encSrc encNat → encCSP encRel encNat (framed lists/pairs, \
    binary variable labels), rather than linear time or logspace."

register_result "finite-domain-csp-core-constants" where
  title := "Constant expansion of a finite core CSP reduces in polynomial time to the core CSP"
  topic := "complexity theory"
  sources := [
    { paper := Bodirsky2026,
      theorem := "Corollary 17.5 (via Lemma 17.3 and Proposition 17.4)",
      locator := "arXiv v3 HTML, Section 17.1" }
  ]
  theorems := [
    Cslib.Complexity.FinCSP.exists_ppDefEq_automorphismOrbit,
    Cslib.Complexity.FinCSP.polyTimeReducible_core_with_constants
  ]
  scope := "Automorphism-orbit pp-definability for arbitrary tuples of a finite core \
    (exists_ppDefEq_automorphismOrbit, Proposition 17.4) and the non-trivial reduction direction \
    CSP(Γ, ({d})_{d ∈ D}) ≤_p CSP(Γ) (polyTimeReducible_core_with_constants, Corollary 17.5) for \
    a fixed finite core constraint language (IsCore arity sem) over a finite domain D (with \
    [DecidableEq D]) and finite nonempty target alphabet Rel (for the exact-arity reject target). \
    Proves native multi-tape Turing machine PolyTimeReducible under encCSP (encSum encRel encD) \
    encNat → encCSP encRel encNat."
