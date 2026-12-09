/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.RingTheory.DedekindDomainsUniqueIdealFactorizationAndClassGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Checked Witnesses and Axiom Guards for `DedekindDomainsUniqueIdealFactorizationAndClassGroup`

Verifies:
1. Strict `module`-client zero-`Real` and zero-`Complex` compilation (`assert_not_exists Real` and
   `assert_not_exists Complex`).
2. Concrete binder-free witnesses for the Dedekind–Hasse PID criterion (on `ℤ` and
   `QuadraticAlgebra ℤ (-5) 1`), Motzkin–Campoli non-Euclidicity of `ℤ[(1 + √(-19))/2]`, and
   `QuadraticAlgebra ℤ (-5) 0` (`ℤ[√(-5)]`: `IsDedekindDomain`, non-unique irreducible
   factorization of `6`, prime-ideal factorization `⟨6⟩ = p2^2 * p3+ * p3-`, ideal-class dichotomy,
   and `Nonempty (ClassGroup (QuadraticAlgebra ℤ (-5) 0) ≃* Multiplicative (ZMod 2))`).
3. Standard-axiom `#guard_msgs in #print axioms` audits for all `19 / 19` public declarations.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.RingTheory.DedekindAndClassGroup

open Cslib.RingTheory.DedekindAndClassGroup

/-! ### 1. Dedekind–Hasse criterion & Motzkin universal side divisors -/

example : ∃ N : ℤ → ℕ, IsDedekindHasseNorm N :=
  (isPrincipalIdealRing_iff_exists_dedekindHasseNorm ℤ).mp inferInstance

example : ∃ u : ℤ, IsUniversalSideDivisor u :=
  exists_universalSideDivisor_of_wf_div
    (r := fun a b : ℤ => a.natAbs < b.natAbs)
    (measure Int.natAbs).wf
    (fun a b hb => ⟨a / b, a % b, (Int.mul_ediv_add_emod a b).symm,
      Or.inr (by have h1 := Int.emod_nonneg a hb; have h2 := Int.emod_lt a hb; omega)⟩)
    ⟨2, by decide, fun hu => by rcases Int.isUnit_iff.mp hu with h | h <;> cases h⟩

/-! ### 2. `QuadraticAlgebra ℤ (-5) 1` (`ℤ[(1 + √(-19))/2]`): non-Euclidean PID witnesses -/

example :
    (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-5) 1) ^ 2 =
      QuadraticAlgebra.omega - 5 ∧
    (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-5) 1).norm = 5 := by
  decide

example :
    IsDomain (QuadraticAlgebra ℤ (-5) 1) ∧
    IsDedekindHasseNorm (fun z : QuadraticAlgebra ℤ (-5) 1 => z.norm.natAbs) ∧
    IsPrincipalIdealRing (QuadraticAlgebra ℤ (-5) 1) ∧
    IsDedekindDomain (QuadraticAlgebra ℤ (-5) 1) ∧
    (¬ ∃ u : QuadraticAlgebra ℤ (-5) 1, IsUniversalSideDivisor u) ∧
    ¬ ∃ E : EuclideanDomain (QuadraticAlgebra ℤ (-5) 1),
      E.toCommRing = (inferInstance : CommRing (QuadraticAlgebra ℤ (-5) 1)) := by
  have : IsDomain (QuadraticAlgebra ℤ (-5) 1) := isDomain_quadNegNineteen
  have : IsPrincipalIdealRing (QuadraticAlgebra ℤ (-5) 1) := isPrincipalIdealRing_quadNegNineteen
  exact ⟨isDomain_quadNegNineteen, isDedekindHasseNorm_quadNegNineteen,
    isPrincipalIdealRing_quadNegNineteen, inferInstance,
    not_exists_universalSideDivisor_quadNegNineteen, not_euclideanDomain_quadNegNineteen⟩

/-! ### 3. `QuadraticAlgebra ℤ (-5) 0` (`ℤ[√(-5)]`): `⟨6⟩` resolution & `Cl ≃* ℤ/2ℤ` -/

example :
    IsDedekindDomain (QuadraticAlgebra ℤ (-5) 0) ∧
    ¬ UniqueFactorizationMonoid (QuadraticAlgebra ℤ (-5) 0) ∧
    ¬ IsPrincipalIdealRing (QuadraticAlgebra ℤ (-5) 0) ∧
    (6 : QuadraticAlgebra ℤ (-5) 0) =
      (1 + QuadraticAlgebra.omega) * (1 - QuadraticAlgebra.omega) ∧
    Ideal.span ({(6 : QuadraticAlgebra ℤ (-5) 0)} : Set _) =
      p2NegFive ^ 2 * p3PlusNegFive * p3MinusNegFive :=
  ⟨isDedekindDomain_quadSqrtNegFive,
    not_ufd_and_not_pid_quadSqrtNegFive.left,
    not_ufd_and_not_pid_quadSqrtNegFive.right,
    six_nonunique_factorization_quadSqrtNegFive.right.left,
    span_six_eq_prime_ideal_product_quadSqrtNegFive.right.right.right.right⟩

example :
    p2NegFive.IsMaximal ∧
    ¬ p2NegFive.IsPrincipal ∧
    (p2NegFive * p3PlusNegFive).IsPrincipal ∧
    (p3PlusNegFive * p3MinusNegFive).IsPrincipal := by
  have hmp := p2NegFive_p3NegFive_maximal_and_nonprincipal
  have hdi := quadSqrtNegFive_ideal_class_dichotomy
  have hp3p_ne : p3PlusNegFive ≠ ⊥ := fun hbot => by
    have h3 : (3 : QuadraticAlgebra ℤ (-5) 0) ∈ (⊥ : Ideal (QuadraticAlgebra ℤ (-5) 0)) :=
      hbot ▸ Ideal.subset_span (Or.inl rfl)
    exact absurd (Ideal.mem_bot.mp h3) (by decide)
  have hp3m_ne : p3MinusNegFive ≠ ⊥ := fun hbot => by
    have h3 : (3 : QuadraticAlgebra ℤ (-5) 0) ∈ (⊥ : Ideal (QuadraticAlgebra ℤ (-5) 0)) :=
      hbot ▸ Ideal.subset_span (Or.inl rfl)
    exact absurd (Ideal.mem_bot.mp h3) (by decide)
  have hnp3p : ¬ p3PlusNegFive.IsPrincipal :=
    hmp.right.right.right.right.right.right.right.left
  have hnp3m : ¬ p3MinusNegFive.IsPrincipal :=
    hmp.right.right.right.right.right.right.right.right
  exact ⟨hmp.left, hmp.right.right.right.right.right.right.left,
    (hdi.left hp3p_ne).left.resolve_left hnp3p,
    hdi.right hp3p_ne hp3m_ne hnp3p hnp3m⟩

example :
    Nonempty (ClassGroup (QuadraticAlgebra ℤ (-5) 0) ≃* Multiplicative (ZMod 2)) :=
  classGroup_quadSqrtNegFive_mulEquiv_zmodTwo

/-! ### 4. Standard-axiom `#guard_msgs` audits for all `19 / 19` public declarations -/

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.IsDedekindHasseNorm' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.IsDedekindHasseNorm

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.isPrincipalIdealRing_iff_exists_dedekindHasseNorm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.RingTheory.DedekindAndClassGroup.isPrincipalIdealRing_iff_exists_dedekindHasseNorm

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.IsUniversalSideDivisor' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.IsUniversalSideDivisor

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.exists_universalSideDivisor_of_wf_div' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.exists_universalSideDivisor_of_wf_div

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.isDomain_quadNegNineteen' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.isDomain_quadNegNineteen

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.isDedekindHasseNorm_quadNegNineteen' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.isDedekindHasseNorm_quadNegNineteen

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.isPrincipalIdealRing_quadNegNineteen' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.isPrincipalIdealRing_quadNegNineteen

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.not_exists_universalSideDivisor_quadNegNineteen'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.RingTheory.DedekindAndClassGroup.not_exists_universalSideDivisor_quadNegNineteen

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.not_euclideanDomain_quadNegNineteen' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.not_euclideanDomain_quadNegNineteen

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.isDedekindDomain_quadSqrtNegFive' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.isDedekindDomain_quadSqrtNegFive

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.six_nonunique_factorization_quadSqrtNegFive'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.RingTheory.DedekindAndClassGroup.six_nonunique_factorization_quadSqrtNegFive

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.not_ufd_and_not_pid_quadSqrtNegFive' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.not_ufd_and_not_pid_quadSqrtNegFive

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.p2NegFive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.p2NegFive

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.p3PlusNegFive' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.p3PlusNegFive

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.p3MinusNegFive' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.p3MinusNegFive

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.p2NegFive_p3NegFive_maximal_and_nonprincipal' depends
  on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.p2NegFive_p3NegFive_maximal_and_nonprincipal

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.span_six_eq_prime_ideal_product_quadSqrtNegFive'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.span_six_eq_prime_ideal_product_quadSqrtNegFive

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.quadSqrtNegFive_ideal_class_dichotomy' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.quadSqrtNegFive_ideal_class_dichotomy

/--
info: 'Cslib.RingTheory.DedekindAndClassGroup.classGroup_quadSqrtNegFive_mulEquiv_zmodTwo' depends
  on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RingTheory.DedekindAndClassGroup.classGroup_quadSqrtNegFive_mulEquiv_zmodTwo

end CslibFrontierTests.Foundations.RingTheory.DedekindAndClassGroup
