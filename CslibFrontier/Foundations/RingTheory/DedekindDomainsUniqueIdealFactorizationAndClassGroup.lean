/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.EuclideanDomain.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dedekind–Hasse Norms, Non-Euclidean PID `ℤ[(1 + √(-19))/2]`, and `Cl(ℤ[√(-5)]) ≅ ℤ/2ℤ`

Strictly zero-`Real` (`assert_not_exists Real`) and zero-`Complex` (`assert_not_exists Complex`)
results built directly on Mathlib's zero-`Real` `IsDedekindDomain`, `QuadraticAlgebra`, and
`ClassGroup` APIs without Minkowski geometry:

1. **Dedekind–Hasse PID criterion & Motzkin's universal side divisors:**
   `IsDedekindHasseNorm` (following Dummit–Foote §8.2, omitting multiplicativity while constructing
   a multiplicative witness on any PID), `isPrincipalIdealRing_iff_exists_dedekindHasseNorm`,
   `IsUniversalSideDivisor`, and `exists_universalSideDivisor_of_wf_div` [Motzkin 1949].
2. **Non-Euclidean PID `QuadraticAlgebra ℤ (-5) 1` (`ℤ[(1 + √(-19))/2]`):**
   Proves that `z ↦ z.norm.natAbs` is a Dedekind–Hasse norm (`isDedekindHasseNorm_quadNegNineteen`),
   giving `IsPrincipalIdealRing (QuadraticAlgebra ℤ (-5) 1)` [Campoli 1988], while proving absence
   of universal side divisors and hence nonexistence of any compatible `EuclideanDomain` structure
   (`not_euclideanDomain_quadNegNineteen`) [Motzkin 1949].
3. **`QuadraticAlgebra ℤ (-5) 0` (`ℤ[√(-5)]`) — Dedekind domain, `⟨6⟩` resolution, and exact class
   group `ℤ/2ℤ`:**
   Establishes `IsDedekindDomain (QuadraticAlgebra ℤ (-5) 0)` via Mathlib's fundamental-discriminant
   integrally-closed theorem, exhibits `6 = 2 * 3 = (1 + ω) * (1 - ω)` (`¬ UFD`, `¬ PID`), resolves
   `⟨6⟩ = p2NegFive ^ 2 * p3PlusNegFive * p3MinusNegFive` into distinct non-principal maximal
   ideals, and proves `Nonempty (ClassGroup (QuadraticAlgebra ℤ (-5) 0) ≃* Multiplicative (ZMod 2))`
   by elementary Hermite normal form and integer congruence descent without Minkowski's bound.

## Main definitions

* `Cslib.RingTheory.DedekindAndClassGroup.IsDedekindHasseNorm`
* `Cslib.RingTheory.DedekindAndClassGroup.IsUniversalSideDivisor`
* `Cslib.RingTheory.DedekindAndClassGroup.p2NegFive`
* `Cslib.RingTheory.DedekindAndClassGroup.p3PlusNegFive`
* `Cslib.RingTheory.DedekindAndClassGroup.p3MinusNegFive`

## Main results

* `Cslib.RingTheory.DedekindAndClassGroup.isPrincipalIdealRing_iff_exists_dedekindHasseNorm`
* `Cslib.RingTheory.DedekindAndClassGroup.exists_universalSideDivisor_of_wf_div`
* `Cslib.RingTheory.DedekindAndClassGroup.isDomain_quadNegNineteen`
* `Cslib.RingTheory.DedekindAndClassGroup.isDedekindHasseNorm_quadNegNineteen`
* `Cslib.RingTheory.DedekindAndClassGroup.isPrincipalIdealRing_quadNegNineteen`
* `Cslib.RingTheory.DedekindAndClassGroup.not_exists_universalSideDivisor_quadNegNineteen`
* `Cslib.RingTheory.DedekindAndClassGroup.not_euclideanDomain_quadNegNineteen`
* `Cslib.RingTheory.DedekindAndClassGroup.isDedekindDomain_quadSqrtNegFive`
* `Cslib.RingTheory.DedekindAndClassGroup.six_nonunique_factorization_quadSqrtNegFive`
* `Cslib.RingTheory.DedekindAndClassGroup.not_ufd_and_not_pid_quadSqrtNegFive`
* `Cslib.RingTheory.DedekindAndClassGroup.p2NegFive_p3NegFive_maximal_and_nonprincipal`
* `Cslib.RingTheory.DedekindAndClassGroup.span_six_eq_prime_ideal_product_quadSqrtNegFive`
* `Cslib.RingTheory.DedekindAndClassGroup.quadSqrtNegFive_ideal_class_dichotomy`
* `Cslib.RingTheory.DedekindAndClassGroup.classGroup_quadSqrtNegFive_mulEquiv_zmodTwo`

## References

* R. Dedekind, *Supplement X* to P. G. L. Dirichlet, *Vorlesungen über Zahlentheorie*, 2nd ed.,
  1871.
* H. Hasse, *Über eindeutige Zerlegung in Primelemente oder in Primhauptideale in
  Integritätsbereichen*, J. Reine Angew. Math. 159, 3–12, 1928.
* T. S. Motzkin, *The Euclidean algorithm*, Bull. Amer. Math. Soc. 55, 1142–1146, 1949.
* O. A. Campoli, *A principal ideal domain that is not a Euclidean domain*, Amer. Math. Monthly
  95(9), 868–871, 1988.
* D. S. Dummit and R. M. Foote, *Abstract Algebra*, 3rd ed., §8.2, 2004.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.DedekindAndClassGroup

universe u

/-! ### 1. Dedekind–Hasse PID criterion and Motzkin's universal side divisors -/

/-- A function `N : R → ℕ` is a Dedekind–Hasse norm if it vanishes only at `0` and, whenever
`a, b ≠ 0` satisfy `¬ b ∣ a`, some `R`-linear combination `s * a - t * b` is nonzero of strictly
smaller norm than `b`. Following Dummit–Foote §8.2 (rather than Hasse 1928 Satz 2), multiplicativity
is omitted from the definition; the PID witness built in
`isPrincipalIdealRing_iff_exists_dedekindHasseNorm` is nonetheless multiplicative. -/
@[expose] def IsDedekindHasseNorm {R : Type u} [CommRing R] (N : R → ℕ) : Prop :=
  (∀ a : R, N a = 0 ↔ a = 0) ∧
    ∀ a b : R, a ≠ 0 → b ≠ 0 →
      b ∣ a ∨ ∃ s t : R, 0 < N (s * a - t * b) ∧ N (s * a - t * b) < N b

/-- R. Dedekind & H. Hasse's (1928) principal-ideal norm criterion (`iff`): an integral domain `R`
is a PID iff it admits a Dedekind–Hasse norm `N : R → ℕ`. -/
theorem isPrincipalIdealRing_iff_exists_dedekindHasseNorm (R : Type u) [CommRing R] [IsDomain R] :
    IsPrincipalIdealRing R ↔ ∃ N : R → ℕ, IsDedekindHasseNorm N := by
  constructor
  · intro _
    let _ := Classical.decEq R
    let _ : UniqueFactorizationMonoid R := PrincipalIdealRing.to_uniqueFactorizationMonoid
    let _ : NormalizationMonoid R :=
      (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
    let N : R → ℕ := fun a =>
      if a = 0 then 0 else 2 ^ (UniqueFactorizationMonoid.normalizedFactors a).card
    refine ⟨N, fun a => ?_, fun a b ha0 hb0 => ?_⟩
    · by_cases ha : a = 0
      · simp [N, ha]
      · simp only [N, ite_eq_right ha, ha, iff_false]
        exact pow_ne_zero _ (by decide)
    · by_cases hdvd : b ∣ a
      · exact Or.inl hdvd
      · right
        obtain ⟨d, hd_span⟩ := IsPrincipalIdealRing.principal (Ideal.span ({a, b} : Set R))
        have hd_span' : Ideal.span ({a, b} : Set R) = Ideal.span ({d} : Set R) := hd_span
        have ha_mem : a ∈ Ideal.span ({d} : Set R) := by
          rw [← hd_span']; exact Ideal.subset_span (Or.inl rfl)
        have hb_mem : b ∈ Ideal.span ({d} : Set R) := by
          rw [← hd_span']; exact Ideal.subset_span (Or.inr rfl)
        have hd_mem : d ∈ Ideal.span ({a, b} : Set R) := by
          rw [hd_span']; exact Ideal.subset_span rfl
        have hda : d ∣ a := Ideal.mem_span_singleton.mp ha_mem
        obtain ⟨q, hbq⟩ := Ideal.mem_span_singleton.mp hb_mem
        have hd0 : d ≠ 0 := fun h => hb0 (by simp [hbq, h])
        have hq0 : q ≠ 0 := fun h => hb0 (by simp [hbq, h])
        have hq_nu : ¬ IsUnit q := by
          intro hqu
          apply hdvd
          obtain ⟨u, rfl⟩ := hqu
          have hbd : b ∣ d := ⟨(u⁻¹ : Rˣ), by rw [hbq, mul_assoc, Units.mul_inv, mul_one]⟩
          exact hbd.trans hda
        have hd_comb : ∃ s t : R, s * a - t * b = d := by
          rw [Ideal.mem_span_pair] at hd_mem
          obtain ⟨s, t', hst⟩ := hd_mem
          exact ⟨s, -t', by linear_combination hst⟩
        obtain ⟨s, t, hst⟩ := hd_comb
        refine ⟨s, t, ?_, ?_⟩
        · rw [hst]
          simp only [N, ite_eq_right hd0]
          exact pow_pos (by decide) _
        · rw [hst]
          simp only [N, ite_eq_right hd0, ite_eq_right hb0]
          have hcard_eq : (UniqueFactorizationMonoid.normalizedFactors b).card =
              (UniqueFactorizationMonoid.normalizedFactors d).card +
                (UniqueFactorizationMonoid.normalizedFactors q).card := by
            rw [hbq, UniqueFactorizationMonoid.normalizedFactors_mul hd0 hq0, Multiset.card_add]
          have hq_pos : 0 < (UniqueFactorizationMonoid.normalizedFactors q).card := by
            rw [Multiset.card_pos]
            intro hzero
            exact hq_nu ((UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff hq0).mp hzero)
          rw [hcard_eq]
          exact Nat.pow_lt_pow_right (by decide) (by omega)
  · rintro ⟨N, hN0, hNstep⟩
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · exact ⟨⟨0, by simp [hI]⟩⟩
    · obtain ⟨a₀, ha₀I, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have hex : ∃ n : ℕ, ∃ b ∈ I, b ≠ 0 ∧ N b = n := ⟨N a₀, a₀, ha₀I, ha₀0, rfl⟩
      let _ := Classical.decPred fun n : ℕ => ∃ b ∈ I, b ≠ 0 ∧ N b = n
      obtain ⟨b, hbI, hb0, hNb⟩ := Nat.find_spec hex
      refine ⟨⟨b, le_antisymm (fun a haI => ?_) ((Ideal.span_singleton_le_iff_mem I).mpr hbI)⟩⟩
      by_cases ha0 : a = 0
      · subst ha0; exact Ideal.zero_mem _
      · rcases hNstep a b ha0 hb0 with hba | ⟨s, t, hpos, hlt⟩
        · exact Ideal.mem_span_singleton.mpr hba
        · exfalso
          have hrI : s * a - t * b ∈ I :=
            I.sub_mem (I.mul_mem_left s haI) (I.mul_mem_left t hbI)
          have hr0 : s * a - t * b ≠ 0 := fun h => by
            have h0 : N (s * a - t * b) = 0 := (hN0 _).mpr h
            omega
          exact Nat.find_min hex (hNb ▸ hlt) ⟨s * a - t * b, hrI, hr0, rfl⟩

/-- T. S. Motzkin's (1949) universal-side-divisor condition: a nonzero non-unit `u ∈ R` such that
every `x ∈ R` is congruent modulo `u` to `0` or a unit. -/
@[expose] def IsUniversalSideDivisor {R : Type u} [CommRing R] (u : R) : Prop :=
  u ≠ 0 ∧ ¬ IsUnit u ∧ ∀ x : R, u ∣ x ∨ ∃ v : R, IsUnit v ∧ u ∣ x - v

/-- Motzkin's (1949) necessary criterion for a well-founded Euclidean division algorithm: any
non-field commutative ring admitting a well-founded division relation possesses a universal side
divisor. -/
theorem exists_universalSideDivisor_of_wf_div {R : Type u} [CommRing R]
    {r : R → R → Prop} (hwf : WellFounded r)
    (hdiv : ∀ a b : R, b ≠ 0 → ∃ q rem : R, a = b * q + rem ∧ (rem = 0 ∨ r rem b))
    (hnu : ∃ x : R, x ≠ 0 ∧ ¬ IsUnit x) :
    ∃ u : R, IsUniversalSideDivisor u := by
  let S : Set R := {x | x ≠ 0 ∧ ¬ IsUnit x}
  obtain ⟨u, ⟨hu0, hunu⟩, humin⟩ := hwf.has_min S hnu
  refine ⟨u, hu0, hunu, fun x => ?_⟩
  obtain ⟨q, rem, hEq, hrem⟩ := hdiv x u hu0
  rcases hrem with rfl | hlt
  · exact Or.inl ⟨q, by simpa only [add_zero] using hEq⟩
  · by_cases hrem0 : rem = 0
    · exact Or.inl ⟨q, by simpa only [hrem0, add_zero] using hEq⟩
    · right
      have hrem_unit : IsUnit rem := by
        by_contra hnot
        exact humin rem ⟨hrem0, hnot⟩ hlt
      exact ⟨rem, hrem_unit, ⟨q, by rw [hEq, add_sub_cancel_right]⟩⟩

/-! ### 2. Shared integer arithmetic helpers -/

section SharedIntHelpers

private theorem int_one_le_sq_of_ne_zero {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have h1 : 1 ≤ x ∨ x ≤ -1 := by omega
  rcases h1 with h | h <;> nlinarith

private theorem int_sq_ne_two_three (x : ℤ) : x ^ 2 ≠ 2 ∧ x ^ 2 ≠ 3 := by
  constructor <;> intro h <;>
    (have hle1 : x ≤ 1 := by nlinarith
     have hle2 : -1 ≤ x := by nlinarith
     interval_cases x <;> norm_num at h)

private theorem quad_norm_four_mul {a b : ℤ} (z : QuadraticAlgebra ℤ a b) :
    4 * z.norm = (2 * z.re + b * z.im) ^ 2 + (-QuadraticAlgebra.discr a b) * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def, QuadraticAlgebra.discr_def]; ring

private theorem quad_norm_nonneg {a b : ℤ} (hd : QuadraticAlgebra.discr a b ≤ -1)
    (z : QuadraticAlgebra ℤ a b) : 0 ≤ z.norm := by
  have h4 := quad_norm_four_mul z
  nlinarith [sq_nonneg (2 * z.re + b * z.im), sq_nonneg z.im]

private theorem quad_norm_eq_zero_iff {a b : ℤ} (hd : QuadraticAlgebra.discr a b ≤ -1)
    (z : QuadraticAlgebra ℤ a b) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h0
    have h4 := quad_norm_four_mul z
    have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + b * z.im), sq_nonneg z.im]
    have hre : z.re = 0 := by rw [him] at h4; nlinarith [sq_nonneg (2 * z.re)]
    exact QuadraticAlgebra.ext hre him
  · rintro rfl; exact QuadraticAlgebra.norm_zero

private theorem quad_isUnit_iff {a b : ℤ} (hd : QuadraticAlgebra.discr a b ≤ -5)
    (u : QuadraticAlgebra ℤ a b) : IsUnit u ↔ u = 1 ∨ u = -1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  constructor
  · intro h
    have h1 : u.norm = 1 := h.resolve_right fun hm => by linarith [quad_norm_nonneg (by omega) u]
    have h4 := quad_norm_four_mul u
    have him : u.im = 0 := by
      by_contra hne
      have := int_one_le_sq_of_ne_zero hne
      nlinarith [sq_nonneg (2 * u.re + b * u.im)]
    have hre_sq : u.re ^ 2 = 1 := by rw [h1, him] at h4; linarith
    rcases sq_eq_one_iff.mp hre_sq with hre | hre
    · exact Or.inl (QuadraticAlgebra.ext hre him)
    · exact Or.inr (QuadraticAlgebra.ext hre him)
  · rintro (rfl | rfl)
    · exact Or.inl QuadraticAlgebra.norm_one
    · exact Or.inl (by rw [QuadraticAlgebra.norm_neg, QuadraticAlgebra.norm_one])

private theorem quad_norm_ne_two_three {a b : ℤ} (hd : QuadraticAlgebra.discr a b ≤ -13)
    (z : QuadraticAlgebra ℤ a b) : z.norm ≠ 2 ∧ z.norm ≠ 3 := by
  have h4 := quad_norm_four_mul z
  have hno : ∀ k : ℤ, k = 2 ∨ k = 3 → z.norm ≠ k := by
    intro k hk hzk
    have him : z.im = 0 := by
      by_contra hne
      have := int_one_le_sq_of_ne_zero hne
      rcases hk with rfl | rfl <;> nlinarith [sq_nonneg (2 * z.re + b * z.im)]
    have hre : z.re ^ 2 = k := by rw [hzk, him] at h4; linarith
    rcases hk with rfl | rfl
    · exact (int_sq_ne_two_three z.re).left hre
    · exact (int_sq_ne_two_three z.re).right hre
  exact ⟨hno 2 (Or.inl rfl), hno 3 (Or.inr rfl)⟩

private theorem int_centered_rem_shift (x s : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ q r : ℤ, r = x - (m : ℤ) * q ∧ -(m : ℤ) ≤ 2 * r + s ∧ 2 * r + s < (m : ℤ) := by
  let q : ℤ := (2 * x + s + (m : ℤ)) / (2 * (m : ℤ))
  let r : ℤ := x - (m : ℤ) * q
  have hm_pos : (0 : ℤ) < 2 * (m : ℤ) := by omega
  have hdiv := Int.mul_ediv_add_emod (2 * x + s + (m : ℤ)) (2 * (m : ℤ))
  have hlo := Int.emod_nonneg (2 * x + s + (m : ℤ)) hm_pos.ne'
  have hhi := Int.emod_lt_of_pos (2 * x + s + (m : ℤ)) hm_pos
  refine ⟨q, r, rfl, ?_, ?_⟩ <;> (dsimp only [r, q] at *; linarith)

private theorem exists_wf_div_of_euclideanDomain {R : Type u} [inst : CommRing R]
    (E : EuclideanDomain R) (hE : E.toCommRing = inst) :
    ∃ r : R → R → Prop, WellFounded r ∧
      ∀ a b : R, b ≠ 0 → ∃ q rem : R, a = b * q + rem ∧ (rem = 0 ∨ r rem b) := by
  have hzero : @Zero.zero _ E.toZero = (0 : R) :=
    congrArg (fun C : CommRing R => @Zero.zero _ C.toZero) hE
  have hadd : ∀ x y : R, @Add.add _ E.toAdd x y = x + y := fun x y =>
    congrFun (congrFun (congrArg (fun C : CommRing R => @Add.add _ C.toAdd) hE) x) y
  have hmul : ∀ x y : R, @Mul.mul _ E.toMul x y = x * y := fun x y =>
    congrFun (congrFun (congrArg (fun C : CommRing R => @Mul.mul _ C.toMul) hE) x) y
  refine ⟨E.r, E.r_wellFounded, fun a b hb => ?_⟩
  have hbE : b ≠ @Zero.zero _ E.toZero := hzero.symm ▸ hb
  refine ⟨E.quotient a b, E.remainder a b, ?_, Or.inr (E.remainder_lt a hbE)⟩
  have hEq : @Add.add _ E.toAdd (@Mul.mul _ E.toMul b (E.quotient a b)) (E.remainder a b) = a :=
    E.quotient_mul_add_remainder_eq a b
  rw [hadd, hmul] at hEq
  exact hEq.symm

end SharedIntHelpers

/-! ### 3. Non-Euclidean PID `QuadraticAlgebra ℤ (-5) 1` (`ℤ[(1 + √(-19))/2]`) -/

section QuadNegNineteen

private abbrev Q19 := QuadraticAlgebra ℤ (-5) 1

private theorem discr_Q19 : QuadraticAlgebra.discr (-5 : ℤ) 1 = -19 := by
  rw [QuadraticAlgebra.discr_def]; decide

private theorem norm_Q19_nonneg (z : Q19) : 0 ≤ z.norm :=
  quad_norm_nonneg (by rw [discr_Q19]; decide) z

private theorem norm_Q19_natAbs_cast (z : Q19) : (z.norm.natAbs : ℤ) = z.norm :=
  Int.natAbs_of_nonneg (norm_Q19_nonneg z)

private theorem norm_Q19_eq_zero_iff (z : Q19) : z.norm = 0 ↔ z = 0 :=
  quad_norm_eq_zero_iff (by rw [discr_Q19]; decide) z

private theorem norm_Q19_natAbs_eq_zero_iff (z : Q19) : z.norm.natAbs = 0 ↔ z = 0 := by
  rw [Int.natAbs_eq_zero, norm_Q19_eq_zero_iff]

/-- `QuadraticAlgebra ℤ (-5) 1` (`ℤ[(1 + √(-19))/2]`) is an integral domain (discriminant `-19`). -/
theorem isDomain_quadNegNineteen : IsDomain (QuadraticAlgebra ℤ (-5) 1) := by
  rw [QuadraticAlgebra.Int.isDomain_iff]
  rintro ⟨r, hr⟩
  rw [discr_Q19] at hr
  nlinarith

private theorem isUnit_Q19_iff (u : Q19) : IsUnit u ↔ u = 1 ∨ u = -1 :=
  quad_isUnit_iff (by rw [discr_Q19]; decide) u

private theorem norm_Q19_ne_two_three (z : Q19) : z.norm ≠ 2 ∧ z.norm ≠ 3 :=
  quad_norm_ne_two_three (by rw [discr_Q19]; decide) z

private theorem campoli_reduced_step {u v : ℤ} {m : ℕ} (hm : 2 ≤ m)
    (hgcd : Nat.gcd (Nat.gcd u.natAbs v.natAbs) m = 1) :
    ∃ s t : Q19,
      0 < (s * ⟨u, v⟩ - ⟨(m : ℤ), 0⟩ * t).norm.natAbs ∧
      (s * ⟨u, v⟩ - ⟨(m : ℤ), 0⟩ * t).norm.natAbs < m ^ 2 := by
  let d : ℕ := Nat.gcd v.natAbs m
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hd_dvd_m : d ∣ m := Nat.gcd_dvd_right _ _
  have hd_dvd_v : (d : ℤ) ∣ v := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  by_cases hd1 : 1 < d
  · let qm : ℕ := m / d
    have hqmd : qm * d = m := Nat.div_mul_cancel hd_dvd_m
    obtain ⟨v', hv'⟩ := hd_dvd_v
    obtain ⟨qx, r, hr_def, hr_lo, hr_hi⟩ :=
      int_centered_rem_shift ((qm : ℤ) * u) 0 (by omega : 1 ≤ m)
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hmdvd : (m : ℤ) ∣ (qm : ℤ) * u := ⟨qx, by linarith⟩
      have hddvd_u : (d : ℤ) ∣ u := by
        obtain ⟨k, hk⟩ := hmdvd
        have hqm_pos : (0 : ℤ) < (qm : ℤ) := by
          have : 0 < qm := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_m) hd_pos
          omega
        refine ⟨k, mul_left_cancel₀ hqm_pos.ne' ?_⟩
        have hcast : (qm : ℤ) * (d : ℤ) = (m : ℤ) := by exact_mod_cast hqmd
        calc (qm : ℤ) * u = (m : ℤ) * k := hk
          _ = (qm : ℤ) * ((d : ℤ) * k) := by rw [← hcast, mul_assoc]
      have hd_dvd_all : d ∣ Nat.gcd (Nat.gcd u.natAbs v.natAbs) m :=
        Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.mp hddvd_u) (Nat.gcd_dvd_left _ _)) hd_dvd_m
      rw [hgcd] at hd_dvd_all
      have := Nat.le_of_dvd (by decide) hd_dvd_all
      omega
    have hw : (⟨(qm : ℤ), 0⟩ : Q19) * ⟨u, v⟩ - ⟨(m : ℤ), 0⟩ * ⟨qx, v'⟩ = ⟨r, 0⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul]; linarith
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]
        have hcast : (qm : ℤ) * (d : ℤ) = (m : ℤ) := by exact_mod_cast hqmd
        rw [hv']
        linear_combination v' * hcast
    refine ⟨⟨(qm : ℤ), 0⟩, ⟨qx, v'⟩, ?_, ?_⟩
    · rw [hw]
      by_contra h0
      have hEq0 : (⟨r, 0⟩ : Q19) = 0 :=
        (norm_Q19_natAbs_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero (not_lt.mp h0))
      exact hr_ne (congrArg QuadraticAlgebra.re hEq0)
    · rw [hw]
      have hcast : ((⟨r, 0⟩ : Q19).norm.natAbs : ℤ) = r ^ 2 := by
        rw [norm_Q19_natAbs_cast, QuadraticAlgebra.norm_def]; ring
      have hltZ : ((⟨r, 0⟩ : Q19).norm.natAbs : ℤ) < ((m ^ 2 : ℕ) : ℤ) := by
        rw [hcast, Nat.cast_pow]; nlinarith
      exact_mod_cast hltZ
  · have hd_eq1 : d = 1 := by omega
    by_cases hm3 : 3 ≤ m
    · have hbez := Int.gcd_eq_gcd_ab v (m : ℤ)
      have hgcd_vm : Int.gcd v (m : ℤ) = 1 := hd_eq1
      rw [hgcd_vm, Nat.cast_one] at hbez
      let k : ℤ := Int.gcdA v (m : ℤ)
      let l : ℤ := Int.gcdB v (m : ℤ)
      have hkl : k * v + l * (m : ℤ) = 1 := by linarith
      obtain ⟨qx, r, hr_def, hr_lo, hr_hi⟩ := int_centered_rem_shift (k * u) 1 (by omega : 1 ≤ m)
      have hw : (⟨k, 0⟩ : Q19) * ⟨u, v⟩ - ⟨(m : ℤ), 0⟩ * ⟨qx, -l⟩ = ⟨r, 1⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul]; linarith
        · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]; linarith
      refine ⟨⟨k, 0⟩, ⟨qx, -l⟩, ?_, ?_⟩
      · rw [hw]
        by_contra h0
        have hEq0 : (⟨r, 1⟩ : Q19) = 0 :=
          (norm_Q19_natAbs_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero (not_lt.mp h0))
        have h10 : (1 : ℤ) = 0 := congrArg QuadraticAlgebra.im hEq0
        omega
      · rw [hw]
        have h4 : 4 * ((⟨r, 1⟩ : Q19).norm.natAbs : ℤ) = (2 * r + 1) ^ 2 + 19 := by
          rw [norm_Q19_natAbs_cast, QuadraticAlgebra.norm_def]; ring
        have hltZ : ((⟨r, 1⟩ : Q19).norm.natAbs : ℤ) < ((m ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_pow]
          have hmZ : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm3
          nlinarith
        exact_mod_cast hltZ
    · have hm2 : m = 2 := by omega
      subst hm2
      have hv_odd : v % 2 = 1 := by
        by_contra hne
        have hv_even : v % 2 = 0 := by omega
        have h2v : (2 : ℕ) ∣ v.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hv_even)
        have h2d : 2 ∣ d := Nat.dvd_gcd h2v dvd_rfl
        rw [hd_eq1] at h2d
        exact absurd (Nat.le_of_dvd (by decide) h2d) (by decide)
      by_cases hu_even : u % 2 = 0
      · have hw : (⟨1, -1⟩ : Q19) * ⟨u, v⟩ -
            ⟨((2 : ℕ) : ℤ), 0⟩ * ⟨(u + 5 * v - 1) / 2, (-u) / 2⟩ = ⟨1, 0⟩ := by
          apply QuadraticAlgebra.ext <;>
            simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
              QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul] <;> omega
        refine ⟨⟨1, -1⟩, ⟨(u + 5 * v - 1) / 2, (-u) / 2⟩, ?_, ?_⟩ <;>
          · rw [hw]; decide
      · have hu_odd : u % 2 = 1 := by omega
        have hw : (⟨0, 1⟩ : Q19) * ⟨u, v⟩ -
            ⟨((2 : ℕ) : ℤ), 0⟩ * ⟨(-5 * v - 1) / 2, (u + v) / 2⟩ = ⟨1, 0⟩ := by
          apply QuadraticAlgebra.ext <;>
            simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
              QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul] <;> omega
        refine ⟨⟨0, 1⟩, ⟨(-5 * v - 1) / 2, (u + v) / 2⟩, ?_, ?_⟩ <;>
          · rw [hw]; decide

/-- O. A. Campoli's (1988) elementary proof that the quadratic norm on `ℤ[(1 + √(-19))/2]` is a
Dedekind–Hasse norm. -/
theorem isDedekindHasseNorm_quadNegNineteen :
    IsDedekindHasseNorm (fun z : QuadraticAlgebra ℤ (-5) 1 => z.norm.natAbs) := by
  have : IsDomain Q19 := isDomain_quadNegNineteen
  refine ⟨norm_Q19_natAbs_eq_zero_iff, fun a b ha0 hb0 => ?_⟩
  let p : Q19 := a * star b
  let N : ℕ := b.norm.natAbs
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h => hb0 ((norm_Q19_natAbs_eq_zero_iff b).mp h)
  have hmul_star : b * star b = ⟨(N : ℤ), 0⟩ := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, norm_Q19_natAbs_cast]
    rfl
  let g : ℕ := Nat.gcd (Nat.gcd p.re.natAbs p.im.natAbs) N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hN_pos
  have hg_re : (g : ℤ) ∣ p.re :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hg_im : (g : ℤ) ∣ p.im :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hg_N : g ∣ N := Nat.gcd_dvd_right _ _
  obtain ⟨u, hu⟩ := hg_re
  obtain ⟨v, hv⟩ := hg_im
  let m : ℕ := N / g
  have hgm : g * m = N := Nat.mul_div_cancel' hg_N
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN_pos hg_N) hg_pos
  by_cases hm1 : m = 1
  · left
    have hgN_eq : g = N := by rw [← hgm, hm1, mul_one]
    have hp_eq : p = ⟨(N : ℤ), 0⟩ * ⟨u, v⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul]; rw [hu, ← hgN_eq]; ring
      · simp only [QuadraticAlgebra.im_mul]; rw [hv, ← hgN_eq]; ring
    have hstar_ne : star b ≠ 0 := by
      intro h0
      have hbN : b * star b = 0 := by rw [h0, mul_zero]
      rw [hmul_star] at hbN
      have hN0 : (N : ℤ) = 0 := congrArg QuadraticAlgebra.re hbN
      omega
    refine ⟨⟨u, v⟩, mul_right_cancel₀ hstar_ne ?_⟩
    calc a * star b = p := rfl
      _ = ⟨(N : ℤ), 0⟩ * ⟨u, v⟩ := hp_eq
      _ = (b * star b) * ⟨u, v⟩ := by rw [hmul_star]
      _ = (b * ⟨u, v⟩) * star b := by ring
  · right
    have hm2 : 2 ≤ m := by omega
    have hgcd1 : Nat.gcd (Nat.gcd u.natAbs v.natAbs) m = 1 := by
      have hu_abs : p.re.natAbs = g * u.natAbs := by
        rw [hu, Int.natAbs_mul, Int.natAbs_natCast]
      have hv_abs : p.im.natAbs = g * v.natAbs := by
        rw [hv, Int.natAbs_mul, Int.natAbs_natCast]
      have hmul_g : g * Nat.gcd (Nat.gcd u.natAbs v.natAbs) m = g := by
        calc g * Nat.gcd (Nat.gcd u.natAbs v.natAbs) m
            = Nat.gcd (g * Nat.gcd u.natAbs v.natAbs) (g * m) := (Nat.gcd_mul_left _ _ _).symm
          _ = Nat.gcd (Nat.gcd (g * u.natAbs) (g * v.natAbs)) (g * m) := by
              rw [← Nat.gcd_mul_left]
          _ = g := by rw [← hu_abs, ← hv_abs, hgm]
      exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul_g.trans (mul_one g).symm)
    obtain ⟨s, t, hpos, hlt⟩ := campoli_reduced_step hm2 hgcd1
    have hrel : (s * a - t * b) * star b = ⟨(g : ℤ), 0⟩ * (s * ⟨u, v⟩ - ⟨(m : ℤ), 0⟩ * t) := by
      have hp_fac : p = ⟨(g : ℤ), 0⟩ * ⟨u, v⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul]; rw [hu]; ring
        · simp only [QuadraticAlgebra.im_mul]; rw [hv]; ring
      have hN_fac : (⟨(N : ℤ), 0⟩ : Q19) = ⟨(g : ℤ), 0⟩ * ⟨(m : ℤ), 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul]
          have hgmZ : (g : ℤ) * (m : ℤ) = (N : ℤ) := by exact_mod_cast hgm
          linarith
        · simp only [QuadraticAlgebra.im_mul]; ring
      calc (s * a - t * b) * star b
          = s * p - t * (b * star b) := by ring
        _ = s * (⟨(g : ℤ), 0⟩ * ⟨u, v⟩) - t * (⟨(g : ℤ), 0⟩ * ⟨(m : ℤ), 0⟩) := by
            rw [hp_fac, hmul_star, hN_fac]
        _ = ⟨(g : ℤ), 0⟩ * (s * ⟨u, v⟩ - ⟨(m : ℤ), 0⟩ * t) := by ring
    have hg_norm : (⟨(g : ℤ), 0⟩ : Q19).norm.natAbs = g ^ 2 := by
      apply Int.natCast_inj.mp
      rw [norm_Q19_natAbs_cast, QuadraticAlgebra.norm_def, Nat.cast_pow]; ring
    have hnorm_eq : (s * a - t * b).norm.natAbs * N =
        g ^ 2 * (s * ⟨u, v⟩ - ⟨(m : ℤ), 0⟩ * t).norm.natAbs := by
      calc (s * a - t * b).norm.natAbs * N
          = (s * a - t * b).norm.natAbs * (star b).norm.natAbs := by
              rw [QuadraticAlgebra.norm_star]
        _ = ((s * a - t * b) * star b).norm.natAbs := by
              rw [map_mul, Int.natAbs_mul]
        _ = g ^ 2 * (s * ⟨u, v⟩ - ⟨(m : ℤ), 0⟩ * t).norm.natAbs := by
              rw [hrel, map_mul, Int.natAbs_mul, hg_norm]
    refine ⟨s, t, ?_, ?_⟩
    · have hprod_pos : 0 < (s * a - t * b).norm.natAbs * N := by
        rw [hnorm_eq]; exact Nat.mul_pos (pow_pos hg_pos 2) hpos
      exact Nat.pos_of_mul_pos_right hprod_pos
    · have hprod_lt : (s * a - t * b).norm.natAbs * N < N * N := by
        rw [hnorm_eq, ← hgm]
        calc g ^ 2 * (s * ⟨u, v⟩ - ⟨(m : ℤ), 0⟩ * t).norm.natAbs
            < g ^ 2 * m ^ 2 := Nat.mul_lt_mul_of_pos_left hlt (pow_pos hg_pos 2)
          _ = (g * m) * (g * m) := by ring
      exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- `QuadraticAlgebra ℤ (-5) 1` (`ℤ[(1 + √(-19))/2]`) is a principal ideal domain. -/
theorem isPrincipalIdealRing_quadNegNineteen :
    IsPrincipalIdealRing (QuadraticAlgebra ℤ (-5) 1) := by
  have : IsDomain Q19 := isDomain_quadNegNineteen
  exact (isPrincipalIdealRing_iff_exists_dedekindHasseNorm Q19).mpr
    ⟨fun z => z.norm.natAbs, isDedekindHasseNorm_quadNegNineteen⟩

/-- T. S. Motzkin (1949): `QuadraticAlgebra ℤ (-5) 1` (`ℤ[(1 + √(-19))/2]`) has no universal side
divisor. -/
theorem not_exists_universalSideDivisor_quadNegNineteen :
    ¬ ∃ u : QuadraticAlgebra ℤ (-5) 1, IsUniversalSideDivisor u := by
  rintro ⟨u, hu0, hunu, hdiv⟩
  have hnu_ge4 : 4 ≤ u.norm := by
    have hnn := norm_Q19_nonneg u
    have h0 : u.norm ≠ 0 := fun h => hu0 ((norm_Q19_eq_zero_iff u).mp h)
    have h1 : u.norm ≠ 1 := fun h1 =>
      hunu (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [h1]; exact isUnit_one))
    have h23 := norm_Q19_ne_two_three u
    omega
  have hu_two_or_three : u = 2 ∨ u = -2 ∨ u = 3 ∨ u = -3 := by
    have h2_or_3 : u ∣ (2 : Q19) ∨ u ∣ (3 : Q19) := by
      rcases hdiv 2 with h2 | ⟨v, hvu, h2v⟩
      · exact Or.inl h2
      · rcases (isUnit_Q19_iff v).mp hvu with rfl | rfl
        · exfalso
          have h1 : (2 : Q19) - 1 = 1 := by ring
          rw [h1] at h2v
          exact hunu (isUnit_of_dvd_one h2v)
        · right
          have h3 : (2 : Q19) - -1 = 3 := by ring
          rwa [h3] at h2v
    have hnorm_eq : ∀ {c : ℤ} (hc : c = 2 ∨ c = 3), u.norm = c ^ 2 → u = c ∨ u = -c := by
      intro c hc hnu
      have h4 : (2 * u.re + u.im) ^ 2 + 19 * u.im ^ 2 = 4 * c ^ 2 := by
        rw [QuadraticAlgebra.norm_def] at hnu; linarith
      have him : u.im = 0 := by
        by_contra hne
        have h1 := int_one_le_sq_of_ne_zero hne
        rcases hc with rfl | rfl
        · nlinarith [sq_nonneg (2 * u.re + u.im)]
        · have him_sq : u.im ^ 2 = 1 := by nlinarith [sq_nonneg (2 * u.re + u.im)]
          rcases sq_eq_one_iff.mp him_sq with h | h <;> rw [h] at h4
          · have h17 : (2 * u.re + 1) ^ 2 = 17 := by linarith
            have hle1 : u.re ≤ 2 := by nlinarith
            have hle2 : -3 ≤ u.re := by nlinarith
            interval_cases u.re <;> norm_num at h17
          · have h17 : (2 * u.re - 1) ^ 2 = 17 := by linarith
            have hle1 : u.re ≤ 3 := by nlinarith
            have hle2 : -2 ≤ u.re := by nlinarith
            interval_cases u.re <;> norm_num at h17
      have hre : (u.re - c) * (u.re + c) = 0 := by rw [him] at h4; linarith
      rcases mul_eq_zero.mp hre with h | h
      · exact Or.inl (QuadraticAlgebra.ext
          (by simp only [QuadraticAlgebra.re_intCast, Int.cast_id]; linarith)
          (by simp only [QuadraticAlgebra.im_intCast]; exact him))
      · exact Or.inr (QuadraticAlgebra.ext
          (by simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_intCast, Int.cast_id]
              linarith)
          (by simp only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_intCast, neg_zero]
              exact him))
    have hfactor_pos : ∀ {k : Q19} {n : ℤ}, 0 < n → u.norm * k.norm = n → 1 ≤ k.norm := by
      intro k n hn hmul
      have hkn := norm_Q19_nonneg k
      by_contra hlt
      have : k.norm = 0 := by omega
      rw [this, mul_zero] at hmul; omega
    rcases h2_or_3 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hmul : u.norm * k.norm = 4 := by rw [← map_mul, ← hk]; decide
      have hk1 := hfactor_pos (by decide) hmul
      rcases hnorm_eq (c := 2) (Or.inl rfl) (by nlinarith) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hmul : u.norm * k.norm = 9 := by rw [← map_mul, ← hk]; decide
      have hk1 := hfactor_pos (by decide) hmul
      have hnu9 : u.norm = 9 := by
        have hkeq1 : k.norm = 1 := by
          by_contra hne
          have hge2 : 2 ≤ k.norm := by omega
          have hu4 : u.norm = 4 := by nlinarith
          rw [hu4] at hmul; omega
        rw [hkeq1, mul_one] at hmul; exact hmul
      rcases hnorm_eq (c := 3) (Or.inr rfl) hnu9 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hnot_dvd_im1 : ∀ w : Q19, w.im = 1 → ¬ u ∣ w := by
    rintro w hw ⟨k, hk⟩
    have him := congrArg QuadraticAlgebra.im hk
    rw [hw] at him
    rcases hu_two_or_three with rfl | rfl | rfl | rfl <;>
      (simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at him; omega)
  rcases hdiv QuadraticAlgebra.omega with hth | ⟨v, hvu, hthv⟩
  · exact hnot_dvd_im1 QuadraticAlgebra.omega rfl hth
  · rcases (isUnit_Q19_iff v).mp hvu with rfl | rfl
    · exact hnot_dvd_im1 (QuadraticAlgebra.omega - 1) rfl hthv
    · exact hnot_dvd_im1 (QuadraticAlgebra.omega - -1) rfl hthv

/-- T. S. Motzkin (1949): `QuadraticAlgebra ℤ (-5) 1` (`ℤ[(1 + √(-19))/2]`) admits no compatible
`EuclideanDomain` structure (while being a PID by `isPrincipalIdealRing_quadNegNineteen`). -/
theorem not_euclideanDomain_quadNegNineteen :
    ¬ ∃ E : EuclideanDomain (QuadraticAlgebra ℤ (-5) 1),
      E.toCommRing = (inferInstance : CommRing (QuadraticAlgebra ℤ (-5) 1)) := by
  rintro ⟨E, hE⟩
  obtain ⟨r, hwf, hdiv⟩ := exists_wf_div_of_euclideanDomain E hE
  have h2nu : ∃ x : Q19, x ≠ 0 ∧ ¬ IsUnit x :=
    ⟨2, by decide, fun hu => by rcases (isUnit_Q19_iff 2).mp hu with h | h <;> cases h⟩
  exact not_exists_universalSideDivisor_quadNegNineteen
    (exists_universalSideDivisor_of_wf_div hwf hdiv h2nu)

end QuadNegNineteen

/-! ### 4. `QuadraticAlgebra ℤ (-5) 0` (`ℤ[√(-5)]`): Dedekind domain, `⟨6⟩`, and `Cl ≅ ℤ/2ℤ` -/

section QuadSqrtNegFive

open scoped nonZeroDivisors

private abbrev Q5 := QuadraticAlgebra ℤ (-5) 0

private theorem discr_Q5 : QuadraticAlgebra.discr (-5 : ℤ) 0 = -20 := by
  rw [QuadraticAlgebra.discr_def]; decide

private theorem norm_Q5_nonneg (z : Q5) : 0 ≤ z.norm :=
  quad_norm_nonneg (by rw [discr_Q5]; decide) z

private theorem norm_Q5_eq_zero_iff (z : Q5) : z.norm = 0 ↔ z = 0 :=
  quad_norm_eq_zero_iff (by rw [discr_Q5]; decide) z

private theorem isDomain_Q5 : IsDomain Q5 := by
  rw [QuadraticAlgebra.Int.isDomain_iff]
  rintro ⟨r, hr⟩
  rw [discr_Q5] at hr
  nlinarith

private theorem isFundamentalDiscr_neg_twenty :
    Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-5 : ℤ) 0) := by
  rw [QuadraticAlgebra.discr_def, Int.isFundamentalDiscr_def]
  refine ⟨Or.inl (by decide), fun x hx => ?_, fun p hp hodd hp2 => ?_⟩
  · have hx5 : x = -5 := by omega
    subst hx5
    decide
  · have hle : (p : ℤ) ^ 2 ≤ 20 := by
      have hdvd : (p : ℤ) ^ 2 ∣ 20 := by
        have hneg : (p : ℤ) ^ 2 ∣ -((0 : ℤ) ^ 2 + 4 * (-5)) := dvd_neg.mpr hp2
        simpa only [show -((0 : ℤ) ^ 2 + 4 * (-5)) = (20 : ℤ) by decide] using hneg
      exact Int.le_of_dvd (by decide) hdvd
    have hp3 : 3 ≤ p := by
      have hp2' := hp.two_le
      have hne2 : p ≠ 2 := fun h => by subst h; exact absurd hodd (by decide)
      omega
    have hp_le4 : p ≤ 4 := by
      by_contra hgt
      have h5 : (5 : ℤ) ≤ (p : ℤ) := by omega
      nlinarith
    rcases (by omega : p = 3 ∨ p = 4) with rfl | rfl
    · exact absurd hp2 (by decide)
    · exact absurd hodd (by decide)

/-- `QuadraticAlgebra ℤ (-5) 0` (`ℤ[√(-5)]`) is a Dedekind domain, proved directly via Mathlib's
fundamental-discriminant criterion (`discr (-5) 0 = -20`) with zero `Real` or `Complex` imports. -/
instance isDedekindDomain_quadSqrtNegFive :
    IsDedekindDomain (QuadraticAlgebra ℤ (-5) 0) := by
  have : IsDomain Q5 := isDomain_Q5
  have : IsIntegrallyClosed Q5 :=
    QuadraticAlgebra.Int.isIntegrallyClosed_iff.mpr isFundamentalDiscr_neg_twenty
  have : IsNoetherianRing Q5 :=
    isNoetherianRing_iff.mpr
      (isNoetherian_of_tower ℤ (isNoetherian_of_isNoetherianRing_of_finite ℤ Q5))
  have : Ring.DimensionLEOne Q5 := Ring.DimensionLEOne.of_isIntegral ℤ Q5
  exact {}

private theorem isUnit_Q5_iff (u : Q5) : IsUnit u ↔ u = 1 ∨ u = -1 :=
  quad_isUnit_iff (by rw [discr_Q5]; decide) u

private theorem norm_Q5_ne_two_three (z : Q5) : z.norm ≠ 2 ∧ z.norm ≠ 3 :=
  quad_norm_ne_two_three (by rw [discr_Q5]; decide) z

private theorem irreducible_of_norm_Q5_four_six_nine {x : Q5}
    (hx : x.norm = 4 ∨ x.norm = 6 ∨ x.norm = 9) : Irreducible x := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h1 : x.norm = 1 := by
      rcases (isUnit_Q5_iff x).mp hu with rfl | rfl
      · exact QuadraticAlgebra.norm_one
      · rw [QuadraticAlgebra.norm_neg, QuadraticAlgebra.norm_one]
    omega
  · have hmul : a.norm * b.norm = x.norm := by rw [← map_mul, hab]
    have ha23 := norm_Q5_ne_two_three a
    have hb23 := norm_Q5_ne_two_three b
    have hann := norm_Q5_nonneg a
    have hbnn := norm_Q5_nonneg b
    have h1 : a.norm = 1 ∨ b.norm = 1 := by
      rcases hx with h | h | h <;> rw [h] at hmul <;>
        (by_contra hnot; push Not at hnot
         have ha0 : a.norm ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; omega
         have hb0 : b.norm ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
         have ha4 : 4 ≤ a.norm := by omega
         have hb4 : 4 ≤ b.norm := by omega
         nlinarith)
    rcases h1 with ha1 | hb1
    · exact Or.inl (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (ha1 ▸ isUnit_one))
    · exact Or.inr (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hb1 ▸ isUnit_one))

private theorem not_associated_Q5 {a b : Q5} (h1 : a ≠ b) (h2 : a ≠ -b) : ¬ Associated a b := by
  rintro ⟨u, hu⟩
  rcases (isUnit_Q5_iff (u : Q5)).mp u.isUnit with heq | heq
  · rw [heq, mul_one] at hu; exact h1 hu
  · rw [heq, mul_neg_one] at hu; exact h2 (by rw [← hu, neg_neg])

/-- Non-unique irreducible factorizations of `6` in `ℤ[√(-5)]`:
`6 = 2 * 3 = (1 + ω) * (1 - ω)` with all four factors irreducible and `2` non-associated to
`1 ± ω`. -/
theorem six_nonunique_factorization_quadSqrtNegFive :
    let ω : QuadraticAlgebra ℤ (-5) 0 := QuadraticAlgebra.omega
    (6 : QuadraticAlgebra ℤ (-5) 0) = 2 * 3 ∧
    (6 : QuadraticAlgebra ℤ (-5) 0) = (1 + ω) * (1 - ω) ∧
    Irreducible (2 : QuadraticAlgebra ℤ (-5) 0) ∧
    Irreducible (3 : QuadraticAlgebra ℤ (-5) 0) ∧
    Irreducible (1 + ω) ∧
    Irreducible (1 - ω) ∧
    ¬ Associated (2 : QuadraticAlgebra ℤ (-5) 0) (1 + ω) ∧
    ¬ Associated (2 : QuadraticAlgebra ℤ (-5) 0) (1 - ω) := by
  dsimp only
  refine ⟨by decide, by decide,
    irreducible_of_norm_Q5_four_six_nine (Or.inl (by decide)),
    irreducible_of_norm_Q5_four_six_nine (Or.inr (Or.inr (by decide))),
    irreducible_of_norm_Q5_four_six_nine (Or.inr (Or.inl (by decide))),
    irreducible_of_norm_Q5_four_six_nine (Or.inr (Or.inl (by decide))),
    not_associated_Q5 (by decide) (by decide),
    not_associated_Q5 (by decide) (by decide)⟩

/-- `QuadraticAlgebra ℤ (-5) 0` (`ℤ[√(-5)]`) is neither a UFD nor a PID (while being a Dedekind
domain by `isDedekindDomain_quadSqrtNegFive`). -/
theorem not_ufd_and_not_pid_quadSqrtNegFive :
    ¬ UniqueFactorizationMonoid (QuadraticAlgebra ℤ (-5) 0) ∧
    ¬ IsPrincipalIdealRing (QuadraticAlgebra ℤ (-5) 0) := by
  have : IsDomain Q5 := isDomain_Q5
  have hnot_ufd : ¬ UniqueFactorizationMonoid Q5 := by
    intro _
    have hirr2 : Irreducible (2 : Q5) :=
      six_nonunique_factorization_quadSqrtNegFive.right.right.left
    have hprime2 : Prime (2 : Q5) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr2
    have hdvd : (2 : Q5) ∣ (1 + QuadraticAlgebra.omega) * (1 - QuadraticAlgebra.omega) :=
      ⟨3, by decide⟩
    rcases hprime2.dvd_or_dvd hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
    · have him := congrArg QuadraticAlgebra.im hk
      simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at him
      omega
    · have him := congrArg QuadraticAlgebra.im hk
      simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at him
      omega
  exact ⟨hnot_ufd, fun _ => hnot_ufd PrincipalIdealRing.to_uniqueFactorizationMonoid⟩

/-- The ramified non-principal maximal ideal `⟨2, 1 + ω⟩` above `2` in `ℤ[√(-5)]`. -/
@[expose] noncomputable def p2NegFive : Ideal (QuadraticAlgebra ℤ (-5) 0) :=
  Ideal.span ({(2 : QuadraticAlgebra ℤ (-5) 0), 1 + QuadraticAlgebra.omega} :
    Set (QuadraticAlgebra ℤ (-5) 0))

/-- The split non-principal maximal ideal `⟨3, 1 + ω⟩` above `3` in `ℤ[√(-5)]`. -/
@[expose] noncomputable def p3PlusNegFive : Ideal (QuadraticAlgebra ℤ (-5) 0) :=
  Ideal.span ({(3 : QuadraticAlgebra ℤ (-5) 0), 1 + QuadraticAlgebra.omega} :
    Set (QuadraticAlgebra ℤ (-5) 0))

/-- The conjugate non-principal maximal ideal `⟨3, 1 - ω⟩` above `3` in `ℤ[√(-5)]`. -/
@[expose] noncomputable def p3MinusNegFive : Ideal (QuadraticAlgebra ℤ (-5) 0) :=
  Ideal.span ({(3 : QuadraticAlgebra ℤ (-5) 0), 1 - QuadraticAlgebra.omega} :
    Set (QuadraticAlgebra ℤ (-5) 0))

private def modHomQ5 (p : ℕ) (r : ZMod p) (hr : r * r = (-5 : ℤ) • (1 : ZMod p) + (0 : ℤ) • r) :
    Q5 →+* ZMod p :=
  (QuadraticAlgebra.lift (R := ℤ) (a := (-5 : ℤ)) (b := (0 : ℤ)) (A := ZMod p) ⟨r, hr⟩).toRingHom

private theorem modHomQ5_apply (p : ℕ) (r : ZMod p)
    (hr : r * r = (-5 : ℤ) • (1 : ZMod p) + (0 : ℤ) • r) (z : Q5) :
    modHomQ5 p r hr z = (z.re : ZMod p) + (z.im : ZMod p) * r := by
  change z.re • (1 : ZMod p) + z.im • r = _
  simp only [zsmul_eq_mul, mul_one]

private theorem modHomQ5_surjective (p : ℕ) [NeZero p] (r : ZMod p)
    (hr : r * r = (-5 : ℤ) • (1 : ZMod p) + (0 : ℤ) • r) :
    Function.Surjective (modHomQ5 p r hr) := by
  intro a
  refine ⟨⟨(a.val : ℤ), 0⟩, ?_⟩
  rw [modHomQ5_apply]
  simp only [Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
  exact ZMod.natCast_zmod_val a

private theorem maximal_ker_modHomQ5 (p : ℕ) [Fact p.Prime] (r : ZMod p)
    (hr : r * r = (-5 : ℤ) • (1 : ZMod p) + (0 : ℤ) • r) :
    (RingHom.ker (modHomQ5 p r hr)).IsMaximal := by
  have heq : (Q5 ⧸ RingHom.ker (modHomQ5 p r hr)) ≃+* ZMod p :=
    RingHom.quotientKerEquivOfSurjective (modHomQ5_surjective p r hr)
  exact Ideal.Quotient.maximal_of_isField _ (heq.toMulEquiv.isField (Field.toIsField (ZMod p)))

private theorem span_p_s_eq_ker_modHomQ5 (p : ℕ) (s : ℤ) (r : ZMod p)
    (hr : r * r = (-5 : ℤ) • (1 : ZMod p) + (0 : ℤ) • r) (hr_eq : r = (-s : ZMod p)) :
    Ideal.span ({(p : Q5), ⟨s, 1⟩} : Set Q5) = RingHom.ker (modHomQ5 p r hr) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    change modHomQ5 p r hr x = 0
    rcases hx with rfl | rfl
    · rw [modHomQ5_apply, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      simp only [Int.cast_natCast, ZMod.natCast_self, Int.cast_zero, zero_mul, add_zero]
    · rw [modHomQ5_apply, hr_eq]
      simp only [Int.cast_one, one_mul, add_neg_cancel]
  · intro z hz
    have hmod : ((z.re - s * z.im : ℤ) : ZMod p) = 0 := by
      have hz' : modHomQ5 p r hr z = 0 := hz
      rw [modHomQ5_apply, hr_eq] at hz'
      push_cast
      linear_combination hz'
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
    have hz_eq : z = ⟨k, 0⟩ * (p : Q5) + ⟨z.im, 0⟩ * ⟨s, 1⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
        linarith
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
        ring
    rw [hz_eq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))

private theorem p2NegFive_eq_ker :
    p2NegFive = RingHom.ker (modHomQ5 2 1 (by decide)) :=
  span_p_s_eq_ker_modHomQ5 2 1 1 (by decide) (by decide)

private theorem p3PlusNegFive_eq_ker :
    p3PlusNegFive = RingHom.ker (modHomQ5 3 (-1) (by decide)) :=
  span_p_s_eq_ker_modHomQ5 3 1 (-1) (by decide) (by decide)

private theorem p3MinusNegFive_eq_ker :
    p3MinusNegFive = RingHom.ker (modHomQ5 3 1 (by decide)) := by
  have hspan : p3MinusNegFive = Ideal.span ({((3 : ℕ) : Q5), ⟨-1, 1⟩} : Set Q5) := by
    unfold p3MinusNegFive
    apply le_antisymm <;> rw [Ideal.span_le] <;> intro z hz <;> rcases hz with rfl | rfl
    · exact Ideal.subset_span (Or.inl rfl)
    · have : (1 - QuadraticAlgebra.omega : Q5) = -(⟨-1, 1⟩ : Q5) := by decide
      rw [this]; exact Submodule.neg_mem _ (Ideal.subset_span (Or.inr rfl))
    · exact Ideal.subset_span (Or.inl rfl)
    · have : (⟨-1, 1⟩ : Q5) = -(1 - QuadraticAlgebra.omega : Q5) := by decide
      rw [this]; exact Submodule.neg_mem _ (Ideal.subset_span (Or.inr rfl))
  rw [hspan]
  exact span_p_s_eq_ker_modHomQ5 3 (-1) 1 (by decide) (by decide)

private theorem not_isPrincipal_of_max_norm_dvd {I : Ideal Q5} (hmax : I.IsMaximal)
    {a b : Q5} (ha : a ∈ I) (hb : b ∈ I) (ha0 : a ≠ 0) {g : ℕ} (hg1 : 1 ≤ g) (hg3 : g ≤ 3)
    (hgcd : Nat.gcd a.norm.natAbs b.norm.natAbs ∣ g) : ¬ I.IsPrincipal := by
  rintro ⟨⟨c, hc⟩⟩
  obtain ⟨k₁, hk₁⟩ := Ideal.mem_span_singleton.mp (hc ▸ ha)
  obtain ⟨k₂, hk₂⟩ := Ideal.mem_span_singleton.mp (hc ▸ hb)
  have hn1 : c.norm.natAbs ∣ a.norm.natAbs :=
    ⟨k₁.norm.natAbs, by rw [← Int.natAbs_mul, ← map_mul, ← hk₁]⟩
  have hn2 : c.norm.natAbs ∣ b.norm.natAbs :=
    ⟨k₂.norm.natAbs, by rw [← Int.natAbs_mul, ← map_mul, ← hk₂]⟩
  have hnc_dvd : c.norm.natAbs ∣ g := (Nat.dvd_gcd hn1 hn2).trans hgcd
  have hle : c.norm.natAbs ≤ 3 := (Nat.le_of_dvd hg1 hnc_dvd).trans hg3
  have hc_ne0 : c.norm.natAbs ≠ 0 := fun h0 =>
    ha0 (by rw [hk₁, (norm_Q5_eq_zero_iff c).mp (Int.natAbs_eq_zero.mp h0), zero_mul])
  have hc23 := norm_Q5_ne_two_three c
  have hc_cast : (c.norm.natAbs : ℤ) = c.norm := Int.natAbs_of_nonneg (norm_Q5_nonneg c)
  have hc1 : c.norm = 1 := by omega
  have hcu : IsUnit c := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [hc1]; exact isUnit_one)
  exact hmax.ne_top (hc.trans (Ideal.span_singleton_eq_top.mpr hcu))

/-- `p2NegFive`, `p3PlusNegFive`, and `p3MinusNegFive` are pairwise distinct non-principal maximal
ideals of `QuadraticAlgebra ℤ (-5) 0` (`ℤ[√(-5)]`). -/
theorem p2NegFive_p3NegFive_maximal_and_nonprincipal :
    p2NegFive.IsMaximal ∧ p3PlusNegFive.IsMaximal ∧ p3MinusNegFive.IsMaximal ∧
    p2NegFive ≠ p3PlusNegFive ∧ p2NegFive ≠ p3MinusNegFive ∧ p3PlusNegFive ≠ p3MinusNegFive ∧
    ¬ p2NegFive.IsPrincipal ∧ ¬ p3PlusNegFive.IsPrincipal ∧ ¬ p3MinusNegFive.IsPrincipal := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmax2 : p2NegFive.IsMaximal := p2NegFive_eq_ker ▸ maximal_ker_modHomQ5 2 1 (by decide)
  have hmax3p : p3PlusNegFive.IsMaximal :=
    p3PlusNegFive_eq_ker ▸ maximal_ker_modHomQ5 3 (-1) (by decide)
  have hmax3m : p3MinusNegFive.IsMaximal :=
    p3MinusNegFive_eq_ker ▸ maximal_ker_modHomQ5 3 1 (by decide)
  have hne_p2_of_three : ∀ I : Ideal Q5, (3 : Q5) ∈ I → p2NegFive ≠ I := fun I h3 h => by
    have hmem : (3 : Q5) ∈ RingHom.ker (modHomQ5 2 1 (by decide)) := by
      rw [← p2NegFive_eq_ker, h]; exact h3
    have hval : modHomQ5 2 1 (by decide) 3 = 0 := hmem
    rw [modHomQ5_apply] at hval; exact absurd hval (by decide)
  have hne_2_3p : p2NegFive ≠ p3PlusNegFive :=
    hne_p2_of_three p3PlusNegFive (Ideal.subset_span (Or.inl rfl))
  have hne_2_3m : p2NegFive ≠ p3MinusNegFive :=
    hne_p2_of_three p3MinusNegFive (Ideal.subset_span (Or.inl rfl))
  have hne_3p_3m : p3PlusNegFive ≠ p3MinusNegFive := fun h => by
    have hmem : (1 + QuadraticAlgebra.omega : Q5) ∈ RingHom.ker (modHomQ5 3 1 (by decide)) := by
      rw [← p3MinusNegFive_eq_ker, ← h]; exact Ideal.subset_span (Or.inr rfl)
    have hval : modHomQ5 3 1 (by decide) (1 + QuadraticAlgebra.omega) = 0 := hmem
    rw [modHomQ5_apply] at hval; exact absurd hval (by decide)
  exact ⟨hmax2, hmax3p, hmax3m, hne_2_3p, hne_2_3m, hne_3p_3m,
    not_isPrincipal_of_max_norm_dvd hmax2 (Ideal.subset_span (Or.inl rfl))
      (Ideal.subset_span (Or.inr rfl)) (by decide) (g := 2) (by decide) (by decide) (by decide),
    not_isPrincipal_of_max_norm_dvd hmax3p (Ideal.subset_span (Or.inl rfl))
      (Ideal.subset_span (Or.inr rfl)) (by decide) (g := 3) (by decide) (by decide) (by decide),
    not_isPrincipal_of_max_norm_dvd hmax3m (Ideal.subset_span (Or.inl rfl))
      (Ideal.subset_span (Or.inr rfl)) (by decide) (g := 3) (by decide) (by decide) (by decide)⟩

private theorem span_pair_mul_pair_le_singleton {a₁ a₂ b₁ b₂ c : Q5}
    (h11 : c ∣ a₁ * b₁) (h12 : c ∣ a₁ * b₂) (h21 : c ∣ a₂ * b₁) (h22 : c ∣ a₂ * b₂) :
    Ideal.span ({a₁, a₂} : Set Q5) * Ideal.span ({b₁, b₂} : Set Q5) ≤
      Ideal.span ({c} : Set Q5) := by
  rw [Ideal.span_mul_span, Ideal.span_le]
  rintro z ⟨a, ha, b, hb, rfl⟩
  change a * b ∈ Ideal.span ({c} : Set Q5)
  rw [Ideal.mem_span_singleton]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact h11
  · exact h12
  · exact h21
  · exact h22

private theorem p2NegFive_sq_eq :
    p2NegFive ^ 2 = Ideal.span ({(2 : Q5)} : Set Q5) := by
  rw [sq]
  apply le_antisymm
  · exact span_pair_mul_pair_le_singleton ⟨2, by decide⟩ ⟨1 + QuadraticAlgebra.omega, by decide⟩
      ⟨1 + QuadraticAlgebra.omega, by decide⟩ ⟨⟨-2, 1⟩, by decide⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h2 : (2 : Q5) =
        (2 : Q5) * (1 + QuadraticAlgebra.omega) - (2 : Q5) * (2 : Q5) -
          (1 + QuadraticAlgebra.omega) * (1 + QuadraticAlgebra.omega) := by decide
    rw [h2]
    exact Ideal.sub_mem _
      (Ideal.sub_mem _
        (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl)))
        (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))))
      (Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inr rfl)))

/-- R. Dedekind's (1871) prime-ideal factorization resolving `6 = 2 · 3 = (1 + ω)(1 - ω)` in
`QuadraticAlgebra ℤ (-5) 0` (`ℤ[√(-5)]`). -/
theorem span_six_eq_prime_ideal_product_quadSqrtNegFive :
    p2NegFive ^ 2 = Ideal.span ({(2 : QuadraticAlgebra ℤ (-5) 0)} : Set _) ∧
    p3PlusNegFive * p3MinusNegFive = Ideal.span ({(3 : QuadraticAlgebra ℤ (-5) 0)} : Set _) ∧
    p2NegFive * p3PlusNegFive =
      Ideal.span ({(1 + QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-5) 0)} : Set _) ∧
    p2NegFive * p3MinusNegFive =
      Ideal.span ({(1 - QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-5) 0)} : Set _) ∧
    Ideal.span ({(6 : QuadraticAlgebra ℤ (-5) 0)} : Set _) =
      p2NegFive ^ 2 * p3PlusNegFive * p3MinusNegFive := by
  have hp3pm : p3PlusNegFive * p3MinusNegFive = Ideal.span ({(3 : Q5)} : Set Q5) := by
    apply le_antisymm
    · exact span_pair_mul_pair_le_singleton ⟨3, by decide⟩ ⟨1 - QuadraticAlgebra.omega, by decide⟩
        ⟨1 + QuadraticAlgebra.omega, by decide⟩ ⟨2, by decide⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have h3 : (3 : Q5) = (3 : Q5) * (3 : Q5) -
          (1 + QuadraticAlgebra.omega) * (1 - QuadraticAlgebra.omega) := by decide
      rw [h3]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl)))
        (Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inr rfl)))
  have hp23p : p2NegFive * p3PlusNegFive =
      Ideal.span ({(1 + QuadraticAlgebra.omega : Q5)} : Set Q5) := by
    apply le_antisymm
    · exact span_pair_mul_pair_le_singleton ⟨1 - QuadraticAlgebra.omega, by decide⟩ ⟨2, by decide⟩
        ⟨3, by decide⟩ ⟨1 + QuadraticAlgebra.omega, by decide⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1p : (1 + QuadraticAlgebra.omega : Q5) =
          (1 + QuadraticAlgebra.omega) * (3 : Q5) - (2 : Q5) * (1 + QuadraticAlgebra.omega) := by
        decide
      rw [h1p]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inl rfl)))
        (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl)))
  have hp23m : p2NegFive * p3MinusNegFive =
      Ideal.span ({(1 - QuadraticAlgebra.omega : Q5)} : Set Q5) := by
    apply le_antisymm
    · exact span_pair_mul_pair_le_singleton ⟨1 + QuadraticAlgebra.omega, by decide⟩ ⟨2, by decide⟩
        ⟨⟨-2, 1⟩, by decide⟩ ⟨1 + QuadraticAlgebra.omega, by decide⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1m : (1 - QuadraticAlgebra.omega : Q5) =
          (2 : Q5) * (3 : Q5) - (2 : Q5) * (1 - QuadraticAlgebra.omega) -
            (1 + QuadraticAlgebra.omega) * (3 : Q5) := by decide
      rw [h1m]
      exact Ideal.sub_mem _
        (Ideal.sub_mem _
          (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl)))
          (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))))
        (Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inl rfl)))
  have h6 : Ideal.span ({(6 : Q5)} : Set Q5) =
      p2NegFive ^ 2 * p3PlusNegFive * p3MinusNegFive := by
    rw [mul_assoc, p2NegFive_sq_eq, hp3pm, Ideal.span_singleton_mul_span_singleton]
    have : (2 : Q5) * (3 : Q5) = 6 := by decide
    rw [this]
  exact ⟨p2NegFive_sq_eq, hp3pm, hp23p, hp23m, h6⟩

private theorem quadSqrtNegFive_ideal_hnf {I : Ideal Q5} (hI : I ≠ ⊥) :
    ∃ (e m : ℕ) (c₀ : ℤ), 1 ≤ e ∧ 1 ≤ m ∧ (m : ℤ) ∣ c₀ ^ 2 + 5 ∧
      I = Ideal.span ({⟨(e : ℤ), 0⟩} : Set Q5) *
        Ideal.span ({⟨(m : ℤ), 0⟩, ⟨c₀, 1⟩} : Set Q5) := by
  obtain ⟨z₀, hz₀I, hz₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hN0_pos : 0 < z₀.norm.natAbs :=
    Int.natAbs_pos.mpr fun h => hz₀0 ((norm_Q5_eq_zero_iff z₀).mp h)
  have hN0_mem : (⟨(z₀.norm.natAbs : ℤ), 0⟩ : Q5) ∈ I := by
    have hmul : z₀ * star z₀ = ⟨(z₀.norm.natAbs : ℤ), 0⟩ := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
        Int.natAbs_of_nonneg (norm_Q5_nonneg z₀)]
      rfl
    exact hmul ▸ I.mul_mem_right (star z₀) hz₀I
  have hN0_im_mem : (⟨0, (z₀.norm.natAbs : ℤ)⟩ : Q5) ∈ I := by
    have h := I.mul_mem_right QuadraticAlgebra.omega hN0_mem
    have heq : (⟨(z₀.norm.natAbs : ℤ), 0⟩ : Q5) * QuadraticAlgebra.omega =
        ⟨0, (z₀.norm.natAbs : ℤ)⟩ := by
      apply QuadraticAlgebra.ext <;>
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] <;> ring
    exact heq ▸ h
  have hex_e : ∃ e : ℕ, 0 < e ∧ ∃ r : ℤ, (⟨r, (e : ℤ)⟩ : Q5) ∈ I :=
    ⟨z₀.norm.natAbs, hN0_pos, 0, hN0_im_mem⟩
  have hex_d : ∃ d : ℕ, 0 < d ∧ (⟨(d : ℤ), 0⟩ : Q5) ∈ I :=
    ⟨z₀.norm.natAbs, hN0_pos, hN0_mem⟩
  let _ := Classical.decPred fun e : ℕ => 0 < e ∧ ∃ r : ℤ, (⟨r, (e : ℤ)⟩ : Q5) ∈ I
  let _ := Classical.decPred fun d : ℕ => 0 < d ∧ (⟨(d : ℤ), 0⟩ : Q5) ∈ I
  let e := Nat.find hex_e
  obtain ⟨he_pos, r, hre_mem⟩ := Nat.find_spec hex_e
  let d := Nat.find hex_d
  obtain ⟨hd_pos, hd_mem⟩ := Nat.find_spec hex_d
  have hmin_dvd : ∀ {k : ℕ} (hk : 0 < k) (P : ℤ → Prop),
      (∀ n : ℕ, 0 < n → n < k → ¬ P (n : ℤ)) →
      ∀ a : ℤ, P (a % (k : ℤ)) → (k : ℤ) ∣ a := by
    intro k hk P hmin a hrem
    have hkZ : (0 : ℤ) < (k : ℤ) := by omega
    have hnn : 0 ≤ a % (k : ℤ) := Int.emod_nonneg a hkZ.ne'
    have hlt : a % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos a hkZ
    have hrem0 : a % (k : ℤ) = 0 := by
      by_contra hne
      have hpos : 0 < (a % (k : ℤ)).natAbs := Int.natAbs_pos.mpr hne
      have hltN : (a % (k : ℤ)).natAbs < k := by omega
      have hcast : ((a % (k : ℤ)).natAbs : ℤ) = a % (k : ℤ) := Int.natAbs_of_nonneg hnn
      exact hmin _ hpos hltN (hcast ▸ hrem)
    exact Int.dvd_of_emod_eq_zero hrem0
  have he_dvd_im : ∀ z ∈ I, (e : ℤ) ∣ z.im := fun z hzI => by
    refine hmin_dvd he_pos (fun t => ∃ s : ℤ, (⟨s, t⟩ : Q5) ∈ I)
      (fun n hn hlt h => Nat.find_min hex_e hlt ⟨hn, h⟩) z.im ⟨z.re - (z.im / (e : ℤ)) * r, ?_⟩
    have hsub := I.sub_mem hzI (I.mul_mem_left ⟨z.im / (e : ℤ), 0⟩ hre_mem)
    have hdiv := Int.mul_ediv_add_emod z.im (e : ℤ)
    have heq : z - ⟨z.im / (e : ℤ), 0⟩ * ⟨r, (e : ℤ)⟩ =
        ⟨z.re - (z.im / (e : ℤ)) * r, z.im % (e : ℤ)⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul]; ring
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]; linarith
    exact heq ▸ hsub
  have hd_dvd_re : ∀ a : ℤ, (⟨a, 0⟩ : Q5) ∈ I → (d : ℤ) ∣ a := fun a haI => by
    refine hmin_dvd hd_pos (fun t => (⟨t, 0⟩ : Q5) ∈ I)
      (fun n hn hlt h => Nat.find_min hex_d hlt ⟨hn, h⟩) a ?_
    have hsub := I.sub_mem haI (I.mul_mem_left ⟨a / (d : ℤ), 0⟩ hd_mem)
    have hdiv := Int.mul_ediv_add_emod a (d : ℤ)
    have heq : (⟨a, 0⟩ : Q5) - ⟨a / (d : ℤ), 0⟩ * ⟨(d : ℤ), 0⟩ = ⟨a % (d : ℤ), 0⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul]; linarith
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]; ring
    exact heq ▸ hsub
  have he_dvd_r : (e : ℤ) ∣ r := by
    have hw := I.mul_mem_right QuadraticAlgebra.omega hre_mem
    have him : ((⟨r, (e : ℤ)⟩ : Q5) * QuadraticAlgebra.omega).im = r := by
      simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
      ring
    exact him ▸ he_dvd_im _ hw
  obtain ⟨c₀, hc₀⟩ := he_dvd_r
  have he_dvd_d : e ∣ d := by
    have hw := I.mul_mem_right QuadraticAlgebra.omega hd_mem
    have him : ((⟨(d : ℤ), 0⟩ : Q5) * QuadraticAlgebra.omega).im = (d : ℤ) := by
      simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
      ring
    exact Int.natCast_dvd_natCast.mp (him ▸ he_dvd_im _ hw)
  let m : ℕ := d / e
  have hem : e * m = d := Nat.mul_div_cancel' he_dvd_d
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hd_pos he_dvd_d) he_pos
  have hm_dvd : (m : ℤ) ∣ c₀ ^ 2 + 5 := by
    have hprod := I.mul_mem_right (⟨c₀, -1⟩ : Q5) hre_mem
    have heq : (⟨r, (e : ℤ)⟩ : Q5) * ⟨c₀, -1⟩ = ⟨(e : ℤ) * (c₀ ^ 2 + 5), 0⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul]; rw [hc₀]; ring
      · simp only [QuadraticAlgebra.im_mul]; rw [hc₀]; ring
    obtain ⟨k, hk⟩ := hd_dvd_re _ (heq ▸ hprod)
    have heZ_ne : (e : ℤ) ≠ 0 := by omega
    have hemZ : (e : ℤ) * (m : ℤ) = (d : ℤ) := by exact_mod_cast hem
    refine ⟨k, mul_left_cancel₀ heZ_ne ?_⟩
    calc (e : ℤ) * (c₀ ^ 2 + 5) = (d : ℤ) * k := hk
      _ = (e : ℤ) * ((m : ℤ) * k) := by rw [← hemZ, mul_assoc]
  refine ⟨e, m, c₀, he_pos, hm_pos, hm_dvd, le_antisymm ?_ ?_⟩
  · intro z hzI
    obtain ⟨q, hq⟩ := he_dvd_im z hzI
    have hsub : (⟨z.re - q * r, 0⟩ : Q5) ∈ I := by
      have h := I.sub_mem hzI (I.mul_mem_left ⟨q, 0⟩ hre_mem)
      have heq : z - ⟨q, 0⟩ * ⟨r, (e : ℤ)⟩ = ⟨z.re - q * r, 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul]; ring
        · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]; rw [hq]; ring
      exact heq ▸ h
    obtain ⟨q', hq'⟩ := hd_dvd_re _ hsub
    have hz_eq : z = ⟨(e : ℤ), 0⟩ * (⟨q', 0⟩ * ⟨(m : ℤ), 0⟩ + ⟨q, 0⟩ * ⟨c₀, 1⟩) := by
      have hemZ : (e : ℤ) * (m : ℤ) = (d : ℤ) := by exact_mod_cast hem
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.im_mul]
        have h1 : z.re = (d : ℤ) * q' + q * r := by linarith
        rw [h1, ← hemZ, hc₀]; ring
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.re_mul]
        rw [hq]; ring
    rw [hz_eq]
    refine Ideal.mul_mem_mul (Ideal.subset_span rfl) ?_
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
  · rw [Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl
    rcases hb with rfl | rfl
    · change (⟨(e : ℤ), 0⟩ : Q5) * ⟨(m : ℤ), 0⟩ ∈ I
      have heq : (⟨(e : ℤ), 0⟩ : Q5) * ⟨(m : ℤ), 0⟩ = ⟨(d : ℤ), 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul]
          have : (e : ℤ) * (m : ℤ) = (d : ℤ) := by exact_mod_cast hem
          linarith
        · simp only [QuadraticAlgebra.im_mul]; ring
      rw [heq]; exact hd_mem
    · change (⟨(e : ℤ), 0⟩ : Q5) * ⟨c₀, 1⟩ ∈ I
      have heq : (⟨(e : ℤ), 0⟩ : Q5) * ⟨c₀, 1⟩ = ⟨r, (e : ℤ)⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul]; rw [hc₀]; ring
        · simp only [QuadraticAlgebra.im_mul]; ring
      rw [heq]; exact hre_mem

private theorem quadSqrtNegFive_primitive_class_two :
    ∀ m : ℕ, 1 ≤ m → ∀ c₀ : ℤ, (m : ℤ) ∣ c₀ ^ 2 + 5 →
      let J : Ideal Q5 := Ideal.span ({⟨(m : ℤ), 0⟩, ⟨c₀, 1⟩} : Set Q5)
      J.IsPrincipal ∨ (p2NegFive * J).IsPrincipal := by
  have : IsDedekindDomain Q5 := isDedekindDomain_quadSqrtNegFive
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm c₀ hm_dvd
    dsimp only
    by_cases hm1 : m = 1
    · subst hm1
      left
      refine ⟨⟨1, le_antisymm (fun _ _ => Ideal.mem_span_singleton.mpr (one_dvd _)) ?_⟩⟩
      rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span (Or.inl rfl)
    · by_cases hm2 : m = 2
      · subst hm2
        right
        have hc₀_odd : c₀ % 2 = 1 := by
          obtain ⟨k, hk⟩ := hm_dvd
          have hpar : c₀ % 2 = 0 ∨ c₀ % 2 = 1 := by omega
          rcases hpar with h0 | h1
          · exfalso
            obtain ⟨l, hl⟩ : ∃ l, c₀ = 2 * l := ⟨c₀ / 2, by omega⟩
            have hsq : (2 * l) ^ 2 + 5 = 2 * (2 * l ^ 2 + 2) + 1 := by ring
            rw [hl, hsq] at hk; omega
          · exact h1
        have hJ_eq : Ideal.span ({⟨((2 : ℕ) : ℤ), 0⟩, ⟨c₀, 1⟩} : Set Q5) = p2NegFive := by
          unfold p2NegFive
          apply le_antisymm <;> rw [Ideal.span_le] <;> intro z hz <;> rcases hz with rfl | rfl
          · exact Ideal.subset_span (Or.inl rfl)
          · have heq : (⟨c₀, 1⟩ : Q5) =
                ⟨(c₀ - 1) / 2, 0⟩ * (2 : Q5) + (1 + QuadraticAlgebra.omega) := by
              apply QuadraticAlgebra.ext <;>
                simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
                  QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_one,
                  QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
                  QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega] <;> omega
            rw [heq]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
              (Ideal.subset_span (Or.inr rfl))
          · exact Ideal.subset_span (Or.inl rfl)
          · have heq : (1 + QuadraticAlgebra.omega : Q5) =
                ⟨c₀, 1⟩ - ⟨(c₀ - 1) / 2, 0⟩ * ⟨((2 : ℕ) : ℤ), 0⟩ := by
              apply QuadraticAlgebra.ext <;>
                simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one,
                  QuadraticAlgebra.re_omega, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
                  QuadraticAlgebra.im_add, QuadraticAlgebra.im_one, QuadraticAlgebra.im_omega,
                  QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul] <;> omega
            rw [heq]
            exact Ideal.sub_mem _ (Ideal.subset_span (Or.inr rfl))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
        rw [hJ_eq, ← sq, p2NegFive_sq_eq]
        exact ⟨⟨2, rfl⟩⟩
      · have hm3 : 3 ≤ m := by omega
        obtain ⟨q, c, hc_def, hc_lo, hc_hi⟩ := int_centered_rem_shift c₀ 0 hm
        have hJ_eq : Ideal.span ({⟨(m : ℤ), 0⟩, ⟨c₀, 1⟩} : Set Q5) =
            Ideal.span ({⟨(m : ℤ), 0⟩, ⟨c, 1⟩} : Set Q5) := by
          apply le_antisymm <;> rw [Ideal.span_le] <;> intro z hz <;> rcases hz with rfl | rfl
          · exact Ideal.subset_span (Or.inl rfl)
          · have heq : (⟨c₀, 1⟩ : Q5) = ⟨c, 1⟩ + ⟨q, 0⟩ * ⟨(m : ℤ), 0⟩ := by
              apply QuadraticAlgebra.ext <;>
                simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
                  QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul] <;> linarith
            rw [heq]
            exact Ideal.add_mem _ (Ideal.subset_span (Or.inr rfl))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
          · exact Ideal.subset_span (Or.inl rfl)
          · have heq : (⟨c, 1⟩ : Q5) = ⟨c₀, 1⟩ - ⟨q, 0⟩ * ⟨(m : ℤ), 0⟩ := by
              apply QuadraticAlgebra.ext <;>
                simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
                  QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul] <;> linarith
            rw [heq]
            exact Ideal.sub_mem _ (Ideal.subset_span (Or.inr rfl))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
        have hm_dvd_c : (m : ℤ) ∣ c ^ 2 + 5 := by
          obtain ⟨k, hk⟩ := hm_dvd
          refine ⟨k - 2 * c₀ * q + (m : ℤ) * q ^ 2, ?_⟩
          rw [hc_def]; linarith
        obtain ⟨mZ, hmZ⟩ := hm_dvd_c
        have hmZ_pos' : 0 < mZ := by
          have hpos : 0 < (m : ℤ) * mZ := by nlinarith [sq_nonneg c]
          nlinarith
        let m' : ℕ := mZ.toNat
        have hm'_cast : (m' : ℤ) = mZ := Int.toNat_of_nonneg hmZ_pos'.le
        have hm'_mul : (m : ℤ) * (m' : ℤ) = c ^ 2 + 5 := by rw [hm'_cast, ← hmZ]
        have hm'_pos : 1 ≤ m' := by omega
        have hm'_lt : m' < m := by
          have hmZ3 : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm3
          have hltZ : (m' : ℤ) < (m : ℤ) := by
            have h4 : 4 * ((m : ℤ) * (m' : ℤ)) = (2 * c) ^ 2 + 20 := by linarith
            nlinarith
          exact_mod_cast hltZ
        let J : Ideal Q5 := Ideal.span ({⟨(m : ℤ), 0⟩, ⟨c, 1⟩} : Set Q5)
        let J' : Ideal Q5 := Ideal.span ({⟨(m' : ℤ), 0⟩, ⟨c, 1⟩} : Set Q5)
        have hJJ' : J * J' = Ideal.span ({(⟨c, 1⟩ : Q5)} : Set Q5) := by
          apply le_antisymm
          · rw [Ideal.span_mul_span, Ideal.span_le]
            rintro z ⟨a, ha, b, hb, rfl⟩
            change a * b ∈ Ideal.span ({(⟨c, 1⟩ : Q5)} : Set Q5)
            rw [Ideal.mem_span_singleton]
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · refine ⟨⟨c, -1⟩, ?_⟩
              apply QuadraticAlgebra.ext
              · simp only [QuadraticAlgebra.re_mul]; linarith
              · simp only [QuadraticAlgebra.im_mul]; ring
            · exact ⟨⟨(m : ℤ), 0⟩, mul_comm _ _⟩
            · exact ⟨⟨(m' : ℤ), 0⟩, rfl⟩
            · exact ⟨⟨c, 1⟩, rfl⟩
          · rw [Ideal.span_singleton_le_iff_mem]
            have hgcd1 : Nat.gcd (Nat.gcd m m') (2 * c).natAbs = 1 := by
              by_contra hne
              set g := Nat.gcd (Nat.gcd m m') (2 * c).natAbs
              let p := g.minFac
              have hp : p.Prime := Nat.minFac_prime hne
              have hpg : p ∣ g := Nat.minFac_dvd g
              have hpm : p ∣ m := hpg.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
              have hpm' : p ∣ m' :=
                hpg.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
              have hp2c : p ∣ (2 * c).natAbs := hpg.trans (Nat.gcd_dvd_right _ _)
              have hp2_dvd : (p : ℤ) ^ 2 ∣ c ^ 2 + 5 := by
                rw [← hm'_mul, sq]
                exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hpm)
                  (Int.natCast_dvd_natCast.mpr hpm')
              by_cases hp2 : p = 2
              · rw [hp2] at hp2_dvd
                obtain ⟨k, hk⟩ := hp2_dvd
                have hmod : (c ^ 2 + 5) % 4 = 0 := by omega
                have hsq4 := Int.sq_emod_four c
                omega
              · have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
                have hpc : (p : ℤ) ∣ c := by
                  have h2c : (p : ℤ) ∣ 2 * c := Int.natCast_dvd.mpr hp2c
                  have hcN : Nat.Coprime p 2 :=
                    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
                      hp2 (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
                  have hcop : IsCoprime (p : ℤ) 2 := by exact_mod_cast hcN.isCoprime
                  exact hcop.dvd_of_dvd_mul_left h2c
                have hp2_5 : (p : ℤ) ^ 2 ∣ 5 := by
                  simpa only [add_sub_cancel_left] using dvd_sub hp2_dvd (pow_dvd_pow_of_dvd hpc 2)
                have hle5 : (p : ℤ) ^ 2 ≤ 5 := Int.le_of_dvd (by decide) hp2_5
                have hpZ3 : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_ge3
                nlinarith
            let g₁ : ℕ := Nat.gcd m m'
            have hbez1 := Int.gcd_eq_gcd_ab (m : ℤ) (m' : ℤ)
            have hbez2 := Int.gcd_eq_gcd_ab (g₁ : ℤ) (2 * c)
            have hg₁_eq : (Int.gcd (m : ℤ) (m' : ℤ) : ℤ) = (g₁ : ℤ) := rfl
            have hg₂_eq : (Int.gcd (g₁ : ℤ) (2 * c) : ℤ) = 1 := by
              change (Nat.gcd g₁ (2 * c).natAbs : ℤ) = 1; rw [hgcd1]; rfl
            rw [hg₁_eq] at hbez1
            rw [hg₂_eq] at hbez2
            let A := Int.gcdA (g₁ : ℤ) (2 * c) * Int.gcdA (m : ℤ) (m' : ℤ)
            let B := Int.gcdA (g₁ : ℤ) (2 * c) * Int.gcdB (m : ℤ) (m' : ℤ)
            let C := Int.gcdB (g₁ : ℤ) (2 * c)
            have hABC : A * (m : ℤ) + B * (m' : ℤ) + C * (2 * c) = 1 := by
              dsimp only [A, B, C]
              linear_combination Int.gcdA (g₁ : ℤ) (2 * c) * hbez1.symm + hbez2.symm
            have h2c_mem : (⟨2 * c, 0⟩ : Q5) * ⟨c, 1⟩ ∈ J * J' := by
              have heq : (⟨2 * c, 0⟩ : Q5) * ⟨c, 1⟩ =
                  ⟨c, 1⟩ * ⟨c, 1⟩ + ⟨(m : ℤ), 0⟩ * ⟨(m' : ℤ), 0⟩ := by
                apply QuadraticAlgebra.ext
                · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add]; linarith
                · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add]; ring
              rw [heq]
              exact Ideal.add_mem _
                (Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl))
                  (Ideal.subset_span (Or.inr rfl)))
                (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl))
                  (Ideal.subset_span (Or.inl rfl)))
            have hcomb : (⟨c, 1⟩ : Q5) =
                ⟨A, 0⟩ * (⟨(m : ℤ), 0⟩ * ⟨c, 1⟩) +
                ⟨B, 0⟩ * (⟨c, 1⟩ * ⟨(m' : ℤ), 0⟩) +
                ⟨C, 0⟩ * (⟨2 * c, 0⟩ * ⟨c, 1⟩) := by
              have hscalar : (⟨1, 0⟩ : Q5) =
                  ⟨A, 0⟩ * ⟨(m : ℤ), 0⟩ + ⟨B, 0⟩ * ⟨(m' : ℤ), 0⟩ + ⟨C, 0⟩ * ⟨2 * c, 0⟩ := by
                apply QuadraticAlgebra.ext
                · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul]; linarith
                · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul]; ring
              calc (⟨c, 1⟩ : Q5) = ⟨1, 0⟩ * ⟨c, 1⟩ := (one_mul _).symm
                _ = (⟨A, 0⟩ * ⟨(m : ℤ), 0⟩ + ⟨B, 0⟩ * ⟨(m' : ℤ), 0⟩ + ⟨C, 0⟩ * ⟨2 * c, 0⟩) *
                      ⟨c, 1⟩ := by rw [hscalar]
                _ = _ := by ring
            rw [hcomb]
            exact Ideal.add_mem _
              (Ideal.add_mem _
                (Ideal.mul_mem_left _ _
                  (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl))
                    (Ideal.subset_span (Or.inr rfl))))
                (Ideal.mul_mem_left _ _
                  (Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl))
                    (Ideal.subset_span (Or.inl rfl)))))
              (Ideal.mul_mem_left _ _ h2c_mem)
        have hc1_ne : (⟨c, 1⟩ : Q5) ≠ 0 := fun h => by
          have : (1 : ℤ) = 0 := congrArg QuadraticAlgebra.im h; omega
        have hspan_ne_bot : ∀ {x : Q5}, x ≠ 0 → Ideal.span ({x} : Set Q5) ≠ ⊥ := fun hx hbot =>
          hx (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
        have hm'_dvd : (m' : ℤ) ∣ c ^ 2 + 5 := ⟨(m : ℤ), by linarith⟩
        rw [hJ_eq]
        rcases ih m' hm'_lt hm'_pos c hm'_dvd with ⟨⟨α, hJ'p⟩⟩ | ⟨⟨α, hp2J'p⟩⟩
        · left
          have hJ'p' : J' = Ideal.span ({α} : Set Q5) := hJ'p
          have hle : Ideal.span ({(⟨c, 1⟩ : Q5)} : Set Q5) ≤ Ideal.span ({α} : Set Q5) := by
            rw [← hJJ', hJ'p']; exact Ideal.mul_le_right
          obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl))
          have hα0 : α ≠ 0 := fun h => hc1_ne (by simp [hβ, h])
          refine ⟨⟨β, mul_left_cancel₀ (hspan_ne_bot hα0) ?_⟩⟩
          calc Ideal.span ({α} : Set Q5) * J = J * J' := by rw [mul_comm, hJ'p']
            _ = Ideal.span ({(⟨c, 1⟩ : Q5)} : Set Q5) := hJJ'
            _ = Ideal.span ({α * β} : Set Q5) := by rw [hβ]
            _ = Ideal.span ({α} : Set Q5) * Ideal.span ({β} : Set Q5) :=
                (Ideal.span_singleton_mul_span_singleton α β).symm
        · right
          have hp2J'p' : p2NegFive * J' = Ideal.span ({α} : Set Q5) := hp2J'p
          have hmul : Ideal.span ({α} : Set Q5) * (p2NegFive * J) =
              Ideal.span ({(2 : Q5) * ⟨c, 1⟩} : Set Q5) := by
            calc Ideal.span ({α} : Set Q5) * (p2NegFive * J)
                = (p2NegFive * J') * (p2NegFive * J) := by rw [hp2J'p']
              _ = p2NegFive ^ 2 * (J * J') := by ring
              _ = Ideal.span ({(2 : Q5)} : Set Q5) * Ideal.span ({(⟨c, 1⟩ : Q5)} : Set Q5) := by
                    rw [p2NegFive_sq_eq, hJJ']
              _ = Ideal.span ({(2 : Q5) * ⟨c, 1⟩} : Set Q5) :=
                    Ideal.span_singleton_mul_span_singleton _ _
          have hle : Ideal.span ({(2 : Q5) * ⟨c, 1⟩} : Set Q5) ≤ Ideal.span ({α} : Set Q5) :=
            hmul ▸ Ideal.mul_le_left
          obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl))
          have hα0 : α ≠ 0 := fun h =>
            mul_ne_zero (by decide : (2 : Q5) ≠ 0) hc1_ne (by simp [hβ, h])
          refine ⟨⟨β, mul_left_cancel₀ (hspan_ne_bot hα0) ?_⟩⟩
          rw [hmul, hβ, Ideal.span_singleton_mul_span_singleton]

/-- Ideal-class dichotomy for `QuadraticAlgebra ℤ (-5) 0` (`ℤ[√(-5)]`, zero `Real`, zero Minkowski):
for every nonzero ideal `I`, strictly one of `I` or `p2NegFive * I` is principal, and `I * J` is
principal whenever both `I` and `J` are nonzero non-principal ideals. -/
theorem quadSqrtNegFive_ideal_class_dichotomy :
    (∀ {I : Ideal (QuadraticAlgebra ℤ (-5) 0)}, I ≠ ⊥ →
      (I.IsPrincipal ∨ (p2NegFive * I).IsPrincipal) ∧
      ¬ (I.IsPrincipal ∧ (p2NegFive * I).IsPrincipal)) ∧
    (∀ {I J : Ideal (QuadraticAlgebra ℤ (-5) 0)}, I ≠ ⊥ → J ≠ ⊥ →
      ¬ I.IsPrincipal → ¬ J.IsPrincipal → (I * J).IsPrincipal) := by
  have : IsDedekindDomain Q5 := isDedekindDomain_quadSqrtNegFive
  have hspan_ne_bot : ∀ {x : Q5}, x ≠ 0 → Ideal.span ({x} : Set Q5) ≠ ⊥ := fun hx hbot =>
    hx (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
  have hor : ∀ {I : Ideal Q5}, I ≠ ⊥ → I.IsPrincipal ∨ (p2NegFive * I).IsPrincipal := by
    intro I hI
    obtain ⟨e, m, c₀, _, hm, hm_dvd, hIeq⟩ := quadSqrtNegFive_ideal_hnf hI
    rcases quadSqrtNegFive_primitive_class_two m hm c₀ hm_dvd with ⟨⟨c, hJ⟩⟩ | ⟨⟨c, hp2J⟩⟩
    · left
      refine ⟨⟨⟨(e : ℤ), 0⟩ * c, ?_⟩⟩
      have hJ' : Ideal.span ({⟨(m : ℤ), 0⟩, ⟨c₀, 1⟩} : Set Q5) = Ideal.span ({c} : Set Q5) := hJ
      rw [hIeq, hJ', Ideal.span_singleton_mul_span_singleton]
    · right
      refine ⟨⟨⟨(e : ℤ), 0⟩ * c, ?_⟩⟩
      have hp2J' : p2NegFive * Ideal.span ({⟨(m : ℤ), 0⟩, ⟨c₀, 1⟩} : Set Q5) =
          Ideal.span ({c} : Set Q5) := hp2J
      rw [hIeq, mul_left_comm, hp2J', Ideal.span_singleton_mul_span_singleton]
  have hp2_np : ¬ p2NegFive.IsPrincipal :=
    p2NegFive_p3NegFive_maximal_and_nonprincipal.right.right.right.right.right.right.left
  refine ⟨fun {I} hI => ⟨hor hI, ?_⟩, fun {I J} hI hJ hInp hJnp => ?_⟩
  · rintro ⟨⟨⟨c₁, hI1⟩⟩, ⟨⟨c₂, hI2⟩⟩⟩
    have hI1' : I = Ideal.span ({c₁} : Set Q5) := hI1
    have hI2' : p2NegFive * I = Ideal.span ({c₂} : Set Q5) := hI2
    have hc₁0 : c₁ ≠ 0 := fun h => hI (hI1'.trans (by simp [h]))
    have hle : Ideal.span ({c₂} : Set Q5) ≤ Ideal.span ({c₁} : Set Q5) := by
      rw [← hI2', hI1']; exact Ideal.mul_le_right
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl))
    have hp2_eq : p2NegFive = Ideal.span ({q} : Set Q5) := by
      apply mul_left_cancel₀ (hspan_ne_bot hc₁0)
      calc Ideal.span ({c₁} : Set Q5) * p2NegFive = p2NegFive * I := by rw [mul_comm, hI1']
        _ = Ideal.span ({c₂} : Set Q5) := hI2'
        _ = Ideal.span ({c₁ * q} : Set Q5) := by rw [hq]
        _ = Ideal.span ({c₁} : Set Q5) * Ideal.span ({q} : Set Q5) :=
            (Ideal.span_singleton_mul_span_singleton c₁ q).symm
    exact hp2_np ⟨⟨q, hp2_eq⟩⟩
  · obtain ⟨⟨a, ha⟩⟩ := (hor hI).resolve_left hInp
    obtain ⟨⟨b, hb⟩⟩ := (hor hJ).resolve_left hJnp
    have ha' : p2NegFive * I = Ideal.span ({a} : Set Q5) := ha
    have hb' : p2NegFive * J = Ideal.span ({b} : Set Q5) := hb
    have h2IJ : Ideal.span ({(2 : Q5)} : Set Q5) * (I * J) = Ideal.span ({a * b} : Set Q5) := by
      calc Ideal.span ({(2 : Q5)} : Set Q5) * (I * J)
          = p2NegFive ^ 2 * (I * J) := by rw [p2NegFive_sq_eq]
        _ = (p2NegFive * I) * (p2NegFive * J) := by ring
        _ = Ideal.span ({a} : Set Q5) * Ideal.span ({b} : Set Q5) := by rw [ha', hb']
        _ = Ideal.span ({a * b} : Set Q5) := Ideal.span_singleton_mul_span_singleton a b
    have hle : Ideal.span ({a * b} : Set Q5) ≤ Ideal.span ({(2 : Q5)} : Set Q5) :=
      h2IJ ▸ Ideal.mul_le_left
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl))
    refine ⟨⟨c, mul_left_cancel₀ (hspan_ne_bot (by decide : (2 : Q5) ≠ 0)) ?_⟩⟩
    rw [h2IJ, hc, Ideal.span_singleton_mul_span_singleton]

private theorem classGroup_mulEquiv_zmodTwo_of_dichotomy {R : Type*} [CommRing R]
    [IsDedekindDomain R] (P : Ideal R) (hP_ne : P ≠ 0) (hP_np : ¬ P.IsPrincipal)
    (hP_sq : (P ^ 2).IsPrincipal)
    (hcover : ∀ I : Ideal R, I ≠ ⊥ → I.IsPrincipal ∨ (P * I).IsPrincipal) :
    Nonempty (ClassGroup R ≃* Multiplicative (ZMod 2)) := by
  have hP_mem : P ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero hP_ne
  let P₀ : (Ideal R)⁰ := ⟨P, hP_mem⟩
  let g : ClassGroup R := ClassGroup.mk0 P₀
  have hg_ne_one : g ≠ 1 := fun h1 => hP_np ((ClassGroup.mk0_eq_one_iff hP_mem).mp h1)
  have hg_sq : g * g = 1 := by
    change ClassGroup.mk0 P₀ * ClassGroup.mk0 P₀ = 1
    rw [← map_mul, ClassGroup.mk0_eq_one_iff]
    change (P * P).IsPrincipal
    rwa [← sq]
  have hgen : ∀ x : ClassGroup R, x = 1 ∨ x = g := by
    intro x
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
    have hI_ne : I.val ≠ ⊥ := nonZeroDivisors.ne_zero I.property
    rcases hcover I.val hI_ne with hpr | hPpr
    · exact Or.inl ((ClassGroup.mk0_eq_one_iff I.property).mpr hpr)
    · right
      have hgx : g * ClassGroup.mk0 I = 1 := by
        change ClassGroup.mk0 P₀ * ClassGroup.mk0 I = 1
        rw [← map_mul, ClassGroup.mk0_eq_one_iff]
        exact hPpr
      calc ClassGroup.mk0 I = (g * g) * ClassGroup.mk0 I := by rw [hg_sq, one_mul]
        _ = g * (g * ClassGroup.mk0 I) := mul_assoc g g _
        _ = g := by rw [hgx, mul_one]
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let φ : Multiplicative (ZMod 2) →* ClassGroup R :=
    { toFun := fun a => if Multiplicative.toAdd a = 0 then 1 else g
      map_one' := by simp only [toAdd_one, ↓reduceIte]
      map_mul' := fun a b => by
        change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 then 1 else g) =
          (if Multiplicative.toAdd a = 0 then 1 else g) *
          (if Multiplicative.toAdd b = 0 then 1 else g)
        rcases hz2 (Multiplicative.toAdd a) with ha | ha <;>
          rcases hz2 (Multiplicative.toAdd b) with hb | hb <;>
          rw [ha, hb]
        · simp only [zero_add, ↓reduceIte, mul_one]
        · simp only [zero_add, one_ne_zero, ↓reduceIte, one_mul]
        · simp only [add_zero, one_ne_zero, ↓reduceIte, mul_one]
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp only [h11, one_ne_zero, ↓reduceIte, hg_sq] }
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · apply Multiplicative.toAdd.injective
      have hxy : (if Multiplicative.toAdd a = 0 then (1 : ClassGroup R) else g) =
          if Multiplicative.toAdd b = 0 then 1 else g := hab
      rcases hz2 (Multiplicative.toAdd a) with ha | ha <;>
        rcases hz2 (Multiplicative.toAdd b) with hb | hb <;>
        rw [ha, hb] at hxy ⊢
      · simp only [one_ne_zero, ↓reduceIte] at hxy; exact absurd hxy.symm hg_ne_one
      · simp only [one_ne_zero, ↓reduceIte] at hxy; exact absurd hxy hg_ne_one
    · rcases hgen x with rfl | rfl
      · exact ⟨Multiplicative.ofAdd (0 : ZMod 2), by simp only [φ, MonoidHom.coe_mk,
          OneHom.coe_mk, toAdd_ofAdd, ↓reduceIte]⟩
      · exact ⟨Multiplicative.ofAdd (1 : ZMod 2), by simp only [φ, MonoidHom.coe_mk,
          OneHom.coe_mk, toAdd_ofAdd, one_ne_zero, ↓reduceIte]⟩
  exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩

/-- Exact ideal class group `Cl(ℤ[√(-5)]) ≃* Multiplicative (ZMod 2)` (zero `Real`, zero Minkowski),
bridging the elementary ideal-class dichotomy directly to Mathlib's `ClassGroup`. -/
theorem classGroup_quadSqrtNegFive_mulEquiv_zmodTwo :
    Nonempty (ClassGroup (QuadraticAlgebra ℤ (-5) 0) ≃* Multiplicative (ZMod 2)) := by
  have hp2_ne : p2NegFive ≠ 0 := fun hbot => by
    have h2 : (2 : Q5) ∈ (⊥ : Ideal Q5) := by
      rw [← Ideal.zero_eq_bot, ← hbot]
      exact Ideal.subset_span (Or.inl rfl)
    exact absurd (Ideal.mem_bot.mp h2) (by decide)
  exact classGroup_mulEquiv_zmodTwo_of_dichotomy p2NegFive hp2_ne
    p2NegFive_p3NegFive_maximal_and_nonprincipal.right.right.right.right.right.right.left
    (p2NegFive_sq_eq ▸ ⟨⟨2, rfl⟩⟩)
    (fun I hI => (quadSqrtNegFive_ideal_class_dichotomy.left hI).left)

end QuadSqrtNegFive

end Cslib.RingTheory.DedekindAndClassGroup
