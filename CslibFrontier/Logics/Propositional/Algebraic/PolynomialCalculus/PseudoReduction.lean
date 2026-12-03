/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BooleanQuotient

/-!
# Pseudo-reduction operators

A **degree-`k` pseudo-reduction operator** for a set `F` of functions on the cube
(`Cslib.Logic.PL.PC.IsPseudoReduction`) is a linear map on the functions of degree at most `k`
that vanishes on the axioms and whose kernel is closed under multiplication by a variable while the
degree stays at most `k`. This is the operator form of Razborov's method for polynomial calculus
degree lower bounds [Razborov1998], as formulated in Definition 4.1 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026].

* It vanishes on everything derivable in degree `k`
  (`Cslib.Logic.PL.PC.IsPseudoReduction.map_eq_zero_of_mem_cubeDerivable`), so a nonzero one rules
  out refutations of degree at most `k`
  (`Cslib.Logic.PL.PC.IsPseudoReduction.one_notMem_cubeDerivable`). These are the two parts of
  Lemma 4.2 of the report.
* The quotient by the derivable functions is a pseudo-reduction operator whose kernel is exactly
  what is derivable (`Cslib.Logic.PL.PC.isPseudoReduction_mkQ`), Proposition 4.3.

The report allows a set `F₀` of background axioms and works with functions on their common zeros;
here there are none, so the domain consists of functions on the whole cube, and the case of a
nonempty `F₀` is not covered. The report works over `F₂`; the statements here hold over every
commutative ring and into every module. Axioms of degree greater than `k` lie outside the domain
and are not constrained. Over a field, a nonzero image is a positive rank.

## Main definitions

* `Cslib.Logic.PL.PC.IsPseudoReduction`: pseudo-reduction operators.

## Main results

* `Cslib.Logic.PL.PC.IsPseudoReduction.map_eq_zero_of_mem_cubeDerivable`,
  `Cslib.Logic.PL.PC.IsPseudoReduction.one_notMem_cubeDerivable`: the pseudo-reduction lemma.
* `Cslib.Logic.PL.PC.isPseudoReduction_mkQ`: the quotient map is a pseudo-reduction operator.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
* [A. A. Razborov, *Lower bounds for the polynomial calculus*][Razborov1998]
-/

public section

namespace Cslib.Logic.PL.PC

open Cslib.BitString

variable {V R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] {F : Set ((V → Bool) → R)}
  {k : ℕ}

/-- A **degree-`k` pseudo-reduction operator** for the axioms `F`: a linear map on the functions of
degree at most `k` that vanishes on the axioms and whose kernel is closed under multiplication by a
variable while the degree stays at most `k`. -/
structure IsPseudoReduction (F : Set ((V → Bool) → R)) (r : lowDegree R V k →ₗ[R] W) : Prop where
  /-- The operator vanishes on every axiom of degree at most `k`. -/
  map_axiom : ∀ f : lowDegree R V k, (f : (V → Bool) → R) ∈ F → r f = 0
  /-- If the operator vanishes on `p`, it vanishes on `x i * p` when that has degree at most
  `k`. -/
  map_bitVal_mul : ∀ (p : lowDegree R V k) (i : V)
    (h : (fun x => bitVal R (x i)) * (p : (V → Bool) → R) ∈ lowDegree R V k),
    r p = 0 → r ⟨_, h⟩ = 0

variable {r : lowDegree R V k →ₗ[R] W}

/-- **The pseudo-reduction lemma, first part**: a pseudo-reduction operator vanishes on every
function derivable in its degree. -/
theorem IsPseudoReduction.map_eq_zero_of_mem_cubeDerivable (h : IsPseudoReduction F r)
    {p : lowDegree R V k} (hp : (p : (V → Bool) → R) ∈ cubeDerivable F k) : r p = 0 := by
  have : cubeDerivable F k ≤ (LinearMap.ker r).map (lowDegree R V k).subtype := by
    refine cubeDerivable_le (fun f hf hd => ⟨⟨f, hd⟩, h.map_axiom _ hf, rfl⟩) fun i q hq hd => ?_
    obtain ⟨q, hq, rfl⟩ := hq
    exact ⟨⟨_, hd⟩, h.map_bitVal_mul q i hd hq, rfl⟩
  obtain ⟨q, hq, hqp⟩ := this hp
  rwa [← Subtype.ext hqp]

/-- **The pseudo-reduction lemma, second part**: if a degree-`k` pseudo-reduction operator for `F`
is not zero, then `F` has no refutation of degree at most `k`. -/
theorem IsPseudoReduction.one_notMem_cubeDerivable (h : IsPseudoReduction F r) (hr : r ≠ 0) :
    (1 : (V → Bool) → R) ∉ cubeDerivable F k := by
  intro h1
  -- a refutation makes every function of degree at most `k` derivable
  have : lowDegree R V k ≤ cubeDerivable F k := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨S, hS, rfl⟩
    simpa using mul_mem_cubeDerivable h1 (one_mem_lowDegree 0) (monomial_mem_lowDegree le_rfl)
      (show 0 + S.card ≤ k by simpa using hS)
  exact hr (LinearMap.ext fun p => h.map_eq_zero_of_mem_cubeDerivable (this p.property))

/-- **Completeness of pseudo-reduction operators**: the quotient map by the functions derivable in
degree `k` is a degree-`k` pseudo-reduction operator. Its kernel consists of exactly those
functions, by `Submodule.ker_mkQ`. -/
theorem isPseudoReduction_mkQ (F : Set ((V → Bool) → R)) (k : ℕ) :
    IsPseudoReduction F ((cubeDerivable F k).comap (lowDegree R V k).subtype).mkQ where
  map_axiom f hf := (Submodule.Quotient.mk_eq_zero _).2 (mem_cubeDerivable_of_mem hf f.property)
  map_bitVal_mul _ _ h hp := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp ⊢
    exact bitVal_mul_mem_cubeDerivable hp h

end Cslib.Logic.PL.PC
