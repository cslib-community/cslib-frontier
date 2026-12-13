/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.NDivision
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PseudoReduction
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.NDivisionApproximation
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Semantic
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaRestriction
import Mathlib.Algebra.Field.ZMod

/-!
# Size of semantic `ΣΠΣΠ[w]` refutations on the `n`-division

Theorem 4.5 and Corollary 4.6 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (not peer reviewed). Split `N = n h` variables
into `n` parts of size `h`, and let the background `F₀` be the products of two distinct variables of
one part (`Cslib.Logic.PL.PC.nDivisionIdeal`). Let the axioms `F` have degree at most `d₀` modulo
`F₀`, and let `R` be a pseudo-reduction operator for `F` modulo `F₀` of degree
`B ≥ 3 (k + max d₀ (r w))`. Then a semantic `ΣΠΣΠ[w]` refutation `π` of `F` on the points of the
division has `rank (R_k) ≤ 2 C(n, k) h^k exp (-(r / 4) (k / (2 N))^w) S(π)`. Here
`R_k` is the restriction of `R` to the functions of degree at most `k`, and `S(π)` is the number of
distinct non-zero classes modulo `F₀` of the top product terms of the lines
(`Cslib.Logic.PL.SemanticPC.topProductClasses`). With parts of size `1` there is no background, and
the bound reads `rank (R_k) ≤ 2 C(n, k) exp (-(r / 4) (k / (2 n))^w) S(π)` for every polynomial
system on `n` variables, with `S(π)` the number of distinct non-zero functions computed by top
product terms (`Cslib.Logic.PL.SemanticPC.topProductTerms`).

A line is a `ΣΠΣΠ` circuit: a sum of products of bottom gates
(`Cslib.Logic.PL.SemanticPC.SigmaPiSigmaPi`). A bottom gate of a `ΣΠΣΠ[w]` circuit computes a
polynomial of degree at most `w`, and it is recorded by the function it computes on the cube, of
degree at most `w`; the size only counts top product terms. A line is read through the set where it
vanishes (`Cslib.Logic.PL.IsSemanticRefutation`), on the points of the division. A semantic
refutation on the whole cube restricts to these points
(`Cslib.Logic.PL.IsSemanticRefutation.preimage` with `Subtype.val`), and the axioms `F₀` may be
among `F` or not.

The proof is the report's. Every top product term `T` has an approximation `a_T` of degree at most
`r w` whose error `T + a_T` has few multiples of degree at most `k` on the points of the division
(Lemma 4.9, `Cslib.Logic.PL.PC.exists_approximation_exp`). Some `f` of degree at most `k` with
`R f ≠ 0` annihilates the errors of representatives of the classes (Lemma 4.8,
`Cslib.Logic.PL.SemanticPC.exists_annihilator_of_finrank_map_le`). Multiplied by `f`, every line is
congruent to a function of degree at most `k + r w`, and polynomial calculus modulo `F₀` derives `f`
from `F` in degree `3 (k + max d₀ (r w))` (Lemma 4.10,
`Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_mul_lines`), so `R f = 0`.

The report assumes `B = 3 (k + max d₀ (r w)) ≤ n` and `w ≥ 1`; neither is needed, and neither
are `2 w ≤ k` and `h ≥ 1`, which the explicit form of Lemma 4.9 needs. When `B ≥ d₀ + n`, every
point of the division has an indicator of degree at most `n` modulo `F₀`
(`Cslib.Logic.PL.PC.exists_mem_lowDegree_card_indicator`), so the axioms are refuted in degree
`d₀ + n ≤ B` modulo `F₀` (`Cslib.Logic.PL.SemanticPC.one_mem_cubeDerivableModulo_of_indicator`) and
`R = 0`; when `h = 0` the cube has one point, and the indicator `1` gives the same. Otherwise
`3 k < n` and `r k < n` for `k < 2 w`, so the exponential factor is at least `1 / 2`. Then the
approximations are not needed: `R_k` has rank at most `H(k) ≤ 2 C(n, k) h^k` (Lemma 4.8 for the
indicator of the points alone), and `S(π) ≥ 2` unless `R = 0`. With at most one class, every line
is `0` or one function `u` on the points, a line without zeros makes `u` non-zero there, and the
first line without zeros is an axiom without zeros, so `1` is derivable. When `N = 0`, Lean reads
`k / (2 N)` as `0`. The general form, with the Hilbert function `H` of the division in place of the
explicit bound, needs only `w ≤ k`.

## Main definitions

* `Cslib.Logic.PL.SemanticPC.SigmaPiSigmaPi`: `ΣΠΣΠ` circuits.
* `Cslib.Logic.PL.SemanticPC.topProductClasses`: the classes counted by the size of a refutation.

## Main results

* `Cslib.Logic.PL.SemanticPC.finrank_range_le_nDivisionHilbert_mul_ncard_topProductClasses`,
  `Cslib.Logic.PL.SemanticPC.finrank_range_le_exp_mul_ncard_topProductClasses`: Theorem 4.5.
* `Cslib.Logic.PL.SemanticPC.finrank_range_le_exp_mul_ncard_topProductTerms`: Corollary 4.6.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 4.2.
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Module Cslib.BitString Cslib.Logic.PL.PC

variable {V W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-! ### `ΣΠΣΠ` circuits -/

/-- A **`ΠΣΠ` circuit**: a product of bottom `ΣΠ` gates, each recorded by the function it computes
on the cube. A bottom gate of a `ΣΠΣΠ[w]` circuit computes a polynomial of degree at most `w`, so a
function of degree at most `w`. -/
abbrev PiSigmaPi (V : Type*) := List ((V → Bool) → ZMod 2)

/-- A **`ΣΠΣΠ` circuit**: a sum of `ΠΣΠ` circuits, its top product terms. -/
abbrev SigmaPiSigmaPi (V : Type*) := List (PiSigmaPi V)

/-- The function computed by a `ΠΣΠ` circuit. -/
@[expose] def PiSigmaPi.eval (T : PiSigmaPi V) : (V → Bool) → ZMod 2 :=
  List.prod T

/-- The function computed by a `ΣΠΣΠ` circuit. -/
@[expose] def SigmaPiSigmaPi.eval (g : SigmaPiSigmaPi V) : (V → Bool) → ZMod 2 :=
  (g.map PiSigmaPi.eval).sum

@[simp] theorem SigmaPiSigmaPi.eval_nil : SigmaPiSigmaPi.eval ([] : SigmaPiSigmaPi V) = 0 := rfl

@[simp] theorem SigmaPiSigmaPi.eval_cons (T : PiSigmaPi V) (g : SigmaPiSigmaPi V) :
    SigmaPiSigmaPi.eval (T :: g) = T.eval + SigmaPiSigmaPi.eval g := by
  simp [SigmaPiSigmaPi.eval]

/-- The **top product terms** of a family `π` of `ΣΠΣΠ` circuits: the distinct non-zero functions
computed by their top product gates. -/
@[expose] def topProductTerms {ι : Type*} (π : ι → SigmaPiSigmaPi V) :
    Set ((V → Bool) → ZMod 2) :=
  {g | g ≠ 0 ∧ ∃ i, ∃ T ∈ π i, T.eval = g}

/-- The **classes of the top product terms modulo an ideal `I`**: the distinct non-zero classes in
the quotient by `I` of the functions computed by the top product gates of a family `π` of `ΣΠΣΠ`
circuits. For the lines of a refutation and the ideal of the background axioms `F₀`, their number is
the size `S(π)` of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 4, p. 26. -/
@[expose] def topProductClasses (I : Ideal ((V → Bool) → ZMod 2)) {ι : Type*}
    (π : ι → SigmaPiSigmaPi V) : Set (((V → Bool) → ZMod 2) ⧸ I) :=
  {c | c ≠ 0 ∧ ∃ i, ∃ T ∈ π i, Ideal.Quotient.mk I T.eval = c}

/-- A finite family of circuits has finitely many classes of top product terms. -/
theorem finite_topProductClasses (I : Ideal ((V → Bool) → ZMod 2)) {ι : Type*} [Finite ι]
    (π : ι → SigmaPiSigmaPi V) : (topProductClasses I π).Finite := by
  have h : (⋃ i, {T | T ∈ π i}).Finite := Set.finite_iUnion fun i => (π i).finite_toSet
  refine ((h.image PiSigmaPi.eval).image (Ideal.Quotient.mk I)).subset fun c hc => ?_
  obtain ⟨-, i, T, hT, rfl⟩ := hc
  exact ⟨T.eval, ⟨T, Set.mem_iUnion.2 ⟨i, hT⟩, rfl⟩, rfl⟩

/-- Modulo the zero ideal, the classes of the top product terms are as many as the top product
terms. -/
theorem ncard_topProductClasses_bot {ι : Type*} (π : ι → SigmaPiSigmaPi V) :
    (topProductClasses ⊥ π).ncard = (topProductTerms π).ncard := by
  have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal ((V → Bool) → ZMod 2))) :=
    fun a b h => sub_eq_zero.1 (Ideal.mem_bot.1 (Ideal.Quotient.eq.1 h))
  have h : topProductClasses ⊥ π = Ideal.Quotient.mk ⊥ '' topProductTerms π := by
    ext c
    constructor
    · rintro ⟨hc, i, T, hT, rfl⟩
      exact ⟨T.eval, ⟨fun h => hc (by rw [h, map_zero]), i, T, hT, rfl⟩, rfl⟩
    · rintro ⟨g, ⟨hg, i, T, hT, rfl⟩, rfl⟩
      exact ⟨fun h => hg (hinj (h.trans (map_zero _).symm)), i, T, hT, rfl⟩
  rw [h, Set.ncard_image_of_injective _ hinj]

/-! ### The size bound from approximations -/

/-- **Theorem 4.5 from approximations**, for any background ideal `I`. Let the axioms `F` have
degree at most `d₀` modulo `I`, let `R` be a pseudo-reduction operator for `F` modulo `I` of degree
`B ≥ 3 (k + max d₀ d)`, and let `π` be a semantic refutation of `F` on a set `Ω` of points that
contains the common zeros of `I`. If every top product term `T` has an approximation `a` of degree
at most `d` and an error multiplier `e`, whose multiples of degree at most `k` span a space of
dimension at most `c`, such that `(T + a) f ∈ I` whenever `e f = 0`, then the rank of `R` on the
functions of degree at most `k` is at most `c` times the number of classes of top product terms. -/
private theorem finrank_range_le_ncard_mul_of_approx [Finite V]
    {I : Ideal ((V → Bool) → ZMod 2)} {Ω : Set (V → Bool)}
    (hΩ : ∀ x, (∀ e ∈ I, e x = 0) → x ∈ Ω) {F : Set ((V → Bool) → ZMod 2)} {d₀ d k B t c : ℕ}
    (hF : ∀ g ∈ F, ∃ g' ∈ lowDegree (ZMod 2) V d₀, g' - g ∈ I) (hB : 3 * (k + max d₀ d) ≤ B)
    {R : lowDegree (ZMod 2) V B →ₗ[ZMod 2] W} (hR : IsPseudoReduction I F R)
    {π : Fin t → SigmaPiSigmaPi V}
    (hπ : IsSemanticRefutation ((fun g => {x : Ω | g x = 0}) '' F)
      fun j => {x : Ω | (π j).eval x = 0})
    (happrox : ∀ j, ∀ T ∈ π j, ∃ a ∈ lowDegree (ZMod 2) V d, ∃ e : (V → Bool) → ZMod 2,
      finrank (ZMod 2) ((lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) e)) ≤ c ∧
      ∀ f, e * f = 0 → (T.eval + a) * f ∈ I) :
    finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) ≤
      (topProductClasses I π).ncard * c := by
  classical
  by_contra hlt
  have hfin := finite_topProductClasses I π
  -- a representative of every class, with its approximation
  have hrep : ∀ cl ∈ hfin.toFinset, ∃ T : PiSigmaPi V, ∃ a e : (V → Bool) → ZMod 2,
      Ideal.Quotient.mk I T.eval = cl ∧ a ∈ lowDegree (ZMod 2) V d ∧
      finrank (ZMod 2) ((lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) e)) ≤ c ∧
      ∀ f, e * f = 0 → (T.eval + a) * f ∈ I := by
    intro cl hcl
    obtain ⟨-, j, T, hT, rfl⟩ := hfin.mem_toFinset.1 hcl
    obtain ⟨a, ha, e, he, hae⟩ := happrox j T hT
    exact ⟨T, a, e, rfl, ha, he, hae⟩
  choose! Tc ac ec hTc hac hec hae using hrep
  have hS : #(hfin.toFinset.image ec) ≤ (topProductClasses I π).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact card_image_le
  -- the common annihilator of the errors
  obtain ⟨f, hRf, hann⟩ := exists_annihilator_of_finrank_map_le
    (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega))) (hfin.toFinset.image ec)
    (c := c) (fun g hg => by
      obtain ⟨cl, hcl, rfl⟩ := mem_image.1 hg
      exact hec cl hcl)
    ((Nat.mul_le_mul_right _ hS).trans_lt (not_le.1 hlt))
  set f' : (V → Bool) → ZMod 2 := (f : (V → Bool) → ZMod 2) with hf'
  have hfdeg : f' ∈ lowDegree (ZMod 2) V k := f.property
  -- multiplied by `f`, a top product term is congruent to a function of degree at most `k + d`
  let ρ (T : PiSigmaPi V) : (V → Bool) → ZMod 2 :=
    if T.eval ∈ I then 0 else -(f' * ac (Ideal.Quotient.mk I T.eval))
  have hρ (j : Fin t) (T : PiSigmaPi V) (hT : T ∈ π j) :
      ρ T ∈ lowDegree (ZMod 2) V (k + d) ∧ f' * T.eval - ρ T ∈ I := by
    by_cases h0 : T.eval ∈ I
    · simp only [ρ, h0, ↓reduceIte, sub_zero]
      exact ⟨zero_mem _, I.mul_mem_left f' h0⟩
    simp only [ρ, h0, ↓reduceIte]
    set cl := Ideal.Quotient.mk I T.eval with hcl_def
    have hcl : cl ∈ hfin.toFinset := hfin.mem_toFinset.2
      ⟨fun h => h0 (Ideal.Quotient.eq_zero_iff_mem.1 h), j, T, hT, rfl⟩
    refine ⟨neg_mem (mul_mem_lowDegree hfdeg (hac cl hcl)), ?_⟩
    have h1 : (Tc cl).eval - T.eval ∈ I := Ideal.Quotient.eq.1 ((hTc cl hcl).trans hcl_def)
    have h2 : ((Tc cl).eval + ac cl) * f' ∈ I := hae cl hcl f' (hann _ (mem_image_of_mem _ hcl))
    have heq : f' * T.eval - -(f' * ac cl) =
        ((Tc cl).eval + ac cl) * f' - f' * ((Tc cl).eval - T.eval) := by ring
    rw [heq]
    exact I.sub_mem h2 (I.mul_mem_left f' h1)
  -- so is every line
  have hsum (g : SigmaPiSigmaPi V)
      (hg : ∀ T ∈ g, ρ T ∈ lowDegree (ZMod 2) V (k + d) ∧ f' * T.eval - ρ T ∈ I) :
      (g.map ρ).sum ∈ lowDegree (ZMod 2) V (k + d) ∧ f' * g.eval - (g.map ρ).sum ∈ I := by
    induction g with
    | nil => simp
    | cons T g ih =>
      obtain ⟨h1, h2⟩ := hg T List.mem_cons_self
      obtain ⟨h3, h4⟩ := ih fun T' hT' => hg T' (List.mem_cons_of_mem _ hT')
      rw [List.map_cons, List.sum_cons, SigmaPiSigmaPi.eval_cons]
      refine ⟨add_mem h1 h3, ?_⟩
      convert add_mem h2 h4 using 1
      ring
  -- so `f` is derivable, and `R f = 0`
  refine hRf (hR.map_eq_zero_of_mem_cubeDerivableModulo ?_)
  exact cubeDerivableModulo_mono subset_rfl hB (mem_cubeDerivableModulo_of_mul_lines hΩ hF hfdeg
    (P := fun j => (π j).eval) (Q := fun j => ((π j).map ρ).sum) (fun j => hsum (π j) (hρ j)) hπ)

/-- `finrank_range_le_ncard_mul_of_approx` with a real bound `λ` on the dimension of the multiples
of the errors. -/
private theorem finrank_range_le_mul_ncard_of_approx [Finite V]
    {I : Ideal ((V → Bool) → ZMod 2)} {Ω : Set (V → Bool)}
    (hΩ : ∀ x, (∀ e ∈ I, e x = 0) → x ∈ Ω) {F : Set ((V → Bool) → ZMod 2)} {d₀ d k B t : ℕ}
    (hF : ∀ g ∈ F, ∃ g' ∈ lowDegree (ZMod 2) V d₀, g' - g ∈ I) (hB : 3 * (k + max d₀ d) ≤ B)
    {R : lowDegree (ZMod 2) V B →ₗ[ZMod 2] W} (hR : IsPseudoReduction I F R)
    {π : Fin t → SigmaPiSigmaPi V}
    (hπ : IsSemanticRefutation ((fun g => {x : Ω | g x = 0}) '' F)
      fun j => {x : Ω | (π j).eval x = 0})
    {lam : ℝ} (hlam : 0 ≤ lam)
    (happrox : ∀ j, ∀ T ∈ π j, ∃ a ∈ lowDegree (ZMod 2) V d, ∃ e : (V → Bool) → ZMod 2,
      (finrank (ZMod 2) ((lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) e)) : ℝ) ≤
        lam ∧ ∀ f, e * f = 0 → (T.eval + a) * f ∈ I) :
    (finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) : ℝ) ≤
      lam * (topProductClasses I π).ncard := by
  have h := finrank_range_le_ncard_mul_of_approx hΩ hF hB hR hπ (c := ⌊lam⌋₊) fun j T hT => by
    obtain ⟨a, ha, e, he, hae⟩ := happrox j T hT
    exact ⟨a, ha, e, Nat.le_floor he, hae⟩
  calc (finrank (ZMod 2) (LinearMap.range
          (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) : ℝ)
      ≤ ((topProductClasses I π).ncard * ⌊lam⌋₊ : ℕ) := by exact_mod_cast h
    _ = (topProductClasses I π).ncard * (⌊lam⌋₊ : ℝ) := by push_cast; ring
    _ ≤ (topProductClasses I π).ncard * lam :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hlam) (Nat.cast_nonneg _)
    _ = lam * (topProductClasses I π).ncard := mul_comm _ _

/-! ### Refutations without approximations -/

/-- A pseudo-reduction operator vanishes once `1` is derivable in its degree. -/
private theorem finrank_range_eq_zero_of_one_mem {I : Ideal ((V → Bool) → ZMod 2)}
    {F : Set ((V → Bool) → ZMod 2)} {k D B : ℕ} {R : lowDegree (ZMod 2) V B →ₗ[ZMod 2] W}
    (hR : IsPseudoReduction I F R) (hkB : k ≤ B) (hD : D ≤ B)
    (h1 : 1 ∈ cubeDerivableModulo I F D) :
    finrank (ZMod 2) (LinearMap.range (R ∘ₗ Submodule.inclusion (lowDegree_mono hkB))) = 0 := by
  have hR0 : R = 0 := by_contra fun h =>
    hR.one_notMem_cubeDerivableModulo h (cubeDerivableModulo_mono subset_rfl hD h1)
  rw [hR0, LinearMap.zero_comp, LinearMap.range_zero, finrank_bot]

/-- **A refutation with at most one class of top product terms refutes one axiom.** Let `π` be a
semantic refutation of `F` on the common zeros `Ω` of `I`, with `Ω` nonempty. If the top product
terms have at most one non-zero class modulo `I`, every line is `0` or one function `u` on `Ω`. A
line without zeros makes `u` non-zero on `Ω`, so every line vanishes on all of `Ω` or nowhere on
it, and the first line without zeros is an axiom `g` without zeros on `Ω`. Then `1 - g ∈ I`, and
`1` is derivable modulo `I` in degree `0`. -/
private theorem one_mem_cubeDerivableModulo_of_ncard_topProductClasses_le_one [Finite V]
    {I : Ideal ((V → Bool) → ZMod 2)} {Ω : Set (V → Bool)}
    (hΩ : ∀ x, (∀ e ∈ I, e x = 0) ↔ x ∈ Ω) {x₀ : V → Bool} (hx₀ : x₀ ∈ Ω)
    {F : Set ((V → Bool) → ZMod 2)} {t : ℕ} {π : Fin t → SigmaPiSigmaPi V}
    (hπ : IsSemanticRefutation ((fun g => {x : Ω | g x = 0}) '' F)
      fun j => {x : Ω | (π j).eval x = 0})
    (hS : (topProductClasses I π).ncard ≤ 1) : 1 ∈ cubeDerivableModulo I F 0 := by
  classical
  -- every top product term is `0` or `u` on `Ω`
  obtain ⟨u, hu⟩ : ∃ u : (V → Bool) → ZMod 2,
      ∀ j, ∀ T ∈ π j, ∃ b : ZMod 2, ∀ x ∈ Ω, T.eval x = b * u x := by
    by_cases h : ∃ j, ∃ T ∈ π j, T.eval ∉ I
    · obtain ⟨j₁, T₁, hT₁, h₁⟩ := h
      refine ⟨T₁.eval, fun j T hT => ?_⟩
      by_cases h0 : T.eval ∈ I
      · exact ⟨0, fun x hx => by rw [zero_mul]; exact (hΩ x).2 hx _ h0⟩
      have heq := (Set.ncard_le_one (finite_topProductClasses I π)).1 hS _
        ⟨fun h => h0 (Ideal.Quotient.eq_zero_iff_mem.1 h), j, T, hT, rfl⟩ _
        ⟨fun h => h₁ (Ideal.Quotient.eq_zero_iff_mem.1 h), j₁, T₁, hT₁, rfl⟩
      refine ⟨1, fun x hx => ?_⟩
      rw [one_mul, ← sub_eq_zero]
      exact (hΩ x).2 hx _ (Ideal.Quotient.eq.1 heq)
    · push Not at h
      exact ⟨0, fun j T hT => ⟨0, fun x hx => by rw [zero_mul]; exact (hΩ x).2 hx _ (h j T hT)⟩⟩
  -- so is every line
  have hline (j : Fin t) : ∃ b : ZMod 2, ∀ x ∈ Ω, (π j).eval x = b * u x := by
    suffices ∀ g : SigmaPiSigmaPi V, (∀ T ∈ g, ∃ b : ZMod 2, ∀ x ∈ Ω, T.eval x = b * u x) →
        ∃ b : ZMod 2, ∀ x ∈ Ω, g.eval x = b * u x from this _ (hu j)
    intro g hg
    induction g with
    | nil => exact ⟨0, fun x _ => by simp⟩
    | cons T g ih =>
      obtain ⟨b₁, h₁⟩ := hg T List.mem_cons_self
      obtain ⟨b₂, h₂⟩ := ih fun T' hT' => hg T' (List.mem_cons_of_mem _ hT')
      refine ⟨b₁ + b₂, fun x hx => ?_⟩
      rw [SigmaPiSigmaPi.eval_cons, Pi.add_apply, h₁ x hx, h₂ x hx, add_mul]
  -- a line without zeros makes `u` non-zero on `Ω`
  obtain ⟨j₀, hj₀⟩ := hπ.2
  have hu0 (x : V → Bool) (hx : x ∈ Ω) : u x ≠ 0 := fun h => by
    obtain ⟨b, hb⟩ := hline j₀
    have : (⟨x, hx⟩ : Ω) ∈ {x : Ω | (π j₀).eval x = 0} := by
      change (π j₀).eval x = 0
      rw [hb x hx, h, mul_zero]
    exact hj₀.subset this
  -- so the first line without zeros is an axiom without zeros on `Ω`
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ F, ∀ x ∈ Ω, g x ≠ 0 := by
    by_contra! hne
    have hD : IsSemanticDerivation (∅ : Set (Set Ω)) fun j => {x : Ω | (π j).eval x = 0} :=
      fun j => by
        rcases hπ.1 j with ⟨g, hg, hgj⟩ | h | h
        · obtain ⟨y, hy, hgy⟩ := hne g hg
          obtain ⟨b, hb⟩ := hline j
          have hy' : (π j).eval y = 0 :=
            hgj.subset (show (⟨y, hy⟩ : Ω) ∈ {x : Ω | g x = 0} from hgy)
          rw [hb y hy] at hy'
          have hb0 : b = 0 := (mul_eq_zero.1 hy').resolve_right (hu0 y hy)
          refine Or.inr (Or.inl (Set.eq_univ_of_forall fun x => ?_))
          change (π j).eval x = 0
          rw [hb x x.property, hb0, zero_mul]
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    exact hj₀.subset (hD.mem_of_forall_mem (w := ⟨x₀, hx₀⟩) (by simp) j₀)
  refine mem_cubeDerivableModulo_of_sub_mem (Set.mem_insert_of_mem 0 hg) (one_mem_lowDegree 0)
    (mem_ideal_of_forall_eq_zero fun x hx => ?_)
  rw [Pi.sub_apply, Pi.one_apply, ZMod.eq_one_of_ne_zero (hg0 x ((hΩ x).1 hx)), sub_self]

/-- For `w ≥ 1` and `k, r k ≤ 2 N`, the factor `exp (-(r / 4) (k / (2 N))^w)` of Lemma 4.9 is at
least `1 / 2`. -/
private theorem half_le_exp_neg_mul_pow {N : ℝ} {k r w : ℕ} (hw : w ≠ 0) (hkN : k ≤ 2 * N)
    (hrk : r * k ≤ 2 * N) : 1 / 2 ≤ Real.exp (-(r / 4 * (k / (2 * N)) ^ w)) := by
  have hN : 0 ≤ 2 * N := (Nat.cast_nonneg k).trans hkN
  have hx : (r : ℝ) / 4 * (k / (2 * N)) ^ w ≤ 1 / 4 :=
    calc (r : ℝ) / 4 * (k / (2 * N)) ^ w ≤ r / 4 * (k / (2 * N)) := by
          gcongr
          exact pow_le_of_le_one (div_nonneg (Nat.cast_nonneg _) hN) (div_le_one_of_le₀ hkN hN) hw
      _ = r * k / (2 * N) / 4 := by ring
      _ ≤ 1 / 4 := by
          gcongr
          exact div_le_one_of_le₀ hrk hN
  linarith [Real.add_one_le_exp (-((r : ℝ) / 4 * (k / (2 * N)) ^ w))]

/-- **The rank on the `n`-division is at most the Hilbert function.** A pseudo-reduction operator
modulo the `n`-division ideal vanishes on the ideal, the kernel of the multiplication by the
indicator `χ` of the points; so its rank on the functions of degree at most `k` is at most `H(k)`,
by Lemma 4.8 for `χ` alone. -/
private theorem finrank_range_le_nDivisionHilbert {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {F : Set ((ι × κ → Bool) → ZMod 2)} {k B : ℕ}
    {R : lowDegree (ZMod 2) (ι × κ) B →ₗ[ZMod 2] W}
    (hR : IsPseudoReduction (nDivisionIdeal ι κ) F R) (hkB : k ≤ B) :
    finrank (ZMod 2) (LinearMap.range (R ∘ₗ Submodule.inclusion (lowDegree_mono hkB))) ≤
      nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k := by
  classical
  by_contra! hlt
  obtain ⟨f, hRf, hann⟩ := exists_annihilator_of_finrank_map_le
    (R ∘ₗ Submodule.inclusion (lowDegree_mono hkB)) {nDivisionIndicator ι κ}
    (c := nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k)
    (fun g hg => by rw [mem_singleton.1 hg]; exact (finrank_map_mulLeft_nDivisionIndicator k).le)
    (by rwa [card_singleton, one_mul])
  refine hRf (hR.map_axiom 0 (Set.mem_insert _ _) _ ?_)
  rw [sub_zero]
  exact nDivisionIndicator_mul_eq_zero_iff.1 (hann _ (mem_singleton_self _))

/-! ### Theorem 4.5 -/

/-- **Theorem 4.5** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], general form. On the
variables `ι × κ`, split into the `n = |ι|` parts `{i} × κ` of size `h = |κ|`, let the axioms `F`
have degree at most `d₀` modulo the `n`-division ideal, and let `R` be a pseudo-reduction operator
for `F` modulo it of degree `B ≥ 3 (k + max d₀ (r w))`, with `w ≤ k`. Then every semantic
`ΣΠΣΠ[w]` refutation `π` of `F` on the points of the division has
`rank (R_k) ≤ H(k) (1 - H(k - w) / (2 H(k)))^r S(π)`, where `H` is the Hilbert function of the
division (`Cslib.Logic.PL.PC.nDivisionHilbert`) and `S(π)` the number of distinct non-zero classes
of top product terms modulo the ideal. -/
theorem finrank_range_le_nDivisionHilbert_mul_ncard_topProductClasses {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] {F : Set ((ι × κ → Bool) → ZMod 2)}
    {d₀ w k r B t : ℕ}
    (hF : ∀ g ∈ F, ∃ g' ∈ lowDegree (ZMod 2) (ι × κ) d₀, g' - g ∈ nDivisionIdeal ι κ)
    (hwk : w ≤ k) (hB : 3 * (k + max d₀ (r * w)) ≤ B)
    {R : lowDegree (ZMod 2) (ι × κ) B →ₗ[ZMod 2] W}
    (hR : IsPseudoReduction (nDivisionIdeal ι κ) F R) {π : Fin t → SigmaPiSigmaPi (ι × κ)}
    (hw : ∀ j, ∀ T ∈ π j, ∀ p ∈ T, p ∈ lowDegree (ZMod 2) (ι × κ) w)
    (hπ : IsSemanticRefutation ((fun g => {x : nDivisionPoints ι κ | g x = 0}) '' F)
      fun j => {x : nDivisionPoints ι κ | (π j).eval x = 0}) :
    (finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) : ℝ) ≤
      nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k *
        (1 - nDivisionHilbert (Fintype.card ι) (Fintype.card κ) (k - w) /
          (2 * nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k)) ^ r *
        (topProductClasses (nDivisionIdeal ι κ) π).ncard := by
  classical
  set H := nDivisionHilbert (Fintype.card ι) (Fintype.card κ) k
  set H' := nDivisionHilbert (Fintype.card ι) (Fintype.card κ) (k - w)
  have hH'H : H' ≤ 2 * H := by
    have : H' ≤ H := sum_le_sum_of_subset (range_subset_range.2 (by omega))
    omega
  have hlam : (0 : ℝ) ≤ H * (1 - H' / (2 * H)) ^ r :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀
      (by exact_mod_cast hH'H) (by positivity))) _)
  refine finrank_range_le_mul_ncard_of_approx
    (fun x hx => forall_mem_nDivisionIdeal_eq_zero_iff.1 hx) hF hB hR hπ hlam fun j T hT => ?_
  obtain ⟨q, -, hqdeg, -, hq⟩ := exists_approximation (fun i : Fin T.length => T[i.val])
    (fun i => hw j T hT _ (by simp)) hwk r
  rw [Fin.prod_univ_getElem] at hq
  refine ⟨∏ l, (1 + q l), hqdeg, nDivisionIndicator ι κ * (T.eval + ∏ l, (1 + q l)), hq,
    fun f hf => nDivisionIndicator_mul_eq_zero_iff.1 ?_⟩
  rw [← mul_assoc]
  exact hf

/-- **Theorem 4.5** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. On `N = n h`
variables `ι × κ`, split into the `n = |ι|` parts `{i} × κ` of size `h = |κ|`, let the axioms `F`
have degree at most `d₀` modulo the `n`-division ideal, and let `R` be a pseudo-reduction operator
for `F` modulo it of degree `B ≥ 3 (k + max d₀ (r w))`. Then every semantic `ΣΠΣΠ[w]` refutation
`π` of `F` on the points of the division has
`rank (R_k) ≤ 2 C(n, k) h^k exp (-(r / 4) (k / (2 N))^w) S(π)`, where `S(π)` is the number of
distinct non-zero classes of top product terms modulo the ideal. The report takes
`B = 3 (k + max d₀ (r w)) ≤ n` and `w ≥ 1`. When `B ≥ d₀ + n` or `h = 0`, `F` is refuted in degree
`B` modulo the ideal and `R = 0`; otherwise `3 k < n`. For `2 w ≤ k` the bound comes from
Lemma 4.9. For `k < 2 w` the exponential factor is at least `1 / 2`, `R_k` has rank at most
`H(k) ≤ 2 C(n, k) h^k`, and `S(π) ≥ 2` unless `R = 0`. A refutation on the whole cube restricts to
the points of the division (`Cslib.Logic.PL.IsSemanticRefutation.preimage` with `Subtype.val`). -/
theorem finrank_range_le_exp_mul_ncard_topProductClasses {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {F : Set ((ι × κ → Bool) → ZMod 2)} {d₀ w k r B t : ℕ}
    (hF : ∀ g ∈ F, ∃ g' ∈ lowDegree (ZMod 2) (ι × κ) d₀, g' - g ∈ nDivisionIdeal ι κ)
    (hB : 3 * (k + max d₀ (r * w)) ≤ B) {R : lowDegree (ZMod 2) (ι × κ) B →ₗ[ZMod 2] W}
    (hR : IsPseudoReduction (nDivisionIdeal ι κ) F R) {π : Fin t → SigmaPiSigmaPi (ι × κ)}
    (hw : ∀ j, ∀ T ∈ π j, ∀ p ∈ T, p ∈ lowDegree (ZMod 2) (ι × κ) w)
    (hπ : IsSemanticRefutation ((fun g => {x : nDivisionPoints ι κ | g x = 0}) '' F)
      fun j => {x : nDivisionPoints ι κ | (π j).eval x = 0}) :
    (finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) : ℝ) ≤
      2 * (Fintype.card ι).choose k * Fintype.card κ ^ k *
        Real.exp (-(r / 4 * (k / (2 * (Fintype.card ι * Fintype.card κ))) ^ w)) *
        (topProductClasses (nDivisionIdeal ι κ) π).ncard := by
  classical
  have hΩ (x : ι × κ → Bool) : (∀ e ∈ nDivisionIdeal ι κ, e x = 0) ↔ x ∈ nDivisionPoints ι κ :=
    forall_mem_nDivisionIdeal_eq_zero_iff
  -- if `1` is derivable in degree at most `B`, then `R = 0`
  by_cases h1 : ∃ D ≤ B,
      (1 : (ι × κ → Bool) → ZMod 2) ∈ cubeDerivableModulo (nDivisionIdeal ι κ) F D
  · obtain ⟨D, hD, h1⟩ := h1
    rw [finrank_range_eq_zero_of_one_mem hR (by omega) hD h1, Nat.cast_zero]
    positivity
  push Not at h1
  -- point indicators of degree at most `D` refute `F` in degree `d₀ + D`
  have hind {D : ℕ} (hχ : ∀ x ∈ nDivisionPoints ι κ, ∃ χ ∈ lowDegree (ZMod 2) (ι × κ) D,
      χ x = 1 ∧ ∀ y ∈ nDivisionPoints ι κ, y ≠ x → χ y = 0) : B < d₀ + D := by
    by_contra! hD
    refine h1 _ hD (one_mem_cubeDerivableModulo_of_indicator hF (fun x hx => ?_) fun x hx => ?_)
    · by_contra! h
      exact hπ.not_exists_forall_mem ⟨⟨x, (hΩ x).1 hx⟩, by rintro _ ⟨g, hg, rfl⟩; exact h g hg⟩
    · obtain ⟨χ, hχ, hχx, hχy⟩ := hχ x ((hΩ x).1 hx)
      exact ⟨χ, hχ, hχx, fun y hy => hχy y ((hΩ y).1 hy)⟩
  have hnB : B < d₀ + Fintype.card ι := hind fun x hx => exists_mem_lowDegree_card_indicator hx
  have hκ : 0 < Fintype.card κ := Nat.pos_of_ne_zero fun hκ => by
    have := Fintype.card_eq_zero_iff.1 hκ
    have := hind (D := 0) fun x _ =>
      ⟨1, one_mem_lowDegree 0, rfl, fun y _ hyx => (hyx (Subsingleton.elim y x)).elim⟩
    omega
  by_cases hwk : 2 * w ≤ k
  · have hlam : (0 : ℝ) ≤ 2 * (Fintype.card ι).choose k * Fintype.card κ ^ k *
        Real.exp (-(r / 4 * (k / (2 * (Fintype.card ι * Fintype.card κ))) ^ w)) :=
      mul_nonneg (by positivity) (Real.exp_pos _).le
    refine finrank_range_le_mul_ncard_of_approx (fun x hx => (hΩ x).1 hx) hF hB hR hπ hlam
      fun j T hT => ?_
    obtain ⟨q, -, hqdeg, -, hq⟩ := exists_approximation_exp (fun i : Fin T.length => T[i.val])
      (fun i => hw j T hT _ (by simp)) hwk (by omega) hκ r
    rw [Fin.prod_univ_getElem] at hq
    refine ⟨∏ l, (1 + q l), hqdeg, nDivisionIndicator ι κ * (T.eval + ∏ l, (1 + q l)), hq,
      fun f hf => nDivisionIndicator_mul_eq_zero_iff.1 ?_⟩
    rw [← mul_assoc]
    exact hf
  -- for `k < 2 w`: `S(π) ≥ 2`, and the exponential factor is at least `1 / 2`
  have hS : 2 ≤ (topProductClasses (nDivisionIdeal ι κ) π).ncard := by
    by_contra! hS
    exact h1 0 (Nat.zero_le B) (one_mem_cubeDerivableModulo_of_ncard_topProductClasses_le_one hΩ
      (x₀ := fun _ => false) (by simp [nDivisionPoints]) hπ (by omega))
  have hrk : r * k ≤ 2 * (r * w) :=
    (Nat.mul_le_mul_left r (show k ≤ 2 * w by omega)).trans_eq (Nat.mul_left_comm _ _ _)
  have hnh := Nat.le_mul_of_pos_right (Fintype.card ι) hκ
  have hexp := half_le_exp_neg_mul_pow (N := Fintype.card ι * Fintype.card κ) (k := k) (r := r)
    (show w ≠ 0 by omega)
    (by exact_mod_cast (show k ≤ 2 * (Fintype.card ι * Fintype.card κ) by omega))
    (by exact_mod_cast (show r * k ≤ 2 * (Fintype.card ι * Fintype.card κ) by omega))
  calc (finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) : ℝ)
      ≤ (2 * ((Fintype.card ι).choose k * Fintype.card κ ^ k) : ℕ) := by
        exact_mod_cast (finrank_range_le_nDivisionHilbert hR (by omega)).trans
          (nDivisionHilbert_le_two_mul hκ (by omega))
    _ = 2 * (Fintype.card ι).choose k * Fintype.card κ ^ k * (1 / 2) * 2 := by push_cast; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) (by exact_mod_cast hS)
        (by norm_num) (by positivity)

/-! ### Corollary 4.6 -/

section NoBackground

variable (V) in
/-- The cube of `V × Unit` is the cube of `V`. -/
private def cubeUnitEquiv : (V × Unit → Bool) ≃ (V → Bool) where
  toFun y v := y (v, ())
  invFun x p := x p.1
  left_inv _ := rfl
  right_inv _ := rfl

variable (V) in
/-- Functions on the cube of `V`, read on the cube of `V × Unit`. -/
private abbrev unitLift : ((V → Bool) → ZMod 2) ≃ₗ[ZMod 2] ((V × Unit → Bool) → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (cubeUnitEquiv V)

private theorem lowDegree_unit (k : ℕ) :
    lowDegree (ZMod 2) (V × Unit) k =
      (lowDegree (ZMod 2) V k).map (unitLift V : _ →ₗ[ZMod 2] _) := by
  refine le_antisymm (fun u hu => ?_) (Submodule.map_le_iff_le_comap.2 fun u hu => ?_)
  · refine ⟨fun x => u ((cubeUnitEquiv V).symm x), ?_, rfl⟩
    exact comp_mem_lowDegree (φ := (cubeUnitEquiv V).symm) (fun p => bitVal_mem_lowDegree p.1) hu
  · exact comp_mem_lowDegree (φ := cubeUnitEquiv V) (fun i => bitVal_mem_lowDegree (i, ())) hu

private theorem finrank_map_mulLeft_unitLift (u : (V → Bool) → ZMod 2) (k : ℕ) :
    finrank (ZMod 2) ((lowDegree (ZMod 2) (V × Unit) k).map
        (LinearMap.mulLeft (ZMod 2) (unitLift V u))) =
      finrank (ZMod 2) ((lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) u)) := by
  have h : (LinearMap.mulLeft (ZMod 2) (unitLift V u)).comp (unitLift V : _ →ₗ[ZMod 2] _) =
      (unitLift V : _ →ₗ[ZMod 2] _).comp (LinearMap.mulLeft (ZMod 2) u) :=
    LinearMap.ext fun _ => rfl
  rw [lowDegree_unit, ← Submodule.map_comp, h, Submodule.map_comp, LinearEquiv.finrank_map_eq]

/-- **Lemma 4.9 without background**: the explicit approximation bound for parts of size `1`. -/
private theorem exists_approximation_exp_unit [Fintype V] {J : Type*} [Fintype J]
    (g : J → (V → Bool) → ZMod 2) {w k : ℕ} (hg : ∀ j, g j ∈ lowDegree (ZMod 2) V w)
    (hwk : 2 * w ≤ k) (hkn : 3 * k ≤ Fintype.card V) (r : ℕ) :
    ∃ a ∈ lowDegree (ZMod 2) V (r * w),
      (finrank (ZMod 2) ((lowDegree (ZMod 2) V k).map
          (LinearMap.mulLeft (ZMod 2) (∏ j, g j + a))) : ℝ) ≤
        2 * (Fintype.card V).choose k * Real.exp (-(r / 4 * (k / (2 * Fintype.card V)) ^ w)) := by
  classical
  obtain ⟨q, -, hqdeg, -, hq⟩ := exists_approximation_exp (ι := V) (κ := Unit)
    (fun j => unitLift V (g j)) (fun j => by rw [lowDegree_unit]; exact ⟨g j, hg j, rfl⟩)
    hwk hkn (by simp) r
  have hχ : nDivisionIndicator V Unit = 1 :=
    funext fun _ => nDivisionIndicator_of_mem fun _ _ _ _ _ => Subsingleton.elim _ _
  have hlift : unitLift V (∏ j, g j + (unitLift V).symm (∏ l, (1 + q l))) =
      ∏ j, unitLift V (g j) + ∏ l, (1 + q l) := by
    rw [map_add, LinearEquiv.apply_symm_apply]
    congr 1
    funext y
    simp [Finset.prod_apply]
  have hadeg : (unitLift V).symm (∏ l, (1 + q l)) ∈ lowDegree (ZMod 2) V (r * w) := by
    rw [lowDegree_unit] at hqdeg
    obtain ⟨u, hu, hu'⟩ := hqdeg
    rw [← hu', LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact hu
  refine ⟨(unitLift V).symm (∏ l, (1 + q l)), hadeg, ?_⟩
  rw [hχ, one_mul, ← hlift, finrank_map_mulLeft_unitLift] at hq
  simpa only [Fintype.card_unit, Nat.cast_one, one_pow, mul_one] using hq

end NoBackground

/-- **Corollary 4.6** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. Let the axioms `F`
on `n` variables have degree at most `d₀`, and let `R` be a pseudo-reduction operator for `F` of
degree `B ≥ 3 (k + max d₀ (r w))`. Then every semantic `ΣΠΣΠ[w]` refutation `π` of `F` has
`rank (R_k) ≤ 2 C(n, k) exp (-(r / 4) (k / (2 n))^w) S(π)`, where `S(π)` is the number of
distinct non-zero functions computed by top product terms. The report takes
`B = 3 (k + max d₀ (r w)) ≤ n` and `w ≥ 1`. When `B ≥ d₀ + n`, `F` is refuted in degree `B`
(`Cslib.Logic.PL.SemanticPC.one_mem_cubeDerivable_of_forall_exists_ne_zero`) and `R = 0`;
otherwise `3 k < n`. For `2 w ≤ k` the bound comes from Lemma 4.9. For `k < 2 w` the exponential
factor is at least `1 / 2`, `R_k` has rank at most `∑_{i ≤ k} C(n, i) ≤ 2 C(n, k)`, and `S(π) ≥ 2`
unless `R = 0`. -/
theorem finrank_range_le_exp_mul_ncard_topProductTerms [Fintype V]
    {F : Set ((V → Bool) → ZMod 2)} {d₀ w k r B t : ℕ}
    (hF : ∀ g ∈ F, g ∈ lowDegree (ZMod 2) V d₀) (hB : 3 * (k + max d₀ (r * w)) ≤ B)
    {R : lowDegree (ZMod 2) V B →ₗ[ZMod 2] W} (hR : IsPseudoReduction ⊥ F R)
    {π : Fin t → SigmaPiSigmaPi V} (hw : ∀ j, ∀ T ∈ π j, ∀ p ∈ T, p ∈ lowDegree (ZMod 2) V w)
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' F)
      fun j => {x | (π j).eval x = 0}) :
    (finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) : ℝ) ≤
      2 * (Fintype.card V).choose k * Real.exp (-(r / 4 * (k / (2 * Fintype.card V)) ^ w)) *
        (topProductTerms π).ncard := by
  classical
  -- if `1` is derivable in degree at most `B`, then `R = 0`
  by_cases h1 : ∃ D ≤ B, (1 : (V → Bool) → ZMod 2) ∈ cubeDerivable F D
  · obtain ⟨D, hD, h1⟩ := h1
    rw [finrank_range_eq_zero_of_one_mem hR (by omega) hD (by rwa [cubeDerivableModulo_bot]),
      Nat.cast_zero]
    positivity
  push Not at h1
  have hnB : B < d₀ + Fintype.card V := by
    by_contra! hnB
    exact h1 _ hnB (one_mem_cubeDerivable_of_forall_exists_ne_zero hF fun x => by
      by_contra! hx
      exact hπ.not_exists_forall_mem ⟨x, by rintro _ ⟨g, hg, rfl⟩; exact hx g hg⟩)
  have hπ' := hπ.preimage (Subtype.val : ↥(Set.univ : Set (V → Bool)) → V → Bool)
  rw [Set.image_image] at hπ'
  rw [← ncard_topProductClasses_bot]
  by_cases hwk : 2 * w ≤ k
  · refine finrank_range_le_mul_ncard_of_approx (fun x _ => Set.mem_univ x)
      (fun g hg => ⟨g, hF g hg, Ideal.mem_bot.2 (sub_self g)⟩) hB hR hπ'
      (mul_nonneg (by positivity) (Real.exp_pos _).le) fun j T hT => ?_
    obtain ⟨a, ha, hfin⟩ := exists_approximation_exp_unit (fun i : Fin T.length => T[i.val])
      (fun i => hw j T hT _ (by simp)) hwk (by omega) r
    rw [Fin.prod_univ_getElem] at hfin
    exact ⟨a, ha, T.eval + a, hfin, fun f hf => by rw [hf]; exact zero_mem _⟩
  -- for `k < 2 w`: `S(π) ≥ 2`, and the exponential factor is at least `1 / 2`
  have hS : 2 ≤ (topProductClasses ⊥ π).ncard := by
    by_contra! hS
    refine h1 0 (Nat.zero_le B) ?_
    rw [← cubeDerivableModulo_bot]
    exact one_mem_cubeDerivableModulo_of_ncard_topProductClasses_le_one
      (fun x => ⟨fun _ => Set.mem_univ x, fun _ e he => by rw [Ideal.mem_bot.1 he]; rfl⟩)
      (Set.mem_univ fun _ => false) hπ' (by omega)
  have hrk : r * k ≤ 2 * (r * w) :=
    (Nat.mul_le_mul_left r (show k ≤ 2 * w by omega)).trans_eq (Nat.mul_left_comm _ _ _)
  have hexp := half_le_exp_neg_mul_pow (N := Fintype.card V) (k := k) (r := r)
    (show w ≠ 0 by omega) (by exact_mod_cast (show k ≤ 2 * Fintype.card V by omega))
    (by exact_mod_cast (show r * k ≤ 2 * Fintype.card V by omega))
  calc (finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) : ℝ)
      ≤ (2 * (Fintype.card V).choose k : ℕ) := by
        refine Nat.cast_le.2 ((LinearMap.finrank_range_le _).trans ?_)
        rw [finrank_lowDegree, card_filter_card_le_eq_sum_choose]
        exact sum_range_choose_le_two_mul_choose (by omega)
    _ = 2 * (Fintype.card V).choose k * (1 / 2) * 2 := by push_cast; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) (by exact_mod_cast hS)
        (by norm_num) (by positivity)

end Cslib.Logic.PL.SemanticPC
