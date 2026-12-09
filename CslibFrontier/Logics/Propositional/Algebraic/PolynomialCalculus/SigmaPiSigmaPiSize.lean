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
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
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
division has
`rank (R_k) ≤ 2 C(n, k) h^k exp (-(r / 4) (k / (2 N))^w) S(π)`, for `2 w ≤ k` and `3 k ≤ n`. Here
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
`Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_semantic`), so `R f = 0`.

The report assumes `B = 3 (k + max d₀ (r w)) ≤ n` and `w ≥ 1`; only `3 k ≤ n` is used. The
general form, with the Hilbert function `H` of the division in place of the explicit bound, needs
only `w ≤ k`.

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

namespace Cslib.Logic.PL

/-- **Semantic refutations pull back**: the preimages under any map of the lines of a semantic
refutation form a semantic refutation of the preimages of the initial sets. Restricting a
refutation to a set of points is the preimage under its inclusion. -/
theorem IsSemanticRefutation.preimage {X Y : Type*} {k : ℕ} {init : Set (Set Y)}
    {D : Fin k → Set Y} (h : IsSemanticRefutation init D) (φ : X → Y) :
    IsSemanticRefutation (Set.preimage φ '' init) fun j => φ ⁻¹' D j := by
  refine ⟨fun j => ?_, ?_⟩
  · rcases h.1 j with hj | hj | ⟨i₁, i₂, h₁, h₂, hsub⟩
    · exact Or.inl ⟨D j, hj, rfl⟩
    · exact Or.inr (Or.inl (by simp [hj]))
    · exact Or.inr (Or.inr ⟨i₁, i₂, h₁, h₂, by
        rw [← Set.preimage_inter]
        exact Set.preimage_mono hsub⟩)
  · obtain ⟨j, hj⟩ := h.2
    exact ⟨j, by simp [hj]⟩

end Cslib.Logic.PL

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
the size `S(π)` of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 2.1. -/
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

private theorem zmod_two_eq_of_iff {a b : ZMod 2} (h : a = 0 ↔ b = 0) : a = b := by
  revert a b
  decide

/-- **Lemma 4.10 along a refutation multiplied by `f`.** Let `f` have degree at most `k`, and let
every line `P j` of a semantic refutation of `F` on a set `Ω` of points containing the common zeros
of `I`, multiplied by `f`, be congruent modulo `I` to a function `Q j` of degree at most `k + d`.
Then polynomial calculus modulo `I` derives `f` from `F` in degree `3 (k + max d₀ d)`. -/
private theorem mem_cubeDerivableModulo_of_mul_lines [Finite V]
    {I : Ideal ((V → Bool) → ZMod 2)} {Ω : Set (V → Bool)}
    (hΩ : ∀ x, (∀ e ∈ I, e x = 0) → x ∈ Ω) {F : Set ((V → Bool) → ZMod 2)} {d₀ d k t : ℕ}
    (hF : ∀ g ∈ F, ∃ g' ∈ lowDegree (ZMod 2) V d₀, g' - g ∈ I) {f : (V → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) V k) {P Q : Fin t → (V → Bool) → ZMod 2}
    (hQ : ∀ j, Q j ∈ lowDegree (ZMod 2) V (k + d) ∧ f * P j - Q j ∈ I)
    (hπ : IsSemanticRefutation ((fun g => {x : Ω | g x = 0}) '' F)
      fun j => {x : Ω | P j x = 0}) :
    f ∈ cubeDerivableModulo I F (3 * (k + max d₀ d)) := by
  have hDQ (j : Fin t) : Q j ∈ lowDegree (ZMod 2) V (k + max d₀ d) :=
    lowDegree_mono (by omega) (hQ j).1
  have hval (x : V → Bool) (hx : ∀ e ∈ I, e x = 0) (j : Fin t) : Q j x = f x * P j x := by
    have h := hx _ (hQ j).2
    rw [Pi.sub_apply, Pi.mul_apply, sub_eq_zero] at h
    exact h.symm
  -- every line, multiplied by `f`, is derivable modulo `I`
  have hder (j : Fin t) : Q j ∈ cubeDerivableModulo I F (3 * (k + max d₀ d)) := by
    induction j using WellFoundedLT.induction with | _ j ih => ?_
    rcases hπ.1 j with ⟨g, hg, hgP⟩ | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
    · obtain ⟨g', hg', hgg'⟩ := hF g hg
      have hPg : P j - g' ∈ I := by
        refine mem_ideal_of_forall_eq_zero fun x hx => ?_
        have hiff := Set.ext_iff.1 hgP ⟨x, hΩ x hx⟩
        change (g x = 0 ↔ P j x = 0) at hiff
        have hgx := hx _ hgg'
        rw [Pi.sub_apply, sub_eq_zero] at hgx
        rw [Pi.sub_apply, zmod_two_eq_of_iff hiff.symm, hgx, sub_self]
      have hg'der : g' ∈ cubeDerivableModulo I F (3 * (k + max d₀ d)) :=
        mem_cubeDerivableModulo_of_sub_mem (Set.mem_insert_of_mem 0 hg)
          (lowDegree_mono (by omega) hg') hgg'
      refine mem_cubeDerivableModulo_of_sub_mem_of_mem
        (mul_mem_cubeDerivableModulo hg'der hg' hf (by omega))
        (lowDegree_mono (by omega) (hQ j).1) ?_
      have heq : Q j - f * g' = -(f * P j - Q j) + f * (P j - g') := by ring
      rw [heq]
      exact I.add_mem (I.neg_mem (hQ j).2) (I.mul_mem_left f hPg)
    · have hP : P j ∈ I := mem_ideal_of_forall_eq_zero fun x hx =>
        (Set.eq_univ_iff_forall.1 huniv) ⟨x, hΩ x hx⟩
      refine mem_cubeDerivableModulo_of_sub_mem (Set.mem_insert 0 F)
        (lowDegree_mono (by omega) (hQ j).1) ?_
      have heq : Q j - 0 = f * P j - (f * P j - Q j) := by ring
      rw [heq]
      exact I.sub_mem (I.mul_mem_left f hP) (hQ j).2
    · refine mem_cubeDerivableModulo_of_semantic (ih i₁ h₁) (hDQ i₁) (ih i₂ h₂) (hDQ i₂) (hDQ j)
        fun x hx hx₁ hx₂ => ?_
      rw [hval x hx] at hx₁ hx₂ ⊢
      rcases eq_or_ne (f x) 0 with h0 | h0
      · rw [h0, zero_mul]
      have hmem : (⟨x, hΩ x hx⟩ : Ω) ∈ {y : Ω | P j y = 0} :=
        hsub ⟨(mul_eq_zero.1 hx₁).resolve_left h0, (mul_eq_zero.1 hx₂).resolve_left h0⟩
      have hPj : P j x = 0 := hmem
      rw [hPj, mul_zero]
  -- the last line is `1` on the points, so `f` is congruent to its multiple by `f`
  obtain ⟨j₀, hj₀⟩ := hπ.2
  have hP1 : P j₀ - 1 ∈ I := mem_ideal_of_forall_eq_zero fun x hx => by
    have hne : P j₀ x ≠ 0 := fun h => Set.eq_empty_iff_forall_notMem.1 hj₀ ⟨x, hΩ x hx⟩ h
    rw [Pi.sub_apply, Pi.one_apply, ZMod.eq_one_of_ne_zero hne, sub_self]
  refine mem_cubeDerivableModulo_of_sub_mem_of_mem (hder j₀) (lowDegree_mono (by omega) hf) ?_
  have heq : f - Q j₀ = (f * P j₀ - Q j₀) - f * (P j₀ - 1) := by ring
  rw [heq]
  exact I.sub_mem (hQ j₀).2 (I.mul_mem_left f hP1)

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
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : PiSigmaPi V → (V → Bool) → ZMod 2, ∀ T, ρ T =
      if T.eval ∈ I then 0 else -(f' * ac (Ideal.Quotient.mk I T.eval)) := ⟨_, fun _ => rfl⟩
  have hρ (j : Fin t) (T : PiSigmaPi V) (hT : T ∈ π j) :
      ρ T ∈ lowDegree (ZMod 2) V (k + d) ∧ f' * T.eval - ρ T ∈ I := by
    by_cases h0 : T.eval ∈ I
    · simp only [hρdef T, h0, ↓reduceIte, sub_zero]
      exact ⟨zero_mem _, I.mul_mem_left f' h0⟩
    simp only [hρdef T, h0, ↓reduceIte]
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
      have heq : f' * (T.eval + SigmaPiSigmaPi.eval g) - (ρ T + (g.map ρ).sum) =
          (f' * T.eval - ρ T) + (f' * SigmaPiSigmaPi.eval g - (g.map ρ).sum) := by ring
      rw [heq]
      exact add_mem h2 h4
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
variables `ι × κ`, split into the `n = |ι|` parts `{i} × κ` of size `h = |κ| ≥ 1`, let the axioms
`F` have degree at most `d₀` modulo the `n`-division ideal, and let `R` be a pseudo-reduction
operator for `F` modulo it of degree `B ≥ 3 (k + max d₀ (r w))`, with `2 w ≤ k` and `3 k ≤ n`. Then
every semantic `ΣΠΣΠ[w]` refutation `π` of `F` on the points of the division has
`rank (R_k) ≤ 2 C(n, k) h^k exp (-(r / 4) (k / (2 N))^w) S(π)`, where `S(π)` is the number of
distinct non-zero classes of top product terms modulo the ideal. The report takes
`B = 3 (k + max d₀ (r w)) ≤ n` and `w ≥ 1`. A refutation on the whole cube restricts to the points
of the division (`Cslib.Logic.PL.IsSemanticRefutation.preimage`). -/
theorem finrank_range_le_exp_mul_ncard_topProductClasses {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {F : Set ((ι × κ → Bool) → ZMod 2)} {d₀ w k r B t : ℕ}
    (hF : ∀ g ∈ F, ∃ g' ∈ lowDegree (ZMod 2) (ι × κ) d₀, g' - g ∈ nDivisionIdeal ι κ)
    (hwk : 2 * w ≤ k) (hkn : 3 * k ≤ Fintype.card ι) (hκ : 0 < Fintype.card κ)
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
  have hlam : (0 : ℝ) ≤ 2 * (Fintype.card ι).choose k * Fintype.card κ ^ k *
      Real.exp (-(r / 4 * (k / (2 * (Fintype.card ι * Fintype.card κ))) ^ w)) :=
    mul_nonneg (by positivity) (Real.exp_pos _).le
  refine finrank_range_le_mul_ncard_of_approx
    (fun x hx => forall_mem_nDivisionIdeal_eq_zero_iff.1 hx) hF hB hR hπ hlam fun j T hT => ?_
  obtain ⟨q, -, hqdeg, -, hq⟩ := exists_approximation_exp (fun i : Fin T.length => T[i.val])
    (fun i => hw j T hT _ (by simp)) hwk hkn hκ r
  rw [Fin.prod_univ_getElem] at hq
  refine ⟨∏ l, (1 + q l), hqdeg, nDivisionIndicator ι κ * (T.eval + ∏ l, (1 + q l)), hq,
    fun f hf => nDivisionIndicator_mul_eq_zero_iff.1 ?_⟩
  rw [← mul_assoc]
  exact hf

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
degree `B ≥ 3 (k + max d₀ (r w))`, with `2 w ≤ k` and `3 k ≤ n`. Then every semantic `ΣΠΣΠ[w]`
refutation `π` of `F` has `rank (R_k) ≤ 2 C(n, k) exp (-(r / 4) (k / (2 n))^w) S(π)`, where `S(π)`
is the number of distinct non-zero functions computed by top product terms. The report takes
`B = 3 (k + max d₀ (r w)) ≤ n` and `w ≥ 1`. -/
theorem finrank_range_le_exp_mul_ncard_topProductTerms [Fintype V]
    {F : Set ((V → Bool) → ZMod 2)} {d₀ w k r B t : ℕ}
    (hF : ∀ g ∈ F, g ∈ lowDegree (ZMod 2) V d₀) (hwk : 2 * w ≤ k)
    (hkn : 3 * k ≤ Fintype.card V) (hB : 3 * (k + max d₀ (r * w)) ≤ B)
    {R : lowDegree (ZMod 2) V B →ₗ[ZMod 2] W} (hR : IsPseudoReduction ⊥ F R)
    {π : Fin t → SigmaPiSigmaPi V} (hw : ∀ j, ∀ T ∈ π j, ∀ p ∈ T, p ∈ lowDegree (ZMod 2) V w)
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' F)
      fun j => {x | (π j).eval x = 0}) :
    (finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) : ℝ) ≤
      2 * (Fintype.card V).choose k * Real.exp (-(r / 4 * (k / (2 * Fintype.card V)) ^ w)) *
        (topProductTerms π).ncard := by
  classical
  have hπ' := hπ.preimage (Subtype.val : ↥(Set.univ : Set (V → Bool)) → V → Bool)
  rw [Set.image_image] at hπ'
  rw [← ncard_topProductClasses_bot]
  refine finrank_range_le_mul_ncard_of_approx (fun x _ => Set.mem_univ x)
    (fun g hg => ⟨g, hF g hg, by rw [sub_self]; exact zero_mem _⟩) hB hR hπ'
    (mul_nonneg (by positivity) (Real.exp_pos _).le) fun j T hT => ?_
  obtain ⟨a, ha, hfin⟩ := exists_approximation_exp_unit (fun i : Fin T.length => T[i.val])
    (fun i => hw j T hT _ (by simp)) hwk hkn r
  rw [Fin.prod_univ_getElem] at hfin
  exact ⟨a, ha, T.eval + a, hfin, fun f hf => by rw [hf]; exact zero_mem _⟩

end Cslib.Logic.PL.SemanticPC
