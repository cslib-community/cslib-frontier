/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BooleanQuotient
public import CslibFrontier.Logics.Propositional.SemanticDerivation

/-!
# Semantic polynomial calculus over `ZMod 2`

A line of **semantic polynomial calculus** is a function on the cube, and a line follows from two
earlier ones whenever it vanishes wherever both of them do (Section 2.2 of the ECCC preprint
TR26-316 [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]). Over `ZMod 2` a line is determined
by the set where it vanishes (`Cslib.Logic.PL.SemanticPC.injective_setOf_eq_zero`), so refutations
here are semantic refutations (`Cslib.Logic.PL.IsSemanticRefutation`) from the zero sets of the
axioms whose lines are zero sets of functions of degree at most `d`
(`Cslib.Logic.PL.SemanticPC.RefutableInDegree`). Equal premises cover inferences from one line, and
a derivation may also use the zero function. The empty set is the zero set of the constant `1`
only.

On the cube, semantic polynomial calculus of degree `d` is simulated by polynomial calculus of
degree `3 d`. This is Lemma 2.1 of the report: if `g` vanishes wherever `f₁` and `f₂` do, then
`g = g (1 + f₂) f₁ + g f₂` (`Cslib.Logic.PL.SemanticPC.exists_eq_mul_add_mul`), so `g` is
derivable from `f₁` and `f₂` in degree `3 d`
(`Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_semantic`). Applying this to every inference
shows that every line of a semantic derivation with lines of degree at most `d` is derivable in
degree `3 d` (`Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_isSemanticDerivation`). So a semantic
refutation gives a polynomial calculus refutation of degree `3 d` on the cube
(`Cslib.Logic.PL.SemanticPC.RefutableInDegree.one_mem_cubeDerivable`). With finitely many variables
it also gives a formal refutation from polynomials with the Boolean axioms, of degree at most
`e + 1`, for every `e ≥ 3 d` such that those polynomials have total degree at most `e + 1`
(`Cslib.Logic.PL.SemanticPC.RefutableInDegree.pc_refutableInDegree`).

Modulo an ideal `I`, the same holds on the common zeros of `I`, which is Lemma 4.10 of the report:
there, `g - (g (1 + f₂) f₁ + g f₂)` vanishes at every common zero of `I`, so lies in `I`
(`Cslib.Logic.PL.SemanticPC.mem_ideal_of_forall_eq_zero`), and `g` is derivable modulo `I` in
degree `3 d` (`Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_semantic`,
`Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_isSemanticDerivation`).

## Main definitions

* `Cslib.Logic.PL.SemanticPC.RefutableInDegree`: semantic refutations of bounded degree.

## Main results

* `Cslib.Logic.PL.SemanticPC.exists_eq_mul_add_mul`,
  `Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_semantic`: one semantic inference in polynomial
  calculus.
* `Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_isSemanticDerivation`: the simulation of
  derivations.
* `Cslib.Logic.PL.SemanticPC.RefutableInDegree.one_mem_cubeDerivable`,
  `Cslib.Logic.PL.SemanticPC.RefutableInDegree.pc_refutableInDegree`: the simulation of
  refutations.
* `Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_semantic`,
  `Cslib.Logic.PL.SemanticPC.mem_cubeDerivableModulo_of_isSemanticDerivation`: the simulation
  modulo an ideal, Lemma 4.10.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open MvPolynomial Cslib.BitString Cslib.Logic.PL.Algebraic Cslib.Logic.PL.PC

variable {V : Type*} {F : Set ((V → Bool) → ZMod 2)} {f₁ f₂ g : (V → Bool) → ZMod 2} {d : ℕ}

/-- Over `ZMod 2` a function is determined by the set where it vanishes. -/
theorem injective_setOf_eq_zero {α : Type*} :
    Function.Injective fun f : α → ZMod 2 => {x | f x = 0} := by
  have key : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  exact fun f g h => funext fun x => key _ _ (Set.ext_iff.1 h x)

/-- The functions `F` have a **semantic polynomial calculus refutation of degree at most `d`**: a
semantic refutation from the zero sets of the functions in `F` whose lines are the zero sets of
functions of degree at most `d`. -/
@[expose] def RefutableInDegree (F : Set ((V → Bool) → ZMod 2)) (d : ℕ) : Prop :=
  ∃ (k : ℕ) (L : Fin k → (V → Bool) → ZMod 2), (∀ j, L j ∈ lowDegree (ZMod 2) V d) ∧
    IsSemanticRefutation ((fun f => {x | f x = 0}) '' F) fun j => {x | L j x = 0}

/-- If `g` vanishes wherever `f₁` and `f₂` do, and `f₂` and `g` have degree at most `d`, then
`g = h₁ f₁ + h₂ f₂` with `h₁` and `h₂` of degree at most `2 d`: one may take `h₁ = g (1 + f₂)` and
`h₂ = g`. -/
theorem exists_eq_mul_add_mul (hf₂ : f₂ ∈ lowDegree (ZMod 2) V d)
    (hg : g ∈ lowDegree (ZMod 2) V d) (h : ∀ x, f₁ x = 0 → f₂ x = 0 → g x = 0) :
    ∃ h₁ ∈ lowDegree (ZMod 2) V (2 * d), ∃ h₂ ∈ lowDegree (ZMod 2) V (2 * d),
      g = h₁ * f₁ + h₂ * f₂ := by
  have key : ∀ a b c : ZMod 2, (a = 0 → b = 0 → c = 0) → c = c * (1 + b) * a + c * b := by decide
  refine ⟨g * (1 + f₂), ?_, g, lowDegree_mono (by omega) hg, funext fun x => key _ _ _ (h x)⟩
  rw [Nat.two_mul]
  exact mul_mem_lowDegree hg (add_mem (one_mem_lowDegree d) hf₂)

/-- **One semantic inference in polynomial calculus.** Let `f₁`, `f₂` and `g` have degree at most
`d`, and let `g` vanish wherever `f₁` and `f₂` do. If `f₁` and `f₂` are derivable in degree `3 d`
on the cube, so is `g`. -/
theorem mem_cubeDerivable_of_semantic (h₁ : f₁ ∈ cubeDerivable F (3 * d))
    (hf₁ : f₁ ∈ lowDegree (ZMod 2) V d) (h₂ : f₂ ∈ cubeDerivable F (3 * d))
    (hf₂ : f₂ ∈ lowDegree (ZMod 2) V d) (hg : g ∈ lowDegree (ZMod 2) V d)
    (h : ∀ x, f₁ x = 0 → f₂ x = 0 → g x = 0) : g ∈ cubeDerivable F (3 * d) := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_eq_mul_add_mul hf₂ hg h
  rw [hab]
  exact add_mem (mul_mem_cubeDerivable h₁ hf₁ ha (by omega))
    (mul_mem_cubeDerivable h₂ hf₂ hb (by omega))

/-- **Polynomial calculus simulates semantic derivations**: every line of a semantic derivation
with lines of degree at most `d` is derivable, on the cube, in degree `3 d`. -/
theorem mem_cubeDerivable_of_isSemanticDerivation {k : ℕ} {L : Fin k → (V → Bool) → ZMod 2}
    (hL : ∀ j, L j ∈ lowDegree (ZMod 2) V d)
    (hder : IsSemanticDerivation ((fun f => {x | f x = 0}) '' F) fun j => {x | L j x = 0})
    (j : Fin k) : L j ∈ cubeDerivable F (3 * d) := by
  induction j using WellFoundedLT.induction with | _ j ih => ?_
  rcases hder j with ⟨f, hf, hfL⟩ | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
  · obtain rfl := injective_setOf_eq_zero hfL
    exact mem_cubeDerivable_of_mem hf (lowDegree_mono (by omega) (hL j))
  · have : L j = 0 := injective_setOf_eq_zero (huniv.trans (by simp))
    rw [this]
    exact zero_mem _
  · exact mem_cubeDerivable_of_semantic (ih i₁ h₁) (hL i₁) (ih i₂ h₂) (hL i₂) (hL j)
      fun x hx₁ hx₂ => hsub ⟨hx₁, hx₂⟩

/-- **Polynomial calculus simulates semantic refutations**: a semantic refutation of degree at most
`d` gives a polynomial calculus refutation, on the cube, of degree at most `3 d`. -/
theorem RefutableInDegree.one_mem_cubeDerivable (h : RefutableInDegree F d) :
    (1 : (V → Bool) → ZMod 2) ∈ cubeDerivable F (3 * d) := by
  obtain ⟨k, L, hL, hder, j₀, hj₀⟩ := h
  -- the line without zeros is the constant `1`
  have : L j₀ = 1 := funext fun x => by
    have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact h01 _ (Set.eq_empty_iff_forall_notMem.1 hj₀ x)
  exact this ▸ mem_cubeDerivable_of_isSemanticDerivation hL hder j₀

/-- A semantic refutation of degree at most `d` of the functions of inputs `G` gives a formal
polynomial calculus refutation of `G` with the Boolean axioms of degree at most `e + 1`, for every
`e ≥ 3 d` such that the inputs in `G` have degree at most `e + 1`. -/
theorem RefutableInDegree.pc_refutableInDegree [Fintype V] {G : List (MvPolynomial V (ZMod 2))}
    {e : ℕ} (h : RefutableInDegree (evalCubeHom V (ZMod 2) '' {g | g ∈ G}) d) (he : 3 * d ≤ e)
    (hG : ∀ g ∈ G, g.totalDegree ≤ e + 1) :
    PC.RefutableInDegree (G ++ boolAxioms V (ZMod 2)) (e + 1) := by
  have : Nontrivial (ZMod 2) := ⟨0, 1, by decide⟩
  exact PC.RefutableInDegree.of_one_mem_cubeDerivable hG
    (cubeDerivable_mono subset_rfl he h.one_mem_cubeDerivable)

/-! ### Modulo an ideal -/

/-- **An ideal of functions on a finite cube is determined by its common zeros**: a function that
vanishes at every common zero of `I` lies in `I`. The indicator of a point where some `e ∈ I` does
not vanish is a multiple of `e`. -/
theorem mem_ideal_of_forall_eq_zero [Finite V] {I : Ideal ((V → Bool) → ZMod 2)}
    {f : (V → Bool) → ZMod 2} (hf : ∀ x, (∀ e ∈ I, e x = 0) → f x = 0) : f ∈ I := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [← Finset.univ_sum_single f]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : ∀ e ∈ I, e x = 0
  · rw [hf x hx, Pi.single_zero]
    exact I.zero_mem
  obtain ⟨e, he, hex⟩ : ∃ e ∈ I, e x ≠ 0 := by simpa using hx
  have heq : Pi.single x (f x) = Pi.single x (f x) * e := by
    funext y
    rcases eq_or_ne y x with rfl | hy
    · simp [h01 _ hex]
    · simp [hy]
  rw [heq]
  exact I.mul_mem_left _ he

/-- **One semantic inference modulo an ideal**, Lemma 4.10 of
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. Let `f₁`, `f₂` and `g` have degree at most `d`,
and let `g` vanish at every common zero of `I` where `f₁` and `f₂` do. If `f₁` and `f₂` are
derivable modulo `I` in degree `3 d`, so is `g`: modulo `I`, `g = g (1 + f₂) f₁ + g f₂`. -/
theorem mem_cubeDerivableModulo_of_semantic [Finite V] {I : Ideal ((V → Bool) → ZMod 2)}
    (h₁ : f₁ ∈ cubeDerivableModulo I F (3 * d)) (hf₁ : f₁ ∈ lowDegree (ZMod 2) V d)
    (h₂ : f₂ ∈ cubeDerivableModulo I F (3 * d)) (hf₂ : f₂ ∈ lowDegree (ZMod 2) V d)
    (hg : g ∈ lowDegree (ZMod 2) V d)
    (h : ∀ x, (∀ e ∈ I, e x = 0) → f₁ x = 0 → f₂ x = 0 → g x = 0) :
    g ∈ cubeDerivableModulo I F (3 * d) := by
  have key : ∀ a b c : ZMod 2, (a = 0 → b = 0 → c = 0) → c - (c * (1 + b) * a + c * b) = 0 := by
    decide
  exact mem_cubeDerivableModulo_of_sub_mem_of_mem
    (add_mem (mul_mem_cubeDerivableModulo h₁ hf₁
        (mul_mem_lowDegree hg (add_mem (one_mem_lowDegree d) hf₂)) (by omega))
      (mul_mem_cubeDerivableModulo h₂ hf₂ hg (by omega)))
    (lowDegree_mono (by omega) hg)
    (mem_ideal_of_forall_eq_zero fun x hx => by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.one_apply]
      exact key _ _ _ (h x hx))

/-- **Polynomial calculus modulo an ideal simulates semantic derivations on its common zeros**,
Lemma 4.10 of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: every line of a semantic
derivation with lines of degree at most `d` is derivable modulo `I` in degree `3 d`. A line is read
through the set of common zeros of `I` where it vanishes, so an initial line is an axiom up to
congruence modulo `I`. -/
theorem mem_cubeDerivableModulo_of_isSemanticDerivation [Finite V]
    {I : Ideal ((V → Bool) → ZMod 2)} {k : ℕ} {L : Fin k → (V → Bool) → ZMod 2}
    (hL : ∀ j, L j ∈ lowDegree (ZMod 2) V d)
    (hder : IsSemanticDerivation ((fun f => {x | (∀ e ∈ I, e x = 0) → f x = 0}) '' F)
      fun j => {x | (∀ e ∈ I, e x = 0) → L j x = 0})
    (j : Fin k) : L j ∈ cubeDerivableModulo I F (3 * d) := by
  have key : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → b - a = 0 := by decide
  induction j using WellFoundedLT.induction with | _ j ih => ?_
  rcases hder j with ⟨f, hf, hfL⟩ | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
  · refine mem_cubeDerivableModulo_of_sub_mem (Set.mem_insert_of_mem 0 hf)
      (lowDegree_mono (by omega) (hL j)) (mem_ideal_of_forall_eq_zero fun x hx => ?_)
    have hx' := Set.ext_iff.1 hfL x
    rw [Pi.sub_apply]
    exact key _ _ ⟨fun h => hx'.1 (fun _ => h) hx, fun h => hx'.2 (fun _ => h) hx⟩
  · refine mem_cubeDerivableModulo_of_sub_mem (Set.mem_insert 0 F)
      (lowDegree_mono (by omega) (hL j)) (mem_ideal_of_forall_eq_zero fun x hx => ?_)
    have hx' : (∀ e ∈ I, e x = 0) → L j x = 0 := Set.eq_univ_iff_forall.1 huniv x
    simpa using hx' hx
  · exact mem_cubeDerivableModulo_of_semantic (ih i₁ h₁) (hL i₁) (ih i₂ h₂) (hL i₂) (hL j)
      fun x hx hx₁ hx₂ => hsub ⟨fun _ => hx₁, fun _ => hx₂⟩ hx

end Cslib.Logic.PL.SemanticPC
