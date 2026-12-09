/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PseudoReduction
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigma
public import CslibFrontier.Logics.Propositional.SemanticDerivation
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Semantic
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaRestriction
import Mathlib.Algebra.Field.ZMod

/-!
# Size of semantic `ΣΠΣ` refutations from the rank of a pseudo-reduction operator

Theorem 4.4 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (not peer reviewed). Let the axioms `F` be
functions of degree at most `d₀` on a cube of `n` variables over `𝔽₂`, and let `R` be a
pseudo-reduction operator for `F` of degree `B ≥ 3 (k + max d₀ r)`. Then a semantic `ΣΠΣ`
polynomial calculus refutation of `F` has at least `rank (R_k) / (2 C(n - r, k))` distinct non-zero
product terms, where `R_k` is the restriction of `R` to the functions of degree at most `k`. So a
pseudo-reduction operator of large rank gives a size lower bound, where a non-zero one only gives a
degree lower bound
(`Cslib.Logic.PL.PC.IsPseudoReduction.one_notMem_cubeDerivableModulo`).

A line of a refutation is a `ΣΠΣ` circuit, read through the set where it vanishes
(`Cslib.Logic.PL.IsSemanticRefutation`). The size counts the distinct non-zero functions computed
by the product terms of the lines (`Cslib.Logic.PL.SemanticPC.productTerms`), so two product terms
computing one function count once.

The proof is the report's. Some function `f` of degree at most `k` with `R f ≠ 0` annihilates every
product term of rank at least `r` (Lemma 4.7,
`Cslib.Logic.PL.SemanticPC.exists_annihilator_of_le_rank`). Multiplied by `f`, every line has
degree at most `k + r`, and polynomial calculus derives `f` from `F` in degree
`3 (k + max d₀ r)`, so `R f = 0`.

The bound is first proved with the number of sets of at most `k` of `n - r` coordinates in place
of `2 C(n - r, k)`
(`Cslib.Logic.PL.SemanticPC.finrank_range_le_ncard_productTerms_mul`). The report's bound is
`Cslib.Logic.PL.SemanticPC.finrank_range_le_two_mul_choose_mul_ncard_productTerms`. The report
assumes `B = 3 (k + max d₀ r) ≤ n`; neither the equality nor `B ≤ n` is needed, since for
`n - r < 3 k` the axioms have a refutation of degree `B`, so `R = 0`.

## Main definitions

* `Cslib.Logic.PL.SemanticPC.productTerms`: the functions counted by the size of a refutation.

## Main results

* `Cslib.Logic.PL.SemanticPC.finrank_range_le_ncard_productTerms_mul`,
  `Cslib.Logic.PL.SemanticPC.finrank_range_le_two_mul_choose_mul_ncard_productTerms`:
  Theorem 4.4.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  Theorem 4.4.
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Module Cslib.BitString Cslib.Logic.PL.PC

variable {V W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- The distinct non-zero functions computed by the product terms of a family `π` of `ΣΠΣ`
circuits. For the lines of a refutation this is the set `T(π)` of
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 2.1, whose cardinality is the size
`S(π)`. -/
@[expose] def productTerms {ι : Type*} (π : ι → SigmaPiSigma V) : Set ((V → Bool) → ZMod 2) :=
  {g | g ≠ 0 ∧ ∃ i, ∃ T ∈ π i, T.eval = g}

/-- A finite family of circuits has finitely many product terms. -/
theorem finite_productTerms {ι : Type*} [Finite ι] (π : ι → SigmaPiSigma V) :
    (productTerms π).Finite := by
  have h : (⋃ i, {T | T ∈ π i}).Finite := Set.finite_iUnion fun i => (π i).finite_toSet
  refine (h.image PiSigma.eval).subset fun g hg => ?_
  obtain ⟨-, i, T, hT, rfl⟩ := hg
  exact ⟨T, Set.mem_iUnion.2 ⟨i, hT⟩, rfl⟩

/-- A function that annihilates every product term of large rank brings a `ΣΠΣ` circuit down to
low degree. -/
private theorem mul_eval_mem_lowDegree {k r : ℕ} {f : (V → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) V k) (g : SigmaPiSigma V)
    (h : ∀ T ∈ g, r ≤ T.rank → T.eval * f = 0) :
    f * SigmaPiSigma.eval g ∈ lowDegree (ZMod 2) V (k + r) := by
  induction g with
  | nil => simp
  | cons T g ih =>
    rw [SigmaPiSigma.eval_cons, mul_add]
    refine add_mem ?_ (ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
    by_cases hr : r ≤ T.rank
    · rw [mul_comm, h T List.mem_cons_self hr]
      exact zero_mem _
    · exact mul_mem_lowDegree hf
        (lowDegree_mono (by omega) T.eval_mem_lowDegree_rank)

/-- **Theorem 4.4** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], with the number of
sets of at most `k` of `n - r` coordinates as the cost of a product term. Let the axioms `F` have
degree at most `d₀`, and let `R` be a pseudo-reduction operator for `F` of degree `B`, where
`3 (k + max d₀ r) ≤ B`. Then every semantic `ΣΠΣ` refutation `π` of `F` has so many product terms
that the rank of `R` on the functions of degree at most `k` is at most their number times that
cost. -/
theorem finrank_range_le_ncard_productTerms_mul [Fintype V] {F : Set ((V → Bool) → ZMod 2)}
    {d₀ k r B t : ℕ} (hF : ∀ g ∈ F, g ∈ lowDegree (ZMod 2) V d₀) (hB : 3 * (k + max d₀ r) ≤ B)
    {R : lowDegree (ZMod 2) V B →ₗ[ZMod 2] W} (hR : IsPseudoReduction ⊥ F R)
    {π : Fin t → SigmaPiSigma V}
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' F) fun j => {x | (π j).eval x = 0}) :
    finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) ≤
      (productTerms π).ncard * #{U : Finset (Fin (Fintype.card V - r)) | #U ≤ k} := by
  classical
  by_contra hlt
  have hfin := finite_productTerms π
  let S := hfin.toFinset.filter fun g => ∃ T : PiSigma V, T.eval = g ∧ r ≤ T.rank
  have hS : #S ≤ (productTerms π).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact card_filter_le _ _
  obtain ⟨f, hRf, hann⟩ := exists_annihilator_of_le_rank S
    (fun g hg => (mem_filter.1 hg).2) le_rfl
    (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))
    ((Nat.mul_le_mul_right _ hS).trans_lt (not_le.1 hlt))
  have hlines (j : Fin t) : f.val * (π j).eval ∈ lowDegree (ZMod 2) V (k + r) := by
    refine mul_eval_mem_lowDegree f.property _ fun T hT hr => ?_
    by_cases h0 : T.eval = 0
    · rw [h0, zero_mul]
    exact hann _ (mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨h0, j, T, hT, rfl⟩, T, rfl, hr⟩)
  have hπ' := hπ.preimage (Subtype.val : ↥(Set.univ : Set (V → Bool)) → V → Bool)
  rw [Set.image_image] at hπ'
  refine hRf (hR.map_eq_zero_of_mem_cubeDerivableModulo (cubeDerivableModulo_mono subset_rfl hB ?_))
  exact mem_cubeDerivableModulo_of_mul_lines (fun x _ => Set.mem_univ x)
    (fun g hg => ⟨g, hF g hg, by rw [sub_self]; exact zero_mem _⟩) f.property
    (P := fun j => (π j).eval) (Q := fun j => f.val * (π j).eval)
    (fun j => ⟨hlines j, Ideal.mem_bot.2 (sub_eq_zero.2 rfl)⟩) hπ'

/-- **Theorem 4.4** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. Let the axioms `F` on
`n` variables have degree at most `d₀`, and let `R` be a pseudo-reduction operator for `F` of degree
`B ≥ 3 (k + max d₀ r)`. Then every semantic `ΣΠΣ` refutation `π` of `F` has
`rank (R_k) ≤ 2 C(n - r, k) S(π)`. The report takes `B = 3 (k + max d₀ r)` and `B ≤ n`. -/
theorem finrank_range_le_two_mul_choose_mul_ncard_productTerms [Fintype V]
    {F : Set ((V → Bool) → ZMod 2)} {d₀ k r B t : ℕ} (hF : ∀ g ∈ F, g ∈ lowDegree (ZMod 2) V d₀)
    (hB : 3 * (k + max d₀ r) ≤ B) {R : lowDegree (ZMod 2) V B →ₗ[ZMod 2] W}
    (hR : IsPseudoReduction ⊥ F R)
    {π : Fin t → SigmaPiSigma V}
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' F) fun j => {x | (π j).eval x = 0}) :
    finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))) ≤
      2 * (Fintype.card V - r).choose k * (productTerms π).ncard := by
  by_cases hk : 3 * k ≤ Fintype.card V - r
  · refine (finrank_range_le_ncard_productTerms_mul hF hB hR hπ).trans ?_
    rw [Nat.mul_comm, card_filter_card_le_eq_sum_choose, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (sum_range_choose_le_two_mul_choose hk)
  -- otherwise there are so few variables that `F` has a refutation of degree `B`, and `R = 0`
  have hunsat (x : V → Bool) : ∃ g ∈ F, g x ≠ 0 := by
    by_contra! hx
    exact hπ.not_exists_forall_mem ⟨x, by rintro _ ⟨g, hg, rfl⟩; exact hx g hg⟩
  have h1 := cubeDerivable_mono subset_rfl (show d₀ + Fintype.card V ≤ B by omega)
    (one_mem_cubeDerivable_of_forall_exists_ne_zero hF hunsat)
  have hR0 : R = 0 := by_contra fun h =>
    hR.one_notMem_cubeDerivableModulo h (by rwa [cubeDerivableModulo_bot])
  rw [hR0, LinearMap.zero_comp, LinearMap.range_zero, finrank_bot]
  exact Nat.zero_le _

end Cslib.Logic.PL.SemanticPC
