/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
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
functions of degree at most `d₀` on a cube of `n` variables over `𝔽₂`, let
`3 (k + max d₀ r) ≤ n`, and let `R` be a pseudo-reduction operator for `F` of degree
`3 (k + max d₀ r)`. Then a semantic `ΣΠΣ` polynomial calculus refutation of `F` has at least
`rank (R_k) / (2 C(n - r, k))` distinct non-zero product terms, where `R_k` is the restriction of
`R` to the functions of degree at most `k`. So a pseudo-reduction operator of large rank gives a
size lower bound, where a non-zero one only gives a degree lower bound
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

The bound is proved with the number of sets of at most `k` of `n - r` coordinates in place of
`2 C(n - r, k)`, and then needs no relation between `k`, `r` and `n`
(`Cslib.Logic.PL.SemanticPC.finrank_range_le_ncard_productTerms_mul`). The report's form is
`Cslib.Logic.PL.SemanticPC.finrank_range_le_two_mul_choose_mul_ncard_productTerms`.

## Main definitions

* `Cslib.Logic.PL.SemanticPC.productTerms`: the functions counted by the size of a refutation.

## Main results

* `Cslib.Logic.PL.SemanticPC.exists_annihilator_of_le_rank`: Lemma 4.7.
* `Cslib.Logic.PL.SemanticPC.finrank_range_le_ncard_productTerms_mul`,
  `Cslib.Logic.PL.SemanticPC.finrank_range_le_two_mul_choose_mul_ncard_productTerms`:
  Theorem 4.4.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  Lemma 4.7 and Theorem 4.4.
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

/-- The rank of a linear map into a finite product is at most the sum of the ranks of its
components. -/
private theorem finrank_range_pi_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] {ι N : Type*} [Fintype ι] [AddCommGroup N] [Module K N]
    (g : ι → M →ₗ[K] N) :
    finrank K (LinearMap.range (LinearMap.pi g)) ≤
      ∑ i, finrank K (LinearMap.range (g i)) := by
  have hmem (x : LinearMap.range (LinearMap.pi g)) (i : ι) :
      x.val i ∈ LinearMap.range (g i) := by
    obtain ⟨m, hm⟩ := x.property
    exact ⟨m, congrFun hm i⟩
  let φ : LinearMap.range (LinearMap.pi g) →ₗ[K] ∀ i, LinearMap.range (g i) :=
    { toFun := fun x i => ⟨x.val i, hmem x i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun x y h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  exact (LinearMap.finrank_le_finrank_of_injective hφ).trans_eq (finrank_pi_fintype K)

/-- **Lemma 4.7** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. Let `S` be a finite set
of functions computed by `ΠΣ` circuits of rank at least `r` on `n` variables, and `L` a linear map
on the functions of degree at most `k` whose rank exceeds `|S|` times the number of sets of at most
`k` of `n - r` coordinates. Then some `f` of degree at most `k` with `L f ≠ 0` annihilates every
function in `S`. -/
theorem exists_annihilator_of_le_rank [Fintype V] {k r : ℕ} (S : Finset ((V → Bool) → ZMod 2))
    (hS : ∀ g ∈ S, ∃ T : PiSigma V, T.eval = g ∧ r ≤ T.rank)
    (L : lowDegree (ZMod 2) V k →ₗ[ZMod 2] W)
    (h : #S * #{U : Finset (Fin (Fintype.card V - r)) | #U ≤ k} <
      finrank (ZMod 2) (LinearMap.range L)) :
    ∃ f : lowDegree (ZMod 2) V k, L f ≠ 0 ∧ ∀ g ∈ S, g * (f : (V → Bool) → ZMod 2) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ (g : S) : lowDegree (ZMod 2) V k →ₗ[ZMod 2] (V → Bool) → ZMod 2 :=
    (LinearMap.mulLeft (ZMod 2) g.val).comp (lowDegree (ZMod 2) V k).subtype
  -- each function costs at most the number of sets of coordinates
  have hcost (g : S) : finrank (ZMod 2) (LinearMap.range (φ g)) ≤
      #{U : Finset (Fin (Fintype.card V - r)) | #U ≤ k} := by
    obtain ⟨T, hT, hr⟩ := hS g.val g.property
    have hrange : LinearMap.range (φ g) =
        (lowDegree (ZMod 2) V k).map (LinearMap.mulLeft (ZMod 2) T.eval) := by
      rw [LinearMap.range_comp, Submodule.range_subtype, hT]
    rw [hrange]
    exact (T.finrank_map_mulLeft_lowDegree_le k).trans
      (card_filter_card_le_mono (Nat.sub_le_sub_left hr _) k)
  have hrank : finrank (ZMod 2) (LinearMap.range (LinearMap.pi φ)) ≤
      #S * #{U : Finset (Fin (Fintype.card V - r)) | #U ≤ k} :=
    (finrank_range_pi_le φ).trans <| (sum_le_sum fun g _ => hcost g).trans_eq <| by
      rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  -- the common annihilators are not all in the kernel of `L`
  have hker : ¬LinearMap.ker (LinearMap.pi φ) ≤ LinearMap.ker L := fun hle => by
    have h₁ := (LinearMap.pi φ).finrank_range_add_finrank_ker
    have h₂ := L.finrank_range_add_finrank_ker
    have h₃ := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hf, hLf⟩ := not_le_iff_exists_mem_notMem.1 hker
  exact ⟨f, hLf, fun g hg => congrFun (LinearMap.mem_ker.1 hf) ⟨g, hg⟩⟩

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

/-- If `f` has degree at most `k` and every line of a refutation of `F` has degree at most
`k + r` after multiplication by `f`, then polynomial calculus derives `f` from `F` in degree
`3 (k + max d₀ r)`. -/
private theorem mem_cubeDerivable_of_mul_lines {F : Set ((V → Bool) → ZMod 2)} {d₀ k r t : ℕ}
    (hF : ∀ g ∈ F, g ∈ lowDegree (ZMod 2) V d₀) {f : (V → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) V k) {P : Fin t → (V → Bool) → ZMod 2}
    (hP : ∀ j, f * P j ∈ lowDegree (ZMod 2) V (k + r))
    (href : IsSemanticRefutation ((fun g => {x | g x = 0}) '' F) fun j => {x | P j x = 0}) :
    f ∈ cubeDerivable F (3 * (k + max d₀ r)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdeg (j : Fin t) : f * P j ∈ lowDegree (ZMod 2) V (k + max d₀ r) :=
    lowDegree_mono (by omega) (hP j)
  have hline (j : Fin t) : f * P j ∈ cubeDerivable F (3 * (k + max d₀ r)) := by
    induction j using WellFoundedLT.induction with | _ j ih => ?_
    rcases href.1 j with ⟨g, hg, hgP⟩ | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
    · obtain rfl := injective_setOf_eq_zero hgP
      have hg₀ := mem_cubeDerivable_of_mem hg
        (lowDegree_mono (show d₀ ≤ 3 * (k + max d₀ r) by omega) (hF _ hg))
      exact mul_mem_cubeDerivable hg₀ (hF _ hg) hf (by omega)
    · have : P j = 0 := funext fun x => (Set.eq_univ_iff_forall.1 huniv) x
      rw [this, mul_zero]
      exact zero_mem _
    · refine mem_cubeDerivable_of_semantic (ih i₁ h₁) (hdeg i₁) (ih i₂ h₂) (hdeg i₂) (hdeg j)
        fun x hx₁ hx₂ => ?_
      rcases eq_or_ne (f x) 0 with h0 | h0
      · simp [h0]
      have : P j x = 0 :=
        hsub ⟨(mul_eq_zero.1 hx₁).resolve_left h0, (mul_eq_zero.1 hx₂).resolve_left h0⟩
      simp [this]
  obtain ⟨j₀, hj₀⟩ := href.2
  have : P j₀ = 1 := funext fun x =>
    eq_one_of_ne_zero _ (Set.eq_empty_iff_forall_notMem.1 hj₀ x)
  simpa [this] using hline j₀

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
    (fun g hg => (mem_filter.1 hg).2)
    (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ B by omega)))
    ((Nat.mul_le_mul_right _ hS).trans_lt (not_le.1 hlt))
  have hlines (j : Fin t) : f.val * (π j).eval ∈ lowDegree (ZMod 2) V (k + r) := by
    refine mul_eval_mem_lowDegree f.property _ fun T hT hr => ?_
    by_cases h0 : T.eval = 0
    · rw [h0, zero_mul]
    exact hann _ (mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨h0, j, T, hT, rfl⟩, T, rfl, hr⟩)
  have hder := mem_cubeDerivable_of_mul_lines hF f.property hlines hπ
  refine hRf (hR.map_eq_zero_of_mem_cubeDerivableModulo ?_)
  rw [cubeDerivableModulo_bot]
  exact cubeDerivable_mono subset_rfl hB hder

/-- **Theorem 4.4** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], as stated there. Let
the axioms `F` on `n` variables have degree at most `d₀`, put `B = 3 (k + max d₀ r)` with
`B ≤ n`, and let `R` be a degree-`B` pseudo-reduction operator for `F`. Then every semantic `ΣΠΣ`
refutation `π` of `F` has `rank (R_k) ≤ 2 C(n - r, k) S(π)`. -/
theorem finrank_range_le_two_mul_choose_mul_ncard_productTerms [Fintype V]
    {F : Set ((V → Bool) → ZMod 2)} {d₀ k r t : ℕ} (hF : ∀ g ∈ F, g ∈ lowDegree (ZMod 2) V d₀)
    (hn : 3 * (k + max d₀ r) ≤ Fintype.card V)
    {R : lowDegree (ZMod 2) V (3 * (k + max d₀ r)) →ₗ[ZMod 2] W} (hR : IsPseudoReduction ⊥ F R)
    {π : Fin t → SigmaPiSigma V}
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' F) fun j => {x | (π j).eval x = 0}) :
    finrank (ZMod 2) (LinearMap.range
        (R ∘ₗ Submodule.inclusion (lowDegree_mono (show k ≤ 3 * (k + max d₀ r) by omega)))) ≤
      2 * (Fintype.card V - r).choose k * (productTerms π).ncard := by
  refine (finrank_range_le_ncard_productTerms_mul hF le_rfl hR hπ).trans ?_
  rw [Nat.mul_comm, card_filter_card_le_eq_sum_choose, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (sum_range_choose_le_two_mul_choose (by omega))

end Cslib.Logic.PL.SemanticPC
