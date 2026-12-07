/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Gates
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.MajorityCorrelation
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparsity lower bounds for probabilistic polynomials over commutative rings

This module formalizes core unconditional sparsity lower bounds and basis-separation results from
Josh Alman, Arkadev Chattopadhyay, and R. Ryan Williams, *Sparsity Lower Bounds for Probabilistic
Polynomials*, ITCS 2025 [AlmanChattopadhyayWilliams2025] (LIPIcs Vol. 325, Article No. 3,
pp. 3:1–3:25, https://doi.org/10.4230/LIPIcs.ITCS.2025.3), together with Razborov–Smolensky
degree-to-sparsity compression over every prime-characteristic ring
([Razborov1987], [Smolensky1987]):

1. **All-ring Boolean Schwartz–Zippel lemma (`card_ne_zero_ge_of_mem_lowDegree`):**
   Over **every** commutative ring `R` (with no field or integral-domain hypothesis), any function
   `f ∈ BitString.lowDegree R ι d` that does not vanish identically is nonzero on at least
   `2 ^ (Fintype.card ι - d)` points of the Boolean cube `ι → Bool`.
2. **Basis-independent `AND_m` sparsity–degree–error lower bound (ITCS 2025, Theorems 3 & 16):**
   For every commutative ring `R`, distinct basis elements `a ≠ b : R`, and probabilistic polynomial
   for `andBool m` (false `= a`, true `= b`) of sparsity `≤ S`, degree `≤ D`, and error `≤ ε`,
   every `1 ≤ r ≤ k ≤ m` satisfies
   `1 ≤ (2 ^ r + 1) * ε + S * Nat.choose D r * (k / m) ^ r`
   (`andBool_sparsity_degree_error_tradeoff`). Consequently, for every `d ≥ 1` and `e > 0`, there
   exists `c ≥ 1` such that for all sufficiently large `m`, `andBool m` has no `R`-probabilistic
   polynomial of sparsity `≤ 2 ^ (d * m / c)`, degree `≤ m / c`, and error `≤ 2 ^ (-e * m / c)`
   (`not_exists_probPoly_andBool`). Setting `k = m, r = D + 1` also yields the unbounded-sparsity
   bound (tight up to a constant factor) `1 ≤ (2 ^ (D + 1) + 1) * ε` for `D < m`
   (`andBool_degree_error_lb`).
3. **Degree-free exponential sparsity–error lower bounds for `DISJ_n` and `COMP_n`
   (ITCS 2025, Theorems 4 & 5):**
   With `0` representing false and any `b ≠ 0 : R` representing true, and with **no degree
   restriction**, every probabilistic polynomial for `disjBool n` satisfies
   `1 ≤ (2 ^ r + 1) * ε + S * (k / n) ^ r` for `1 ≤ r ≤ k ≤ n`
   (`disjBool_sparsity_error_tradeoff`), and every probabilistic polynomial for `compBool n`
   satisfies `1 ≤ (2 ^ r + 1) * ε + S / 2 ^ (D - k) + S * Nat.choose D r * (k / n) ^ r` for
   `1 ≤ r ≤ k ≤ D ≤ n` (`compBool_sparsity_error_tradeoff`). Both yield exponential lower bounds
   ruling out sparsity `f c * 2 ^ (d * n / c)` and error `f c / 2 ^ (e * n / c)` simultaneously
   (`not_exists_probPoly_disjBool`, `not_exists_probPoly_compBool`).
4. **Basis sensitivity of `COMP_n` (ITCS 2025, Theorem 7):**
   Over every commutative ring `R` with `IsUnit (2 : R)` (including every field of characteristic
   `≠ 2` and `ZMod m` for odd `m`), `compBool n` admits an explicit `{-1, 1}`-basis probabilistic
   polynomial of sparsity `≤ 2 ^ k` and error `≤ (2 ^ k : ℝ)⁻¹` (`exists_probPoly_compBool_pmOne`),
   achieving `poly(n)` sparsity and `1 / poly(n)` error (`exists_poly_probPoly_compBool_pmOne`),
   contrasting sharply with the `{0, 1}` exponential lower bound. Over `ℤ`, exact `{-1, 1}`-valued
   outputs require error at least `1 / 4` already at `n = 2`
   (`compBool_two_int_pmOne_error_ge_quarter`), documenting the exact scope of `IsUnit (2 : R)`.
5. **Generic degree-to-sparsity lower bound (`Ω(2 ^ d)`) and unconditional `2 ^ Ω(√n / p)`
   sparsity lower bound for `majority n`:**
   Over every prime-characteristic commutative ring `R` (`CharP R p`, `Fact p.Prime`), compressing
   each monomial via `Smolensky.andApprox` turns any `ε`-error, sparsity-`≤ S` probabilistic
   polynomial over `{0, 1}` into a degree-`≤ ℓ * (p - 1)` polynomial with disagreement fraction at
   most `ε + S / 2 ^ ℓ` (`exists_lowDegree_approx_of_probPoly_sparsity`), yielding the generic
   degree-to-sparsity bound `sparsity_ge_of_lowDegree_inapprox` and—by chaining with
   `Smolensky.real_agree_majority_le_of_mem_lowDegree`—the unconditional exponential lower bound
   `majority_probPoly_sparsity_exp_lb` over every field of prime characteristic `p`
   (including `p = 2`).

## Main definitions

* `Cslib.Circuits.Boolean.ProbabilisticPoly.encodeBit`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.encodeBits`: Boolean encoding into any basis `{a, b}`
  of a commutative ring.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly`: finite probability distribution over
  multivariate polynomials `MvPolynomial σ R`, with predicates `ProbPoly.SparsityLe`,
  `ProbPoly.DegreeLe`, `ProbPoly.errorProb`, and `ProbPoly.ComputesWithError`.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.andBool`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.disjBool`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.compBool`: `AND_m`, `DISJ_n`, and `COMP_n`.

## Main results

* `Cslib.Circuits.Boolean.ProbabilisticPoly.card_ne_zero_ge_of_mem_lowDegree`: all-ring Boolean
  Schwartz–Zippel lemma.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.andBool_sparsity_degree_error_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.andBool_degree_error_lb`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_andBool`: basis-independent `AND_m`
  sparsity–degree–error lower bounds (ITCS 2025, Theorems 3 & 16).
* `Cslib.Circuits.Boolean.ProbabilisticPoly.disjBool_sparsity_error_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_disjBool`: degree-free `DISJ_n`
  sparsity–error lower bounds (ITCS 2025, Theorem 4).
* `Cslib.Circuits.Boolean.ProbabilisticPoly.compBool_sparsity_error_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.not_exists_probPoly_compBool`: degree-free `COMP_n`
  sparsity–error lower bounds (ITCS 2025, Theorem 5).
* `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_probPoly_compBool_pmOne`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_poly_probPoly_compBool_pmOne`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.compBool_two_int_pmOne_error_ge_quarter`: basis
  sensitivity of `COMP_n` over `{-1, 1}` vs `{0, 1}` (ITCS 2025, Theorem 7).
* `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_lowDegree_approx_of_probPoly_sparsity`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.sparsity_ge_of_lowDegree_inapprox`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.majority_probPoly_sparsity_tradeoff`,
  `Cslib.Circuits.Boolean.ProbabilisticPoly.majority_probPoly_sparsity_exp_lb`: generic
  degree-to-sparsity lower bound and unconditional `2 ^ Ω(√n / p)` sparsity lower bound for
  `majority n`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.ProbabilisticPoly

open Finset BitString MvPolynomial
open scoped symmDiff

/-! ### 1. Basis encodings, probabilistic polynomials, and target Boolean functions -/

/-- Encode a Boolean value into a commutative ring `R` using `a` for `false` and `b` for `true`. -/
def encodeBit {R : Type*} (a b : R) (x : Bool) : R :=
  if x then b else a

@[simp]
theorem encodeBit_false {R : Type*} (a b : R) : encodeBit a b false = a := rfl

@[simp]
theorem encodeBit_true {R : Type*} (a b : R) : encodeBit a b true = b := rfl

@[simp]
theorem encodeBit_zero_one {R : Type*} [CommRing R] (x : Bool) :
    encodeBit (0 : R) 1 x = bitVal R x := by
  cases x <;> rfl

/-- Pointwise encoding of a Boolean vector `x : σ → Bool` into `σ → R` over basis `{a, b}`. -/
def encodeBits {R : Type*} {σ : Type*} (a b : R) (x : σ → Bool) : σ → R :=
  fun i => encodeBit a b (x i)

/-- A finite probability distribution over multivariate polynomials in `MvPolynomial σ R`. -/
structure ProbPoly (R : Type*) [CommRing R] (σ : Type*) where
  /-- Finite sample space indexing the distribution. -/
  Seed : Type
  /-- Finiteness of the sample space. -/
  fintypeSeed : Fintype Seed
  /-- Probability mass of each seed. -/
  weight : Seed → ℝ
  /-- All probability masses are nonnegative. -/
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  /-- Total probability mass equals `1`. -/
  sum_weight_eq_one : ∑ ω, weight ω = 1
  /-- Polynomial selected at each seed. -/
  poly : Seed → MvPolynomial σ R

attribute [instance] ProbPoly.fintypeSeed

namespace ProbPoly

variable {R : Type*} [CommRing R] {σ : Type*}

/-- Every polynomial in the support of `P` has sparsity (nonzero monomial count) at most `S`. -/
def SparsityLe (P : ProbPoly R σ) (S : ℕ) : Prop :=
  ∀ ω, P.weight ω ≠ 0 → (P.poly ω).support.card ≤ S

/-- Every polynomial in the support of `P` has total degree at most `D`. -/
def DegreeLe (P : ProbPoly R σ) (D : ℕ) : Prop :=
  ∀ ω, P.weight ω ≠ 0 → (P.poly ω).totalDegree ≤ D

/-- Pointwise error probability of `P` on input `x` when computing `f` over basis `{a, b}`. -/
noncomputable def errorProb (P : ProbPoly R σ) (a b : R) (f : (σ → Bool) → Bool)
    (x : σ → Bool) : ℝ :=
  open Classical in
  ∑ ω, if MvPolynomial.eval (encodeBits a b x) (P.poly ω) = encodeBit a b (f x) then 0
    else P.weight ω

/-- `P` computes `f` over basis `{a, b}` with worst-case pointwise error at most `ε`. -/
def ComputesWithError (P : ProbPoly R σ) (a b : R) (f : (σ → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ x : σ → Bool, P.errorProb a b f x ≤ ε

/-- Uniform distribution over a nonempty finite family of polynomials. -/
noncomputable def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω]
    (poly : Ω → MvPolynomial σ R) : ProbPoly R σ where
  Seed := Ω
  fintypeSeed := inferInstance
  weight := fun _ => (Fintype.card Ω : ℝ)⁻¹
  weight_nonneg := fun _ => by positivity
  sum_weight_eq_one := by
    have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos
  poly := poly

end ProbPoly

/-- The `m`-variable conjunction `AND_m`. -/
def andBool (m : ℕ) (x : BitString m) : Bool :=
  decide (∀ i : Fin m, x i = true)

/-- The `n`-bit set disjointness function `DISJ_n(x, y) = ∀ i, ¬(x_i ∧ y_i)` on `Fin n ⊕ Fin n`. -/
def disjBool (n : ℕ) (z : (Fin n ⊕ Fin n) → Bool) : Bool :=
  decide (∀ i : Fin n, !(z (.inl i) && z (.inr i)))

/-- The `n`-bit bitwise complements function `COMP_n(x, y) = ∀ i, x_i ≠ y_i` on `Fin n ⊕ Fin n`. -/
def compBool (n : ℕ) (z : (Fin n ⊕ Fin n) → Bool) : Bool :=
  decide (∀ i : Fin n, z (.inl i) ≠ z (.inr i))

/-! ### 2. All-ring Boolean Schwartz–Zippel lemma and subset degree-shrinkage combinatorics -/

/-- Alternating sum over a nonempty powerset vanishes in every commutative ring. -/
private theorem sum_powerset_neg_one_pow {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) :
    ∑ W ∈ s.powerset, (-1 : R) ^ #W = if s = ∅ then 1 else 0 := by
  have hprod : ∑ W ∈ s.powerset, (-1 : R) ^ #W = ∏ _i ∈ s, (1 + (-1 : R)) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun W _ => by
      simp only [Finset.prod_const]
  rw [hprod, add_neg_cancel]
  by_cases hs : s = ∅
  · simp only [hs, Finset.prod_empty, ↓reduceIte]
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hs
    rw [ite_eq_right hs]
    exact Finset.prod_eq_zero hi rfl

/-- Alternating Möbius sum over supersets of `A` inside `S`. -/
private theorem sum_powerset_filter_subset_neg_one_pow {R : Type*} [CommRing R] {ι : Type*}
    [DecidableEq ι] {A S : Finset ι} (hAS : A ⊆ S) :
    ∑ T ∈ S.powerset with A ⊆ T, (-1 : R) ^ #(S \ T) = if A = S then 1 else 0 := by
  have hbij :
      ∑ T ∈ S.powerset with A ⊆ T, (-1 : R) ^ #(S \ T) =
        ∑ W ∈ (S \ A).powerset, (-1 : R) ^ #W := by
    refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT
      exact mem_powerset.2 (sdiff_subset_sdiff Subset.rfl hT.2)
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [mem_filter, mem_powerset] at hT₁ hT₂
      calc T₁ = S \ (S \ T₁) := (Finset.sdiff_sdiff_eq_self hT₁.1).symm
        _ = S \ (S \ T₂) := by rw [heq]
        _ = T₂ := Finset.sdiff_sdiff_eq_self hT₂.1
    · intro W hW
      rw [mem_powerset] at hW
      refine ⟨S \ W, ?_, ?_⟩
      · simp only [mem_filter, mem_powerset]
        refine ⟨sdiff_subset, ?_⟩
        intro i hiA
        exact mem_sdiff.2 ⟨hAS hiA, fun hiW => (mem_sdiff.1 (hW hiW)).2 hiA⟩
      · exact Finset.sdiff_sdiff_eq_self (hW.trans sdiff_subset)
    · intro _ _
      rfl
  rw [hbij, sum_powerset_neg_one_pow]
  by_cases h : A = S
  · subst h
    simp only [Finset.sdiff_self, ↓reduceIte]
  · have hne : S \ A ≠ ∅ := by
      intro hemp
      exact h (Subset.antisymm hAS (sdiff_eq_empty_iff_subset.1 hemp))
    simp only [hne, h, ↓reduceIte]

/-- Any function in `BitString.lowDegree R ι d` admits a coefficient representation supported on
sets of cardinality at most `d`. -/
private theorem exists_coeffs_of_mem_lowDegree {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    {d : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι d) :
    ∃ c : Finset ι → R, (∀ S, d < #S → c S = 0) ∧
      ∀ x, f x = ∑ S : Finset ι, c S * monomial R S x := by
  classical
  have hmem : f ∈ Submodule.span R (Set.range fun S : {S : Finset ι // #S ≤ d} =>
      monomial R S.val) := by
    convert hf using 1
    congr 1
    ext g
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, h2⟩⟩
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨g, hg⟩ := hmem
  refine ⟨fun S => if h : #S ≤ d then g ⟨S, h⟩ else 0, ?_, ?_⟩
  · intro S hS
    exact dite_eq_right (Nat.not_le.2 hS)
  · intro x
    have hx := congrFun hg.symm x
    rw [hx, Finsupp.sum_fintype]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun S : Finset ι => #S ≤ d)]
      have hzero : ∑ S ∈ univ with ¬#S ≤ d, (if h : #S ≤ d then g ⟨S, h⟩ else 0) *
          monomial R S x = 0 :=
        Finset.sum_eq_zero fun S hS => by
          rw [dite_eq_right (mem_filter.1 hS).2, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun S _ => S.val) ?_ ?_ ?_ ?_
      · intro S _
        exact mem_filter.2 ⟨mem_univ _, S.property⟩
      · intro S₁ _ S₂ _ h
        exact Subtype.ext h
      · intro S hS
        exact ⟨⟨S, (mem_filter.1 hS).2⟩, mem_univ _, rfl⟩
      · intro S _
        rw [dite_eq_left S.property]
    · intro _
      simp only [zero_smul]

private theorem mobius_altSum_lowDegree_eq {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → Bool) → R} (c : Finset ι → R)
    (hc_eq : ∀ x, f x = ∑ S : Finset ι, c S * monomial R S x)
    (Sstar Y : Finset ι) (hdisj : Disjoint Y Sstar)
    (hc_above : ∀ U : Finset ι, #Sstar < #U → c U = 0) :
    ∑ T ∈ Sstar.powerset, (-1 : R) ^ #(Sstar \ T) * f (fun i => decide (i ∈ T ∪ Y)) =
      c Sstar := by
  classical
  let ind : Finset ι → (ι → Bool) := fun A i => decide (i ∈ A)
  have hmon_ind (U A : Finset ι) : monomial R U (ind A) = if U ⊆ A then 1 else 0 := by
    rw [monomial_apply]
    simp only [ind, decide_eq_true_eq, Finset.subset_iff]
  calc ∑ T ∈ Sstar.powerset, (-1 : R) ^ #(Sstar \ T) * f (ind (T ∪ Y))
      = ∑ T ∈ Sstar.powerset, ∑ U : Finset ι,
          (-1 : R) ^ #(Sstar \ T) * (c U * monomial R U (ind (T ∪ Y))) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [hc_eq (ind (T ∪ Y)), Finset.mul_sum]
    _ = ∑ U : Finset ι, c U *
          ∑ T ∈ Sstar.powerset, (-1 : R) ^ #(Sstar \ T) * monomial R U (ind (T ∪ Y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by ring
    _ = ∑ U : Finset ι, if U = Sstar then c U else 0 := by
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hU_out : U \ Sstar ⊆ Y
        · have hinner :
              ∑ T ∈ Sstar.powerset, (-1 : R) ^ #(Sstar \ T) * monomial R U (ind (T ∪ Y)) =
                ∑ T ∈ Sstar.powerset with U ∩ Sstar ⊆ T, (-1 : R) ^ #(Sstar \ T) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T hT => ?_
            have hiff : U ⊆ T ∪ Y ↔ U ∩ Sstar ⊆ T := by
              constructor
              · intro hsub i hi
                rcases mem_union.1 (hsub (mem_inter.1 hi).1) with hiT | hiY
                · exact hiT
                · exact absurd (mem_inter.1 hi).2 (Finset.disjoint_left.1 hdisj hiY)
              · intro hsub i hiU
                by_cases hiS : i ∈ Sstar
                · exact mem_union_left Y (hsub (mem_inter.2 ⟨hiU, hiS⟩))
                · exact mem_union_right T (hU_out (mem_sdiff.2 ⟨hiU, hiS⟩))
            rw [hmon_ind, mul_ite, mul_one, mul_zero]
            by_cases hcond : U ∩ Sstar ⊆ T
            · rw [ite_eq_left (hiff.2 hcond), ite_eq_left hcond]
            · rw [ite_eq_right (fun h => hcond (hiff.1 h)), ite_eq_right hcond]
          rw [hinner, sum_powerset_filter_subset_neg_one_pow inter_subset_right]
          by_cases hUS : U ∩ Sstar = Sstar
          · have hsub : Sstar ⊆ U := inter_eq_right.1 hUS
            by_cases heq : U = Sstar
            · rw [ite_eq_left hUS, ite_eq_left heq, mul_one]
            · have hlt : #Sstar < #U := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => heq h.symm⟩)
              rw [hc_above U hlt, zero_mul, ite_eq_right heq]
          · have hneU : U ≠ Sstar := fun h => hUS (by rw [h, inter_self])
            rw [ite_eq_right hUS, mul_zero, ite_eq_right hneU]
        · have hinner0 :
              ∑ T ∈ Sstar.powerset,
                (-1 : R) ^ #(Sstar \ T) * monomial R U (ind (T ∪ Y)) = 0 := by
            refine Finset.sum_eq_zero fun T hT => ?_
            have hnot : ¬ U ⊆ T ∪ Y := fun hsub => hU_out fun i hi => by
              rcases mem_union.1 (hsub (mem_sdiff.1 hi).1) with hiT | hiY
              · exact absurd (mem_powerset.1 hT hiT) (mem_sdiff.1 hi).2
              · exact hiY
            rw [hmon_ind, ite_eq_right hnot, mul_zero]
          have hneU : U ≠ Sstar := fun h =>
            hU_out (by rw [h, Finset.sdiff_self]; exact empty_subset Y)
          rw [hinner0, mul_zero, ite_eq_right hneU]
    _ = c Sstar := by simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]

/-- **All-ring Boolean Schwartz–Zippel lemma:** over *every* commutative ring `R` (with no field
or integral-domain hypothesis), any function `f ∈ BitString.lowDegree R ι d` that is nonzero at
some point of the Boolean cube `ι → Bool` is nonzero on at least `2 ^ (Fintype.card ι - d)`
points. -/
theorem card_ne_zero_ge_of_mem_lowDegree {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {f : (ι → Bool) → R}
    (hf : f ∈ lowDegree R ι d) (hne : ∃ x, f x ≠ 0) :
    open Classical in
    2 ^ (Fintype.card ι - d) ≤ #(univ.filter fun x : ι → Bool => f x ≠ 0) := by
  classical
  obtain ⟨c, hc_deg, hc_eq⟩ := exists_coeffs_of_mem_lowDegree hf
  have hsupp_ne : (univ.filter fun S : Finset ι => c S ≠ 0).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hx
    rw [hc_eq x]
    refine Finset.sum_eq_zero fun S _ => ?_
    have h0 : c S = 0 := by
      by_contra hne0
      have hmem : S ∈ univ.filter fun S : Finset ι => c S ≠ 0 := mem_filter.2 ⟨mem_univ _, hne0⟩
      rw [hemp] at hmem
      exact notMem_empty S hmem
    rw [h0, zero_mul]
  obtain ⟨Sstar, hSstar_mem, hSstar_max⟩ :=
    Finset.exists_max_image (univ.filter fun S : Finset ι => c S ≠ 0) Finset.card hsupp_ne
  have hcSstar : c Sstar ≠ 0 := (mem_filter.1 hSstar_mem).2
  have hSstar_le_d : #Sstar ≤ d := by
    by_contra hlt
    exact hcSstar (hc_deg Sstar (Nat.lt_of_not_ge hlt))
  have hc_above : ∀ U : Finset ι, #Sstar < #U → c U = 0 := by
    intro U hlt
    by_contra hne0
    have hle := hSstar_max U (mem_filter.2 ⟨mem_univ _, hne0⟩)
    omega
  let ind : Finset ι → (ι → Bool) := fun A i => decide (i ∈ A)
  have hexists_T : ∀ Y ∈ (univ \ Sstar).powerset,
      ∃ T ∈ Sstar.powerset, f (ind (T ∪ Y)) ≠ 0 := by
    intro Y hY
    have hdisj : Disjoint Y Sstar :=
      Finset.disjoint_of_subset_left (mem_powerset.1 hY) sdiff_disjoint
    have hmobius := mobius_altSum_lowDegree_eq c hc_eq Sstar Y hdisj hc_above
    by_contra hall
    push Not at hall
    apply hcSstar
    rw [← hmobius]
    exact Finset.sum_eq_zero fun T hT => by rw [hall T hT, mul_zero]
  choose witnessT hwT_mem hwT_ne using hexists_T
  have hcard_le :
      #((univ \ Sstar).powerset) ≤ #(univ.filter fun x : ι → Bool => f x ≠ 0) := by
    refine Finset.card_le_card_of_injOn (fun Y => if h : Y ∈ (univ \ Sstar).powerset
        then ind (witnessT Y h ∪ Y) else ind ∅) ?_ ?_
    · intro Y hY
      have hY' : Y ∈ (univ \ Sstar).powerset := hY
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, dite_eq_left hY']
      exact hwT_ne Y hY'
    · intro Y₁ hY₁ Y₂ hY₂ heq
      have hY₁' : Y₁ ∈ (univ \ Sstar).powerset := hY₁
      have hY₂' : Y₂ ∈ (univ \ Sstar).powerset := hY₂
      simp only [dite_eq_left hY₁', dite_eq_left hY₂'] at heq
      have hT₁ : witnessT Y₁ hY₁' ⊆ Sstar := mem_powerset.1 (hwT_mem Y₁ hY₁')
      have hT₂ : witnessT Y₂ hY₂' ⊆ Sstar := mem_powerset.1 (hwT_mem Y₂ hY₂')
      have hdisj₁ : Disjoint Y₁ Sstar :=
        Finset.disjoint_of_subset_left (mem_powerset.1 hY₁') sdiff_disjoint
      have hdisj₂ : Disjoint Y₂ Sstar :=
        Finset.disjoint_of_subset_left (mem_powerset.1 hY₂') sdiff_disjoint
      ext i
      have hi_eq := congrFun heq i
      simp only [ind, decide_eq_decide, mem_union] at hi_eq
      constructor
      · intro hi₁
        rcases hi_eq.1 (Or.inr hi₁) with hiT₂ | hi₂
        · exact absurd (hT₂ hiT₂) (Finset.disjoint_left.1 hdisj₁ hi₁)
        · exact hi₂
      · intro hi₂
        rcases hi_eq.2 (Or.inr hi₂) with hiT₁ | hi₁
        · exact absurd (hT₁ hiT₁) (Finset.disjoint_left.1 hdisj₂ hi₂)
        · exact hi₁
  have hpow : #((univ \ Sstar).powerset) = 2 ^ (Fintype.card ι - #Sstar) := by
    rw [Finset.card_powerset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hmono : 2 ^ (Fintype.card ι - d) ≤ 2 ^ (Fintype.card ι - #Sstar) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left hSstar_le_d _)
  exact hmono.trans (hpow ▸ hcard_le)

/-- A univariate affine function of a single bit coordinate lies in `BitString.lowDegree R τ 1`,
and any nonnegative power of it remains in `BitString.lowDegree R τ 1`. -/
private theorem affine_bit_pow_mem_lowDegree {R : Type*} [CommRing R] {τ : Type*}
    (c₀ c₁ : R) (j : τ) (k : ℕ) :
    (fun z : τ → Bool => (encodeBit c₀ c₁ (z j)) ^ k) ∈ lowDegree R τ 1 := by
  have hfun : (fun z : τ → Bool => (encodeBit c₀ c₁ (z j)) ^ k) =
      (fun _ => c₀ ^ k) + (c₁ ^ k - c₀ ^ k) • (fun z => bitVal R (z j)) := by
    funext z
    cases hz : z j <;> simp only [hz, encodeBit_false, encodeBit_true, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, bitVal_false, bitVal_true, mul_zero, add_zero, mul_one,
      add_sub_cancel]
  rw [hfun]
  exact Submodule.add_mem _ (const_mem_lowDegree 1 (c₀ ^ k))
    (Submodule.smul_mem _ _ (bitVal_mem_lowDegree j))

/-- Evaluating a single `MvPolynomial` monomial `α` along a coordinate restriction where each
variable `v` maps either to `0`, a constant, or a single coordinate of `τ` via `coord v`:
if any `v ∈ α.support` maps to `0`, the result is `0`; otherwise its degree on `τ → Bool` is at
most `#(α.support ∩ live)`. -/
private theorem eval_monomial_restrict_mem_lowDegree {R : Type*} [CommRing R] {σ τ : Type*}
    [DecidableEq σ] (g : σ → (τ → Bool) → R) (live : Finset σ)
    (hconst : ∀ v ∉ live, ∃ c : R, g v = fun _ => c)
    (hlive : ∀ v ∈ live, ∃ (c₀ c₁ : R) (j : τ), g v = fun z => encodeBit c₀ c₁ (z j))
    (α : σ →₀ ℕ) :
    (fun z : τ → Bool => ∏ v ∈ α.support, (g v z) ^ (α v)) ∈
      lowDegree R τ #(α.support ∩ live) := by
  have hsplit : (fun z : τ → Bool => ∏ v ∈ α.support, (g v z) ^ (α v)) =
      (fun z => ∏ v ∈ α.support \ live, (g v z) ^ (α v)) *
        (fun z => ∏ v ∈ α.support ∩ live, (g v z) ^ (α v)) := by
    funext z
    simp only [Pi.mul_apply]
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter α.support live), Finset.sdiff_union_inter]
  rw [hsplit]
  have h0 : (fun z : τ → Bool => ∏ v ∈ α.support \ live, (g v z) ^ (α v)) ∈ lowDegree R τ 0 := by
    have hprod : (fun z : τ → Bool => ∏ v ∈ α.support \ live, (g v z) ^ (α v)) =
        ∏ v ∈ α.support \ live, (fun z => (g v z) ^ (α v)) := by
      funext z
      simp only [Finset.prod_apply]
    rw [hprod]
    have hmem := prod_mem_lowDegree (R := R) (ι := τ) (α.support \ live) (a := 0)
      (f := fun v z => (g v z) ^ (α v)) fun v hv => by
        obtain ⟨c, hc⟩ := hconst v (mem_sdiff.1 hv).2
        rw [hc]
        exact const_mem_lowDegree 0 (c ^ α v)
    simpa only [mul_zero] using hmem
  have h1 : (fun z : τ → Bool => ∏ v ∈ α.support ∩ live, (g v z) ^ (α v)) ∈
      lowDegree R τ #(α.support ∩ live) := by
    have hprod : (fun z : τ → Bool => ∏ v ∈ α.support ∩ live, (g v z) ^ (α v)) =
        ∏ v ∈ α.support ∩ live, (fun z => (g v z) ^ (α v)) := by
      funext z
      simp only [Finset.prod_apply]
    rw [hprod]
    have hmem := prod_mem_lowDegree (R := R) (ι := τ) (α.support ∩ live) (a := 1)
      (f := fun v z => (g v z) ^ (α v)) fun v hv => by
        obtain ⟨c₀, c₁, j, hj⟩ := hlive v (mem_inter.1 hv).2
        rw [hj]
        exact affine_bit_pow_mem_lowDegree c₀ c₁ j (α v)
    simpa only [mul_one] using hmem
  simpa only [zero_add] using mul_mem_lowDegree h0 h1

/-- If every monomial `α ∈ p.support` either vanishes under `g` or has at most `d` variables in
`live`, then evaluating `p` at `g · z` lies in `BitString.lowDegree R τ d`. -/
private theorem eval_restrict_mem_lowDegree {R : Type*} [CommRing R] {σ τ : Type*}
    [DecidableEq σ] (p : MvPolynomial σ R) (g : σ → (τ → Bool) → R) (live : Finset σ)
    (hconst : ∀ v ∉ live, ∃ c : R, g v = fun _ => c)
    (hlive : ∀ v ∈ live, ∃ (c₀ c₁ : R) (j : τ), g v = fun z => encodeBit c₀ c₁ (z j))
    (d : ℕ)
    (hdeg : ∀ α ∈ p.support,
      (∃ v ∈ α.support, ∀ z, g v z = 0) ∨ #(α.support ∩ live) ≤ d) :
    (fun z : τ → Bool => MvPolynomial.eval (fun v => g v z) p) ∈ lowDegree R τ d := by
  have heq : (fun z : τ → Bool => MvPolynomial.eval (fun v => g v z) p) =
      ∑ α ∈ p.support, p.coeff α • (fun z => ∏ v ∈ α.support, (g v z) ^ (α v)) := by
    funext z
    rw [MvPolynomial.eval_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  refine sum_mem_lowDegree p.support fun α hα => Submodule.smul_mem _ _ ?_
  rcases hdeg α hα with ⟨v, hv, hv0⟩ | hle
  · have hzero : (fun z : τ → Bool => ∏ w ∈ α.support, (g w z) ^ (α w)) = fun _ => 0 := by
      funext z
      refine Finset.prod_eq_zero hv ?_
      rw [hv0 z]
      exact zero_pow (Finsupp.mem_support_iff.1 hv)
    rw [hzero]
    exact const_mem_lowDegree d 0
  · exact lowDegree_mono hle (eval_monomial_restrict_mem_lowDegree g live hconst hlive α)

/-- Exact binomial ratio inequality in `ℕ`:
`Nat.choose (m - r) (k - r) * m ^ r ≤ k ^ r * Nat.choose m k` for all `r ≤ k ≤ m`. -/
private theorem choose_sub_mul_pow_le (m k : ℕ) : ∀ r : ℕ, r ≤ k → k ≤ m →
    Nat.choose (m - r) (k - r) * m ^ r ≤ k ^ r * Nat.choose m k
  | 0, _, _ => by simp only [Nat.sub_zero, pow_zero, mul_one, one_mul, le_refl]
  | r + 1, hrk, hkm => by
    have ih := choose_sub_mul_pow_le m k r (Nat.le_of_succ_le hrk) hkm
    have hmr_pos : 0 < m - r := by omega
    have hkr_pos : 0 < k - r := by omega
    have hid : (m - r) * Nat.choose (m - (r + 1)) (k - (r + 1)) =
        (k - r) * Nat.choose (m - r) (k - r) := by
      have h1 : m - r = (m - (r + 1)) + 1 := by omega
      have h2 : k - r = (k - (r + 1)) + 1 := by omega
      rw [h1, h2]
      simpa only [mul_comm] using Nat.add_one_mul_choose_eq (m - (r + 1)) (k - (r + 1))
    have hcross : (k - r) * m ≤ (m - r) * k := by
      zify [Nat.le_of_succ_le hrk, (Nat.le_of_succ_le hrk).trans hkm]
      have hkm' : (k : ℤ) ≤ (m : ℤ) := Nat.cast_le.2 hkm
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
      nlinarith
    have hmul : (m - r) * (Nat.choose (m - (r + 1)) (k - (r + 1)) * m ^ (r + 1)) ≤
        (m - r) * (k ^ (r + 1) * Nat.choose m k) := by
      calc (m - r) * (Nat.choose (m - (r + 1)) (k - (r + 1)) * m ^ (r + 1))
          = ((m - r) * Nat.choose (m - (r + 1)) (k - (r + 1))) * (m ^ r * m) := by
            rw [pow_succ]; ring
        _ = ((k - r) * Nat.choose (m - r) (k - r)) * (m ^ r * m) := by rw [hid]
        _ = ((k - r) * m) * (Nat.choose (m - r) (k - r) * m ^ r) := by ring
        _ ≤ ((m - r) * k) * (k ^ r * Nat.choose m k) := Nat.mul_le_mul hcross ih
        _ = (m - r) * (k ^ (r + 1) * Nat.choose m k) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul hmr_pos

/-- Counting `k`-subsets containing a fixed `r`-subset `T ⊆ Fin m`. -/
private theorem card_powersetCard_filter_subset {m k : ℕ} (T : Finset (Fin m)) (hTk : #T ≤ k) :
    #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A) =
      Nat.choose (m - #T) (k - #T) := by
  have hbij :
      #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A) =
        #((univ \ T).powersetCard (k - #T)) := by
    refine Finset.card_bij (fun A _ => A \ T) ?_ ?_ ?_
    · intro A hA
      simp only [mem_filter, mem_powersetCard] at hA ⊢
      refine ⟨sdiff_subset_sdiff hA.1.1 Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hA.2, hA.1.2]
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [mem_filter] at hA₁ hA₂
      rw [← Finset.sdiff_union_of_subset hA₁.2, ← Finset.sdiff_union_of_subset hA₂.2, heq]
    · intro B hB
      rw [mem_powersetCard] at hB
      have hdisj : Disjoint B T := Finset.disjoint_of_subset_left hB.1 sdiff_disjoint
      refine ⟨B ∪ T, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hB.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin]

/-- Uniform `k`-subset intersection bound: the number of `k`-subsets `A ⊆ Fin m` meeting `V` in at
least `r` elements satisfies
`#{A | r ≤ #(V ∩ A)} * m ^ r ≤ Nat.choose (#V) r * k ^ r * Nat.choose m k`. -/
private theorem card_powersetCard_inter_ge_le {m k r : ℕ} (V : Finset (Fin m))
    (hrk : r ≤ k) (hkm : k ≤ m) :
    #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => r ≤ #(V ∩ A)) * m ^ r ≤
      Nat.choose (#V) r * k ^ r * Nat.choose m k := by
  have hcount :
      #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => r ≤ #(V ∩ A)) ≤
        ∑ T ∈ V.powersetCard r,
          #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A) := by
    have hsub :
        ((univ : Finset (Fin m)).powersetCard k |>.filter fun A => r ≤ #(V ∩ A)) ⊆
          (V.powersetCard r).biUnion fun T =>
            ((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A) := by
      intro A hA
      simp only [mem_filter, mem_biUnion, mem_powersetCard] at hA ⊢
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hA.2
      exact ⟨T, ⟨hTsub.trans inter_subset_left, hTcard⟩, hA.1, hTsub.trans inter_subset_right⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum :
      ∑ T ∈ V.powersetCard r,
          #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A) =
        Nat.choose (#V) r * Nat.choose (m - r) (k - r) := by
    calc ∑ T ∈ V.powersetCard r,
            #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A)
        = ∑ _T ∈ V.powersetCard r, Nat.choose (m - r) (k - r) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hcard : #T = r := (mem_powersetCard.1 hT).2
          rw [card_powersetCard_filter_subset T (hcard.le.trans hrk), hcard]
      _ = Nat.choose (#V) r * Nat.choose (m - r) (k - r) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  calc #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => r ≤ #(V ∩ A)) * m ^ r
      ≤ (Nat.choose (#V) r * Nat.choose (m - r) (k - r)) * m ^ r :=
        Nat.mul_le_mul_right _ (hsum ▸ hcount)
    _ = Nat.choose (#V) r * (Nat.choose (m - r) (k - r) * m ^ r) := by ring
    _ ≤ Nat.choose (#V) r * (k ^ r * Nat.choose m k) :=
        Nat.mul_le_mul_left _ (choose_sub_mul_pow_le m k r hrk hkm)
    _ = Nat.choose (#V) r * k ^ r * Nat.choose m k := by ring

/-- Uniform `k`-subset containment bound: if `r ≤ #V`, the number of `k`-subsets `A ⊆ Fin m`
containing `V` satisfies `#{A | V ⊆ A} * m ^ r ≤ k ^ r * Nat.choose m k`. -/
private theorem card_powersetCard_subset_le {m k r : ℕ} (V : Finset (Fin m))
    (hrV : r ≤ #V) (hrk : r ≤ k) (hkm : k ≤ m) :
    #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => V ⊆ A) * m ^ r ≤
      k ^ r * Nat.choose m k := by
  obtain ⟨T, hTV, hTcard⟩ := Finset.exists_subset_card_eq hrV
  have hle :
      #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => V ⊆ A) ≤
        #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A) :=
    Finset.card_le_card fun A hA => by
      simp only [mem_filter] at hA ⊢
      exact ⟨hA.1, hTV.trans hA.2⟩
  rw [card_powersetCard_filter_subset T (hTcard.le.trans hrk), hTcard] at hle
  exact (Nat.mul_le_mul_right _ hle).trans (choose_sub_mul_pow_le m k r hrk hkm)

/-- Elementary Stirling-free upper bound `(Nat.choose D r : ℝ) * r ^ r ≤ (3 * D) ^ r`. -/
private theorem choose_mul_pow_le_three_pow (D r : ℕ) :
    (Nat.choose D r : ℝ) * (r : ℝ) ^ r ≤ (3 * (D : ℝ)) ^ r := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  have hdesc : (Nat.factorial r : ℝ) * (Nat.choose D r : ℝ) ≤ (D : ℝ) ^ r := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose D r).symm.le.trans
      (Nat.descFactorial_le_pow D r)
  have hexp : (r : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ (3 : ℝ) ^ r := by
    calc (r : ℝ) ^ r / (Nat.factorial r : ℝ)
        ≤ Real.exp (r : ℝ) := Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
      _ = (Real.exp 1) ^ r := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ (3 : ℝ) ^ r := pow_le_pow_left₀ (Real.exp_pos 1).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) r
  calc (Nat.choose D r : ℝ) * (r : ℝ) ^ r
      = ((Nat.factorial r : ℝ) * (Nat.choose D r : ℝ)) * ((r : ℝ) ^ r / (Nat.factorial r : ℝ)) := by
        field_simp [hfac_pos.ne']
    _ ≤ (D : ℝ) ^ r * (3 : ℝ) ^ r :=
        mul_le_mul hdesc hexp (by positivity) (by positivity)
    _ = (3 * (D : ℝ)) ^ r := by rw [← mul_pow, mul_comm]

/-- Shared Schwartz–Zippel error lower bound on a `k`-dimensional subcube `A → Bool`: if
`Q ∈ lowDegree R A (r - 1)` is nonzero at `z₀`, and every `z ≠ z₀` with `Q z ≠ 0` satisfies
`err z = 1`, then `2 ^ (k - r) ≤ ∑ z, err z`. -/
private theorem sum_err_ge_two_pow_sub_of_lowDegree {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {k r : ℕ} (hcard : Fintype.card ι = k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {Q : (ι → Bool) → R} (hQ : Q ∈ lowDegree R ι (r - 1))
    {z₀ : ι → Bool} (hQz₀ : Q z₀ ≠ 0)
    {err : (ι → Bool) → ℝ} (herr01 : ∀ z, err z = 0 ∨ err z = 1)
    (herr_of : ∀ z, z ≠ z₀ → Q z ≠ 0 → err z = 1) :
    (2 : ℝ) ^ (k - r) ≤ ∑ z : ι → Bool, err z := by
  classical
  have hsz : 2 ^ (k - (r - 1)) ≤ #(univ.filter fun z : ι → Bool => Q z ≠ 0) := by
    have h := card_ne_zero_ge_of_mem_lowDegree hQ ⟨z₀, hQz₀⟩
    rwa [hcard] at h
  have hsub :
      ((univ.filter fun z : ι → Bool => Q z ≠ 0).erase z₀) ⊆
        (univ.filter fun z : ι → Bool => err z = 1) := by
    intro z hz
    rw [mem_erase, mem_filter] at hz
    exact mem_filter.2 ⟨mem_univ _, herr_of z hz.1 hz.2.2⟩
  have h1 : 2 ^ (k - r) + 1 ≤ 2 ^ (k - (r - 1)) := by
    have hexp : k - (r - 1) = (k - r) + 1 := by omega
    rw [hexp, pow_succ]
    have hpos : 1 ≤ 2 ^ (k - r) := Nat.one_le_two_pow
    omega
  have h2 := Finset.pred_card_le_card_erase (s := univ.filter fun z : ι → Bool => Q z ≠ 0) (a := z₀)
  have hcard_err : 2 ^ (k - r) ≤ #(univ.filter fun z : ι → Bool => err z = 1) := by
    have h3 : 2 ^ (k - r) ≤ #((univ.filter fun z : ι → Bool => Q z ≠ 0).erase z₀) := by omega
    exact h3.trans (Finset.card_le_card hsub)
  have hsum_eq : ∑ z : ι → Bool, err z = (#(univ.filter fun z : ι → Bool => err z = 1) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases herr01 z with h0 | h1
    · rw [h0, ite_eq_right (by norm_num), Nat.cast_zero]
    · rw [h1, ite_eq_left rfl, Nat.cast_one]
  rw [hsum_eq]
  exact_mod_cast hcard_err

/-- Every probabilistic polynomial has nonnegative worst-case error bound. -/
private theorem probPoly_error_nonneg {R : Type*} [CommRing R] {σ : Type*}
    {a b : R} {f : (σ → Bool) → Bool} {ε : ℝ} (P : ProbPoly R σ)
    (herr : P.ComputesWithError a b f ε) (x₀ : σ → Bool) : 0 ≤ ε :=
  (Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact le_rfl
    · exact P.weight_nonneg ω).trans (herr x₀)

/-- Shared subcube average-error upper bound: for any family `lift` of `k`-subcubes, summing the
error indicator of `P` over `A ∈ powersetCard k`, `z : A → Bool`, and `ω : P.Seed` is at most
`#subs * 2 ^ k * ε`. -/
private theorem sum_subcube_errInd_le {R : Type*} [CommRing R] {σ : Type*}
    {a b : R} {f : (σ → Bool) → Bool} {m k : ℕ} {ε : ℝ} (P : ProbPoly R σ)
    (herr : P.ComputesWithError a b f ε)
    (lift : (A : Finset (Fin m)) → (A → Bool) → (σ → Bool)) :
    open Classical in
    ∑ A ∈ (univ : Finset (Fin m)).powersetCard k, ∑ z : A → Bool, ∑ ω : P.Seed,
      P.weight ω *
        (if MvPolynomial.eval (encodeBits a b (lift A z)) (P.poly ω) = encodeBit a b (f (lift A z))
          then (0 : ℝ) else 1) ≤
      (#((univ : Finset (Fin m)).powersetCard k) : ℝ) * (2 : ℝ) ^ k * ε := by
  classical
  calc ∑ A ∈ (univ : Finset (Fin m)).powersetCard k, ∑ z : A → Bool, ∑ ω : P.Seed,
          P.weight ω *
            (if MvPolynomial.eval (encodeBits a b (lift A z)) (P.poly ω) =
                encodeBit a b (f (lift A z)) then (0 : ℝ) else 1)
      = ∑ A ∈ (univ : Finset (Fin m)).powersetCard k, ∑ z : A → Bool,
          P.errorProb a b f (lift A z) := by
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun z _ => ?_
        simp only [ProbPoly.errorProb]
        refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    _ ≤ ∑ _A ∈ (univ : Finset (Fin m)).powersetCard k, ∑ _z : _ → Bool, ε :=
        Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun z _ => herr (lift A z)
    _ = ∑ _A ∈ (univ : Finset (Fin m)).powersetCard k, (2 : ℝ) ^ k * ε := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hcardA : #A = k := (mem_powersetCard.1 hA).2
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, hcardA, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = (#((univ : Finset (Fin m)).powersetCard k) : ℝ) * (2 : ℝ) ^ k * ε := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Shared scaling helper dividing `c * m ^ r ≤ A * k ^ r * #subs` by `m ^ r`. -/
private theorem real_le_mul_div_pow {c A k m s : ℝ} {r : ℕ} (hm : 0 < m)
    (h : c * m ^ r ≤ A * k ^ r * s) :
    c ≤ A * (k / m) ^ r * s := by
  have hmr_pos : (0 : ℝ) < m ^ r := pow_pos hm r
  rw [div_pow]
  calc c = c * m ^ r / m ^ r := by field_simp [hmr_pos.ne']
    _ ≤ A * k ^ r * s / m ^ r := div_le_div_of_nonneg_right h hmr_pos.le
    _ = A * (k ^ r / m ^ r) * s := by ring

/-- Shared tail helper: `F * x ^ r ≤ 1 / 8` when `0 ≤ x ≤ 1/2`, `0 < F`, and `8 * F ≤ 2 ^ r`. -/
private theorem mul_pow_le_eighth {F x : ℝ} {r : ℕ} (hF : 0 < F) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / 2) (h2r : 8 * F ≤ (2 : ℝ) ^ r) :
    F * x ^ r ≤ 1 / 8 := by
  calc F * x ^ r
      ≤ F * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx r) hF.le
    _ = F / (2 : ℝ) ^ r := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ F / (8 * F) := div_le_div_of_nonneg_left hF.le (by positivity) h2r
    _ = 1 / 8 := by field_simp [hF.ne']

/-- Ceiling-log threshold guaranteeing `8 * F ≤ 2 ^ rMin`. -/
private theorem eight_mul_le_two_pow_rMin (F : ℝ) :
    8 * F ≤ (2 : ℝ) ^ (Nat.clog 2 (⌈8 * F⌉₊ + 1) + 3) := by
  have h1 : (⌈8 * F⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 (⌈8 * F⌉₊ + 1) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (⌈8 * F⌉₊ + 1)
  have h2 : 8 * F ≤ (⌈8 * F⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : (2 : ℝ) ^ Nat.clog 2 (⌈8 * F⌉₊ + 1) ≤ (2 : ℝ) ^ (Nat.clog 2 (⌈8 * F⌉₊ + 1) + 3) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ 3)
  linarith

/-- Lower bound `e * n / (3 * c) ≤ ⌊e * n / (2 * c)⌋₊` whenever `9 ≤ e * n / (2 * c)`. -/
private theorem floor_half_ge_third {e n c : ℝ} (hge : 9 ≤ e * n / (2 * c)) :
    e * n / (3 * c) ≤ (⌊e * n / (2 * c)⌋₊ : ℝ) := by
  have hfl : e * n / (2 * c) - 1 < (⌊e * n / (2 * c)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have h3 : e * n / (3 * c) = e * n / (2 * c) - e * n / (6 * c) := by ring
  have h6 : e * n / (6 * c) = (e * n / (2 * c)) / 3 := by ring
  linarith

/-- Shared error-term bound `((2 : ℝ) ^ r + 1) * ε ≤ 1 / 4` when `r ≤ e * n / (2 * c)`,
`8 * F ≤ 2 ^ r`, `1 ≤ F`, and `ε ≤ F / 2 ^ (e * n / c)`. -/
private theorem term1_exp_le_quarter {r : ℕ} {e n c F ε : ℝ}
    (he : 0 < e) (hn : 0 < n) (hc : 0 < c) (hF1 : 1 ≤ F) (hε0 : 0 ≤ ε)
    (hr_upper : (r : ℝ) ≤ e * n / (2 * c))
    (h2r_ge : 8 * F ≤ (2 : ℝ) ^ r)
    (hε_le : ε ≤ F / (2 : ℝ) ^ (e * n / c)) :
    ((2 : ℝ) ^ r + 1) * ε ≤ 1 / 4 := by
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h2r_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (e * n / (2 * c)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_upper
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (e * n / (2 * c)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hpow_dbl : (2 : ℝ) ^ (e * n / c) =
      (2 : ℝ) ^ (e * n / (2 * c)) * (2 : ℝ) ^ (e * n / (2 * c)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  calc ((2 : ℝ) ^ r + 1) * ε
      ≤ (2 * (2 : ℝ) ^ (e * n / (2 * c))) * (F / (2 : ℝ) ^ (e * n / c)) :=
        mul_le_mul (by linarith) hε_le hε0 (by positivity)
    _ = 2 * F / (2 : ℝ) ^ (e * n / (2 * c)) := by
        rw [hpow_dbl]
        have hne : (2 : ℝ) ^ (e * n / (2 * c)) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ 2 * F / (2 : ℝ) ^ r := div_le_div_of_nonneg_left (by positivity) h2r_pos h2r_le
    _ ≤ 2 * F / (8 * F) := div_le_div_of_nonneg_left (by positivity) (by positivity) h2r_ge
    _ = 1 / 4 := by
        have hFne : F ≠ 0 := by linarith
        field_simp [hFne]; ring

/-- Shared sparsity bound `S ≤ F * ((2 : ℝ) ^ (3 * d / e)) ^ r` from `S ≤ F * 2 ^ (d * n / c)`
and `e * n / (3 * c) ≤ r`. -/
private theorem sparsity_le_mul_rpow_r {S r : ℕ} {d e n c F : ℝ}
    (hd : 0 < d) (he : 0 < e) (hc : 0 < c) (hF0 : 0 ≤ F)
    (hS_le : (S : ℝ) ≤ F * (2 : ℝ) ^ (d * n / c))
    (hr_lower : e * n / (3 * c) ≤ (r : ℝ)) :
    (S : ℝ) ≤ F * ((2 : ℝ) ^ (3 * d / e)) ^ r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine hS_le.trans ?_
  gcongr
  · norm_num
  · calc d * n / c = (3 * d / e) * (e * n / (3 * c)) := by field_simp [he.ne', hc.ne']
      _ ≤ (3 * d / e) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_lower (by positivity)

/-! ### 3. Basis-independent `AND_m` sparsity–degree–error LB (ITCS 2025, Theorems 3 & 16) -/

/-- Lift an assignment `z : A → Bool` on a subset `A ⊆ Fin m` to `BitString m` by setting all
coordinates outside `A` to `true`. -/
private def liftTrue {m : ℕ} (A : Finset (Fin m)) (z : A → Bool) : BitString m :=
  fun i => if h : i ∈ A then z ⟨i, h⟩ else true

private theorem andBool_liftTrue {m : ℕ} (A : Finset (Fin m)) (z : A → Bool) :
    andBool m (liftTrue A z) = decide (∀ j : A, z j = true) := by
  rw [andBool, decide_eq_decide]
  constructor
  · intro h j
    have hj := h j.val
    simpa only [liftTrue, dite_eq_left j.property] using hj
  · intro h i
    by_cases hi : i ∈ A
    · simpa only [liftTrue, dite_eq_left hi] using h ⟨i, hi⟩
    · simp only [liftTrue, dite_eq_right hi]

private theorem andBool_good_subcube_err_lb {R : Type*} [CommRing R] {a b : R} (hab : a ≠ b)
    {m k r : ℕ} (p : MvPolynomial (Fin m) R) (A : Finset (Fin m)) (hcardA : #A = k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hOne : MvPolynomial.eval (encodeBits a b (fun _ => true)) p = b)
    (hDeg : ∀ α ∈ p.support, #(α.support ∩ A) < r) :
    open Classical in
    (2 : ℝ) ^ (k - r) ≤ ∑ z : A → Bool,
      (if MvPolynomial.eval (encodeBits a b (liftTrue A z)) p =
          encodeBit a b (andBool m (liftTrue A z)) then (0 : ℝ) else 1) := by
  classical
  have hcardA' : Fintype.card A = k := by rw [Fintype.card_coe, hcardA]
  let Q : (A → Bool) → R := fun z => MvPolynomial.eval (encodeBits a b (liftTrue A z)) p - a
  have hQ_mem : Q ∈ lowDegree R A (r - 1) := by
    refine Submodule.sub_mem _ ?_ (const_mem_lowDegree (r - 1) a)
    refine eval_restrict_mem_lowDegree p
      (fun v z => encodeBit a b (liftTrue A z v)) A ?_ ?_ (r - 1) ?_
    · intro v hv
      exact ⟨b, funext fun z => by simp only [liftTrue, dite_eq_right hv, encodeBit_true]⟩
    · intro v hv
      exact ⟨a, b, ⟨v, hv⟩, funext fun z => by simp only [liftTrue, dite_eq_left hv]⟩
    · intro α hα; exact Or.inr (Nat.le_sub_one_of_lt (hDeg α hα))
  have hQ_ne : Q (fun _ => true) ≠ 0 := by
    have hlift : liftTrue A (fun _ => true) = fun _ => true := by
      funext i; simp only [liftTrue, dite_eq_ite, ite_self]
    change MvPolynomial.eval (encodeBits a b (liftTrue A (fun _ => true))) p - a ≠ 0
    rw [hlift, hOne]; exact sub_ne_zero.2 hab.symm
  refine sum_err_ge_two_pow_sub_of_lowDegree hcardA' hr1 hrk hQ_mem hQ_ne ?_ ?_
  · intro z; split_ifs <;> simp only [or_true, true_or]
  · intro z hz hQz
    have hnotall : ¬ ∀ j : A, z j = true := fun hall => hz (funext hall)
    have hand : andBool m (liftTrue A z) = false := by
      rw [andBool_liftTrue]; exact decide_eq_false hnotall
    simp only [hand, encodeBit_false, ite_eq_right (sub_ne_zero.1 hQz)]

private theorem andBool_badDeg_card_le {R : Type*} [CommRing R] {m S D k r : ℕ}
    (p : MvPolynomial (Fin m) R) (hS : p.support.card ≤ S) (hD : p.totalDegree ≤ D)
    (hm_pos : 0 < m) (hrk : r ≤ k) (hkm : k ≤ m) :
    open Classical in
    (#(((univ : Finset (Fin m)).powersetCard k).filter fun A =>
        ¬ ∀ α ∈ p.support, #(α.support ∩ A) < r) : ℝ) ≤
      (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (m : ℝ)) ^ r *
        (#((univ : Finset (Fin m)).powersetCard k) : ℝ) := by
  classical
  let subs : Finset (Finset (Fin m)) := (univ : Finset (Fin m)).powersetCard k
  have hsub_union :
      (subs.filter fun A => ¬ ∀ α ∈ p.support, #(α.support ∩ A) < r) ⊆
        p.support.biUnion fun α => subs.filter fun A => r ≤ #(α.support ∩ A) := by
    intro A hA
    simp only [mem_filter, not_forall, not_lt, mem_biUnion] at hA ⊢
    obtain ⟨α, hα, hge⟩ := hA.2
    exact ⟨α, hα, hA.1, hge⟩
  have hcard_nat :
      #(subs.filter fun A => ¬ ∀ α ∈ p.support, #(α.support ∩ A) < r) * m ^ r ≤
        S * Nat.choose D r * k ^ r * Nat.choose m k := by
    calc #(subs.filter fun A => ¬ ∀ α ∈ p.support, #(α.support ∩ A) < r) * m ^ r
        ≤ (∑ α ∈ p.support, #(subs.filter fun A => r ≤ #(α.support ∩ A))) * m ^ r :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_union).trans Finset.card_biUnion_le)
      _ = ∑ α ∈ p.support, #(subs.filter fun A => r ≤ #(α.support ∩ A)) * m ^ r := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _α ∈ p.support, Nat.choose D r * k ^ r * Nat.choose m k := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hαD : #α.support ≤ D := by
            have hle1 : #α.support ≤ α.sum fun _ e => e := by
              calc #α.support = ∑ _i ∈ α.support, 1 := by
                    simp only [Finset.sum_const, smul_eq_mul, mul_one]
                _ ≤ ∑ i ∈ α.support, α i := Finset.sum_le_sum fun i hi =>
                    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
            exact hle1.trans
              ((Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hα).trans hD)
          exact (card_powersetCard_inter_ge_le α.support hrk hkm).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose r hαD)))
      _ = p.support.card * (Nat.choose D r * k ^ r * Nat.choose m k) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * (Nat.choose D r * k ^ r * Nat.choose m k) := Nat.mul_le_mul_right _ hS
      _ = S * Nat.choose D r * k ^ r * Nat.choose m k := by ring
  have hsubs_card : (#subs : ℝ) = (Nat.choose m k : ℝ) := by
    simp only [subs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine real_le_mul_div_pow (Nat.cast_pos.2 hm_pos) ?_
  rw [hsubs_card]
  exact_mod_cast hcard_nat

private theorem card_powersetCard_fin_real (n k : ℕ) :
    (#((univ : Finset (Fin n)).powersetCard k) : ℝ) = (Nat.choose n k : ℝ) := by
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem sum_ite_not_eq_mul_card_filter {α : Type*} (s : Finset α) (w : ℝ)
    (p : α → Prop) [DecidablePred p] :
    ∑ a ∈ s, (if p a then (0 : ℝ) else w) = w * (#(s.filter fun a => ¬ p a) : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    split_ifs <;> simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one]

private theorem div_pow_le_of_subcube_lb {M lhs ε : ℝ} {k r : ℕ} (hM : 0 < M) (hrk : r ≤ k)
    (hlow : M * lhs * (2 : ℝ) ^ (k - r) ≤ M * (2 : ℝ) ^ k * ε) :
    lhs ≤ (2 : ℝ) ^ r * ε := by
  have hpow_split : (2 : ℝ) ^ k = (2 : ℝ) ^ r * (2 : ℝ) ^ (k - r) := by
    rw [← pow_add, Nat.add_sub_of_le hrk]
  refine le_of_mul_le_mul_right ?_ (mul_pos hM (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - r)))
  calc lhs * (M * (2 : ℝ) ^ (k - r)) = M * lhs * (2 : ℝ) ^ (k - r) := by ring
    _ ≤ M * (2 : ℝ) ^ k * ε := hlow
    _ = (2 : ℝ) ^ r * ε * (M * (2 : ℝ) ^ (k - r)) := by
        rw [hpow_split]
        ring

private theorem card_powersetCard_fin_pos {n k : ℕ} (hkn : k ≤ n) :
    (0 : ℝ) < (#((univ : Finset (Fin n)).powersetCard k) : ℝ) := by
  rw [card_powersetCard_fin_real]
  exact Nat.cast_pos.2 (Nat.choose_pos hkn)

/-- **Exact finite sparsity–degree–error tradeoff for `AND_m` over every commutative ring `R` and
every basis `{a, b}` (`a ≠ b`):** for all `1 ≤ r ≤ k ≤ m`,
`1 ≤ (2 ^ r + 1) * ε + S * Nat.choose D r * (k / m) ^ r`. -/
theorem andBool_sparsity_degree_error_tradeoff {R : Type*} [CommRing R] {a b : R} (hab : a ≠ b)
    {m S D k r : ℕ} {ε : ℝ} (P : ProbPoly R (Fin m))
    (hS : P.SparsityLe S) (hD : P.DegreeLe D)
    (herr : P.ComputesWithError a b (andBool m) ε)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hkm : k ≤ m) :
    1 ≤ ((2 : ℝ) ^ r + 1) * ε + (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (m : ℝ)) ^ r := by
  classical
  let subs : Finset (Finset (Fin m)) := (univ : Finset (Fin m)).powersetCard k
  have hsubs_pos : (0 : ℝ) < (#subs : ℝ) := card_powersetCard_fin_pos hkm
  let errInd (ω : P.Seed) (x : BitString m) : ℝ :=
    if MvPolynomial.eval (encodeBits a b x) (P.poly ω) = encodeBit a b (andBool m x)
      then 0 else 1
  have havg_upper := sum_subcube_errInd_le (k := k) P herr liftTrue
  let goodDeg (ω : P.Seed) (A : Finset (Fin m)) : Prop :=
    ∀ α ∈ (P.poly ω).support, #(α.support ∩ A) < r
  let goodOne (ω : P.Seed) : Prop :=
    MvPolynomial.eval (encodeBits a b (fun _ => true)) (P.poly ω) = b
  set badFrac : ℝ := (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (m : ℝ)) ^ r
  have hε0 : 0 ≤ ε := probPoly_error_nonneg P herr (fun _ => true)
  by_cases hbad1 : 1 ≤ badFrac
  · nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) r]
  · push Not at hbad1
    have hsum_good_A : ∀ ω : P.Seed, P.weight ω ≠ 0 → goodOne ω →
        (#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r) ≤
          ∑ A ∈ subs, ∑ z : A → Bool, errInd ω (liftTrue A z) := by
      intro ω hω hOne
      have hbad := andBool_badDeg_card_le (P.poly ω) (hS ω hω) (hD ω hω) (by omega) hrk hkm
      have hgood_lb : (#subs : ℝ) * (1 - badFrac) ≤ (#(subs.filter fun A => goodDeg ω A) : ℝ) := by
        have hpart := Finset.card_filter_add_card_filter_not (s := subs) (p := goodDeg ω)
        cast_linarith [hbad, hpart]
      calc (#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r)
          ≤ (#(subs.filter fun A => goodDeg ω A) : ℝ) * (2 : ℝ) ^ (k - r) :=
            mul_le_mul_of_nonneg_right hgood_lb (by positivity)
        _ = ∑ _A ∈ subs.filter fun A => goodDeg ω A, (2 : ℝ) ^ (k - r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ subs.filter fun A => goodDeg ω A, ∑ z : A → Bool, errInd ω (liftTrue A z) :=
            Finset.sum_le_sum fun A hA => andBool_good_subcube_err_lb hab (P.poly ω) A
              (mem_powersetCard.1 (mem_filter.1 hA).1).2 hr1 hrk hOne (mem_filter.1 hA).2
        _ ≤ ∑ A ∈ subs, ∑ z : A → Bool, errInd ω (liftTrue A z) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => by
                dsimp only [errInd]
                split_ifs <;> norm_num
    have hweight_goodOne : 1 - ε ≤ ∑ ω ∈ univ with goodOne ω, P.weight ω := by
      have h1 := herr (fun _ => true)
      have hand1 : andBool m (fun _ => true) = true := by
        simp only [andBool, decide_eq_true_eq, implies_true]
      have hsplit : ∑ ω : P.Seed, P.weight ω =
          (∑ ω ∈ univ with goodOne ω, P.weight ω) +
            P.errorProb a b (andBool m) (fun _ => true) := by
        simp only [ProbPoly.errorProb, hand1, encodeBit_true, goodOne, Finset.sum_filter,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : MvPolynomial.eval (encodeBits a b fun _ => true) (P.poly ω) = b <;>
          simp only [h, ↓reduceIte, add_zero, zero_add]
      linarith [P.sum_weight_eq_one]
    have hswap' :
        ∑ A ∈ subs, ∑ z : A → Bool, ∑ ω : P.Seed, P.weight ω * errInd ω (liftTrue A z) =
          ∑ ω : P.Seed, P.weight ω * ∑ A ∈ subs, ∑ z : A → Bool, errInd ω (liftTrue A z) := by
      calc _ = ∑ A ∈ subs, ∑ ω : P.Seed, P.weight ω * ∑ z : A → Bool, errInd ω (liftTrue A z) :=
            Finset.sum_congr rfl fun A _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ ω : P.Seed, ∑ A ∈ subs, P.weight ω * ∑ z : A → Bool, errInd ω (liftTrue A z) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
    have hlow : (#subs : ℝ) * ((1 - ε) * (1 - badFrac)) * (2 : ℝ) ^ (k - r) ≤
        (#subs : ℝ) * (2 : ℝ) ^ k * ε := by
      have hstep : (1 - ε) * ((#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r)) ≤
          ∑ ω : P.Seed, P.weight ω * ∑ A ∈ subs, ∑ z : A → Bool, errInd ω (liftTrue A z) := by
        calc (1 - ε) * ((#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r))
            ≤ (∑ ω ∈ univ with goodOne ω, P.weight ω) *
                ((#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r)) :=
              mul_le_mul_of_nonneg_right hweight_goodOne (by
                have hnb : 0 ≤ 1 - badFrac := by linarith
                positivity)
          _ = ∑ ω ∈ univ with goodOne ω,
                P.weight ω * ((#subs : ℝ) * (1 - badFrac) * (2 : ℝ) ^ (k - r)) := Finset.sum_mul ..
          _ ≤ ∑ ω ∈ univ with goodOne ω,
                P.weight ω * ∑ A ∈ subs, ∑ z : A → Bool, errInd ω (liftTrue A z) := by
              refine Finset.sum_le_sum fun ω hω => ?_
              by_cases hw0 : P.weight ω = 0
              · simp only [hw0, zero_mul, le_refl]
              · exact mul_le_mul_of_nonneg_left
                  (hsum_good_A ω hw0 (mem_filter.1 hω).2) (P.weight_nonneg ω)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
              mul_nonneg (P.weight_nonneg ω) (Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => by
                  dsimp only [errInd]
                  split_ifs <;> norm_num)
      linarith [hswap', havg_upper]
    have hdiv := div_pow_le_of_subcube_lb hsubs_pos hrk hlow
    have hbad0 : 0 ≤ badFrac := by positivity
    nlinarith

/-- **Unbounded-sparsity degree–error lower bound for `AND_m`** over every commutative ring `R`
and every basis `{a, b}` (`a ≠ b`): whenever `D < m`, every degree-`≤ D` probabilistic polynomial
for `andBool m` has error `ε` satisfying `1 ≤ (2 ^ (D + 1) + 1) * ε`. -/
theorem andBool_degree_error_lb {R : Type*} [CommRing R] {a b : R} (hab : a ≠ b)
    {m D : ℕ} {ε : ℝ} (P : ProbPoly R (Fin m))
    (hD : P.DegreeLe D)
    (herr : P.ComputesWithError a b (andBool m) ε)
    (hDm : D < m) :
    1 ≤ ((2 : ℝ) ^ (D + 1) + 1) * ε := by
  have h := andBool_sparsity_degree_error_tradeoff hab P
    (fun ω _ => Finset.le_sup (f := fun ω' => (P.poly ω').support.card) (mem_univ ω)) hD herr
    (k := m) (r := D + 1) (Nat.succ_pos D) hDm le_rfl
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self D)] at h
  simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero] using h

/-- **Alman–Chattopadhyay–Williams (ITCS 2025, Theorems 3 & 16):** for every commutative ring `R`,
every distinct basis `a ≠ b : R`, and all `d ≥ 1` and `e > 0`, there exists `c ≥ 1` such that for
all sufficiently large `m`, `andBool m` has no `R`-probabilistic polynomial (with `a` = false,
`b` = true) simultaneously achieving sparsity `≤ 2 ^ (d * m / c)`, degree `≤ m / c`, and error
`≤ 2 ^ (-e * m / c)`. -/
theorem not_exists_probPoly_andBool {R : Type*} [CommRing R] {a b : R} (hab : a ≠ b)
    {d e : ℝ} (hd : 1 ≤ d) (he : 0 < e) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ {S D : ℕ} {ε : ℝ} (P : ProbPoly R (Fin m)),
        (S : ℝ) ≤ (2 : ℝ) ^ (d * (m : ℝ) / c) →
        (D : ℝ) ≤ (m : ℝ) / c →
        ε ≤ (2 : ℝ) ^ (-(e * (m : ℝ) / c)) →
        P.SparsityLe S →
        P.DegreeLe D →
        ¬ P.ComputesWithError a b (andBool m) ε := by
  have hd_pos : 0 < d := by linarith
  let K : ℝ := (18 / e) * (2 : ℝ) ^ (3 * d / e)
  have hK_pos : 0 < K := by positivity
  let p : ℝ := min (1 / 2) K⁻¹
  have hp_pos : 0 < p := lt_min (by norm_num) (inv_pos.2 hK_pos)
  have hp_half : p ≤ 1 / 2 := min_le_left _ _
  have hp_K : p * K ≤ 1 := by
    calc p * K ≤ K⁻¹ * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK_pos.le
      _ = 1 := inv_mul_cancel₀ hK_pos.ne'
  let c : ℝ := max 1 (e / p)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  have hep_le_c : e / p ≤ c := le_max_right _ _
  have hec_le_p : e / c ≤ p := by
    rw [div_le_iff₀ hc_pos]
    have h1 : e ≤ c * p := by
      have h2 := (div_le_iff₀ hp_pos).1 hep_le_c
      linarith
    linarith
  refine ⟨c, hc1, ⌈18 * c / e⌉₊ + 1, fun m hm S D ε P hS_bd hD_bd hε_bd hS hD herr => ?_⟩
  have hm_ge : 18 * c / e ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < 18 * c / e := by positivity
    linarith
  set r : ℕ := ⌊e * (m : ℝ) / (2 * c)⌋₊
  set k : ℕ := ⌊p * (m : ℝ)⌋₊
  have hem_ge : 9 ≤ e * (m : ℝ) / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ he).1 hm_ge
    linarith
  have hr_ge_3 : 3 ≤ r := by
    have : (3 : ℕ) ≤ ⌊e * (m : ℝ) / (2 * c)⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact this
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have hr_upper : (r : ℝ) ≤ e * (m : ℝ) / (2 * c) := Nat.floor_le (by positivity)
  have hr_lower : e * (m : ℝ) / (3 * c) ≤ (r : ℝ) := floor_half_ge_third hem_ge
  have hrk : r ≤ k := Nat.floor_mono (by
    have : e / (2 * c) ≤ p := by
      have h1 : e / (2 * c) = (e / c) / 2 := by ring
      linarith
    calc e * (m : ℝ) / (2 * c) = (e / (2 * c)) * (m : ℝ) := by ring
      _ ≤ p * (m : ℝ) := mul_le_mul_of_nonneg_right this hm_pos.le)
  have hkm : k ≤ m := Nat.floor_le_of_le (by nlinarith)
  have htrade := andBool_sparsity_degree_error_tradeoff hab P hS hD herr
    (by omega : 1 ≤ r) hrk hkm
  have hterm1 : ((2 : ℝ) ^ r + 1) * ε ≤ 1 / 4 := by
    have h2r_ge : 8 * (1 : ℝ) ≤ (2 : ℝ) ^ r := by
      have h3 : (2 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr_ge_3
      linarith
    refine term1_exp_le_quarter he hm_pos hc_pos le_rfl
      (probPoly_error_nonneg P herr fun _ => true) hr_upper h2r_ge ?_
    simpa only [Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num), one_div] using hε_bd
  have hterm2 : (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (m : ℝ)) ^ r ≤ 1 / 8 := by
    have hchoose_le : (Nat.choose D r : ℝ) ≤ (9 / e) ^ r := by
      have hDr : 3 * (D : ℝ) ≤ (9 / e) * (r : ℝ) := by
        calc 3 * (D : ℝ) ≤ 3 * ((m : ℝ) / c) := by linarith
          _ = (9 / e) * (e * (m : ℝ) / (3 * c)) := by field_simp [he.ne', hc_pos.ne']; ring
          _ ≤ (9 / e) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_lower (by positivity)
      have h2 : (Nat.choose D r : ℝ) * (r : ℝ) ^ r ≤ ((9 / e) ^ r) * (r : ℝ) ^ r :=
        (choose_mul_pow_le_three_pow D r).trans
          ((pow_le_pow_left₀ (by positivity) hDr r).trans_eq (mul_pow _ _ _))
      exact le_of_mul_le_mul_right h2 (pow_pos hr_pos r)
    have hkm_le : (k : ℝ) / (m : ℝ) ≤ p := (div_le_iff₀ hm_pos).2 (Nat.floor_le (by positivity))
    have hS_le : (S : ℝ) ≤ ((2 : ℝ) ^ (3 * d / e)) ^ r := by
      simpa only [one_mul] using sparsity_le_mul_rpow_r hd_pos he hc_pos zero_le_one
        (by simpa only [one_mul] using hS_bd) hr_lower
    have hbase : (2 : ℝ) ^ (3 * d / e) * (9 / e) * p ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ^ (3 * d / e) * (9 / e) * p = (p * K) / 2 := by simp only [K]; ring
      linarith
    calc (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (m : ℝ)) ^ r
        ≤ ((2 : ℝ) ^ (3 * d / e)) ^ r * (9 / e) ^ r * p ^ r := by gcongr
      _ = ((2 : ℝ) ^ (3 * d / e) * (9 / e) * p) ^ r := by rw [← mul_pow, ← mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hbase r
      _ ≤ (1 / 2 : ℝ) ^ (3 : ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_ge_3
      _ = 1 / 8 := by norm_num
  linarith

/-! ### 4. Degree-free exponential sparsity–error lower bounds for `DISJ_n` and `COMP_n`
(ITCS 2025, Theorems 4 & 5) -/

/-- Coordinate index projection `Fin n ⊕ Fin n → Fin n` collapsing `x_i` and `y_i` to `i`. -/
private def pairCoord {n : ℕ} : Fin n ⊕ Fin n → Fin n := Sum.elim id id

/-- Coordinate support of a monomial `α : (Fin n ⊕ Fin n) →₀ ℕ` projected to `Fin n`. -/
private def pairSupport {n : ℕ} (α : (Fin n ⊕ Fin n) →₀ ℕ) : Finset (Fin n) :=
  α.support.image pairCoord

/-- Embed `z : A → Bool` into `DISJ_n` by setting `(x_i, y_i) = (z i, true)` for `i ∈ A` and
`(x_i, y_i) = (false, false)` for `i ∉ A`. -/
private def liftDisj {n : ℕ} (A : Finset (Fin n)) (z : A → Bool) : (Fin n ⊕ Fin n) → Bool
  | .inl i => if h : i ∈ A then z ⟨i, h⟩ else false
  | .inr i => decide (i ∈ A)

private theorem disjBool_liftDisj {n : ℕ} (A : Finset (Fin n)) (z : A → Bool) :
    disjBool n (liftDisj A z) = decide (∀ j : A, z j = false) := by
  rw [disjBool, decide_eq_decide]
  constructor
  · intro h j
    have hj := h j.val
    simp only [liftDisj, dite_eq_left j.property, decide_eq_true j.property, Bool.and_true,
      Bool.not_eq_true'] at hj
    exact hj
  · intro h i
    by_cases hi : i ∈ A
    · simp only [liftDisj, dite_eq_left hi, decide_eq_true hi, Bool.and_true, h ⟨i, hi⟩,
        Bool.not_false]
    · simp only [liftDisj, dite_eq_right hi, Bool.false_and, Bool.not_false]

private theorem disjBool_good_subcube_err_lb {R : Type*} [CommRing R] {b : R} (hb : b ≠ 0)
    {n k r : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) R) (A : Finset (Fin n)) (hcardA : #A = k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hZero : MvPolynomial.eval (encodeBits 0 b (liftDisj A (fun _ => false))) p = b)
    (hDeg : ∀ α ∈ p.support, pairSupport α ⊆ A → #(pairSupport α) < r) :
    open Classical in
    (2 : ℝ) ^ (k - r) ≤ ∑ z : A → Bool,
      (if MvPolynomial.eval (encodeBits 0 b (liftDisj A z)) p =
          encodeBit 0 b (disjBool n (liftDisj A z)) then (0 : ℝ) else 1) := by
  classical
  have hcardA' : Fintype.card A = k := by rw [Fintype.card_coe, hcardA]
  let live : Finset (Fin n ⊕ Fin n) := A.image Sum.inl
  let Q : (A → Bool) → R := fun z => MvPolynomial.eval (encodeBits 0 b (liftDisj A z)) p
  have hQ_mem : Q ∈ lowDegree R A (r - 1) := by
    refine eval_restrict_mem_lowDegree p
      (fun v z => encodeBit 0 b (liftDisj A z v)) live ?_ ?_ (r - 1) ?_
    · intro v hv
      cases v with
      | inl i =>
        have hi : i ∉ A := fun h => hv (mem_image.2 ⟨i, h, rfl⟩)
        exact ⟨0, funext fun z => by simp only [liftDisj, dite_eq_right hi, encodeBit_false]⟩
      | inr i =>
        exact ⟨encodeBit 0 b (decide (i ∈ A)), funext fun z => by simp only [liftDisj]⟩
    · intro v hv
      rcases mem_image.1 hv with ⟨i, hi, rfl⟩
      exact ⟨0, b, ⟨i, hi⟩, funext fun z => by simp only [liftDisj, dite_eq_left hi]⟩
    · intro α hα
      by_cases hsub : pairSupport α ⊆ A
      · right
        have hcard_le : #(α.support ∩ live) ≤ #(pairSupport α) := by
          refine Finset.card_le_card_of_injOn pairCoord
            (fun _ hv => mem_image.2 ⟨_, (mem_inter.1 hv).1, rfl⟩) ?_
          intro v₁ hv₁ v₂ hv₂ heq
          rcases mem_image.1 (mem_inter.1 hv₁).2 with ⟨i₁, _, rfl⟩
          rcases mem_image.1 (mem_inter.1 hv₂).2 with ⟨i₂, _, rfl⟩
          simp only [pairCoord, Sum.elim_inl, id_eq] at heq
          rw [heq]
        exact hcard_le.trans (Nat.le_sub_one_of_lt (hDeg α hα hsub))
      · left
        obtain ⟨i, hi_mem, hi_notA⟩ := Finset.not_subset.1 hsub
        rcases mem_image.1 hi_mem with ⟨v, hv, hcoord⟩
        refine ⟨v, hv, fun z => ?_⟩
        cases v with
        | inl j =>
          simp only [pairCoord, Sum.elim_inl, id_eq] at hcoord; subst hcoord
          simp only [liftDisj, dite_eq_right hi_notA, encodeBit_false]
        | inr j =>
          simp only [pairCoord, Sum.elim_inr, id_eq] at hcoord; subst hcoord
          simp only [liftDisj, decide_eq_false hi_notA, encodeBit_false]
  have hQ_ne : Q (fun _ => false) ≠ 0 := by
    change MvPolynomial.eval (encodeBits 0 b (liftDisj A fun _ => false)) p ≠ 0
    rw [hZero]; exact hb
  refine sum_err_ge_two_pow_sub_of_lowDegree hcardA' hr1 hrk hQ_mem hQ_ne ?_ ?_
  · intro z; split_ifs <;> simp only [or_true, true_or]
  · intro z hz hQz
    dsimp only [Q] at hQz
    have hdisj : disjBool n (liftDisj A z) = false := by
      rw [disjBool_liftDisj]; exact decide_eq_false fun hall => hz (funext hall)
    simp only [hdisj, encodeBit_false, ite_eq_right hQz]

private theorem disjBool_badDeg_card_le {R : Type*} [CommRing R] {n S k r : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (hS : p.support.card ≤ S)
    (hn_pos : 0 < n) (hrk : r ≤ k) (hkn : k ≤ n) :
    open Classical in
    (#(((univ : Finset (Fin n)).powersetCard k).filter fun A =>
        ¬ ∀ α ∈ p.support, pairSupport α ⊆ A → #(pairSupport α) < r) : ℝ) ≤
      (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r * (#((univ : Finset (Fin n)).powersetCard k) : ℝ) := by
  classical
  let subs : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  have hsub_union :
      (subs.filter fun A => ¬ ∀ α ∈ p.support, pairSupport α ⊆ A → #(pairSupport α) < r) ⊆
        (p.support.filter fun α => r ≤ #(pairSupport α)).biUnion fun α =>
          subs.filter fun A => pairSupport α ⊆ A := by
    intro A hA
    simp only [mem_filter, not_forall, not_lt, mem_biUnion] at hA ⊢
    obtain ⟨α, hα, hsubA, hge⟩ := hA.2
    exact ⟨α, ⟨hα, hge⟩, hA.1, hsubA⟩
  have hcard_nat :
      #(subs.filter fun A => ¬ ∀ α ∈ p.support, pairSupport α ⊆ A → #(pairSupport α) < r) *
          n ^ r ≤ S * k ^ r * Nat.choose n k := by
    calc _ ≤ (∑ α ∈ p.support with r ≤ #(pairSupport α),
            #(subs.filter fun A => pairSupport α ⊆ A)) * n ^ r :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_union).trans Finset.card_biUnion_le)
      _ = ∑ α ∈ p.support with r ≤ #(pairSupport α),
            #(subs.filter fun A => pairSupport α ⊆ A) * n ^ r := by rw [Finset.sum_mul]
      _ ≤ ∑ _α ∈ p.support with r ≤ #(pairSupport _α), k ^ r * Nat.choose n k :=
          Finset.sum_le_sum fun α hα =>
            card_powersetCard_subset_le (pairSupport α) (mem_filter.1 hα).2 hrk hkn
      _ = #(p.support.filter fun α => r ≤ #(pairSupport α)) * (k ^ r * Nat.choose n k) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * (k ^ r * Nat.choose n k) :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hS)
      _ = S * k ^ r * Nat.choose n k := by ring
  have hsubs_card : (#subs : ℝ) = (Nat.choose n k : ℝ) := by
    simp only [subs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine real_le_mul_div_pow (Nat.cast_pos.2 hn_pos) ?_
  rw [hsubs_card]
  exact_mod_cast hcard_nat

/-- **Exact finite degree-free sparsity–error tradeoff for `DISJ_n` over any commutative ring `R`**
with `0` = false and any `b ≠ 0` = true: for every `1 ≤ r ≤ k ≤ n`,
`1 ≤ (2 ^ r + 1) * ε + S * (k / n) ^ r`. -/
theorem disjBool_sparsity_error_tradeoff {R : Type*} [CommRing R] {b : R} (hb : b ≠ 0)
    {n S k r : ℕ} {ε : ℝ} (P : ProbPoly R (Fin n ⊕ Fin n))
    (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 b (disjBool n) ε)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n) :
    1 ≤ ((2 : ℝ) ^ r + 1) * ε + (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r := by
  classical
  let subs : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  have hsubs_pos : (0 : ℝ) < (#subs : ℝ) := card_powersetCard_fin_pos hkn
  let errInd (ω : P.Seed) (u : (Fin n ⊕ Fin n) → Bool) : ℝ :=
    if MvPolynomial.eval (encodeBits 0 b u) (P.poly ω) = encodeBit 0 b (disjBool n u)
      then 0 else 1
  have havg_upper := sum_subcube_errInd_le (k := k) P herr liftDisj
  let goodDeg (ω : P.Seed) (A : Finset (Fin n)) : Prop :=
    ∀ α ∈ (P.poly ω).support, pairSupport α ⊆ A → #(pairSupport α) < r
  let goodZero (ω : P.Seed) (A : Finset (Fin n)) : Prop :=
    MvPolynomial.eval (encodeBits 0 b (liftDisj A (fun _ => false))) (P.poly ω) = b
  have hbadZero_sum :
      ∑ A ∈ subs, ∑ ω : P.Seed, (if goodZero ω A then (0 : ℝ) else P.weight ω) ≤
        (#subs : ℝ) * ε := by
    calc ∑ A ∈ subs, ∑ ω : P.Seed, (if goodZero ω A then (0 : ℝ) else P.weight ω)
        = ∑ A ∈ subs, P.errorProb 0 b (disjBool n) (liftDisj A (fun _ => false)) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          have hd0 : disjBool n (liftDisj A (fun _ => false)) = true := by
            rw [disjBool_liftDisj]; simp only [decide_eq_true_eq, implies_true]
          simp only [ProbPoly.errorProb, hd0, encodeBit_true, goodZero]
      _ ≤ ∑ _A ∈ subs, ε := Finset.sum_le_sum fun A _ => herr (liftDisj A (fun _ => false))
      _ = (#subs : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbadDeg_sum :
      ∑ A ∈ subs, ∑ ω : P.Seed, (if goodDeg ω A then (0 : ℝ) else P.weight ω) ≤
        (#subs : ℝ) * ((S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) := by
    rw [Finset.sum_comm]
    calc ∑ ω : P.Seed, ∑ A ∈ subs, (if goodDeg ω A then (0 : ℝ) else P.weight ω)
        = ∑ ω : P.Seed, P.weight ω * (#(subs.filter fun A => ¬ goodDeg ω A) : ℝ) :=
          Finset.sum_congr rfl fun ω _ => sum_ite_not_eq_mul_card_filter subs (P.weight ω) _
      _ ≤ ∑ ω : P.Seed, P.weight ω * ((S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r * (#subs : ℝ)) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hw0 : P.weight ω = 0
          · simp only [hw0, zero_mul, le_refl]
          · exact mul_le_mul_of_nonneg_left
              (disjBool_badDeg_card_le (P.poly ω) (hS ω hw0) (by omega) hrk hkn) (P.weight_nonneg ω)
      _ = (#subs : ℝ) * ((S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) := by
          rw [← Finset.sum_mul, P.sum_weight_eq_one, one_mul]; ring
  have hgood_mass :
      (#subs : ℝ) * (1 - ε - (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) ≤
        ∑ A ∈ subs, ∑ ω : P.Seed, if goodZero ω A ∧ goodDeg ω A then P.weight ω else 0 := by
    have hpoint : ∑ A ∈ subs, ∑ ω : P.Seed, P.weight ω ≤
        (∑ A ∈ subs, ∑ ω : P.Seed, if goodZero ω A ∧ goodDeg ω A then P.weight ω else 0) +
        (∑ A ∈ subs, ∑ ω : P.Seed, if goodZero ω A then (0 : ℝ) else P.weight ω) +
        (∑ A ∈ subs, ∑ ω : P.Seed, if goodDeg ω A then (0 : ℝ) else P.weight ω) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun ω _ => ?_
      have hw := P.weight_nonneg ω
      by_cases h1 : goodZero ω A <;> by_cases h2 : goodDeg ω A <;>
        simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte] <;> linarith
    have htot : ∑ _A ∈ subs, ∑ ω : P.Seed, P.weight ω = (#subs : ℝ) := by
      simp only [P.sum_weight_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hlow : (#subs : ℝ) * (1 - ε - (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) * (2 : ℝ) ^ (k - r) ≤
      (#subs : ℝ) * (2 : ℝ) ^ k * ε := by
    calc (#subs : ℝ) * (1 - ε - (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) * (2 : ℝ) ^ (k - r)
        ≤ (∑ A ∈ subs, ∑ ω : P.Seed, if goodZero ω A ∧ goodDeg ω A then P.weight ω else 0) *
            (2 : ℝ) ^ (k - r) := mul_le_mul_of_nonneg_right hgood_mass (by positivity)
      _ = ∑ A ∈ subs, ∑ ω : P.Seed,
            (if goodZero ω A ∧ goodDeg ω A then P.weight ω else 0) * (2 : ℝ) ^ (k - r) := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ A ∈ subs, ∑ ω : P.Seed, P.weight ω * ∑ z : A → Bool, errInd ω (liftDisj A z) := by
          refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun ω _ => ?_
          split_ifs with hgood
          · exact mul_le_mul_of_nonneg_left
              (disjBool_good_subcube_err_lb hb (P.poly ω) A (mem_powersetCard.1 hA).2 hr1 hrk
                hgood.1 hgood.2) (P.weight_nonneg ω)
          · rw [zero_mul]
            exact mul_nonneg (P.weight_nonneg ω) (Finset.sum_nonneg fun _ _ => by
              simp only [errInd]; split_ifs <;> norm_num)
      _ = ∑ A ∈ subs, ∑ z : A → Bool, ∑ ω : P.Seed, P.weight ω * errInd ω (liftDisj A z) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ ≤ (#subs : ℝ) * (2 : ℝ) ^ k * ε := havg_upper
  have hdiv := div_pow_le_of_subcube_lb hsubs_pos hrk hlow
  linarith

private noncomputable abbrev rMinOf (fc : ℝ) : ℕ :=
  Nat.clog 2 (⌈8 * max 1 fc⌉₊ + 1) + 3

private theorem one_le_rMinOf (fc : ℝ) : 1 ≤ rMinOf fc :=
  (by decide : 1 ≤ 3).trans (Nat.le_add_left 3 _)

private theorem term1_exp_le_quarter_of_rMin {R : Type*} [CommRing R] {σ : Type*}
    {a b : R} {f : (σ → Bool) → Bool} {ε e c fc : ℝ} {n r : ℕ}
    (P : ProbPoly R σ) (herr : P.ComputesWithError a b f ε) (x₀ : σ → Bool)
    (he : 0 < e) (hn : (0 : ℝ) < (n : ℝ)) (hc : 0 < c)
    (hr_ge : rMinOf fc ≤ r)
    (hr_upper : (r : ℝ) ≤ e * (n : ℝ) / (2 * c))
    (hε_bd : ε ≤ fc / (2 : ℝ) ^ (e * (n : ℝ) / c)) :
    8 * max 1 fc ≤ (2 : ℝ) ^ r ∧ ((2 : ℝ) ^ r + 1) * ε ≤ 1 / 4 := by
  have h2r : 8 * max 1 fc ≤ (2 : ℝ) ^ r :=
    (eight_mul_le_two_pow_rMin (max 1 fc)).trans (pow_le_pow_right₀ (by norm_num) hr_ge)
  exact ⟨h2r, term1_exp_le_quarter he hn hc (le_max_left _ _) (probPoly_error_nonneg P herr x₀)
    hr_upper h2r (hε_bd.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))⟩

/-- **Alman–Chattopadhyay–Williams (ITCS 2025, Theorem 4):** for every commutative ring `R`,
every `b ≠ 0 : R`, every function `f : ℝ → ℝ`, and all `d ≥ 1`, `e > 0`, there exists `c ≥ 1` such
that for all sufficiently large `n`, `disjBool n` (with `0` = false, `b` = true) has no
`R`-probabilistic polynomial (of arbitrary degree) simultaneously achieving sparsity
`≤ f c * 2 ^ (d * n / c)` and error `≤ f c / 2 ^ (e * n / c)`. -/
theorem not_exists_probPoly_disjBool {R : Type*} [CommRing R] {b : R} (hb : b ≠ 0)
    (f : ℝ → ℝ) {d e : ℝ} (hd : 1 ≤ d) (he : 0 < e) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {S : ℕ} {ε : ℝ} (P : ProbPoly R (Fin n ⊕ Fin n)),
        (S : ℝ) ≤ f c * (2 : ℝ) ^ (d * (n : ℝ) / c) →
        ε ≤ f c / (2 : ℝ) ^ (e * (n : ℝ) / c) →
        P.SparsityLe S →
        ¬ P.ComputesWithError 0 b (disjBool n) ε := by
  have hd_pos : 0 < d := by linarith
  let p : ℝ := min (1 / 2) ((2 : ℝ) ^ (-(3 * d / e + 1)))
  have hp_pos : 0 < p := lt_min (by norm_num) (by positivity)
  have hp_half : p ≤ 1 / 2 := min_le_left _ _
  have hp_exp : (2 : ℝ) ^ (3 * d / e) * p ≤ 1 / 2 := by
    calc (2 : ℝ) ^ (3 * d / e) * p
        ≤ (2 : ℝ) ^ (3 * d / e) * (2 : ℝ) ^ (-(3 * d / e + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (2 : ℝ) ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ = 1 / 2 := by norm_num
  let c : ℝ := max 1 (e / p)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  have hec_le_p : e / c ≤ p := by
    rw [div_le_iff₀ hc_pos]
    have h1 := (div_le_iff₀ hp_pos).1 (le_max_right (1 : ℝ) (e / p))
    linarith
  let F : ℝ := max 1 (f c)
  let rMin : ℕ := rMinOf (f c)
  refine ⟨c, hc1, ⌈(6 * (rMin : ℝ) + 18) * c / e⌉₊ + 1, fun n hn S ε P hS_bd hε_bd hS herr => ?_⟩
  have hn_ge : (6 * (rMin : ℝ) + 18) * c / e ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
  set r : ℕ := ⌊e * (n : ℝ) / (2 * c)⌋₊
  set k : ℕ := ⌊p * (n : ℝ)⌋₊
  have hen_ge : 3 * (rMin : ℝ) + 9 ≤ e * (n : ℝ) / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ he).1 hn_ge
    linarith
  have hr_ge_min : rMin ≤ r := Nat.le_floor (by linarith)
  have hr_upper : (r : ℝ) ≤ e * (n : ℝ) / (2 * c) := Nat.floor_le (by positivity)
  have hr_lower : e * (n : ℝ) / (3 * c) ≤ (r : ℝ) := floor_half_ge_third (by linarith)
  have hrk : r ≤ k := Nat.floor_mono (by
    have : e / (2 * c) ≤ p := by
      have h1 : e / (2 * c) = (e / c) / 2 := by ring
      linarith
    calc e * (n : ℝ) / (2 * c) = (e / (2 * c)) * (n : ℝ) := by ring
      _ ≤ p * (n : ℝ) := mul_le_mul_of_nonneg_right this hn_pos.le)
  have hkn : k ≤ n := Nat.floor_le_of_le (by nlinarith)
  have htrade := disjBool_sparsity_error_tradeoff hb P hS herr
    ((one_le_rMinOf (f c)).trans hr_ge_min) hrk hkn
  obtain ⟨h2r_ge, hterm1⟩ := term1_exp_le_quarter_of_rMin P herr (fun _ => false)
    he hn_pos hc_pos hr_ge_min hr_upper hε_bd
  have hterm2 : (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r ≤ 1 / 8 := by
    have hkn_le : (k : ℝ) / (n : ℝ) ≤ p := (div_le_iff₀ hn_pos).2 (Nat.floor_le (by positivity))
    have hS_le : (S : ℝ) ≤ F * ((2 : ℝ) ^ (3 * d / e)) ^ r :=
      sparsity_le_mul_rpow_r hd_pos he hc_pos (le_trans zero_le_one (le_max_left _ _))
        (hS_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) hr_lower
    calc (S : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r
        ≤ (F * ((2 : ℝ) ^ (3 * d / e)) ^ r) * p ^ r := by gcongr
      _ = F * ((2 : ℝ) ^ (3 * d / e) * p) ^ r := by rw [mul_assoc, ← mul_pow]
      _ ≤ 1 / 8 := mul_pow_le_eighth (by positivity) (by positivity) hp_exp h2r_ge
  linarith

/-- Embed `z : A → Bool` with outside choice `w : Fin n → Bool` into `COMP_n`:
for `i ∈ A`, `(x_i, y_i) = (z i, true)` (complements iff `z i = false`);
for `i ∉ A`, `(x_i, y_i) = (w i, !(w i))` (always complements, killing each monomial coordinate
outside `A` with probability at least `1 / 2`). -/
private def liftComp {n : ℕ} (A : Finset (Fin n)) (w : Fin n → Bool) (z : A → Bool) :
    (Fin n ⊕ Fin n) → Bool
  | .inl i => if h : i ∈ A then z ⟨i, h⟩ else w i
  | .inr i => if i ∈ A then true else !(w i)

private theorem compBool_liftComp {n : ℕ} (A : Finset (Fin n)) (w : Fin n → Bool) (z : A → Bool) :
    compBool n (liftComp A w z) = decide (∀ j : A, z j = false) := by
  rw [compBool, decide_eq_decide]
  constructor
  · intro h j
    have hj := h j.val
    simp only [liftComp, dite_eq_left j.property, ite_eq_left j.property] at hj
    cases hz : z j with
    | false => rfl
    | true => exact absurd hz hj
  · intro h i
    by_cases hi : i ∈ A
    · simp only [liftComp, dite_eq_left hi, ite_eq_left hi, h ⟨i, hi⟩, ne_eq,
        Bool.false_eq_true, not_false_eq_true]
    · simp only [liftComp, dite_eq_right hi, ite_eq_right hi]
      cases w i <;> decide

/-- For any fixed `A : Finset (Fin n)` and monomial `α` with `m := #(pairSupport α \ A)` outside
coordinates, at most `2 ^ (n - m)` choices of `w : Fin n → Bool` avoid killing `α` under
`liftComp A w`. -/
private theorem card_survive_comp_outside_le {n : ℕ} (A : Finset (Fin n))
    (α : (Fin n ⊕ Fin n) →₀ ℕ) :
    #(univ.filter fun w : Fin n → Bool =>
      ∀ v ∈ α.support, pairCoord v ∉ A →
        (match v with | .inl i => w i | .inr i => !(w i)) = true) *
      2 ^ #(pairSupport α \ A) ≤ 2 ^ n := by
  classical
  -- For each `i ∈ pairSupport α \ A`, pick one variable `v ∈ α.support` with `pairCoord v = i`
  -- which forces `w i` to a unique Boolean value (`true` if `.inl i`, `false` if `.inr i`).
  have hforce : ∀ i ∈ pairSupport α \ A,
      ∃ b : Bool, ∀ w : Fin n → Bool,
        (∀ v ∈ α.support, pairCoord v ∉ A →
          (match v with | .inl j => w j | .inr j => !(w j)) = true) → w i = b := by
    intro i hi
    rcases mem_image.1 (mem_sdiff.1 hi).1 with ⟨v, hv, hcoord⟩
    have hiA : i ∉ A := (mem_sdiff.1 hi).2
    cases v with
    | inl j =>
      simp only [pairCoord, Sum.elim_inl, id_eq] at hcoord
      subst hcoord
      exact ⟨true, fun w hw => hw (.inl j) hv hiA⟩
    | inr j =>
      simp only [pairCoord, Sum.elim_inr, id_eq] at hcoord
      subst hcoord
      refine ⟨false, fun w hw => ?_⟩
      have h := hw (.inr j) hv hiA
      simpa only [Bool.not_eq_true'] using h
  choose forcedBit hforced using hforce
  let S := pairSupport α \ A
  let surv := univ.filter fun w : Fin n → Bool =>
    ∀ v ∈ α.support, pairCoord v ∉ A →
      (match v with | .inl i => w i | .inr i => !(w i)) = true
  -- Project `w ∈ surv` to its restriction on `univ \ S`; this map is injective.
  have hinj : #surv ≤ Fintype.card ((univ \ S : Finset (Fin n)) → Bool) := by
    have h := Finset.card_le_card_of_injOn
      (s := surv) (t := (univ : Finset ((univ \ S : Finset (Fin n)) → Bool)))
      (fun (w : Fin n → Bool) (j : {i : Fin n // i ∈ univ \ S}) => w j.val)
      (fun _ _ => mem_univ _)
      (fun w₁ hw₁ w₂ hw₂ heq => by
        funext i
        by_cases hi : i ∈ S
        · rw [hforced i hi w₁ (mem_filter.1 (Finset.mem_coe.1 hw₁)).2,
            hforced i hi w₂ (mem_filter.1 (Finset.mem_coe.1 hw₂)).2]
        · exact congrFun heq ⟨i, mem_sdiff.2 ⟨mem_univ i, hi⟩⟩)
    simpa only [Finset.card_univ] using h
  have hcard_rhs : Fintype.card ((univ \ S : Finset (Fin n)) → Bool) = 2 ^ (n - #S) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_sdiff,
      Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hS_le : #S ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  calc #surv * 2 ^ #S ≤ 2 ^ (n - #S) * 2 ^ #S := Nat.mul_le_mul_right _ (hcard_rhs ▸ hinj)
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hS_le]

private theorem compBool_good_subcube_err_lb {R : Type*} [CommRing R] {b : R} (hb : b ≠ 0)
    {n D k r : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) R) (A : Finset (Fin n)) (hcardA : #A = k)
    (w : BitString n) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hZero : MvPolynomial.eval (encodeBits 0 b (liftComp A w (fun _ => false))) p = b)
    (hHeavy : ∀ α ∈ p.support, D ≤ #(pairSupport α) →
      ∃ v ∈ α.support, pairCoord v ∉ A ∧
        (match v with | .inl i => w i | .inr i => !(w i)) = false)
    (hLight : ∀ α ∈ p.support, #(pairSupport α) < D → #(pairSupport α ∩ A) < r) :
    open Classical in
    (2 : ℝ) ^ (k - r) ≤ ∑ z : A → Bool,
      (if MvPolynomial.eval (encodeBits 0 b (liftComp A w z)) p =
          encodeBit 0 b (compBool n (liftComp A w z)) then (0 : ℝ) else 1) := by
  classical
  have hcardA' : Fintype.card A = k := by rw [Fintype.card_coe, hcardA]
  let live : Finset (Fin n ⊕ Fin n) := A.image Sum.inl
  let Q : (A → Bool) → R := fun z => MvPolynomial.eval (encodeBits 0 b (liftComp A w z)) p
  have hQ_mem : Q ∈ lowDegree R A (r - 1) := by
    refine eval_restrict_mem_lowDegree p
      (fun v z => encodeBit 0 b (liftComp A w z v)) live ?_ ?_ (r - 1) ?_
    · intro v hv
      cases v with
      | inl i =>
        have hi : i ∉ A := fun h => hv (mem_image.2 ⟨i, h, rfl⟩)
        exact ⟨encodeBit 0 b (w i), funext fun z => by simp only [liftComp, dite_eq_right hi]⟩
      | inr i =>
        exact ⟨encodeBit 0 b (if i ∈ A then true else !(w i)),
          funext fun z => by simp only [liftComp]⟩
    · intro v hv
      rcases mem_image.1 hv with ⟨i, hi, rfl⟩
      exact ⟨0, b, ⟨i, hi⟩, funext fun z => by simp only [liftComp, dite_eq_left hi]⟩
    · intro α hα
      by_cases hDα : D ≤ #(pairSupport α)
      · left
        obtain ⟨v, hv, hvOut, hvFalse⟩ := hHeavy α hα hDα
        refine ⟨v, hv, fun z => ?_⟩
        cases v with
        | inl i =>
          simp only [pairCoord, Sum.elim_inl, id_eq] at hvOut
          simp only [liftComp, dite_eq_right hvOut, hvFalse, encodeBit_false]
        | inr i =>
          simp only [pairCoord, Sum.elim_inr, id_eq] at hvOut
          simp only [liftComp, ite_eq_right hvOut, hvFalse, encodeBit_false]
      · right
        have hltD : #(pairSupport α) < D := Nat.lt_of_not_ge hDα
        have hcard_le : #(α.support ∩ live) ≤ #(pairSupport α ∩ A) := by
          refine Finset.card_le_card_of_injOn pairCoord ?_ ?_
          · intro v hv
            rcases mem_image.1 (mem_inter.1 hv).2 with ⟨i, hi, rfl⟩
            exact mem_inter.2 ⟨mem_image.2 ⟨.inl i, (mem_inter.1 hv).1, rfl⟩, hi⟩
          · intro v₁ hv₁ v₂ hv₂ heq
            rcases mem_image.1 (mem_inter.1 hv₁).2 with ⟨i₁, _, rfl⟩
            rcases mem_image.1 (mem_inter.1 hv₂).2 with ⟨i₂, _, rfl⟩
            simp only [pairCoord, Sum.elim_inl, id_eq] at heq; rw [heq]
        exact hcard_le.trans (Nat.le_sub_one_of_lt (hLight α hα hltD))
  have hQ_ne : Q (fun _ => false) ≠ 0 := by
    change MvPolynomial.eval (encodeBits 0 b (liftComp A w fun _ => false)) p ≠ 0
    rw [hZero]; exact hb
  refine sum_err_ge_two_pow_sub_of_lowDegree hcardA' hr1 hrk hQ_mem hQ_ne ?_ ?_
  · intro z; split_ifs <;> simp only [or_true, true_or]
  · intro z hz hQz
    dsimp only [Q] at hQz
    have hcomp : compBool n (liftComp A w z) = false := by
      rw [compBool_liftComp]; exact decide_eq_false fun hall => hz (funext hall)
    simp only [hcomp, encodeBit_false, ite_eq_right hQz]

private theorem compBool_badHeavy_card_le {R : Type*} [CommRing R] {n S D k : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (hS : p.support.card ≤ S)
    (A : Finset (Fin n)) (hcardA : #A = k) :
    open Classical in
    (#(univ.filter fun w : BitString n =>
        ¬ ∀ α ∈ p.support, D ≤ #(pairSupport α) →
          ∃ v ∈ α.support, pairCoord v ∉ A ∧
            (match v with | .inl i => w i | .inr i => !(w i)) = false) : ℝ) ≤
      (S : ℝ) / (2 : ℝ) ^ (D - k) * (2 : ℝ) ^ n := by
  classical
  have hsub_union :
      (univ.filter fun w : BitString n =>
        ¬ ∀ α ∈ p.support, D ≤ #(pairSupport α) →
          ∃ v ∈ α.support, pairCoord v ∉ A ∧
            (match v with | .inl i => w i | .inr i => !(w i)) = false) ⊆
        (p.support.filter fun α => D ≤ #(pairSupport α)).biUnion fun α =>
          univ.filter fun w : BitString n =>
            ∀ v ∈ α.support, pairCoord v ∉ A →
              (match v with | .inl i => w i | .inr i => !(w i)) = true := by
    intro w hw
    simp only [mem_filter, not_forall, not_exists, not_and, Bool.not_eq_false, mem_biUnion,
      mem_univ, true_and] at hw ⊢
    obtain ⟨α, hα, hDα, hsurv⟩ := hw
    exact ⟨α, ⟨hα, hDα⟩, hsurv⟩
  have hcard_nat :
      #(univ.filter fun w : BitString n =>
        ¬ ∀ α ∈ p.support, D ≤ #(pairSupport α) →
          ∃ v ∈ α.support, pairCoord v ∉ A ∧
            (match v with | .inl i => w i | .inr i => !(w i)) = false) * 2 ^ (D - k) ≤
        S * 2 ^ n := by
    calc _ ≤ (∑ α ∈ p.support with D ≤ #(pairSupport α),
            #(univ.filter fun w : BitString n =>
              ∀ v ∈ α.support, pairCoord v ∉ A →
                (match v with | .inl i => w i | .inr i => !(w i)) = true)) * 2 ^ (D - k) :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_union).trans Finset.card_biUnion_le)
      _ = ∑ α ∈ p.support with D ≤ #(pairSupport α),
            #(univ.filter fun w : BitString n =>
              ∀ v ∈ α.support, pairCoord v ∉ A →
                (match v with | .inl i => w i | .inr i => !(w i)) = true) * 2 ^ (D - k) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _α ∈ p.support with D ≤ #(pairSupport _α), 2 ^ n := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hDα : D ≤ #(pairSupport α) := (mem_filter.1 hα).2
          have hdiff_ge : D - k ≤ #(pairSupport α \ A) := by
            have := Finset.le_card_sdiff A (pairSupport α); omega
          exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hdiff_ge)).trans
            (card_survive_comp_outside_le A α)
      _ = #(p.support.filter fun α => D ≤ #(pairSupport α)) * 2 ^ n := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * 2 ^ n := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hS)
  have hcard_real :
      (#(univ.filter fun w : BitString n =>
        ¬ ∀ α ∈ p.support, D ≤ #(pairSupport α) →
          ∃ v ∈ α.support, pairCoord v ∉ A ∧
            (match v with | .inl i => w i | .inr i => !(w i)) = false) : ℝ) *
        (2 : ℝ) ^ (D - k) ≤ (S : ℝ) * (2 : ℝ) ^ n := by exact_mod_cast hcard_nat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (D - k) := by positivity
  calc _ = _ * (2 : ℝ) ^ (D - k) / (2 : ℝ) ^ (D - k) := by field_simp [hpos.ne']
    _ ≤ (S : ℝ) * (2 : ℝ) ^ n / (2 : ℝ) ^ (D - k) := div_le_div_of_nonneg_right hcard_real hpos.le
    _ = (S : ℝ) / (2 : ℝ) ^ (D - k) * (2 : ℝ) ^ n := by ring

private theorem compBool_badLight_card_le {R : Type*} [CommRing R] {n S D k r : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (hS : p.support.card ≤ S)
    (hn_pos : 0 < n) (hrk : r ≤ k) (hkn : k ≤ n) :
    open Classical in
    (#(((univ : Finset (Fin n)).powersetCard k).filter fun A =>
        ¬ ∀ α ∈ p.support, #(pairSupport α) < D → #(pairSupport α ∩ A) < r) : ℝ) ≤
      (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r *
        (#((univ : Finset (Fin n)).powersetCard k) : ℝ) := by
  classical
  let subs : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  have hsub_union :
      (subs.filter fun A => ¬ ∀ α ∈ p.support, #(pairSupport α) < D → #(pairSupport α ∩ A) < r) ⊆
        (p.support.filter fun α => #(pairSupport α) < D).biUnion fun α =>
          subs.filter fun A => r ≤ #(pairSupport α ∩ A) := by
    intro A hA
    simp only [mem_filter, not_forall, not_lt, mem_biUnion] at hA ⊢
    obtain ⟨α, hα, hltD, hge⟩ := hA.2
    exact ⟨α, ⟨hα, hltD⟩, hA.1, hge⟩
  have hcard_nat :
      #(subs.filter fun A => ¬ ∀ α ∈ p.support, #(pairSupport α) < D →
          #(pairSupport α ∩ A) < r) * n ^ r ≤ S * Nat.choose D r * k ^ r * Nat.choose n k := by
    calc _ ≤ (∑ α ∈ p.support with #(pairSupport α) < D,
            #(subs.filter fun A => r ≤ #(pairSupport α ∩ A))) * n ^ r :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub_union).trans Finset.card_biUnion_le)
      _ = ∑ α ∈ p.support with #(pairSupport α) < D,
            #(subs.filter fun A => r ≤ #(pairSupport α ∩ A)) * n ^ r := by rw [Finset.sum_mul]
      _ ≤ ∑ _α ∈ p.support with #(pairSupport _α) < D,
            Nat.choose D r * k ^ r * Nat.choose n k :=
          Finset.sum_le_sum fun α hα =>
            (card_powersetCard_inter_ge_le (pairSupport α) hrk hkn).trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.choose_le_choose r (mem_filter.1 hα).2.le)))
      _ = #(p.support.filter fun α => #(pairSupport α) < D) *
            (Nat.choose D r * k ^ r * Nat.choose n k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * (Nat.choose D r * k ^ r * Nat.choose n k) :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hS)
      _ = S * Nat.choose D r * k ^ r * Nat.choose n k := by ring
  have hsubs_card : (#subs : ℝ) = (Nat.choose n k : ℝ) := by
    simp only [subs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine real_le_mul_div_pow (Nat.cast_pos.2 hn_pos) ?_
  rw [hsubs_card]
  exact_mod_cast hcard_nat

private abbrev compGoodHeavy {R : Type*} [CommRing R] {n D : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (A : Finset (Fin n)) (w : BitString n) : Prop :=
  ∀ α ∈ p.support, D ≤ #(pairSupport α) →
    ∃ v ∈ α.support, pairCoord v ∉ A ∧
      (match v with | .inl i => w i | .inr i => !(w i)) = false

private abbrev compGoodLight {R : Type*} [CommRing R] {n D r : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (A : Finset (Fin n)) : Prop :=
  ∀ α ∈ p.support, #(pairSupport α) < D → #(pairSupport α ∩ A) < r

private abbrev compGoodZero {R : Type*} [CommRing R] {n : ℕ} (b : R)
    (p : MvPolynomial (Fin n ⊕ Fin n) R) (A : Finset (Fin n)) (w : BitString n) : Prop :=
  MvPolynomial.eval (encodeBits 0 b (liftComp A w (fun _ => false))) p = b

private theorem compBool_goodMass_lb {R : Type*} [CommRing R] {b : R}
    {n S D k r : ℕ} {ε : ℝ} (P : ProbPoly R (Fin n ⊕ Fin n))
    (hS : P.SparsityLe S) (herr : P.ComputesWithError 0 b (compBool n) ε)
    (hn_pos : 0 < n) (hrk : r ≤ k) (hkn : k ≤ n) :
    open Classical in
    (#((univ : Finset (Fin n)).powersetCard k) : ℝ) * (2 : ℝ) ^ n *
        (1 - ε - (S : ℝ) / (2 : ℝ) ^ (D - k) -
          (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r) ≤
      ∑ A ∈ (univ : Finset (Fin n)).powersetCard k, ∑ w : BitString n, ∑ ω : P.Seed,
        if compGoodZero b (P.poly ω) A w ∧ compGoodHeavy (D := D) (P.poly ω) A w ∧
            compGoodLight (D := D) (r := r) (P.poly ω) A then P.weight ω else 0 := by
  classical
  set subs : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  set badH : ℝ := (S : ℝ) / (2 : ℝ) ^ (D - k)
  set badL : ℝ := (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r
  have hZ : ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
      (if compGoodZero b (P.poly ω) A w then (0 : ℝ) else P.weight ω) ≤
        (#subs : ℝ) * (2 : ℝ) ^ n * ε := by
    calc _ = ∑ A ∈ subs, ∑ w : BitString n,
            P.errorProb 0 b (compBool n) (liftComp A w (fun _ => false)) := by
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun w _ => ?_
          have hc0 : compBool n (liftComp A w (fun _ => false)) = true := by
            rw [compBool_liftComp]; simp only [decide_eq_true_eq, implies_true]
          simp only [ProbPoly.errorProb, hc0, encodeBit_true, compGoodZero]
      _ ≤ ∑ _A ∈ subs, ∑ _w : BitString n, ε :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun w _ =>
            herr (liftComp A w (fun _ => false))
      _ = (#subs : ℝ) * (2 : ℝ) ^ n * ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hH : ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
      (if compGoodHeavy (D := D) (P.poly ω) A w then (0 : ℝ) else P.weight ω) ≤
        (#subs : ℝ) * (2 : ℝ) ^ n * badH := by
    calc _ = ∑ A ∈ subs, ∑ ω : P.Seed,
            P.weight ω *
              (#(univ.filter fun w : BitString n =>
                ¬ compGoodHeavy (D := D) (P.poly ω) A w) : ℝ) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ω _ =>
            sum_ite_not_eq_mul_card_filter (univ : Finset (BitString n)) (P.weight ω) _
      _ ≤ ∑ A ∈ subs, ∑ ω : P.Seed, P.weight ω * (badH * (2 : ℝ) ^ n) := by
          refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun ω _ => ?_
          by_cases hw0 : P.weight ω = 0
          · simp only [hw0, zero_mul, le_refl]
          · exact mul_le_mul_of_nonneg_left
              (show (#(univ.filter fun w : BitString n =>
                  ¬ compGoodHeavy (D := D) (P.poly ω) A w) : ℝ) ≤ badH * (2 : ℝ) ^ n from
                compBool_badHeavy_card_le (P.poly ω) (hS ω hw0) A (mem_powersetCard.1 hA).2)
              (P.weight_nonneg ω)
      _ = (#subs : ℝ) * (2 : ℝ) ^ n * badH := by
          simp only [← Finset.sum_mul, P.sum_weight_eq_one, one_mul, Finset.sum_const,
            nsmul_eq_mul]
          ring
  have hL : ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
      (if compGoodLight (D := D) (r := r) (P.poly ω) A then (0 : ℝ) else P.weight ω) ≤
        (#subs : ℝ) * (2 : ℝ) ^ n * badL := by
    calc _ = ∑ A ∈ subs, (2 : ℝ) ^ n *
            ∑ ω : P.Seed,
              (if compGoodLight (D := D) (r := r) (P.poly ω) A then (0 : ℝ) else P.weight ω) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = (2 : ℝ) ^ n * ∑ ω : P.Seed,
            P.weight ω *
              (#(subs.filter fun A => ¬ compGoodLight (D := D) (r := r) (P.poly ω) A) : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact congrArg ((2 : ℝ) ^ n * ·) (Finset.sum_congr rfl fun ω _ =>
            sum_ite_not_eq_mul_card_filter subs (P.weight ω) _)
      _ ≤ (2 : ℝ) ^ n * ∑ ω : P.Seed, P.weight ω * (badL * (#subs : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) (by positivity)
          by_cases hw0 : P.weight ω = 0
          · simp only [hw0, zero_mul, le_refl]
          · exact mul_le_mul_of_nonneg_left
              (show (#(subs.filter fun A =>
                  ¬ compGoodLight (D := D) (r := r) (P.poly ω) A) : ℝ) ≤
                    badL * (#subs : ℝ) from
                compBool_badLight_card_le (P.poly ω) (hS ω hw0) hn_pos hrk hkn)
              (P.weight_nonneg ω)
      _ = (#subs : ℝ) * (2 : ℝ) ^ n * badL := by
          rw [← Finset.sum_mul, P.sum_weight_eq_one, one_mul]; ring
  have hpoint :
      ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed, P.weight ω ≤
        (∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
          if compGoodZero b (P.poly ω) A w ∧ compGoodHeavy (D := D) (P.poly ω) A w ∧
              compGoodLight (D := D) (r := r) (P.poly ω) A then P.weight ω else 0) +
        (∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
          if compGoodZero b (P.poly ω) A w then (0 : ℝ) else P.weight ω) +
        (∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
          if compGoodHeavy (D := D) (P.poly ω) A w then (0 : ℝ) else P.weight ω) +
        (∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
          if compGoodLight (D := D) (r := r) (P.poly ω) A then (0 : ℝ) else P.weight ω) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun ω _ => ?_
    have hw := P.weight_nonneg ω
    split_ifs <;> first | linarith | tauto
  have htot : ∑ _A ∈ subs, ∑ _w : BitString n, ∑ ω : P.Seed, P.weight ω =
      (#subs : ℝ) * (2 : ℝ) ^ n := by
    simp only [P.sum_weight_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  linarith

/-- **Exact finite degree-free sparsity–error tradeoff for `COMP_n` over any commutative ring `R`**
with `0` = false and any `b ≠ 0` = true: for every `1 ≤ r ≤ k ≤ D ≤ n`,
`1 ≤ (2 ^ r + 1) * ε + S / 2 ^ (D - k) + S * Nat.choose D r * (k / n) ^ r`. -/
theorem compBool_sparsity_error_tradeoff {R : Type*} [CommRing R] {b : R} (hb : b ≠ 0)
    {n S D k r : ℕ} {ε : ℝ} (P : ProbPoly R (Fin n ⊕ Fin n))
    (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 b (compBool n) ε)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hkD : k ≤ D) (hDn : D ≤ n) :
    1 ≤ ((2 : ℝ) ^ r + 1) * ε + (S : ℝ) / (2 : ℝ) ^ (D - k) +
      (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r := by
  classical
  have hkn : k ≤ n := hkD.trans hDn
  let subs : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  have hsubs_pos : (0 : ℝ) < (#subs : ℝ) * (2 : ℝ) ^ n := by
    rw [card_powersetCard_fin_real]
    exact mul_pos (Nat.cast_pos.2 (Nat.choose_pos hkn)) (by positivity)
  let errInd (ω : P.Seed) (u : (Fin n ⊕ Fin n) → Bool) : ℝ :=
    if MvPolynomial.eval (encodeBits 0 b u) (P.poly ω) = encodeBit 0 b (compBool n u)
      then 0 else 1
  have havg_upper :
      ∑ A ∈ subs, ∑ w : BitString n, ∑ z : A → Bool, ∑ ω : P.Seed,
          P.weight ω * errInd ω (liftComp A w z) ≤
        (#subs : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ k * ε := by
    rw [show ∑ A ∈ subs, ∑ w : BitString n, ∑ z : A → Bool, ∑ ω : P.Seed,
          P.weight ω * errInd ω (liftComp A w z) =
        ∑ w : BitString n, ∑ A ∈ subs, ∑ z : A → Bool, ∑ ω : P.Seed,
          P.weight ω * errInd ω (liftComp A w z) from Finset.sum_comm]
    calc _ ≤ ∑ _w : BitString n, (#subs : ℝ) * (2 : ℝ) ^ k * ε :=
          Finset.sum_le_sum fun w _ => sum_subcube_errInd_le P herr (fun A z => liftComp A w z)
      _ = (#subs : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ k * ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  set badH : ℝ := (S : ℝ) / (2 : ℝ) ^ (D - k)
  set badL : ℝ := (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r
  have hgood_mass := compBool_goodMass_lb (D := D) (k := k) (r := r) P hS herr (by omega) hrk hkn
  have hlow : (#subs : ℝ) * (2 : ℝ) ^ n * (1 - ε - badH - badL) * (2 : ℝ) ^ (k - r) ≤
      (#subs : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ k * ε := by
    calc (#subs : ℝ) * (2 : ℝ) ^ n * (1 - ε - badH - badL) * (2 : ℝ) ^ (k - r)
        ≤ (∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
            if compGoodZero b (P.poly ω) A w ∧ compGoodHeavy (D := D) (P.poly ω) A w ∧
                compGoodLight (D := D) (r := r) (P.poly ω) A then P.weight ω else 0) *
            (2 : ℝ) ^ (k - r) := mul_le_mul_of_nonneg_right hgood_mass (by positivity)
      _ = ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
            (if compGoodZero b (P.poly ω) A w ∧ compGoodHeavy (D := D) (P.poly ω) A w ∧
                compGoodLight (D := D) (r := r) (P.poly ω) A then P.weight ω else 0) *
              (2 : ℝ) ^ (k - r) := by simp only [Finset.sum_mul]
      _ ≤ ∑ A ∈ subs, ∑ w : BitString n, ∑ ω : P.Seed,
            P.weight ω * ∑ z : A → Bool, errInd ω (liftComp A w z) := by
          refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun w _ =>
            Finset.sum_le_sum fun ω _ => ?_
          split_ifs with hg
          · exact mul_le_mul_of_nonneg_left
              (compBool_good_subcube_err_lb hb (P.poly ω) A (mem_powersetCard.1 hA).2 w hr1 hrk
                hg.1 hg.2.1 hg.2.2) (P.weight_nonneg ω)
          · rw [zero_mul]
            exact mul_nonneg (P.weight_nonneg ω) (Finset.sum_nonneg fun _ _ => by
              simp only [errInd]; split_ifs <;> norm_num)
      _ = ∑ A ∈ subs, ∑ w : BitString n, ∑ z : A → Bool, ∑ ω : P.Seed,
            P.weight ω * errInd ω (liftComp A w z) := by
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ ≤ (#subs : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ k * ε := havg_upper
  have hdiv := div_pow_le_of_subcube_lb hsubs_pos hrk hlow
  linarith

private theorem compBool_heavy_term_le {S n k D rMin : ℕ} {d e c F : ℝ}
    (hF1 : 1 ≤ F) (hkD : k ≤ D) (hrMin_pow : 8 * F ≤ (2 : ℝ) ^ rMin)
    (hdn_ge : (rMin : ℝ) + 2 ≤ d * (n : ℝ) / c)
    (hD_gt : (e + 3 * d) * (n : ℝ) / c - 1 < (D : ℝ))
    (hk_le : (k : ℝ) ≤ e * (n : ℝ) / c)
    (hS_bd : (S : ℝ) ≤ F * (2 : ℝ) ^ (d * (n : ℝ) / c)) :
    (S : ℝ) / (2 : ℝ) ^ (D - k) ≤ 1 / 8 := by
  have hsplit : (e + 3 * d) * (n : ℝ) / c - e * (n : ℝ) / c = 3 * (d * (n : ℝ) / c) := by ring
  have hDk_lower : 2 * (d * (n : ℝ) / c) ≤ ((D - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkD]
    linarith
  have h2Dk_ge : (2 : ℝ) ^ (d * (n : ℝ) / c) * (2 : ℝ) ^ (d * (n : ℝ) / c) ≤
      (2 : ℝ) ^ (D - k) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2dn_ge : 8 * F ≤ (2 : ℝ) ^ (d * (n : ℝ) / c) := by
    refine hrMin_pow.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (S : ℝ) / (2 : ℝ) ^ (D - k)
      ≤ (F * (2 : ℝ) ^ (d * (n : ℝ) / c)) /
          ((2 : ℝ) ^ (d * (n : ℝ) / c) * (2 : ℝ) ^ (d * (n : ℝ) / c)) :=
        div_le_div₀ (by positivity) hS_bd (by positivity) h2Dk_ge
    _ = F / (2 : ℝ) ^ (d * (n : ℝ) / c) := by
        have hne : (2 : ℝ) ^ (d * (n : ℝ) / c) ≠ 0 := by positivity
        field_simp [hne]
    _ ≤ F / (8 * F) := div_le_div_of_nonneg_left (by positivity) (by positivity) h2dn_ge
    _ = 1 / 8 := by field_simp [show F ≠ 0 by linarith]

/-- **Alman–Chattopadhyay–Williams ([AlmanChattopadhyayWilliams2025], Theorem 5):** for every
commutative ring `R`, every `b ≠ 0 : R`, every function `f : ℝ → ℝ`, and all `d ≥ 1`, `e > 0`,
there exists `c ≥ 1` such that for all sufficiently large `n`, `compBool n` (with `0` = false,
`b` = true) has no `R`-probabilistic polynomial (of arbitrary degree) simultaneously achieving
sparsity `≤ f c * 2 ^ (d * n / c)` and error `≤ f c / 2 ^ (e * n / c)`. -/
theorem not_exists_probPoly_compBool {R : Type*} [CommRing R] {b : R} (hb : b ≠ 0)
    (f : ℝ → ℝ) {d e : ℝ} (hd : 1 ≤ d) (he : 0 < e) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {S : ℕ} {ε : ℝ} (P : ProbPoly R (Fin n ⊕ Fin n)),
        (S : ℝ) ≤ f c * (2 : ℝ) ^ (d * (n : ℝ) / c) →
        ε ≤ f c / (2 : ℝ) ^ (e * (n : ℝ) / c) →
        P.SparsityLe S →
        ¬ P.ComputesWithError 0 b (compBool n) ε := by
  have hd_pos : 0 < d := by linarith
  let c : ℝ := max 1 (max (e + 3 * d) (18 * (e + 3 * d) * (2 : ℝ) ^ (3 * d / e)))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  have hc_ge_ed : e + 3 * d ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc_ge_big : 18 * (e + 3 * d) * (2 : ℝ) ^ (3 * d / e) ≤ c :=
    (le_max_right _ _).trans (le_max_right _ _)
  let F : ℝ := max 1 (f c)
  let rMin : ℕ := rMinOf (f c)
  let n0 : ℕ := max (⌈(6 * (rMin : ℝ) + 18) * c / e⌉₊ + 1) (⌈((rMin : ℝ) + 2) * c / d⌉₊ + 1)
  refine ⟨c, hc1, n0, fun n hn S ε P hS_bd hε_bd hS herr => ?_⟩
  have hn_e : (6 * (rMin : ℝ) + 18) * c / e ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_left _ _).trans hn))
  have hn_d : ((rMin : ℝ) + 2) * c / d ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_e
  set r : ℕ := ⌊e * (n : ℝ) / (2 * c)⌋₊
  set k : ℕ := ⌊e * (n : ℝ) / c⌋₊
  set D : ℕ := ⌊(e + 3 * d) * (n : ℝ) / c⌋₊
  have hbase_e := (div_le_iff₀ he).1 hn_e
  have hbase_d := (div_le_iff₀ hd_pos).1 hn_d
  have hen_ge : 3 * (rMin : ℝ) + 9 ≤ e * (n : ℝ) / (2 * c) :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  have hdn_ge : (rMin : ℝ) + 2 ≤ d * (n : ℝ) / c :=
    (le_div_iff₀ hc_pos).2 (by linarith)
  have hr_ge_min : rMin ≤ r := Nat.le_floor (by linarith)
  have hr1 : 1 ≤ r := (one_le_rMinOf (f c)).trans hr_ge_min
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr1
  have hr_upper : (r : ℝ) ≤ e * (n : ℝ) / (2 * c) := Nat.floor_le (by positivity)
  have hr_lower : e * (n : ℝ) / (3 * c) ≤ (r : ℝ) := floor_half_ge_third (by linarith)
  have hrk : r ≤ k := Nat.floor_mono (by
    have : 0 ≤ e * (n : ℝ) / c := by positivity
    linarith [show e * (n : ℝ) / (2 * c) = (e * (n : ℝ) / c) / 2 by ring])
  have hkD : k ≤ D := Nat.floor_mono (div_le_div_of_nonneg_right (by nlinarith) hc_pos.le)
  have hDn : D ≤ n := Nat.floor_le_of_le (by
    rw [div_le_iff₀ hc_pos, mul_comm (n : ℝ) c]
    exact mul_le_mul_of_nonneg_right hc_ge_ed hn_pos.le)
  have htrade := compBool_sparsity_error_tradeoff hb P hS herr hr1 hrk hkD hDn
  obtain ⟨h2r_ge, hterm1⟩ := term1_exp_le_quarter_of_rMin P herr (fun _ => false)
    he hn_pos hc_pos hr_ge_min hr_upper hε_bd
  have hS_F : (S : ℝ) ≤ F * (2 : ℝ) ^ (d * (n : ℝ) / c) :=
    hS_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hterm2 : (S : ℝ) / (2 : ℝ) ^ (D - k) ≤ 1 / 8 :=
    compBool_heavy_term_le (le_max_left _ _) hkD (eight_mul_le_two_pow_rMin F) hdn_ge
      (Nat.sub_one_lt_floor _) (Nat.floor_le (by positivity)) hS_F
  have hterm3 : (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r ≤ 1 / 8 := by
    have hchoose_le : (Nat.choose D r : ℝ) ≤ (9 * (e + 3 * d) / e) ^ r := by
      have hD_le : (D : ℝ) ≤ (e + 3 * d) * (n : ℝ) / c := Nat.floor_le (by positivity)
      have hDr : 3 * (D : ℝ) ≤ (9 * (e + 3 * d) / e) * (r : ℝ) := by
        calc 3 * (D : ℝ) ≤ 3 * ((e + 3 * d) * (n : ℝ) / c) := by linarith
          _ = (9 * (e + 3 * d) / e) * (e * (n : ℝ) / (3 * c)) := by
              field_simp [he.ne', hc_pos.ne']
              ring
          _ ≤ (9 * (e + 3 * d) / e) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_lower (by positivity)
      have h2 : (Nat.choose D r : ℝ) * (r : ℝ) ^ r ≤ ((9 * (e + 3 * d) / e) ^ r) * (r : ℝ) ^ r :=
        (choose_mul_pow_le_three_pow D r).trans
          ((pow_le_pow_left₀ (by positivity) hDr r).trans_eq (mul_pow _ _ _))
      exact le_of_mul_le_mul_right h2 (pow_pos hr_pos r)
    have hkn_le : (k : ℝ) / (n : ℝ) ≤ e / c := by
      rw [div_le_iff₀ hn_pos]
      calc (k : ℝ) ≤ e * (n : ℝ) / c := Nat.floor_le (by positivity)
        _ = e / c * (n : ℝ) := by ring
    have hS_le : (S : ℝ) ≤ F * ((2 : ℝ) ^ (3 * d / e)) ^ r :=
      sparsity_le_mul_rpow_r hd_pos he hc_pos (le_trans zero_le_one (le_max_left _ _)) hS_F hr_lower
    have hbase : (2 : ℝ) ^ (3 * d / e) * (9 * (e + 3 * d) / e) * (e / c) ≤ 1 / 2 := by
      have hsimpl : (2 : ℝ) ^ (3 * d / e) * (9 * (e + 3 * d) / e) * (e / c) =
          9 * (e + 3 * d) * (2 : ℝ) ^ (3 * d / e) / c := by field_simp [he.ne', hc_pos.ne']
      rw [hsimpl, div_le_iff₀ hc_pos]
      linarith
    calc (S : ℝ) * (Nat.choose D r : ℝ) * ((k : ℝ) / (n : ℝ)) ^ r
        ≤ (F * ((2 : ℝ) ^ (3 * d / e)) ^ r) * (9 * (e + 3 * d) / e) ^ r * (e / c) ^ r := by gcongr
      _ = F * ((2 : ℝ) ^ (3 * d / e) * (9 * (e + 3 * d) / e) * (e / c)) ^ r := by
          rw [mul_pow, mul_pow]
          ring
      _ ≤ 1 / 8 := mul_pow_le_eighth (by positivity) (by positivity) hbase h2r_ge
  linarith

/-! ### 5. Basis sensitivity of `COMP_n`: `{-1, 1}` upper bound vs `{0, 1}` lower bound
(ITCS 2025, Theorem 7) -/

/-- Exponent vector of the multilinear pair monomial `∏ i ∈ S, x_i y_i`. -/
private noncomputable def pairExpo {n : ℕ} (S : Finset (Fin n)) : (Fin n ⊕ Fin n) →₀ ℕ :=
  Finsupp.onFinset (S.image Sum.inl ∪ S.image Sum.inr)
    (fun v => if pairCoord v ∈ S then 1 else 0)
    (fun v hv => by
      have hmem : pairCoord v ∈ S := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hv
        exact hv rfl
      cases v with
      | inl i => exact mem_union_left _ (mem_image.2 ⟨i, hmem, rfl⟩)
      | inr i => exact mem_union_right _ (mem_image.2 ⟨i, hmem, rfl⟩))

/-- The single multilinear pair monomial `∏ i ∈ S, x_i y_i` in `MvPolynomial (Fin n ⊕ Fin n) R`. -/
private noncomputable def pairMonomial {R : Type*} [CommRing R] {n : ℕ} (S : Finset (Fin n)) :
    MvPolynomial (Fin n ⊕ Fin n) R :=
  MvPolynomial.monomial (pairExpo S) 1

private theorem eval_pairMonomial {R : Type*} [CommRing R] {n : ℕ} (S : Finset (Fin n))
    (f : (Fin n ⊕ Fin n) → R) :
    MvPolynomial.eval f (pairMonomial S) = ∏ i ∈ S, (f (.inl i) * f (.inr i)) := by
  rw [pairMonomial, MvPolynomial.eval_monomial, one_mul]
  have hsupp : (pairExpo S).support = S.image Sum.inl ∪ S.image Sum.inr := by
    ext v
    simp only [Finsupp.mem_support_iff, pairExpo, Finsupp.onFinset_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, Classical.not_not, mem_union, mem_image]
    cases v with
    | inl i =>
      simp only [pairCoord, Sum.elim_inl, id_eq, Sum.inl.injEq, exists_eq_right,
        reduceCtorEq, and_false, exists_false, or_false]
    | inr i =>
      simp only [pairCoord, Sum.elim_inr, id_eq, reduceCtorEq, and_false, exists_false,
        Sum.inr.injEq, exists_eq_right, false_or]
  have hdisj : Disjoint (S.image Sum.inl) (S.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases mem_image.1 hv1 with ⟨_, _, rfl⟩
    rcases mem_image.1 hv2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [Finsupp.prod, hsupp, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
    Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [pairExpo, Finsupp.onFinset_apply, pairCoord, Sum.elim_inl, Sum.elim_inr, id_eq, hi,
    ↓reduceIte, pow_one]

/-- Parity-reduced support `{i | Odd #{j ∈ U | i ∈ T j}}` for collapsing products of `{-1, 1}`
monomials. -/
private def paritySupport {n k : ℕ} (T : Fin k → Finset (Fin n)) (U : Finset (Fin k)) :
    Finset (Fin n) :=
  univ.filter fun i => Odd #(U.filter fun j => i ∈ T j)

/-- Explicit `{-1, 1}`-basis probabilistic polynomial for `COMP_n` at seed `T` over any
commutative ring `R` with a unit `u2 = 2`. -/
private noncomputable def compPmOnePoly {R : Type*} [CommRing R] {n k : ℕ} (u2 : Rˣ)
    (T : Fin k → Finset (Fin n)) : MvPolynomial (Fin n ⊕ Fin n) R :=
  C (-1) + C (2 * (u2.inv ^ k)) *
    ∑ U : Finset (Fin k),
      C ((-1 : R) ^ (∑ j ∈ U, #(T j))) * pairMonomial (paritySupport T U)

private theorem support_card_compPmOnePoly_le {R : Type*} [CommRing R] {n k : ℕ} (u2 : Rˣ)
    (T : Fin k → Finset (Fin n)) :
    (compPmOnePoly u2 T).support.card ≤ 2 ^ k := by
  have hexpo_empty : pairExpo (n := n) ∅ = 0 := by
    ext v
    simp only [pairExpo, Finsupp.onFinset_apply, notMem_empty, ↓reduceIte, Finsupp.coe_zero,
      Pi.zero_apply]
  have hsub : (compPmOnePoly u2 T).support ⊆
      (univ : Finset (Finset (Fin k))).image (fun U => pairExpo (paritySupport T U)) := by
    intro α hα
    rw [MvPolynomial.mem_support_iff] at hα
    by_contra hnot
    apply hα
    have hα_ne0 : α ≠ 0 := by
      intro h0
      apply hnot
      rw [h0]
      refine mem_image.2 ⟨∅, mem_univ _, ?_⟩
      have hpar0 : paritySupport T ∅ = ∅ := by
        ext i; simp only [paritySupport, mem_filter, mem_univ, true_and, filter_empty,
          card_empty, Nat.not_odd_zero, notMem_empty]
      rw [hpar0, hexpo_empty]
    have hsum0 : ∑ U : Finset (Fin k),
        (-1 : R) ^ (∑ j ∈ U, #(T j)) * (pairMonomial (R := R) (paritySupport T U)).coeff α = 0 := by
      refine Finset.sum_eq_zero fun U _ => ?_
      have hne : pairExpo (paritySupport T U) ≠ α :=
        fun h => hnot (mem_image.2 ⟨U, mem_univ _, h⟩)
      rw [pairMonomial, MvPolynomial.coeff_monomial, ite_eq_right hne, mul_zero]
    rw [compPmOnePoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_C_of_ne_zero hα_ne0, zero_add, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, hsum0, mul_zero]
  calc (compPmOnePoly u2 T).support.card
      ≤ ((univ : Finset (Finset (Fin k))).image (fun U => pairExpo (paritySupport T U))).card :=
        Finset.card_le_card hsub
    _ ≤ (univ : Finset (Finset (Fin k))).card := Finset.card_image_le
    _ = 2 ^ k := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

private theorem eval_compPmOnePoly {R : Type*} [CommRing R] {n k : ℕ} (u2 : Rˣ)
    (T : Fin k → Finset (Fin n)) (z : (Fin n ⊕ Fin n) → Bool) :
    MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) =
      -1 + 2 * ∏ j : Fin k, (u2.inv * (1 + (-1 : R) ^ #(T j) *
        ∏ i ∈ T j, (encodeBit (-1) 1 (z (.inl i)) * encodeBit (-1) 1 (z (.inr i))))) := by
  let g (i : Fin n) : R := encodeBit (-1) 1 (z (.inl i)) * encodeBit (-1) 1 (z (.inr i))
  have hg_sq (i : Fin n) : g i ^ 2 = 1 := by
    simp only [g]
    cases z (.inl i) <;> cases z (.inr i) <;> simp only [encodeBit_false, encodeBit_true] <;> ring
  have hg_pow (i : Fin n) (m : ℕ) : g i ^ m = if Odd m then g i else 1 := by
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hnot : ¬ Odd (t + t) := by rw [← two_mul]; exact Nat.not_odd_iff_even.2 (even_two_mul t)
      rw [ite_eq_right hnot, ← two_mul, pow_mul, hg_sq, one_pow]
    · have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
      rw [ite_eq_left hodd, pow_succ, pow_mul, hg_sq, one_pow, one_mul]
  let q (j : Fin k) : R := (-1 : R) ^ #(T j) * ∏ i ∈ T j, g i
  have hprod_U (U : Finset (Fin k)) :
      ∏ j ∈ U, q j = (-1 : R) ^ (∑ j ∈ U, #(T j)) * ∏ i ∈ paritySupport T U, g i := by
    calc ∏ j ∈ U, q j
        = (∏ j ∈ U, (-1 : R) ^ #(T j)) * (∏ j ∈ U, ∏ i ∈ T j, g i) :=
          Finset.prod_mul_distrib
      _ = (-1 : R) ^ (∑ j ∈ U, #(T j)) * (∏ j ∈ U, ∏ i : Fin n, if i ∈ T j then g i else 1) := by
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Finset.prod_ite_mem, Finset.univ_inter]
      _ = (-1 : R) ^ (∑ j ∈ U, #(T j)) * (∏ i : Fin n, ∏ j ∈ U, if i ∈ T j then g i else 1) := by
          rw [Finset.prod_comm]
      _ = (-1 : R) ^ (∑ j ∈ U, #(T j)) * (∏ i : Fin n, g i ^ #(U.filter fun j => i ∈ T j)) := by
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_filter, Finset.prod_const]
      _ = (-1 : R) ^ (∑ j ∈ U, #(T j)) * ∏ i ∈ paritySupport T U, g i := by
          congr 1
          calc ∏ i : Fin n, g i ^ #(U.filter fun j => i ∈ T j)
              = ∏ i : Fin n, if Odd #(U.filter fun j => i ∈ T j) then g i else 1 :=
                Finset.prod_congr rfl fun i _ => hg_pow i _
            _ = ∏ i ∈ paritySupport T U, g i := by
                rw [paritySupport, Finset.prod_filter]
  simp only [compPmOnePoly, map_add, map_mul, map_sum, MvPolynomial.eval_C, eval_pairMonomial]
  have hsum :
      ∑ U : Finset (Fin k), (-1 : R) ^ (∑ j ∈ U, #(T j)) * ∏ i ∈ paritySupport T U, g i =
        ∏ j : Fin k, (1 + q j) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun U _ => (hprod_U U).symm
  change -1 + 2 * u2.inv ^ k *
      (∑ U : Finset (Fin k), (-1 : R) ^ (∑ j ∈ U, #(T j)) * ∏ i ∈ paritySupport T U, g i) =
    -1 + 2 * ∏ j : Fin k, (u2.inv * (1 + q j))
  rw [hsum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private theorem compPmOne_badS_card_le {R : Type*} [CommRing R] {n : ℕ}
    (z : (Fin n ⊕ Fin n) → Bool) (iStar : Fin n) (hiStar : z (.inl iStar) = z (.inr iStar)) :
    open Classical in
    2 * #(univ.filter fun S : Finset (Fin n) =>
      (-1 : R) ^ #S * ∏ i ∈ S, encodeBit (-1) 1 (z (.inl i)) * encodeBit (-1) 1 (z (.inr i)) ≠
        -1) ≤ 2 ^ n := by
  classical
  let g (i : Fin n) : R := encodeBit (-1) 1 (z (.inl i)) * encodeBit (-1) 1 (z (.inr i))
  let q (S : Finset (Fin n)) : R := (-1 : R) ^ #S * ∏ i ∈ S, g i
  have hgiStar : g iStar = 1 := by
    simp only [g, hiStar]
    cases z (.inr iStar) <;> simp only [encodeBit_false, encodeBit_true, mul_one, neg_mul_neg]
  have hq_toggle (S : Finset (Fin n)) : q (S ∆ {iStar}) = -q S := by
    by_cases hi : iStar ∈ S
    · rw [symmDiff_of_ge (Finset.singleton_subset_iff.2 hi), Finset.sdiff_singleton_eq_erase]
      have hcard : #S = #(S.erase iStar) + 1 := (Finset.card_erase_add_one hi).symm
      have hprod : ∏ i ∈ S, g i = ∏ i ∈ S.erase iStar, g i := by
        rw [← Finset.mul_prod_erase S g hi, hgiStar, one_mul]
      simp only [q, hcard, hprod, pow_succ]
      ring
    · rw [(Finset.disjoint_singleton_right.2 hi).symmDiff_eq_sup, Finset.union_singleton]
      have hcard : #(insert iStar S) = #S + 1 := Finset.card_insert_of_notMem hi
      have hprod : ∏ i ∈ insert iStar S, g i = ∏ i ∈ S, g i := by
        rw [Finset.prod_insert hi, hgiStar, one_mul]
      simp only [q, hcard, hprod, pow_succ]
      ring
  have hq_pm (S : Finset (Fin n)) : q S = 1 ∨ q S = -1 := by
    have hprod_pm : ∀ A : Finset (Fin n), (∏ i ∈ A, g i) = 1 ∨ (∏ i ∈ A, g i) = -1 := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        left
        simp only [Finset.prod_empty]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hga : g a = 1 ∨ g a = -1 := by
          simp only [g]
          cases z (.inl a) <;> cases z (.inr a) <;>
            simp only [encodeBit_false, encodeBit_true, mul_one, one_mul, neg_mul_neg,
              or_true, true_or]
        rcases hga with h1 | h1 <;> rcases ih with h2 | h2 <;> simp only [h1, h2]
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)
        · exact Or.inr (by ring)
        · exact Or.inl (by ring)
    rcases Nat.even_or_odd #S with hev | hodd <;> rcases hprod_pm S with hp | hp
    · exact Or.inl (by simp only [q, hev.neg_one_pow, hp, mul_one])
    · exact Or.inr (by simp only [q, hev.neg_one_pow, hp, one_mul])
    · exact Or.inr (by simp only [q, hodd.neg_one_pow, hp, mul_one])
    · exact Or.inl (by simp only [q, hodd.neg_one_pow, hp, neg_mul_neg, one_mul])
  set BadS : Finset (Finset (Fin n)) := univ.filter fun S => q S ≠ -1
  by_cases htriv : (-1 : R) = 1
  · have hemp : BadS = ∅ := by
      ext S
      simp only [BadS, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not]
      rcases hq_pm S with h1 | h1
      · exact h1.trans htriv.symm
      · exact h1
    rw [hemp, card_empty, mul_zero]
    exact Nat.zero_le _
  · set GoodS : Finset (Finset (Fin n)) := univ.filter fun S => q S = -1
    have htot : #BadS + #GoodS = 2 ^ n := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
        (p := fun S => q S = -1)
      rw [add_comm] at h
      simpa only [BadS, GoodS, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using h
    have hle : #BadS ≤ #GoodS :=
      Finset.card_le_card_of_injOn (· ∆ {iStar})
        (fun S hS => by
          simp only [BadS, GoodS, Finset.coe_filter, Set.mem_ofPred_eq, mem_univ,
            true_and] at hS ⊢
          rcases hq_pm S with h1 | h1
          · rw [hq_toggle, h1]
          · exact absurd h1 hS)
        (fun S₁ _ S₂ _ h => by
          simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ {iStar}) h)
    omega

/-- **Alman–Chattopadhyay–Williams ([AlmanChattopadhyayWilliams2025], Theorem 7 — `{-1, 1}` upper
bound):** over every commutative ring `R` with `IsUnit (2 : R)` (including every field of
characteristic `≠ 2`, `ℚ`, `ℝ`, and `ZMod m` for odd `m`), for all `n, k : ℕ`, `compBool n` has an
explicit `{-1, 1}`-basis probabilistic polynomial of sparsity at most `2 ^ k` and error at most
`(2 ^ k : ℝ)⁻¹`. -/
theorem exists_probPoly_compBool_pmOne {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) (n k : ℕ) :
    ∃ P : ProbPoly R (Fin n ⊕ Fin n),
      P.SparsityLe (2 ^ k) ∧
      P.ComputesWithError (-1) 1 (compBool n) ((2 ^ k : ℝ)⁻¹) := by
  classical
  obtain ⟨u2, hu2⟩ := h2
  let P : ProbPoly R (Fin n ⊕ Fin n) :=
    ProbPoly.uniform (Fin k → Finset (Fin n)) (compPmOnePoly u2)
  refine ⟨P, fun T _ => support_card_compPmOnePoly_le u2 T, fun z => ?_⟩
  let g (i : Fin n) : R := encodeBit (-1) 1 (z (.inl i)) * encodeBit (-1) 1 (z (.inr i))
  let q (S : Finset (Fin n)) : R := (-1 : R) ^ #S * ∏ i ∈ S, g i
  by_cases hcomp : compBool n z = true
  · have hzero : P.errorProb (-1) 1 (compBool n) z = 0 := by
      simp only [ProbPoly.errorProb, P, ProbPoly.uniform, hcomp, encodeBit_true]
      refine Finset.sum_eq_zero fun T _ => ?_
      have hall : ∀ i : Fin n, z (.inl i) ≠ z (.inr i) := of_decide_eq_true hcomp
      have hg_neg (i : Fin n) : g i = -1 := by
        have hi := hall i
        simp only [g]
        cases h1 : z (.inl i) <;> cases h2 : z (.inr i) <;>
          simp only [h1, h2, ne_eq, not_true_eq_false] at hi <;>
          simp only [encodeBit_false, encodeBit_true, mul_one, one_mul]
      have heval : MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) = 1 := by
        rw [eval_compPmOnePoly]
        have hP : ∏ j : Fin k, u2.inv * (1 + (-1 : R) ^ #(T j) * ∏ i ∈ T j, g i) = 1 :=
          Finset.prod_eq_one fun j _ => by
            have hprod : ∏ i ∈ T j, g i = (-1 : R) ^ #(T j) := by
              rw [Finset.prod_congr rfl fun i _ => hg_neg i, Finset.prod_const]
            have h2u : (1 : R) + 1 = (u2 : R) := by
              rw [hu2]
              ring
            rw [hprod, ← mul_pow, neg_one_mul, neg_neg, one_pow, h2u]
            exact u2.inv_val
        change -1 + 2 * (∏ j : Fin k, u2.inv * (1 + (-1 : R) ^ #(T j) * ∏ i ∈ T j, g i)) = 1
        rw [hP]
        ring
      rw [ite_eq_left heval]
    rw [hzero]
    positivity
  · have hfalse : compBool n z = false := Bool.eq_false_iff.2 hcomp
    have hex : ∃ i : Fin n, z (.inl i) = z (.inr i) := by
      have hnot : ¬ ∀ i : Fin n, z (.inl i) ≠ z (.inr i) := of_decide_eq_false hfalse
      push Not at hnot
      exact hnot
    obtain ⟨iStar, hiStar⟩ := hex
    set BadS : Finset (Finset (Fin n)) := univ.filter fun S => q S ≠ -1
    have hBadS_card : 2 * #BadS ≤ 2 ^ n := compPmOne_badS_card_le (R := R) z iStar hiStar
    have herr_sub :
        (univ.filter fun T : Fin k → Finset (Fin n) =>
          MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) ≠ -1) ⊆
          Fintype.piFinset (fun _ : Fin k => BadS) := by
      intro T hT
      rw [mem_filter] at hT
      rw [Fintype.mem_piFinset]
      intro j
      rw [mem_filter]
      refine ⟨mem_univ _, fun hj => hT.2 ?_⟩
      rw [eval_compPmOnePoly]
      have hzero : ∏ j' : Fin k, u2.inv * (1 + q (T j')) = 0 :=
        Finset.prod_eq_zero (mem_univ j) (by rw [hj, add_neg_cancel, mul_zero])
      change -1 + 2 * (∏ j' : Fin k, u2.inv * (1 + q (T j'))) = -1
      rw [hzero, mul_zero, add_zero]
    have hcard_err :
        #(univ.filter fun T : Fin k → Finset (Fin n) =>
          MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) ≠ -1) * 2 ^ k ≤
          (2 ^ n) ^ k := by
      calc _ ≤ #(Fintype.piFinset (fun _ : Fin k => BadS)) * 2 ^ k :=
            Nat.mul_le_mul_right _ (Finset.card_le_card herr_sub)
        _ = (2 * #BadS) ^ k := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              mul_pow, mul_comm]
        _ ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left hBadS_card k
    have herr_eq :
        P.errorProb (-1) 1 (compBool n) z =
          (#(univ.filter fun T : Fin k → Finset (Fin n) =>
            MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) ≠ -1) : ℝ) /
            ((2 ^ n : ℝ) ^ k) := by
      simp only [ProbPoly.errorProb, P, ProbPoly.uniform, hfalse, encodeBit_false]
      rw [Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul,
        show (Fintype.card (Fin k → Finset (Fin n)) : ℝ) = (2 ^ n : ℝ) ^ k by
          simp only [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow,
            Nat.cast_ofNat]]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases h : MvPolynomial.eval (encodeBits (-1) 1 z) (compPmOnePoly u2 T) = -1
      · rw [ite_eq_left h, ite_eq_right (not_not.2 h), Nat.cast_zero, zero_mul]
      · rw [ite_eq_right h, ite_eq_left h, Nat.cast_one, one_mul]
    rw [herr_eq, div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ n : ℝ) ^ k),
      mul_comm ((2 ^ k : ℝ)⁻¹), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ k : ℝ))]
    exact_mod_cast hcard_err

/-- **Polynomial sparsity and inverse-polynomial error for `COMP_n` over `{-1, 1}`**
(Alman–Chattopadhyay–Williams ITCS 2025, Theorem 7): for every commutative ring `R` with
`IsUnit (2 : R)` and every `d : ℕ`, `compBool n` admits a `{-1, 1}`-basis probabilistic polynomial
with sparsity at most `2 * (n + 2) ^ d` and error at most `((n + 2) ^ d : ℝ)⁻¹`. -/
theorem exists_poly_probPoly_compBool_pmOne {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    (n d : ℕ) :
    ∃ P : ProbPoly R (Fin n ⊕ Fin n),
      P.SparsityLe (2 * (n + 2) ^ d) ∧
      P.ComputesWithError (-1) 1 (compBool n) (((n + 2 : ℝ) ^ d)⁻¹) := by
  let k : ℕ := Nat.clog 2 ((n + 2) ^ d)
  obtain ⟨P, hS, herr⟩ := exists_probPoly_compBool_pmOne h2 n k
  have hk_ge : (n + 2) ^ d ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
  have hk_le : 2 ^ k ≤ 2 * (n + 2) ^ d := by
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]
      have hpos : 1 ≤ (n + 2) ^ d := Nat.one_le_pow d (n + 2) (by omega)
      omega
    · have hlt : 2 ^ (k - 1) < (n + 2) ^ d :=
        (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (Nat.pred_lt hk0)
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0), pow_succ, mul_comm]
      omega
  refine ⟨P, fun ω hω => (hS ω hω).trans hk_le, fun z => (herr z).trans ?_⟩
  have hgeR : ((n + 2 : ℝ) ^ d) ≤ (2 ^ k : ℝ) := by exact_mod_cast hk_ge
  exact inv_anti₀ (by positivity) hgeR

/-- **Sharp integer boundary for Theorem 7:** over `ℤ` (where `2` is not a unit), every
probabilistic polynomial computing `compBool 2` with exact `{-1, 1}` outputs has worst-case error
at least `1 / 4`, because for any `p ∈ ℤ[x₁, x₂, y₁, y₂]` the sum of `p(1, 1, y₁, y₂)` over
`(y₁, y₂) ∈ {-1, 1}²` is divisible by `4`, whereas the target truth-table sum is `-2`. -/
theorem compBool_two_int_pmOne_error_ge_quarter {ε : ℝ}
    (P : ProbPoly ℤ (Fin 2 ⊕ Fin 2))
    (herr : P.ComputesWithError (-1) 1 (compBool 2) ε) :
    1 / 4 ≤ ε := by
  classical
  -- Four inputs `u b₁ b₂` with `x = (true, true)` and `y = (b₁, b₂)`
  let u (b₁ b₂ : Bool) : (Fin 2 ⊕ Fin 2) → Bool
    | .inl _ => true
    | .inr ⟨0, _⟩ => b₁
    | .inr ⟨1, _⟩ => b₂
  -- Every polynomial `p : MvPolynomial (Fin 2 ⊕ Fin 2) ℤ` errs on at least one of the 4 inputs
  have hdet : ∀ p : MvPolynomial (Fin 2 ⊕ Fin 2) ℤ,
      ∃ b₁ b₂ : Bool,
        MvPolynomial.eval (encodeBits (-1) 1 (u b₁ b₂)) p ≠
          encodeBit (-1) 1 (compBool 2 (u b₁ b₂)) := by
    intro p
    by_contra hall
    push Not at hall
    have hsum_target :
        encodeBit (-1 : ℤ) 1 (compBool 2 (u false false)) +
        encodeBit (-1 : ℤ) 1 (compBool 2 (u false true)) +
        encodeBit (-1 : ℤ) 1 (compBool 2 (u true false)) +
        encodeBit (-1 : ℤ) 1 (compBool 2 (u true true)) = -2 := by decide
    -- Show `4 ∣ ∑ b₁, ∑ b₂, eval (encodeBits (-1) 1 (u b₁ b₂)) p`
    have hdiv4 : (4 : ℤ) ∣
        MvPolynomial.eval (encodeBits (-1) 1 (u false false)) p +
        MvPolynomial.eval (encodeBits (-1) 1 (u false true)) p +
        MvPolynomial.eval (encodeBits (-1) 1 (u true false)) p +
        MvPolynomial.eval (encodeBits (-1) 1 (u true true)) p := by
      have hterm : ∀ α ∈ p.support,
          (4 : ℤ) ∣
            (p.coeff α * (∏ v, (encodeBits (-1) 1 (u false false) v) ^ (α v)) +
             p.coeff α * (∏ v, (encodeBits (-1) 1 (u false true) v) ^ (α v)) +
             p.coeff α * (∏ v, (encodeBits (-1) 1 (u true false) v) ^ (α v)) +
             p.coeff α * (∏ v, (encodeBits (-1) 1 (u true true) v) ^ (α v))) := by
        intro α _
        let e1 := α (.inr 0)
        let e2 := α (.inr 1)
        have hprod_eval (b₁ b₂ : Bool) :
            (∏ v, (encodeBits (-1 : ℤ) 1 (u b₁ b₂) v) ^ (α v)) =
              (encodeBit (-1 : ℤ) 1 b₁) ^ e1 * (encodeBit (-1 : ℤ) 1 b₂) ^ e2 := by
          rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
          simp only [encodeBits, u, encodeBit_true, one_pow, mul_one, one_mul, e1, e2]
        rw [hprod_eval, hprod_eval, hprod_eval, hprod_eval]
        have hfac :
            p.coeff α * ((-1 : ℤ) ^ e1 * (-1 : ℤ) ^ e2) +
            p.coeff α * ((-1 : ℤ) ^ e1 * (1 : ℤ) ^ e2) +
            p.coeff α * ((1 : ℤ) ^ e1 * (-1 : ℤ) ^ e2) +
            p.coeff α * ((1 : ℤ) ^ e1 * (1 : ℤ) ^ e2) =
            p.coeff α * (((-1 : ℤ) ^ e1 + 1) * ((-1 : ℤ) ^ e2 + 1)) := by
          simp only [one_pow]; ring
        simp only [encodeBit_false, encodeBit_true]
        rw [hfac]
        have h2dvd (e : ℕ) : (2 : ℤ) ∣ (-1 : ℤ) ^ e + 1 := by
          rcases Nat.even_or_odd e with hev | hodd
          · rw [hev.neg_one_pow]; norm_num
          · rw [hodd.neg_one_pow]; norm_num
        rcases h2dvd e1 with ⟨k1, hk1⟩
        rcases h2dvd e2 with ⟨k2, hk2⟩
        refine ⟨p.coeff α * k1 * k2, ?_⟩
        rw [hk1, hk2]; ring
      simp only [MvPolynomial.eval_eq']
      have hrearr :
          (∑ α ∈ p.support, p.coeff α * ∏ v, (encodeBits (-1) 1 (u false false) v) ^ (α v)) +
          (∑ α ∈ p.support, p.coeff α * ∏ v, (encodeBits (-1) 1 (u false true) v) ^ (α v)) +
          (∑ α ∈ p.support, p.coeff α * ∏ v, (encodeBits (-1) 1 (u true false) v) ^ (α v)) +
          (∑ α ∈ p.support, p.coeff α * ∏ v, (encodeBits (-1) 1 (u true true) v) ^ (α v)) =
          ∑ α ∈ p.support,
            (p.coeff α * (∏ v, (encodeBits (-1) 1 (u false false) v) ^ (α v)) +
             p.coeff α * (∏ v, (encodeBits (-1) 1 (u false true) v) ^ (α v)) +
             p.coeff α * (∏ v, (encodeBits (-1) 1 (u true false) v) ^ (α v)) +
             p.coeff α * (∏ v, (encodeBits (-1) 1 (u true true) v) ^ (α v))) := by
        simp only [← Finset.sum_add_distrib]
      rw [hrearr]
      exact Finset.dvd_sum hterm
    rw [hall false false, hall false true, hall true false, hall true true, hsum_target] at hdiv4
    norm_num at hdiv4
  -- Average error over the 4 inputs is at least `1 / 4`
  have hsum_err :
      1 ≤ P.errorProb (-1) 1 (compBool 2) (u false false) +
          P.errorProb (-1) 1 (compBool 2) (u false true) +
          P.errorProb (-1) 1 (compBool 2) (u true false) +
          P.errorProb (-1) 1 (compBool 2) (u true true) := by
    rw [← P.sum_weight_eq_one]
    simp only [ProbPoly.errorProb, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    obtain ⟨b₁, b₂, hne⟩ := hdet (P.poly ω)
    have hw := P.weight_nonneg ω
    cases b₁ <;> cases b₂ <;> simp only [ite_eq_right hne] <;> split_ifs <;> linarith
  have h4 : 1 ≤ 4 * ε := by
    linarith [herr (u false false), herr (u false true), herr (u true false), herr (u true true)]
  linarith

/-! ### 6. Generic degree-to-sparsity lower bound (`Ω(2 ^ d)`) and unconditional `2 ^ Ω(√n / p)`
sparsity lower bound for `MAJORITY_n` -/

/-- Razborov–Smolensky degree-`ℓ * (p - 1)` approximator of a single Boolean monomial
`monomial R M` using shared random subsets `T : Fin ℓ → Finset (Fin n)`. -/
private def approxMonomial {R : Type*} [CommRing R] (p : ℕ) {n ℓ : ℕ}
    (T : Fin ℓ → Finset (Fin n)) (M : Finset (Fin n)) (x : BitString n) : R :=
  Smolensky.andApprox p (fun j => T j ∩ M) (fun i => bitVal R (x i))

private theorem approxMonomial_mem_lowDegree {R : Type*} [CommRing R] (p : ℕ) {n ℓ : ℕ}
    (T : Fin ℓ → Finset (Fin n)) (M : Finset (Fin n)) :
    approxMonomial (R := R) p T M ∈ lowDegree R (Fin n) (ℓ * (p - 1)) := by
  have h := Smolensky.andApprox_comp_mem (R := R) (D := 1) p (fun j => T j ∩ M)
    (v := fun i x => bitVal R (x i)) (fun i => bitVal_mem_lowDegree i)
  rw [mul_one] at h
  exact h

private theorem card_approxMonomial_wrong_mul_le {R : Type*} [CommRing R] [DecidableEq R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {n ℓ : ℕ} (M : Finset (Fin n)) (x : BitString n) :
    #(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
      approxMonomial (R := R) p T M x ≠ monomial R M x) * 2 ^ ℓ ≤ (2 ^ n) ^ ℓ := by
  let u : Fin n → Bool := fun i => decide (i ∈ M) && !(x i)
  have hsum_eq (S : Finset (Fin n)) :
      ∑ i ∈ S ∩ M, (1 - bitVal R (x i)) = ∑ i ∈ S, bitVal R (u i) := by
    have hfilt : S ∩ M = S.filter (fun i => i ∈ M) := by
      ext i; simp only [mem_inter, mem_filter]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ M
    · simp only [hi, ↓reduceIte, u, decide_true, Bool.true_and]
      cases x i <;> simp only [bitVal_false, bitVal_true, Bool.not_false, Bool.not_true, sub_zero,
        sub_self]
    · simp only [hi, ↓reduceIte, u, decide_false, Bool.false_and, bitVal_false]
  have happrox_eq (T : Fin ℓ → Finset (Fin n)) :
      approxMonomial (R := R) p T M x = 1 - Smolensky.orApprox p T (fun i => bitVal R (u i)) := by
    simp only [approxMonomial, Smolensky.andApprox, Smolensky.orApprox]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hsum_eq (T j)]
  have hmon_eq : monomial R M x = 1 - bitVal R (decide (∃ j : Fin n, u j = true)) := by
    rw [monomial_apply]
    by_cases hall : ∀ i ∈ M, x i = true
    · have hno : ¬ ∃ j : Fin n, u j = true := by
        rintro ⟨j, hj⟩
        simp only [u, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hj
        exact Bool.false_ne_true (hj.2.symm.trans (hall j hj.1))
      rw [ite_eq_left hall, decide_eq_false hno, bitVal_false, sub_zero]
    · have hex : ∃ j : Fin n, u j = true := by
        push Not at hall
        obtain ⟨j, hjM, hjx⟩ := hall
        refine ⟨j, ?_⟩
        simp only [u, hjM, decide_true, Bool.true_and, Bool.not_eq_true']
        exact Bool.eq_false_iff.2 hjx
      rw [ite_eq_right hall, decide_eq_true hex, bitVal_true, sub_self]
  have hfilt_eq :
      (univ.filter fun T : Fin ℓ → Finset (Fin n) =>
        approxMonomial (R := R) p T M x ≠ monomial R M x) =
      (univ.filter fun T : Fin ℓ → Finset (Fin n) =>
        Smolensky.orApprox p T (fun i => bitVal R (u i)) ≠
          bitVal R (decide (∃ j : Fin n, u j = true))) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, happrox_eq, hmon_eq, ne_eq]
    constructor <;> intro h heq <;> apply h
    · rw [heq]
    · exact sub_right_injective heq
  rw [hfilt_eq]
  exact Smolensky.card_orApprox_wrong_mul_le u

/-- Evaluating `MvPolynomial` on `{0, 1}` bits collapses every monomial `α` to the multilinear
monomial `monomial R α.support x`. -/
private theorem eval_encodeBits_zero_one {R : Type*} [CommRing R] {n : ℕ}
    (q : MvPolynomial (Fin n) R) (x : BitString n) :
    MvPolynomial.eval (encodeBits 0 1 x) q =
      ∑ α ∈ q.support, q.coeff α * monomial R α.support x := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun α _ => congrArg (q.coeff α * ·) ?_
  unfold BitString.monomial
  refine Finset.prod_congr rfl fun i hi => ?_
  have hpos : α i ≠ 0 := Finsupp.mem_support_iff.1 hi
  simp only [encodeBits, encodeBit_zero_one]
  cases x i with
  | false => simp only [bitVal_false, zero_pow hpos]
  | true => simp only [bitVal_true, one_pow]

private theorem approxPoly_compress_card_le {R : Type*} [CommRing R] [DecidableEq R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {n S ℓ : ℕ} (q : MvPolynomial (Fin n) R)
    (hS : q.support.card ≤ S) (x : BitString n) :
    open Classical in
    (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
      (∑ α ∈ q.support, q.coeff α * approxMonomial p T α.support x) ≠
        MvPolynomial.eval (encodeBits 0 1 x) q) : ℝ) ≤
      (S : ℝ) / (2 : ℝ) ^ ℓ * ((2 ^ n : ℝ) ^ ℓ) := by
  classical
  have hsub :
      (univ.filter fun T : Fin ℓ → Finset (Fin n) =>
        (∑ α ∈ q.support, q.coeff α * approxMonomial p T α.support x) ≠
          MvPolynomial.eval (encodeBits 0 1 x) q) ⊆
      q.support.biUnion fun α =>
        univ.filter fun T : Fin ℓ → Finset (Fin n) =>
          approxMonomial (R := R) p T α.support x ≠ monomial R α.support x := by
    intro T hT; rw [mem_filter] at hT; rw [mem_biUnion]
    by_contra hall; push Not at hall; apply hT.2; rw [eval_encodeBits_zero_one]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hnot := hall α hα
    simp only [mem_filter, mem_univ, true_and, not_not] at hnot
    rw [hnot]
  have hnat :
      #(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
        (∑ α ∈ q.support, q.coeff α * approxMonomial p T α.support x) ≠
          MvPolynomial.eval (encodeBits 0 1 x) q) * 2 ^ ℓ ≤ S * (2 ^ n) ^ ℓ := by
    calc _ ≤ (∑ α ∈ q.support, #(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
              approxMonomial (R := R) p T α.support x ≠ monomial R α.support x)) * 2 ^ ℓ :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ α ∈ q.support, #(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
              approxMonomial (R := R) p T α.support x ≠ monomial R α.support x) * 2 ^ ℓ := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _α ∈ q.support, (2 ^ n) ^ ℓ :=
          Finset.sum_le_sum fun α _ => card_approxMonomial_wrong_mul_le α.support x
      _ = q.support.card * (2 ^ n) ^ ℓ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S * (2 ^ n) ^ ℓ := Nat.mul_le_mul_right _ hS
  have hreal :
      (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
        (∑ α ∈ q.support, q.coeff α * approxMonomial p T α.support x) ≠
          MvPolynomial.eval (encodeBits 0 1 x) q) : ℝ) * (2 : ℝ) ^ ℓ ≤
        (S : ℝ) * ((2 ^ n : ℝ) ^ ℓ) := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  calc (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
          (∑ α ∈ q.support, q.coeff α * approxMonomial p T α.support x) ≠
            MvPolynomial.eval (encodeBits 0 1 x) q) : ℝ)
      = (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
          (∑ α ∈ q.support, q.coeff α * approxMonomial p T α.support x) ≠
            MvPolynomial.eval (encodeBits 0 1 x) q) : ℝ) * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ ℓ := by
        field_simp [hpos.ne']
    _ ≤ (S : ℝ) * ((2 ^ n : ℝ) ^ ℓ) / (2 : ℝ) ^ ℓ := div_le_div_of_nonneg_right hreal hpos.le
    _ = (S : ℝ) / (2 : ℝ) ^ ℓ * ((2 ^ n : ℝ) ^ ℓ) := by ring

private theorem approxPoly_sum_bound {R : Type*} [CommRing R] [DecidableEq R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {n S ℓ : ℕ} {ε : ℝ} {f : BitString n → Bool}
    (P : ProbPoly R (Fin n)) (hS : P.SparsityLe S) (herr : P.ComputesWithError 0 1 f ε) :
    open Classical in
    ∑ ω : P.Seed, P.weight ω * ∑ T : Fin ℓ → Finset (Fin n),
        (#(univ.filter fun x : BitString n =>
          (∑ α ∈ (P.poly ω).support, (P.poly ω).coeff α * approxMonomial p T α.support x) ≠
            bitVal R (f x)) : ℝ) ≤
      ((2 ^ n : ℝ) ^ ℓ) * (2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by
  classical
  let Q (ω : P.Seed) (T : Fin ℓ → Finset (Fin n)) (x : BitString n) : R :=
    ∑ α ∈ (P.poly ω).support, (P.poly ω).coeff α * approxMonomial p T α.support x
  have hper_x (x : BitString n) :
      ∑ ω : P.Seed, P.weight ω *
          (#(univ.filter fun T : Fin ℓ → Finset (Fin n) => Q ω T x ≠ bitVal R (f x)) : ℝ) ≤
        ((2 ^ n : ℝ) ^ ℓ) * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by
    have htri (ω : P.Seed) :
        (#(univ.filter fun T : Fin ℓ → Finset (Fin n) => Q ω T x ≠ bitVal R (f x)) : ℝ) ≤
          (if MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω) = bitVal R (f x) then 0
            else ((2 ^ n : ℝ) ^ ℓ)) +
          (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
            Q ω T x ≠ MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω)) : ℝ) := by
      by_cases heq : MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω) = bitVal R (f x)
      · rw [ite_eq_left heq, zero_add, heq]
      · rw [ite_eq_right heq]
        have hcard_le : #(univ.filter fun T : Fin ℓ → Finset (Fin n) => Q ω T x ≠ bitVal R (f x)) ≤
            (2 ^ n) ^ ℓ := (Finset.card_filter_le _ _).trans_eq (by
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin])
        have hcardR : (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
            Q ω T x ≠ bitVal R (f x)) : ℝ) ≤ ((2 ^ n : ℝ) ^ ℓ) := by exact_mod_cast hcard_le
        linarith [Nat.cast_nonneg (α := ℝ) #(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
          Q ω T x ≠ MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω))]
    calc _ ≤ ∑ ω : P.Seed, P.weight ω *
            ((if MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω) = bitVal R (f x) then 0
              else ((2 ^ n : ℝ) ^ ℓ)) +
             (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
               Q ω T x ≠ MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω)) : ℝ)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (htri ω) (P.weight_nonneg ω)
      _ = (∑ ω : P.Seed, P.weight ω *
            if MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω) = bitVal R (f x) then 0
            else ((2 ^ n : ℝ) ^ ℓ)) +
          (∑ ω : P.Seed, P.weight ω * (#(univ.filter fun T : Fin ℓ → Finset (Fin n) =>
              Q ω T x ≠ MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω)) : ℝ)) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ ((2 ^ n : ℝ) ^ ℓ) * ε + ((2 ^ n : ℝ) ^ ℓ) * ((S : ℝ) / (2 : ℝ) ^ ℓ) := by
          refine add_le_add ?_ ?_
          · have heq1 :
                ∑ ω : P.Seed, P.weight ω *
                  (if MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω) = bitVal R (f x) then 0
                   else ((2 ^ n : ℝ) ^ ℓ)) =
                  ((2 ^ n : ℝ) ^ ℓ) * P.errorProb 0 1 f x := by
              rw [ProbPoly.errorProb, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ => by
                simp only [encodeBit_zero_one]; split_ifs <;> ring
            rw [heq1]; exact mul_le_mul_of_nonneg_left (herr x) (by positivity)
          · calc _ ≤ ∑ ω : P.Seed, P.weight ω * ((S : ℝ) / (2 : ℝ) ^ ℓ * ((2 ^ n : ℝ) ^ ℓ)) := by
                  refine Finset.sum_le_sum fun ω _ => ?_
                  by_cases hw0 : P.weight ω = 0
                  · simp only [hw0, zero_mul, le_refl]
                  · exact mul_le_mul_of_nonneg_left
                      (approxPoly_compress_card_le (P.poly ω) (hS ω hw0) x) (P.weight_nonneg ω)
              _ = ((2 ^ n : ℝ) ^ ℓ) * ((S : ℝ) / (2 : ℝ) ^ ℓ) := by
                  rw [← Finset.sum_mul, P.sum_weight_eq_one, one_mul]; ring
      _ = ((2 ^ n : ℝ) ^ ℓ) * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by ring
  have hswap :
      ∑ ω : P.Seed, P.weight ω * ∑ T : Fin ℓ → Finset (Fin n),
          (#(univ.filter fun x : BitString n => Q ω T x ≠ bitVal R (f x)) : ℝ) =
        ∑ x : BitString n, ∑ ω : P.Seed, P.weight ω *
          (#(univ.filter fun T : Fin ℓ → Finset (Fin n) => Q ω T x ≠ bitVal R (f x)) : ℝ) := by
    calc _ = ∑ ω : P.Seed, P.weight ω * ∑ x : BitString n,
              (#(univ.filter fun T : Fin ℓ → Finset (Fin n) => Q ω T x ≠ bitVal R (f x)) : ℝ) :=
            Finset.sum_congr rfl fun ω _ => by
              simp only [Finset.card_filter, Nat.cast_sum]; rw [Finset.sum_comm]
      _ = ∑ ω : P.Seed, ∑ x : BitString n, P.weight ω *
              (#(univ.filter fun T : Fin ℓ → Finset (Fin n) => Q ω T x ≠ bitVal R (f x)) : ℝ) :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = _ := Finset.sum_comm
  rw [hswap]
  calc _ ≤ ∑ _x : BitString n, ((2 ^ n : ℝ) ^ ℓ) * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) :=
        Finset.sum_le_sum fun x _ => hper_x x
    _ = ((2 ^ n : ℝ) ^ ℓ) * (2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- **Razborov–Smolensky sparsity-to-degree compression over every prime-characteristic ring `R`:**
given any `ε`-error, sparsity-`≤ S` probabilistic polynomial over `R` (`CharP R p`, `p` prime)
computing `f : BitString n → Bool` in the `{0, 1}` basis, for every `ℓ : ℕ` there exists a
deterministic polynomial `Q ∈ BitString.lowDegree R (Fin n) (ℓ * (p - 1))` disagreeing with `f`
on at most `(ε + S / 2 ^ ℓ) * 2 ^ n` inputs. -/
theorem exists_lowDegree_approx_of_probPoly_sparsity {R : Type*} [CommRing R] [DecidableEq R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {n S ℓ : ℕ} {ε : ℝ} {f : BitString n → Bool}
    (P : ProbPoly R (Fin n)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 f ε) :
    ∃ Q : BitString n → R,
      Q ∈ lowDegree R (Fin n) (ℓ * (p - 1)) ∧
      (#(univ.filter fun x : BitString n => Q x ≠ bitVal R (f x)) : ℝ) / (2 : ℝ) ^ n ≤
        ε + (S : ℝ) / (2 : ℝ) ^ ℓ := by
  classical
  let Q (ω : P.Seed) (T : Fin ℓ → Finset (Fin n)) (x : BitString n) : R :=
    ∑ α ∈ (P.poly ω).support, (P.poly ω).coeff α * approxMonomial p T α.support x
  have hQ_mem (ω : P.Seed) (T : Fin ℓ → Finset (Fin n)) :
      Q ω T ∈ lowDegree R (Fin n) (ℓ * (p - 1)) := by
    have hfun : Q ω T = ∑ α ∈ (P.poly ω).support,
        (P.poly ω).coeff α • approxMonomial (R := R) p T α.support := by
      funext x; simp only [Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact sum_mem_lowDegree _ fun α _ =>
      Submodule.smul_mem _ _ (approxMonomial_mem_lowDegree p T α.support)
  let totalErr (ω : P.Seed) (T : Fin ℓ → Finset (Fin n)) : ℝ :=
    (#(univ.filter fun x : BitString n => Q ω T x ≠ bitVal R (f x)) : ℝ)
  have hsum_bound := approxPoly_sum_bound (p := p) (ℓ := ℓ) P hS herr
  have hex : ∃ ω : P.Seed, ∃ T : Fin ℓ → Finset (Fin n),
      totalErr ω T ≤ (2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by
    by_contra hall; push Not at hall
    have hne_pos : ∃ ω : P.Seed, 0 < P.weight ω := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ ω : P.Seed, P.weight ω = 0 :=
        Finset.sum_eq_zero fun ω _ => le_antisymm (hnone ω) (P.weight_nonneg ω)
      linarith [P.sum_weight_eq_one]
    have hcard_T : (Fintype.card (Fin ℓ → Finset (Fin n)) : ℝ) = (2 ^ n : ℝ) ^ ℓ := by
      simp only [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
    have hinner_lt (ω : P.Seed) :
        ((2 ^ n : ℝ) ^ ℓ) * ((2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ)) <
          ∑ T : Fin ℓ → Finset (Fin n), totalErr ω T := by
      calc _ = ∑ _T : Fin ℓ → Finset (Fin n), (2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_T]
        _ < ∑ T : Fin ℓ → Finset (Fin n), totalErr ω T :=
            Finset.sum_lt_sum_of_nonempty univ_nonempty fun T _ => hall ω T
    obtain ⟨ω₀, hω₀⟩ := hne_pos
    have hgt : ((2 ^ n : ℝ) ^ ℓ) * (2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ) <
        ∑ ω : P.Seed, P.weight ω * ∑ T : Fin ℓ → Finset (Fin n), totalErr ω T := by
      calc _ = (∑ ω : P.Seed, P.weight ω) *
              (((2 ^ n : ℝ) ^ ℓ) * ((2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ))) := by
            rw [P.sum_weight_eq_one, one_mul]; ring
        _ = ∑ ω : P.Seed, P.weight ω *
              (((2 ^ n : ℝ) ^ ℓ) * ((2 : ℝ) ^ n * (ε + (S : ℝ) / (2 : ℝ) ^ ℓ))) := by
            rw [Finset.sum_mul]
        _ < _ := Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hinner_lt ω).le
              (P.weight_nonneg ω)) ⟨ω₀, mem_univ _, mul_lt_mul_of_pos_left (hinner_lt ω₀) hω₀⟩
    linarith
  obtain ⟨ω₀, T₀, hle⟩ := hex
  refine ⟨Q ω₀ T₀, hQ_mem ω₀ T₀, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  simpa only [totalErr, mul_comm] using hle

/-- **Generic degree-to-sparsity lower bound (`Ω(2 ^ d)`):** over any prime-characteristic ring `R`
(`CharP R p`, `p` prime), if every degree-`≤ ℓ * (p - 1)` polynomial agrees with `f` on at most
a `γ`-fraction of inputs, then every `ε`-error `{0, 1}`-basis probabilistic polynomial for `f` of
sparsity `≤ S` satisfies `(1 - γ - ε) * 2 ^ ℓ ≤ S`. Over `ZMod 2`, `p - 1 = 1`, yielding
`S ≥ (1 - γ - ε) * 2 ^ ℓ = Ω(2 ^ ℓ)`. -/
theorem sparsity_ge_of_lowDegree_inapprox {R : Type*} [CommRing R] [DecidableEq R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {n S ℓ : ℕ} {ε γ : ℝ} {f : BitString n → Bool}
    (P : ProbPoly R (Fin n)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 f ε)
    (hinapprox : ∀ Q : BitString n → R, Q ∈ lowDegree R (Fin n) (ℓ * (p - 1)) →
      (#(univ.filter fun x : BitString n => Q x = bitVal R (f x)) : ℝ) / (2 : ℝ) ^ n ≤ γ) :
    (1 - γ - ε) * (2 : ℝ) ^ ℓ ≤ (S : ℝ) := by
  obtain ⟨Q, hQ_mem, hQ_err⟩ :=
    exists_lowDegree_approx_of_probPoly_sparsity (p := p) (ℓ := ℓ) P hS herr
  have hQ_agree := hinapprox Q hQ_mem
  have htot :
      #(univ.filter fun x : BitString n => Q x = bitVal R (f x)) +
      #(univ.filter fun x : BitString n => Q x ≠ bitVal R (f x)) = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      (p := fun x => Q x = bitVal R (f x))
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  have htotR :
      (#(univ.filter fun x : BitString n => Q x = bitVal R (f x)) : ℝ) / (2 : ℝ) ^ n +
      (#(univ.filter fun x : BitString n => Q x ≠ bitVal R (f x)) : ℝ) / (2 : ℝ) ^ n = 1 := by
    rw [← add_div]
    have hsum :
        (#(univ.filter fun x : BitString n => Q x = bitVal R (f x)) : ℝ) +
        (#(univ.filter fun x : BitString n => Q x ≠ bitVal R (f x)) : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast htot
    rw [hsum, div_self (by positivity)]
  have hdiv : 1 - γ - ε ≤ (S : ℝ) / (2 : ℝ) ^ ℓ := by linarith
  exact (le_div_iff₀ (by positivity)).1 hdiv

/-- **Sparsity–error tradeoff for `majority n` over every field `F` of prime characteristic `p`**
(all primes `p`, including `p = 2`): chaining `sparsity_ge_of_lowDegree_inapprox` with
`Smolensky.real_agree_majority_le_of_mem_lowDegree` yields
`1 / 2 - ε ≤ (ℓ * (p - 1) + 1) / √(n + 1) + S / 2 ^ ℓ` for every `ℓ : ℕ`. -/
theorem majority_probPoly_sparsity_tradeoff {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {n S ℓ : ℕ} {ε : ℝ}
    (P : ProbPoly F (Fin n)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 (majority n) ε) :
    1 / 2 - ε ≤ ((ℓ * (p - 1) + 1 : ℕ) : ℝ) / Real.sqrt ((n : ℝ) + 1) + (S : ℝ) / (2 : ℝ) ^ ℓ := by
  classical
  have h := sparsity_ge_of_lowDegree_inapprox (p := p) (ℓ := ℓ) P hS herr
    (γ := 1 / 2 + ((ℓ * (p - 1) + 1 : ℕ) : ℝ) / Real.sqrt ((n : ℝ) + 1)) fun Q hQ => by
      have hm := Smolensky.real_agree_majority_le_of_mem_lowDegree hQ
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hm
  have hdiv := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity)).2 h
  linarith

/-- **Unconditional `2 ^ Ω(√n / p)` probabilistic sparsity lower bound for `majority n` over every
field `F` of prime characteristic `p` (including `p = 2`):** for every `n ≥ 63`, every `1 / 4`-error
`{0, 1}`-basis probabilistic polynomial for `majority n` over `F` (of arbitrary degree) has sparsity
`S` satisfying `2 ^ ((Nat.sqrt (n + 1) / 8 - 1) / (p - 1)) ≤ 8 * S`. -/
theorem majority_probPoly_sparsity_exp_lb {F : Type*} [Field F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {n S : ℕ} {ε : ℝ}
    (hn : 63 ≤ n) (hε : ε ≤ 1 / 4)
    (P : ProbPoly F (Fin n)) (hS : P.SparsityLe S)
    (herr : P.ComputesWithError 0 1 (majority n) ε) :
    2 ^ ((Nat.sqrt (n + 1) / 8 - 1) / (p - 1)) ≤ 8 * S := by
  classical
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  set ℓ : ℕ := (Nat.sqrt (n + 1) / 8 - 1) / (p - 1)
  have htrade := majority_probPoly_sparsity_tradeoff (p := p) (ℓ := ℓ) P hS herr
  have hsq_ge8 : 8 ≤ Nat.sqrt (n + 1) := by
    rw [Nat.le_sqrt]
    omega
  have hmul_le : ℓ * (p - 1) + 1 ≤ Nat.sqrt (n + 1) / 8 := by
    have h1 : ℓ * (p - 1) ≤ Nat.sqrt (n + 1) / 8 - 1 := Nat.div_mul_le_self _ _
    omega
  have hsqrt_le : (Nat.sqrt (n + 1) : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le (n + 1)
  have hfrac_le : ((ℓ * (p - 1) + 1 : ℕ) : ℝ) / Real.sqrt ((n : ℝ) + 1) ≤ 1 / 8 := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    rw [div_le_iff₀ hsqrt_pos]
    have hnat8 : 8 * (ℓ * (p - 1) + 1) ≤ Nat.sqrt (n + 1) := by
      calc 8 * (ℓ * (p - 1) + 1) ≤ 8 * (Nat.sqrt (n + 1) / 8) := Nat.mul_le_mul_left 8 hmul_le
        _ ≤ Nat.sqrt (n + 1) := Nat.mul_div_le _ _
    cast_linarith [hnat8, hsqrt_le]
  have hS_real : (2 : ℝ) ^ ℓ ≤ 8 * (S : ℝ) := by
    have h1 : (1 / 8 : ℝ) ≤ (S : ℝ) / (2 : ℝ) ^ ℓ := by linarith
    have h2 := (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity)).1 h1
    linarith
  exact_mod_cast hS_real

end Cslib.Circuits.Boolean.ProbabilisticPoly
