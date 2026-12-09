/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.FunctionalPigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Combination
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Invariant
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Sharp Nullstellensatz `n + 1` lower bound and tight Polynomial Calculus `⌈n / 2⌉ + 1` upper bound
for `algFPHP`

This module resolves the open sharpness and separation gaps noted in
`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.FunctionalPigeonhole` on the
algebraic functional pigeonhole principle `algFPHP m n R` (`m` pigeons, `n` holes):

1. **Sharp Nullstellensatz degree `n + 1`** (extending the Nullstellensatz degree framework of
   [BeameEtAl1996] to an exact zero-division characterization for `algFPHP`):
   - **Lower bound (`Cslib.Logic.PL.NS.not_refutableInDegree_algFPHP_of_factorial_ne_zero`):**
     over every commutative ring `R` in which `(n.factorial : R) ≠ 0` (including `ℤ`, every field
     of characteristic `0`, and every field of characteristic `> n`), for `n ≥ 1`, `algFPHP m n R`
     has no Nullstellensatz refutation of degree `≤ n`. The proof uses a zero-division linear
     functional assigning `((n - ρ.card).factorial : R)` to each partial matching `ρ` and `0` to
     non-matchings, annihilating every Boolean, functionality, and hole multiple as well as every
     pigeon-axiom multiple of degree `≤ n` while evaluating to `(n.factorial : R) ≠ 0` on `1`.
   - **Matching upper bound (`Cslib.Logic.PL.NS.refutableInDegree_algFPHP_succ`):** over every
     commutative ring `R`, for `n < m`, `algFPHP m n R` admits an explicit Nullstellensatz
     refutation of degree `≤ n + 1` via injective-tuple expansion across pigeons `0, …, n`.
   - **Exact characterization
     (`Cslib.Logic.PL.NS.refutableInDegree_algFPHP_iff_of_factorial_ne_zero`):**
     whenever `1 ≤ n < m` and `(n.factorial : R) ≠ 0`,
     `NS.RefutableInDegree (algFPHP m n R) d ↔ n + 1 ≤ d`.
2. **Tight Polynomial Calculus degree `⌈n / 2⌉ + 1`:**
   - **Upper bound (`Cslib.Logic.PL.PC.refutableInDegree_algFPHP_ceil_half_succ`):** over every
     commutative ring `R` (of any characteristic, with zero division), for `n < m`, `algFPHP m n R`
     admits an explicit Polynomial Calculus refutation of degree `≤ (n + 1) / 2 + 1 = ⌈n / 2⌉ + 1`,
     matching Razborov [Razborov1998] and Impagliazzo–Pudlák–Sgall [ImpagliazzoPudlakSgall1999].
     The derivation descends inductively on the hole-subset size `u` from `⌊n / 2⌋` down to `0`
     using the truncated inclusion-exclusion polynomials
     `Φ(S, U) = ∑_{t ≤ |U|} (-1)^t e_t(S, U)` (`|S| + |U| = n + 1`), reaching `Φ(S, ∅) = 1`.
   - **Exact characterization (`Cslib.Logic.PL.PC.refutableInDegree_algFPHP_iff`):** over every
     nontrivial commutative ring `R`, for `1 ≤ n < m`,
     `PC.RefutableInDegree (algFPHP m n R) d ↔ (n + 1) / 2 + 1 ≤ d`.
3. **Exact factor-2 PC vs. NS degree separation on `algFPHP`
   (`Cslib.Logic.PL.PC.refutableInDegree_and_not_ns_refutableInDegree_algFPHP`):**
   whenever `2 ≤ n < m` and `(n.factorial : R) ≠ 0`, `algFPHP m n R` is PC-refutable in degree
   `(n + 1) / 2 + 1 ≤ n` yet has no Nullstellensatz refutation of degree `≤ n` (at `n = 1`, both
   PC and NS have exact degree `2`, so `2 ≤ n` is the exact threshold for strict separation).

## Main results

* `Cslib.Logic.PL.NS.not_refutableInDegree_algFPHP_of_factorial_ne_zero`
* `Cslib.Logic.PL.NS.refutableInDegree_algFPHP_succ`
* `Cslib.Logic.PL.NS.refutableInDegree_algFPHP_iff_of_factorial_ne_zero`
* `Cslib.Logic.PL.PC.refutableInDegree_algFPHP_ceil_half_succ`
* `Cslib.Logic.PL.PC.refutableInDegree_algFPHP_iff`
* `Cslib.Logic.PL.PC.refutableInDegree_and_not_ns_refutableInDegree_algFPHP`

## References

* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, and P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*, Proc. London Math. Soc. s3-73(1), 1–26][BeameEtAl1996]
* [A. A. Razborov, *Lower Bounds for the Polynomial Calculus*, Computational Complexity
  7(4), 291–324][Razborov1998]
* [R. Impagliazzo, P. Pudlák, and J. Sgall, *Lower Bounds for the Polynomial Calculus and the
  Gröbner Basis Algorithm*, Computational Complexity 8(2), 127–144][ImpagliazzoPudlakSgall1999]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Algebraic

private theorem totalDegree_finset_prod_le {ι V R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial V R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-! ### 1. Sharp `n + 1` Nullstellensatz degree lower bound via matching-factorial functional -/

section NSLowerBound

variable {m n : ℕ} {R : Type*} [CommRing R]

private def IsMatch (ρ : Finset (Fin m × Fin n)) : Prop :=
  ∀ p ∈ ρ, ∀ q ∈ ρ, (p.1 = q.1 ∨ p.2 = q.2) → p = q

private noncomputable def matchWeight (n : ℕ) (R : Type*) [CommRing R]
    (ρ : Finset (Fin m × Fin n)) : R :=
  open scoped Classical in
  if IsMatch ρ then ((n - ρ.card).factorial : R) else 0

private theorem isMatch_empty : IsMatch (∅ : Finset (Fin m × Fin n)) := fun _ hp => nomatch hp

private theorem isMatch_mono {ρ₁ ρ₂ : Finset (Fin m × Fin n)}
    (h : IsMatch ρ₂) (hsub : ρ₁ ⊆ ρ₂) : IsMatch ρ₁ :=
  fun p hp q hq hor => h p (hsub hp) q (hsub hq) hor

private theorem card_ran_eq_of_isMatch {ρ : Finset (Fin m × Fin n)} (hρ : IsMatch ρ) :
    (ρ.image Prod.snd).card = ρ.card :=
  Finset.card_image_of_injOn fun p hp q hq h => hρ p hp q hq (Or.inr h)

private theorem isMatch_insert_iff {ρ : Finset (Fin m × Fin n)} {i : Fin m} {j : Fin n}
    (hρ : IsMatch ρ) (hi : i ∉ ρ.image Prod.fst) :
    IsMatch (insert (i, j) ρ) ↔ j ∉ ρ.image Prod.snd := by
  constructor
  · intro hins hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hj
    have heq := hins (i, p.2) (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp)
      (Or.inr rfl)
    exact hi (Finset.mem_image.2 ⟨p, hp, (Prod.mk.inj heq).1.symm⟩)
  · intro hj p hp q hq hor
    rcases Finset.mem_insert.1 hp with rfl | hp' <;>
    rcases Finset.mem_insert.1 hq with rfl | hq'
    · rfl
    · exfalso
      rcases hor with h1 | h2
      · exact hi (Finset.mem_image.2 ⟨q, hq', h1.symm⟩)
      · exact hj (Finset.mem_image.2 ⟨q, hq', h2.symm⟩)
    · exfalso
      rcases hor with h1 | h2
      · exact hi (Finset.mem_image.2 ⟨p, hp', h1⟩)
      · exact hj (Finset.mem_image.2 ⟨p, hp', h2⟩)
    · exact hρ p hp' q hq' hor

/-- Linear functional sending `c • X^μ` to `c * ((n - |supp μ|)!)` when `supp μ` is a partial
matching, and `0` otherwise. -/
private noncomputable def nsMatchEval (m n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin m × Fin n) R →ₗ[R] R where
  toFun p := ∑ μ ∈ p.support, p.coeff μ * matchWeight n R μ.support
  map_add' p q := by
    classical
    have h1 : ∑ μ ∈ (p + q).support, (p + q).coeff μ * matchWeight n R μ.support =
        ∑ μ ∈ p.support ∪ q.support, (p + q).coeff μ * matchWeight n R μ.support :=
      Finset.sum_subset support_add fun μ _ h => by rw [notMem_support_iff.1 h, zero_mul]
    have h2 : ∑ μ ∈ p.support, p.coeff μ * matchWeight n R μ.support =
        ∑ μ ∈ p.support ∪ q.support, p.coeff μ * matchWeight n R μ.support :=
      Finset.sum_subset Finset.subset_union_left fun μ _ h => by
        rw [notMem_support_iff.1 h, zero_mul]
    have h3 : ∑ μ ∈ q.support, q.coeff μ * matchWeight n R μ.support =
        ∑ μ ∈ p.support ∪ q.support, q.coeff μ * matchWeight n R μ.support :=
      Finset.sum_subset Finset.subset_union_right fun μ _ h => by
        rw [notMem_support_iff.1 h, zero_mul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [show (p + q).coeff μ = p.coeff μ + q.coeff μ from (lcoeff R μ).map_add p q, add_mul]
  map_smul' r p := by
    classical
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (r • p).support ⊆ p.support := fun μ hμ => by
      rw [mem_support_iff] at hμ ⊢
      intro h0; exact hμ (by simp [h0])
    have h1 : ∑ μ ∈ (r • p).support, (r • p).coeff μ * matchWeight n R μ.support =
        ∑ μ ∈ p.support, (r • p).coeff μ * matchWeight n R μ.support :=
      Finset.sum_subset hsub fun μ _ h => by rw [notMem_support_iff.1 h, zero_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun μ _ => by
      rw [show (r • p).coeff μ = r * p.coeff μ from (lcoeff R μ).map_smul r p, mul_assoc]

private theorem nsMatchEval_monomial (μ : (Fin m × Fin n) →₀ ℕ) (c : R) :
    nsMatchEval m n R (monomial μ c) = c * matchWeight n R μ.support := by
  classical
  dsimp only [nsMatchEval, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∑ s ∈ (monomial μ c).support, (monomial μ c).coeff s * matchWeight n R s.support =
      ∑ s ∈ ({μ} : Finset ((Fin m × Fin n) →₀ ℕ)),
        (monomial μ c).coeff s * matchWeight n R s.support :=
    Finset.sum_subset support_monomial_subset fun s _ h => by
      rw [notMem_support_iff.1 h, zero_mul]
  rw [h1, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

private theorem nsMatchEval_one :
    nsMatchEval m n R (1 : MvPolynomial (Fin m × Fin n) R) = (n.factorial : R) := by
  classical
  rw [show (1 : MvPolynomial (Fin m × Fin n) R) = monomial 0 1 from rfl,
    nsMatchEval_monomial, one_mul, Finsupp.support_zero, matchWeight, ite_eq_left isMatch_empty,
    Finset.card_empty, Nat.sub_zero]

private theorem support_add_single_eq (v : Fin m × Fin n) (μ : (Fin m × Fin n) →₀ ℕ) :
    (Finsupp.single v 1 + μ).support = insert v μ.support := by
  classical
  ext w
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases hvw : v = w
  · subst hvw; simp
  · simp [hvw, eq_comm]

private theorem support_add_single_two_eq (v : Fin m × Fin n) (μ : (Fin m × Fin n) →₀ ℕ) :
    (Finsupp.single v 2 + μ).support = insert v μ.support := by
  classical
  ext w
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases hvw : v = w
  · subst hvw; simp
  · simp [hvw, eq_comm]

private theorem nsMatchEval_boolAxiom_mul (v : Fin m × Fin n)
    (P : MvPolynomial (Fin m × Fin n) R) :
    nsMatchEval m n R (boolAxiom v * P) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    have hmul : boolAxiom v * monomial μ c =
        monomial (Finsupp.single v 2 + μ) c - monomial (Finsupp.single v 1 + μ) c := by
      rw [boolAxiom, sq, sub_mul, mul_assoc, X, monomial_mul_monomial, one_mul,
        monomial_mul_monomial, one_mul, ← add_assoc, ← Finsupp.single_add]
    rw [hmul, map_sub, nsMatchEval_monomial, nsMatchEval_monomial, support_add_single_two_eq,
      support_add_single_eq, sub_self]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

private theorem nsMatchEval_conflict_mul {u v : Fin m × Fin n} (hne : u ≠ v)
    (hconf : u.1 = v.1 ∨ u.2 = v.2) (P : MvPolynomial (Fin m × Fin n) R) :
    nsMatchEval m n R (X u * X v * P) = 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    have hmul : X u * X v * monomial μ c =
        monomial (Finsupp.single u 1 + (Finsupp.single v 1 + μ)) c := by
      rw [X, X, mul_assoc, monomial_mul_monomial, one_mul, monomial_mul_monomial, one_mul]
    rw [hmul, nsMatchEval_monomial, support_add_single_eq, support_add_single_eq, matchWeight]
    have hnot : ¬ IsMatch (insert u (insert v μ.support)) := fun hm =>
      hne (hm u (Finset.mem_insert_self _ _) v
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hconf)
    rw [ite_eq_right hnot, mul_zero]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

private theorem card_support_le_degree (μ : (Fin m × Fin n) →₀ ℕ) :
    μ.support.card ≤ μ.degree := by
  change μ.support.card ≤ μ.sum fun _ k => k
  rw [Finsupp.sum]
  calc μ.support.card = ∑ _v ∈ μ.support, 1 := by simp
    _ ≤ ∑ v ∈ μ.support, μ v := Finset.sum_le_sum fun v hv =>
        Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)

private theorem nsMatchEval_pigeonPoly_mul_monomial (i : Fin m)
    {μ : (Fin m × Fin n) →₀ ℕ} (hdeg : μ.degree + 1 ≤ n) (c : R) :
    nsMatchEval m n R (algPHPPigeonPoly i * monomial μ c) = 0 := by
  classical
  have hmul : algPHPPigeonPoly i * monomial μ c =
      monomial μ c - ∑ j : Fin n, monomial (Finsupp.single (i, j) 1 + μ) c := by
    rw [algPHPPigeonPoly, sumEqOnePoly, sub_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [X, monomial_mul_monomial, one_mul]
  rw [hmul, map_sub, map_sum, nsMatchEval_monomial]
  have hsum : ∑ j : Fin n, nsMatchEval m n R (monomial (Finsupp.single (i, j) 1 + μ) c) =
      c * ∑ j : Fin n, matchWeight n R (insert (i, j) μ.support) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nsMatchEval_monomial, support_add_single_eq]
  rw [hsum, ← mul_sub]
  suffices h : matchWeight n R μ.support -
      ∑ j : Fin n, matchWeight n R (insert (i, j) μ.support) = 0 by
    rw [h, mul_zero]
  by_cases hρ : IsMatch μ.support
  · by_cases hi : i ∈ μ.support.image Prod.fst
    · obtain ⟨p, hp, hpi⟩ := Finset.mem_image.1 hi
      have hpeq : (i, p.2) = p := Prod.ext hpi.symm rfl
      have hsingle : ∑ j : Fin n, matchWeight n R (insert (i, j) μ.support) =
          matchWeight n R μ.support := by
        rw [Finset.sum_eq_single p.2]
        · rw [hpeq, Finset.insert_eq_of_mem hp]
        · intro j _ hne
          rw [matchWeight]
          refine ite_eq_right fun hm => hne ?_
          have heq := hm (i, j) (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp)
            (Or.inl hpi.symm)
          exact (Prod.mk.inj heq).2
        · intro hnot; exact absurd (Finset.mem_univ p.2) hnot
      rw [hsingle, sub_self]
    · have hcard_lt : μ.support.card < n :=
        lt_of_le_of_lt (card_support_le_degree μ) (by omega)
      have hsum_free : ∑ j : Fin n, matchWeight n R (insert (i, j) μ.support) =
          ∑ j ∈ (Finset.univ : Finset (Fin n)) \ μ.support.image Prod.snd,
            ((n - (μ.support.card + 1)).factorial : R) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjnot : j ∉ μ.support.image Prod.snd := (Finset.mem_sdiff.1 hj).2
          have hins : IsMatch (insert (i, j) μ.support) := (isMatch_insert_iff hρ hi).2 hjnot
          have hnotmem : (i, j) ∉ μ.support := fun hmem =>
            hi (Finset.mem_image.2 ⟨(i, j), hmem, rfl⟩)
          rw [matchWeight, ite_eq_left hins, Finset.card_insert_of_notMem hnotmem]
        · intro j _ hnot
          have hjmem : j ∈ μ.support.image Prod.snd := by
            by_contra hjnot
            exact hnot (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjnot⟩)
          have hnotm : ¬ IsMatch (insert (i, j) μ.support) :=
            fun hm => ((isMatch_insert_iff hρ hi).1 hm) hjmem
          rw [matchWeight, ite_eq_right hnotm]
      rw [hsum_free, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, card_ran_eq_of_isMatch hρ, matchWeight, ite_eq_left hρ]
      have hfac : (n - μ.support.card) * (n - (μ.support.card + 1)).factorial =
          (n - μ.support.card).factorial := by
        have hsub : n - μ.support.card = (n - (μ.support.card + 1)) + 1 := by omega
        rw [hsub, Nat.factorial_succ]
      have hcast : ((n - μ.support.card : ℕ) : R) * ((n - (μ.support.card + 1)).factorial : R) =
          ((n - μ.support.card).factorial : R) := by rw [← Nat.cast_mul, hfac]
      rw [hcast, sub_self]
  · have hzero : ∑ j : Fin n, matchWeight n R (insert (i, j) μ.support) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [matchWeight, ite_eq_right fun hm => hρ (isMatch_mono hm (Finset.subset_insert _ _))]
    rw [matchWeight, ite_eq_right hρ, hzero, sub_self]

private theorem nsMatchEval_pigeonPoly_mul (i : Fin m)
    {P : MvPolynomial (Fin m × Fin n) R} (hdeg : P.totalDegree + 1 ≤ n) :
    nsMatchEval m n R (algPHPPigeonPoly i * P) = 0 := by
  classical
  rw [P.as_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hμdeg : μ.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
  exact nsMatchEval_pigeonPoly_mul_monomial i (by omega) (P.coeff μ)

/-- **Sharp `n + 1` Nullstellensatz degree lower bound for `algFPHP`** (extending the
Nullstellensatz degree framework of [BeameEtAl1996]): over every commutative ring `R` in which
`(n.factorial : R) ≠ 0` (in particular every field of characteristic `0` or `> n`, and `ℤ`), for
`n ≥ 1` holes and any number `m` of pigeons, `algFPHP m n R` has no Nullstellensatz refutation of
degree `≤ n`. -/
theorem NS.not_refutableInDegree_algFPHP_of_factorial_ne_zero {m n : ℕ} {R : Type*} [CommRing R]
    (hn : 0 < n) (hfac : (n.factorial : R) ≠ 0) :
    ¬ NS.RefutableInDegree (algFPHP m n R) n := by
  have : Nontrivial R := ⟨⟨(n.factorial : R), 0, hfac⟩⟩
  rintro ⟨P, hP, hdeg⟩
  rw [NS.degree_le_iff] at hdeg
  have hzero : nsMatchEval m n R (∑ k : Fin (algFPHP m n R).length,
      (algFPHP m n R).get k * P k) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hPk : P k = 0
    · rw [hPk, mul_zero, map_zero]
    · have hk_deg := hdeg k hPk
      have hmem : (algFPHP m n R).get k ∈ algFPHP m n R := List.get_mem _ _
      rcases mem_algFPHP.1 hmem with hc | ⟨v, hv⟩
      · rcases mem_algFPHPConstraints.1 hc with ⟨i, hi⟩ | ⟨i, j, j', hjj', hfn⟩ |
            ⟨i, i', j, hii', hhl⟩
        · rw [← hi] at hk_deg ⊢
          rw [totalDegree_algPHPPigeonPoly_eq_one hn i] at hk_deg
          exact nsMatchEval_pigeonPoly_mul i (by omega)
        · rw [← hfn]
          exact nsMatchEval_conflict_mul (fun h => hjj'.ne (Prod.mk.inj h).2) (Or.inl rfl) (P k)
        · rw [← hhl]
          exact nsMatchEval_conflict_mul (fun h => hii'.ne (Prod.mk.inj h).1) (Or.inr rfl) (P k)
      · rw [← hv]
        exact nsMatchEval_boolAxiom_mul v (P k)
  rw [hP, nsMatchEval_one] at hzero
  exact hfac hzero

end NSLowerBound

/-! ### 2. Matching `n + 1` Nullstellensatz degree upper bound over every commutative ring -/

section NSUpperBound

variable {m n : ℕ} {R : Type*} [CommRing R]

private noncomputable def tupleMono {k : ℕ} (hk : k ≤ m) (f : Fin k ↪ Fin n) :
    MvPolynomial (Fin m × Fin n) R :=
  ∏ t : Fin k, X (⟨t.val, lt_of_lt_of_le t.isLt hk⟩, f t)

private noncomputable def tupleSum (k : ℕ) (hk : k ≤ m) : MvPolynomial (Fin m × Fin n) R :=
  ∑ f : Fin k ↪ Fin n, tupleMono (R := R) hk f

private theorem totalDegree_tupleMono_le {k : ℕ} (hk : k ≤ m) (f : Fin k ↪ Fin n) :
    (tupleMono (R := R) hk f).totalDegree ≤ k := by
  calc (tupleMono (R := R) hk f).totalDegree
      ≤ ∑ t : Fin k, (X (⟨t.val, lt_of_lt_of_le t.isLt hk⟩, f t) :
          MvPolynomial (Fin m × Fin n) R).totalDegree :=
        totalDegree_finset_prod_le _ _
    _ ≤ ∑ _t : Fin k, 1 := Finset.sum_le_sum fun t _ => MvPolynomial.totalDegree_X_le _
    _ = k := by simp

private theorem totalDegree_prod_erase_tupleMono_le {k : ℕ} (hk : k ≤ m) (f : Fin k ↪ Fin n)
    (r : Fin k) :
    (∏ t ∈ (Finset.univ : Finset (Fin k)).erase r,
        (X (⟨t.val, lt_of_lt_of_le t.isLt hk⟩, f t) : MvPolynomial (Fin m × Fin n) R)).totalDegree ≤
      k - 1 := by
  calc (∏ t ∈ (Finset.univ : Finset (Fin k)).erase r,
          (X (⟨t.val, lt_of_lt_of_le t.isLt hk⟩, f t) : MvPolynomial (Fin m × Fin n) R)).totalDegree
      ≤ ∑ t ∈ (Finset.univ : Finset (Fin k)).erase r,
          (X (⟨t.val, lt_of_lt_of_le t.isLt hk⟩,
              f t) : MvPolynomial (Fin m × Fin n) R).totalDegree :=
        totalDegree_finset_prod_le _ _
    _ ≤ ∑ _t ∈ (Finset.univ : Finset (Fin k)).erase r, 1 :=
        Finset.sum_le_sum fun t _ => MvPolynomial.totalDegree_X_le _
    _ = k - 1 := by simp [Finset.card_erase_of_mem]

private def extendEmb {k : ℕ} (f : Fin k ↪ Fin n) (j : Fin n) (hj : j ∉ Set.range f) :
    Fin (k + 1) ↪ Fin n where
  toFun t := if h : t.val < k then f ⟨t.val, h⟩ else j
  inj' a b hab := by
    dsimp only at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (Fin.mk.inj (f.injective hab))
    · exact absurd ⟨⟨a.val, ha⟩, hab⟩ hj
    · exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ hj
    · exact Fin.ext (by omega)

private theorem tupleMono_extendEmb {k : ℕ} (hk : k + 1 ≤ m) (f : Fin k ↪ Fin n) (j : Fin n)
    (hj : j ∉ Set.range f) :
    tupleMono (R := R) hk (extendEmb f j hj) =
      tupleMono (R := R) (Nat.le_of_succ_le hk) f * X (⟨k, hk⟩, j) := by
  unfold tupleMono
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    congr 1
    exact congrArg (Prod.mk _) (dite_eq_left t.isLt)
  · congr 1
    exact congrArg (Prod.mk _) (dite_eq_right (lt_irrefl k))

private theorem tupleSum_step_ns {k : ℕ} (hk : k + 1 ≤ m) :
    ∃ P, NS.IsProof (algFPHP m n R) P
        (tupleSum (R := R) k (Nat.le_of_succ_le hk) - tupleSum (R := R) (k + 1) hk) ∧
      NS.degree (algFPHP m n R) P ≤ k + 1 := by
  classical
  -- Pigeon-axiom part: `∑ f, algPHPPigeonPoly ⟨k, hk⟩ * tupleMono f`
  obtain ⟨P₁, hP₁, hdeg₁⟩ := NS.exists_isProof_of_sum (F := algFPHP m n R)
    (s := (Finset.univ : Finset (Fin k ↪ Fin n)))
    (f := fun _ => algPHPPigeonPoly (R := R) ⟨k, hk⟩)
    (g := fun f => tupleMono (R := R) (Nat.le_of_succ_le hk) f)
    (fun _ _ => algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP ⟨k, hk⟩))
    (d := k + 1) fun f _ _ => by
      have h1 := totalDegree_algPHPPigeonPoly_le (m := m) (n := n) (R := R) ⟨k, hk⟩
      have h2 := totalDegree_tupleMono_le (R := R) (Nat.le_of_succ_le hk) f
      omega
  -- Hole-axiom part: `∑ f, ∑ r : Fin k, (X (r, f r) * X (k, f r)) * (∏ t ≠ r, X (t, f t))`
  let holeAx (p : (Fin k ↪ Fin n) × Fin k) : MvPolynomial (Fin m × Fin n) R :=
    X (⟨p.2.val, lt_of_lt_of_le p.2.isLt (Nat.le_of_succ_le hk)⟩, p.1 p.2) * X (⟨k, hk⟩, p.1 p.2)
  let holeCof (p : (Fin k ↪ Fin n) × Fin k) : MvPolynomial (Fin m × Fin n) R :=
    ∏ t ∈ (Finset.univ : Finset (Fin k)).erase p.2,
      X (⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_succ_le hk)⟩, p.1 t)
  obtain ⟨P₂, hP₂, hdeg₂⟩ := NS.exists_isProof_of_sum (F := algFPHP m n R)
    (s := (Finset.univ : Finset ((Fin k ↪ Fin n) × Fin k)))
    (f := holeAx) (g := holeCof)
    (fun p _ => algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (p.1 p.2)))
    (d := k + 1) fun p _ _ => by
      have h1 : (holeAx p).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (MvPolynomial.totalDegree_X_le _) (MvPolynomial.totalDegree_X_le _))
      have h2 : (holeCof p).totalDegree ≤ k - 1 :=
        totalDegree_prod_erase_tupleMono_le (R := R) (Nat.le_of_succ_le hk) p.1 p.2
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact p.2.elim0)
      omega
  -- Verify algebraic sum equals `tupleSum k - tupleSum (k + 1)`
  have hsum_eq :
      (∑ f : Fin k ↪ Fin n, algPHPPigeonPoly ⟨k, hk⟩ * tupleMono (Nat.le_of_succ_le hk) f) +
        (∑ p : (Fin k ↪ Fin n) × Fin k, holeAx p * holeCof p) =
        tupleSum (R := R) k (Nat.le_of_succ_le hk) - tupleSum (R := R) (k + 1) hk := by
    have hsplit (f : Fin k ↪ Fin n) :
        algPHPPigeonPoly ⟨k, hk⟩ * tupleMono (Nat.le_of_succ_le hk) f +
          ∑ r : Fin k, holeAx (f, r) * holeCof (f, r) =
          tupleMono (R := R) (Nat.le_of_succ_le hk) f -
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ Set.range f),
              tupleMono (R := R) (Nat.le_of_succ_le hk) f * X (⟨k, hk⟩, j) := by
      rw [algPHPPigeonPoly, sumEqOnePoly, sub_mul, one_mul, Finset.sum_mul]
      have hhole_eq : ∑ r : Fin k, holeAx (f, r) * holeCof (f, r) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∈ Set.range f),
            tupleMono (R := R) (Nat.le_of_succ_le hk) f * X (⟨k, hk⟩, j) := by
        refine Finset.sum_nbij (fun r : Fin k => f r)
          (fun r _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨r, rfl⟩⟩)
          (fun r₁ _ r₂ _ h => f.injective h)
          (fun j hj => by
            obtain ⟨r, rfl⟩ := (Finset.mem_filter.1 hj).2
            exact ⟨r, Finset.mem_univ _, rfl⟩)
          fun r _ => ?_
        dsimp only [holeAx, holeCof, tupleMono]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        ring
      have hpart :
          (∑ j : Fin n, (X (⟨k, hk⟩, j) : MvPolynomial (Fin m × Fin n) R) *
            tupleMono (Nat.le_of_succ_le hk) f) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∈ Set.range f),
            tupleMono (R := R) (Nat.le_of_succ_le hk) f * X (⟨k, hk⟩, j)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ Set.range f),
            tupleMono (R := R) (Nat.le_of_succ_le hk) f * X (⟨k, hk⟩, j)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ Set.range f)]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hhole_eq, hpart]
      ring
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    have h1 : ∑ f : Fin k ↪ Fin n, (algPHPPigeonPoly ⟨k, hk⟩ *
        tupleMono (Nat.le_of_succ_le hk) f + ∑ r : Fin k, holeAx (f, r) * holeCof (f, r)) =
        tupleSum (R := R) k (Nat.le_of_succ_le hk) -
          ∑ f : Fin k ↪ Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ Set.range f),
            tupleMono (R := R) (Nat.le_of_succ_le hk) f * X (⟨k, hk⟩, j) := by
      rw [tupleSum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun f _ => hsplit f
    rw [h1]
    congr 1
    -- Bijection between `(f, j ∉ range f)` and `Fin (k + 1) ↪ Fin n`
    rw [tupleSum, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p hp => extendEmb p.1 p.2 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      (fun g _ => ?_)
      (fun p hp => (tupleMono_extendEmb hk p.1 p.2
        (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2).symm)
    · have hf : p₁.1 = p₂.1 := by
        refine Function.Embedding.ext fun t => ?_
        have := congrArg (fun e : Fin (k + 1) ↪ Fin n => e t.castSucc) heq
        change (if h : t.val < k then p₁.1 ⟨t.val, h⟩ else p₁.2) =
          (if h : t.val < k then p₂.1 ⟨t.val, h⟩ else p₂.2) at this
        rwa [dite_eq_left t.isLt, dite_eq_left t.isLt] at this
      have hj : p₁.2 = p₂.2 := by
        have := congrArg (fun e : Fin (k + 1) ↪ Fin n => e (Fin.last k)) heq
        change (if h : k < k then p₁.1 ⟨k, h⟩ else p₁.2) =
          (if h : k < k then p₂.1 ⟨k, h⟩ else p₂.2) at this
        rwa [dite_eq_right (lt_irrefl k), dite_eq_right (lt_irrefl k)] at this
      cases p₁; cases p₂; dsimp only at hf hj; subst hf; subst hj; rfl
    · refine ⟨⟨⟨fun t => g t.castSucc, fun a b h => Fin.castSucc_inj.1 (g.injective h)⟩,
          g (Fin.last k)⟩,
        Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rintro ⟨t, ht⟩; exact (Fin.castSucc_lt_last t).ne (g.injective ht)⟩⟩, ?_⟩
      refine Function.Embedding.ext fun t => ?_
      change (if h : t.val < k then g (⟨t.val, h⟩ : Fin k).castSucc else g (Fin.last k)) = g t
      split_ifs with ht
      · exact congrArg g (Fin.ext rfl)
      · exact congrArg g (Fin.ext (by have := t.isLt; simp only [Fin.val_last]; omega))
  refine ⟨fun i => P₁ i + P₂ i, hsum_eq ▸ hP₁.add hP₂, NS.degree_le_iff.2 fun i hi => ?_⟩
  rw [NS.degree_le_iff] at hdeg₁ hdeg₂
  by_cases h1 : P₁ i = 0
  · rw [h1, zero_add] at hi ⊢; exact hdeg₂ i hi
  · by_cases h2 : P₂ i = 0
    · rw [h2, add_zero] at hi ⊢; exact hdeg₁ i hi
    · exact (Nat.add_le_add_left (MvPolynomial.totalDegree_add _ _) _).trans
        (by have := hdeg₁ i h1; have := hdeg₂ i h2; omega)

/-- **Matching `n + 1` Nullstellensatz degree upper bound for `algFPHP`**: over every commutative
ring `R`, whenever `n < m`, `algFPHP m n R` has a Nullstellensatz refutation of degree at most
`n + 1`. -/
theorem NS.refutableInDegree_algFPHP_succ {m n : ℕ} {R : Type*} [CommRing R] (hnm : n < m) :
    NS.RefutableInDegree (algFPHP m n R) (n + 1) := by
  classical
  have hstep : ∀ k : ℕ, (hk : k ≤ n + 1) →
      ∃ P, NS.IsProof (algFPHP m n R) P
          (tupleSum (R := R) 0 (Nat.zero_le m) - tupleSum (R := R) k (hk.trans hnm)) ∧
        NS.degree (algFPHP m n R) P ≤ n + 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, by simp [NS.IsProof], by simp [NS.degree]⟩
    | succ k ih =>
      intro hk
      obtain ⟨P₁, hP₁, hd₁⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨P₂, hP₂, hd₂⟩ := tupleSum_step_ns (m := m) (n := n) (R := R) (hk.trans hnm)
      refine ⟨fun i => P₁ i + P₂ i, ?_, NS.degree_le_iff.2 fun i hi => ?_⟩
      · have heq : (tupleSum (n := n) (R := R) 0 (Nat.zero_le m) -
            tupleSum (n := n) (R := R) k ((Nat.le_of_succ_le hk).trans hnm)) +
            (tupleSum (n := n) (R := R) k ((Nat.le_of_succ_le hk).trans hnm) -
            tupleSum (n := n) (R := R) (k + 1) (hk.trans hnm)) =
            tupleSum (n := n) (R := R) 0 (Nat.zero_le m) -
            tupleSum (n := n) (R := R) (k + 1) (hk.trans hnm) := by
          ring
        exact heq ▸ hP₁.add hP₂
      · rw [NS.degree_le_iff] at hd₁ hd₂
        by_cases h1 : P₁ i = 0
        · rw [h1, zero_add] at hi ⊢; exact (hd₂ i hi).trans hk
        · by_cases h2 : P₂ i = 0
          · rw [h2, add_zero] at hi ⊢; exact hd₁ i hi
          · exact (Nat.add_le_add_left (MvPolynomial.totalDegree_add _ _) _).trans
              (by have := hd₁ i h1; have := (hd₂ i h2).trans hk; omega)
  obtain ⟨P, hP, hdeg⟩ := hstep (n + 1) le_rfl
  have h0 : tupleSum (m := m) (n := n) (R := R) 0 (Nat.zero_le m) = 1 := by
    have : Unique (Fin 0 ↪ Fin n) :=
      { default := ⟨Fin.elim0, fun a => a.elim0⟩
        uniq := fun f => by ext a; exact a.elim0 }
    simp [tupleSum, tupleMono]
  have htop : tupleSum (m := m) (n := n) (R := R) (n + 1) hnm = 0 := by
    have : IsEmpty (Fin (n + 1) ↪ Fin n) := ⟨fun f => by
      have hcard := Fintype.card_le_of_injective f f.injective
      simp at hcard⟩
    simp [tupleSum]
  rw [h0, htop, sub_zero] at hP
  exact ⟨P, hP, hdeg⟩

/-- **Exact Nullstellensatz degree of `algFPHP`**: over every commutative ring `R` with
`(n.factorial : R) ≠ 0`, for `1 ≤ n < m`, `algFPHP m n R` is Nullstellensatz-refutable in degree
`d` if and only if `n + 1 ≤ d`. -/
theorem NS.refutableInDegree_algFPHP_iff_of_factorial_ne_zero {m n d : ℕ} {R : Type*} [CommRing R]
    (hn : 0 < n) (hnm : n < m) (hfac : (n.factorial : R) ≠ 0) :
    NS.RefutableInDegree (algFPHP m n R) d ↔ n + 1 ≤ d :=
  ⟨fun h => by
    by_contra hlt
    exact NS.not_refutableInDegree_algFPHP_of_factorial_ne_zero hn hfac
      (h.mono (fun _ hx => hx) (by omega)),
   fun hd => (NS.refutableInDegree_algFPHP_succ hnm).mono (fun _ hx => hx) hd⟩

end NSUpperBound

/-! ### 3. Tight `⌈n / 2⌉ + 1` Polynomial Calculus degree upper bound over every commutative ring -/

section PCUpperBound

variable {m n : ℕ} {R : Type*} [CommRing R]

private def DerivableInDeg (F : List (MvPolynomial (Fin m × Fin n) R)) (d : ℕ)
    (p : MvPolynomial (Fin m × Fin n) R) : Prop :=
  ∃ ls, PC.IsProof F ls ∧ p ∈ ls ∧ PC.degree ls ≤ d

private theorem DerivableInDeg.mem {F : List (MvPolynomial (Fin m × Fin n) R)} {d : ℕ}
    {f : MvPolynomial (Fin m × Fin n) R} (hf : f ∈ F) (hdeg : f.totalDegree ≤ d) :
    DerivableInDeg F d f :=
  ⟨[f], PC.IsProof.nil.mem hf, List.mem_cons_self, by simp [hdeg]⟩

private theorem DerivableInDeg.zero {F : List (MvPolynomial (Fin m × Fin n) R)} {d : ℕ}
    (hne : ∃ f ∈ F, f.totalDegree ≤ d) : DerivableInDeg F d 0 := by
  obtain ⟨f, hf, hdeg⟩ := hne
  refine ⟨(C (0 : R) * f + C 0 * f) :: [f],
    (PC.IsProof.nil.mem hf).linear 0 0 List.mem_cons_self List.mem_cons_self, ?_, ?_⟩
  · simp
  · simp [hdeg]

private theorem DerivableInDeg.linear {F : List (MvPolynomial (Fin m × Fin n) R)} {d : ℕ}
    {p q : MvPolynomial (Fin m × Fin n) R} (a b : R)
    (hp : DerivableInDeg F d p) (hq : DerivableInDeg F d q) :
    DerivableInDeg F d (C a * p + C b * q) := by
  obtain ⟨ls₁, hls₁, hp₁, hd₁⟩ := hp
  obtain ⟨ls₂, hls₂, hq₂, hd₂⟩ := hq
  have hp_deg : p.totalDegree ≤ d := PC.degree_le_iff.1 hd₁ p hp₁
  have hq_deg : q.totalDegree ≤ d := PC.degree_le_iff.1 hd₂ q hq₂
  have hcomb_deg : (C a * p + C b * q).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_add _ _).trans <| max_le
      ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using hp_deg))
      ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using hq_deg))
  refine ⟨(C a * p + C b * q) :: (ls₁ ++ ls₂),
    (hls₁.append hls₂).linear a b (List.mem_append_left _ hp₁) (List.mem_append_right _ hq₂),
    List.mem_cons_self, ?_⟩
  rw [PC.degree_cons, max_le_iff]
  refine ⟨hcomb_deg, PC.degree_le_iff.2 fun r hr => ?_⟩
  rcases List.mem_append.1 hr with h1 | h2
  · exact PC.degree_le_iff.1 hd₁ r h1
  · exact PC.degree_le_iff.1 hd₂ r h2

private theorem DerivableInDeg.add {F : List (MvPolynomial (Fin m × Fin n) R)} {d : ℕ}
    {p q : MvPolynomial (Fin m × Fin n) R}
    (hp : DerivableInDeg F d p) (hq : DerivableInDeg F d q) :
    DerivableInDeg F d (p + q) := by
  simpa only [map_one, one_mul] using hp.linear 1 1 hq

private theorem DerivableInDeg.sub {F : List (MvPolynomial (Fin m × Fin n) R)} {d : ℕ}
    {p q : MvPolynomial (Fin m × Fin n) R}
    (hp : DerivableInDeg F d p) (hq : DerivableInDeg F d q) :
    DerivableInDeg F d (p - q) := by
  have h := hp.linear 1 (-1) hq
  simpa only [map_one, map_neg, one_mul, neg_mul, sub_eq_add_neg] using h

private theorem DerivableInDeg.smul {F : List (MvPolynomial (Fin m × Fin n) R)} {d : ℕ}
    (a : R) {p : MvPolynomial (Fin m × Fin n) R} (hp : DerivableInDeg F d p) :
    DerivableInDeg F d (a • p) := by
  have h := hp.linear a 0 hp
  simpa only [map_zero, zero_mul, add_zero, C_mul'] using h

private theorem DerivableInDeg.sum {ι : Type*} {F : List (MvPolynomial (Fin m × Fin n) R)}
    {d : ℕ} (hne : ∃ f ∈ F, f.totalDegree ≤ d) (s : Finset ι)
    (g : ι → MvPolynomial (Fin m × Fin n) R) (hg : ∀ i ∈ s, DerivableInDeg F d (g i)) :
    DerivableInDeg F d (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using DerivableInDeg.zero hne
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem DerivableInDeg.mul_X {F : List (MvPolynomial (Fin m × Fin n) R)} {d : ℕ}
    (v : Fin m × Fin n) {p : MvPolynomial (Fin m × Fin n) R}
    (hp : DerivableInDeg F d p) (hdeg : (X v * p).totalDegree ≤ d) :
    DerivableInDeg F d (X v * p) := by
  obtain ⟨ls, hls, hmem, hd⟩ := hp
  exact ⟨X v * p :: ls, hls.mulVar v hmem, List.mem_cons_self,
    by rw [PC.degree_cons]; exact max_le hdeg hd⟩

private theorem DerivableInDeg.mul_monomial {F : List (MvPolynomial (Fin m × Fin n) R)} {d : ℕ}
    (μ : (Fin m × Fin n) →₀ ℕ) {p : MvPolynomial (Fin m × Fin n) R}
    (hp : DerivableInDeg F d p) (hdeg : μ.degree + p.totalDegree ≤ d) :
    DerivableInDeg F d (monomial μ 1 * p) := by
  classical
  rw [← Finsupp.toMultiset_toFinsupp μ] at hdeg ⊢
  generalize Finsupp.toMultiset μ = ms at hdeg ⊢
  induction ms using Multiset.induction_on with
  | empty =>
    simpa only [Multiset.toFinsupp_zero, monomial_zero', map_one, one_mul] using hp
  | cons v s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton] at hdeg ⊢
    have hdeg_s : s.toFinsupp.degree + p.totalDegree ≤ d := by
      rw [map_add, Finsupp.degree_single] at hdeg; omega
    have hprev := ih hdeg_s
    have heq : monomial (Finsupp.single v 1 + s.toFinsupp) 1 * p =
        X v * (monomial s.toFinsupp 1 * p) := by
      rw [monomial_single_add, pow_one, mul_assoc]
    rw [heq]
    refine hprev.mul_X v ?_
    rw [← heq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    exact (Nat.add_le_add_right (MvPolynomial.totalDegree_monomial_le _ _) _).trans hdeg

private theorem DerivableInDeg.mul_poly {F : List (MvPolynomial (Fin m × Fin n) R)} {d : ℕ}
    (hne : ∃ f ∈ F, f.totalDegree ≤ d) {p q : MvPolynomial (Fin m × Fin n) R}
    (hp : DerivableInDeg F d p) (hdeg : q.totalDegree + p.totalDegree ≤ d) :
    DerivableInDeg F d (q * p) := by
  classical
  rw [q.as_sum, Finset.sum_mul]
  refine DerivableInDeg.sum hne q.support _ fun μ hμ => ?_
  have hμdeg : μ.degree ≤ q.totalDegree := MvPolynomial.le_totalDegree hμ
  have heq : monomial μ (q.coeff μ) * p = q.coeff μ • (monomial μ 1 * p) := by
    rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
  rw [heq]
  exact (hp.mul_monomial μ (by omega)).smul (q.coeff μ)

private theorem algFPHP_has_low_deg (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d) :
    ∃ f ∈ algFPHP m n R, f.totalDegree ≤ d :=
  ⟨algPHPPigeonPoly ⟨0, hm⟩,
    algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP ⟨0, hm⟩),
    (totalDegree_algPHPPigeonPoly_le _).trans hd⟩

private noncomputable def rowSum (i : Fin m) (U : Finset (Fin n)) :
    MvPolynomial (Fin m × Fin n) R :=
  ∑ j ∈ U, X (i, j)

private noncomputable def elemSym (S : Finset (Fin m)) (U : Finset (Fin n)) (t : ℕ) :
    MvPolynomial (Fin m × Fin n) R :=
  ∑ I ∈ S.powersetCard t, ∏ i ∈ I, rowSum i U

private noncomputable def phi (S : Finset (Fin m)) (U : Finset (Fin n)) :
    MvPolynomial (Fin m × Fin n) R :=
  ∑ t ∈ Finset.range (U.card + 1), (-1 : R) ^ t • elemSym S U t

private theorem totalDegree_rowSum_le (i : Fin m) (U : Finset (Fin n)) :
    (rowSum (R := R) i U).totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_finsetSum_le fun _ _ => MvPolynomial.totalDegree_X_le _

private theorem totalDegree_prod_rowSum_le (I : Finset (Fin m)) (U : Finset (Fin n)) :
    (∏ i ∈ I, rowSum (R := R) i U).totalDegree ≤ I.card :=
  (totalDegree_finset_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => totalDegree_rowSum_le i U).trans_eq (by simp)

private theorem totalDegree_elemSym_le (S : Finset (Fin m)) (U : Finset (Fin n)) (t : ℕ) :
    (elemSym (R := R) S U t).totalDegree ≤ t :=
  MvPolynomial.totalDegree_finsetSum_le fun I hI =>
    (totalDegree_prod_rowSum_le I U).trans_eq (Finset.mem_powersetCard.1 hI).2

private theorem totalDegree_phi_le (S : Finset (Fin m)) (U : Finset (Fin n)) :
    (phi (R := R) S U).totalDegree ≤ U.card :=
  MvPolynomial.totalDegree_finsetSum_le fun t ht => by
    rw [smul_eq_C_mul]
    have hC : (C ((-1 : R) ^ t) : MvPolynomial (Fin m × Fin n) R).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [hC, zero_add]
    exact (totalDegree_elemSym_le S U t).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))

private theorem phi_empty (S : Finset (Fin m)) : phi (n := n) (R := R) S ∅ = 1 := by
  simp [phi, elemSym]

private theorem elemSym_zero (S : Finset (Fin m)) (U : Finset (Fin n)) :
    elemSym (R := R) S U 0 = 1 := by
  simp [elemSym]

private theorem elemSym_insert_succ {a : Fin m} {S : Finset (Fin m)} (ha : a ∉ S)
    (U : Finset (Fin n)) (t : ℕ) :
    elemSym (R := R) (insert a S) U (t + 1) =
      elemSym S U (t + 1) + rowSum a U * elemSym S U t := by
  unfold elemSym
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun I hI => ?_
      have haI : a ∉ I := fun h => ha ((Finset.mem_powersetCard.1 hI).1 h)
      rw [Finset.prod_insert haI]
    · intro I₁ hI₁ I₂ hI₂ heq
      have h1 : a ∉ I₁ := fun h => ha ((Finset.mem_powersetCard.1 hI₁).1 h)
      have h2 : a ∉ I₂ := fun h => ha ((Finset.mem_powersetCard.1 hI₂).1 h)
      have := congrArg (fun s => Finset.erase s a) heq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
  · rw [Finset.disjoint_left]
    intro I hI₁ hI₂
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.1 hI₂
    exact ha ((Finset.mem_powersetCard.1 hI₁).1 (Finset.mem_insert_self a J))

private theorem one_sub_rowSum_mul_phi {a : Fin m} {S : Finset (Fin m)} (ha : a ∉ S)
    (U : Finset (Fin n)) :
    (1 - rowSum a U) * phi (R := R) S U =
      phi (insert a S) U + (-1 : R) ^ (U.card + 1) • (rowSum a U * elemSym S U U.card) := by
  unfold phi
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hsplit : ∑ t ∈ Finset.range (U.card + 1), (-1 : R) ^ t • elemSym (insert a S) U t =
      (1 : MvPolynomial (Fin m × Fin n) R) +
        ∑ t ∈ Finset.range U.card,
          (-1 : R) ^ (t + 1) • (elemSym S U (t + 1) + rowSum a U * elemSym S U t) := by
    rw [Finset.sum_range_succ', pow_zero, one_smul, elemSym_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => by rw [elemSym_insert_succ ha]
  have hfirst : ∑ t ∈ Finset.range (U.card + 1), (-1 : R) ^ t • elemSym S U t =
      (1 : MvPolynomial (Fin m × Fin n) R) +
        ∑ t ∈ Finset.range U.card, (-1 : R) ^ (t + 1) • elemSym S U (t + 1) := by
    rw [Finset.sum_range_succ', pow_zero, one_smul, elemSym_zero, add_comm]
  have hsecond : ∑ t ∈ Finset.range (U.card + 1),
      rowSum (R := R) a U * ((-1 : R) ^ t • elemSym S U t) =
      (∑ t ∈ Finset.range U.card, (-1 : R) ^ t • (rowSum (R := R) a U * elemSym S U t)) +
        (-1 : R) ^ U.card • (rowSum (R := R) a U * elemSym S U U.card) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => by rw [mul_smul_comm]
    · rw [mul_smul_comm]
  rw [hsplit, hfirst, hsecond]
  have hneg : ∀ t : ℕ, (-1 : R) ^ (t + 1) • (rowSum (R := R) a U * elemSym S U t) =
      -((-1 : R) ^ t • (rowSum (R := R) a U * elemSym S U t)) := fun t => by
    rw [pow_succ, mul_neg_one, neg_smul]
  simp only [smul_add, Finset.sum_add_distrib, hneg, Finset.sum_neg_distrib]
  abel

private theorem prod_one_sub_rowSum (S : Finset (Fin m)) (U : Finset (Fin n)) :
    ∏ i ∈ S, (1 - rowSum (R := R) i U) =
      ∑ t ∈ Finset.range (S.card + 1), (-1 : R) ^ t • elemSym S U t := by
  induction S using Finset.induction_on with
  | empty => simp [elemSym_zero]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, sub_mul, one_mul,
      Finset.mul_sum]
    have h1 : ∑ t ∈ Finset.range (S.card + 1 + 1),
        (-1 : R) ^ t • elemSym (R := R) (insert a S) U t =
        (1 : MvPolynomial (Fin m × Fin n) R) +
          ∑ t ∈ Finset.range (S.card + 1),
            (-1 : R) ^ (t + 1) • (elemSym (R := R) S U (t + 1) + rowSum a U * elemSym S U t) := by
      rw [Finset.sum_range_succ', pow_zero, one_smul, elemSym_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by rw [elemSym_insert_succ ha]
    have htop : elemSym (R := R) S U (S.card + 1) = 0 := by
      unfold elemSym
      rw [Finset.powersetCard_eq_empty.2 (by omega), Finset.sum_empty]
    have h2 : ∑ t ∈ Finset.range (S.card + 1), (-1 : R) ^ t • elemSym (R := R) S U t =
        (1 : MvPolynomial (Fin m × Fin n) R) +
          ∑ t ∈ Finset.range (S.card + 1), (-1 : R) ^ (t + 1) • elemSym (R := R) S U (t + 1) := by
      rw [Finset.sum_range_succ (fun t => (-1 : R) ^ (t + 1) • elemSym (R := R) S U (t + 1)),
        htop, smul_zero, add_zero, Finset.sum_range_succ', pow_zero, one_smul, elemSym_zero,
        add_comm]
    rw [h1, h2]
    have hneg : ∀ t : ℕ, (-1 : R) ^ (t + 1) • (rowSum (R := R) a U * elemSym S U t) =
        -((-1 : R) ^ t • (rowSum (R := R) a U * elemSym S U t)) := fun t => by
      rw [pow_succ, mul_neg_one, neg_smul]
    have hmul : ∑ t ∈ Finset.range (S.card + 1),
        rowSum (R := R) a U * ((-1 : R) ^ t • elemSym S U t) =
        ∑ t ∈ Finset.range (S.card + 1), (-1 : R) ^ t • (rowSum (R := R) a U * elemSym S U t) :=
      Finset.sum_congr rfl fun t _ => by rw [mul_smul_comm]
    rw [hmul]
    simp only [smul_add, Finset.sum_add_distrib, hneg, Finset.sum_neg_distrib]
    abel

/-- **Hole-collision derivation**: whenever `W.card < I.card ≤ d`, `∏ i ∈ I, rowSum i W` is
PC-derivable from `algFPHP m n R` in degree `≤ d`. -/
private theorem derivable_prod_rowSum_of_card_lt (hm : 0 < m) {d : ℕ}
    {I : Finset (Fin m)} {W : Finset (Fin n)} (hWI : W.card < I.card) (hId : I.card ≤ d) :
    DerivableInDeg (algFPHP m n R) d (∏ i ∈ I, rowSum i W) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hne := algFPHP_has_low_deg (n := n) (R := R) hm hd1
  have hexp : ∏ i ∈ I, rowSum (R := R) i W =
      ∑ f ∈ Fintype.piFinset (fun _ : I => W), ∏ i : I, X (i.val, f i) := by
    unfold rowSum
    rw [← Finset.prod_coe_sort I (fun i => ∑ j ∈ W, X (i, j)), Finset.prod_sum]
    refine Finset.sum_nbij'
      (fun g => fun i : I => g i (Finset.mem_univ i))
      (fun f => fun i _ => f i)
      (fun g hg => Fintype.mem_piFinset.2 fun i => (Finset.mem_pi.1 hg) i (Finset.mem_univ i))
      (fun f hf => Finset.mem_pi.2 fun i _ => Fintype.mem_piFinset.1 hf i)
      (fun g _ => by funext i hi; rfl)
      (fun f _ => by funext i; rfl)
      fun g _ => by
        rw [Finset.prod_attach (Finset.univ : Finset I) (fun i => X (i.val,
            g i (Finset.mem_univ i)))]
  rw [hexp]
  refine DerivableInDeg.sum hne _ _ fun f hf => ?_
  have hfW : ∀ i : I, f i ∈ W := Fintype.mem_piFinset.1 hf
  have hcard : Fintype.card W < Fintype.card I := by simpa only [Fintype.card_coe] using hWI
  obtain ⟨i₁, i₂, hne12, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : I => (⟨f i, hfW i⟩ : W)) hcard
  have hval_ne : i₁.val ≠ i₂.val := fun h => hne12 (Subtype.ext h)
  have hfval : f i₁ = f i₂ := congrArg Subtype.val hfeq
  set j := f i₁
  have h2le : 2 ≤ d := by
    have h1I : 1 < I.card := by
      simpa only [Fintype.card_coe] using Fintype.one_lt_card_iff.2 ⟨i₁, i₂, hne12⟩
    omega
  have hhole : DerivableInDeg (algFPHP m n R) d (X (i₁.val, j) * X (i₂.val, j)) :=
    DerivableInDeg.mem (algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP hval_ne j))
      ((MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add (MvPolynomial.totalDegree_X_le _) (MvPolynomial.totalDegree_X_le _)).trans
          h2le))
  have hprod_eq : (∏ i : I, (X (i.val, f i) : MvPolynomial (Fin m × Fin n) R)) =
      (∏ i ∈ ((Finset.univ : Finset I).erase i₁).erase i₂, X (i.val, f i)) *
        (X (i₁.val, j) * X (i₂.val, j)) := by
    have hi₂_mem : i₂ ∈ (Finset.univ : Finset I).erase i₁ :=
      Finset.mem_erase.2 ⟨hne12.symm, Finset.mem_univ i₂⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase ((Finset.univ : Finset I).erase i₁) _ hi₂_mem, ← hfval]
    ring
  rw [hprod_eq]
  refine hhole.mul_poly hne ?_
  have hdeg1 : (∏ i ∈ ((Finset.univ : Finset I).erase i₁).erase i₂,
      (X (i.val, f i) : MvPolynomial (Fin m × Fin n) R)).totalDegree ≤ I.card - 2 := by
    refine (totalDegree_finset_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_X_le _).trans ?_
    have hi₂_mem : i₂ ∈ (Finset.univ : Finset I).erase i₁ :=
      Finset.mem_erase.2 ⟨hne12.symm, Finset.mem_univ i₂⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hi₂_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_coe]
    omega
  have hdeg2 : (X (i₁.val, j) * X (i₂.val, j) : MvPolynomial (Fin m × Fin n) R).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (MvPolynomial.totalDegree_X_le _) (MvPolynomial.totalDegree_X_le _))
  omega

/-- **Single-hole absorption**: when `a ∉ I` and `h ∉ U`, multiplying
`∏ i ∈ I, rowSum i (insert h U) - ∏ i ∈ I, rowSum i U` by `X (a, h)` is PC-derivable in degree
`≤ I.card + 1`. -/
private theorem derivable_X_mul_prod_rowSum_sub (hm : 0 < m) {d : ℕ}
    {a : Fin m} {h : Fin n} {U : Finset (Fin n)} (hh : h ∉ U) :
    ∀ (I : Finset (Fin m)), a ∉ I → I.card + 1 ≤ d →
      DerivableInDeg (algFPHP m n R) d
        (X (a, h) * (∏ i ∈ I, rowSum i (insert h U) - ∏ i ∈ I, rowSum i U)) := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ hd
    rw [Finset.prod_empty, Finset.prod_empty, sub_self, mul_zero]
    exact DerivableInDeg.zero (algFPHP_has_low_deg hm (by omega))
  | @insert b I hb ih =>
    intro ha hd
    have hba : a ≠ b := fun h => ha (h ▸ Finset.mem_insert_self b I)
    have haI : a ∉ I := fun h => ha (Finset.mem_insert_of_mem h)
    have hcard : (insert b I).card = I.card + 1 := Finset.card_insert_of_notMem hb
    have hrow : rowSum (R := R) b (insert h U) = X (b, h) + rowSum b U := by
      unfold rowSum; rw [Finset.sum_insert hh]
    have hdecomp : X (a, h) *
          (∏ i ∈ insert b I, rowSum (R := R) i (insert h U) - ∏ i ∈ insert b I, rowSum i U) =
        (∏ i ∈ I, rowSum i (insert h U)) * (X (a, h) * X (b, h)) +
        rowSum b U * (X (a, h) * (∏ i ∈ I, rowSum i (insert h U) - ∏ i ∈ I, rowSum i U)) := by
      rw [Finset.prod_insert hb, Finset.prod_insert hb, hrow]
      ring
    rw [hdecomp]
    have hne := algFPHP_has_low_deg (n := n) (d := d) (R := R) hm (by omega)
    have hhole : DerivableInDeg (algFPHP m n R) d (X (a, h) * X (b, h)) :=
      DerivableInDeg.mem (algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP hba h))
        ((MvPolynomial.totalDegree_mul _ _).trans
          ((Nat.add_le_add (MvPolynomial.totalDegree_X_le _)
            (MvPolynomial.totalDegree_X_le _)).trans (by omega)))
    have h1 : DerivableInDeg (algFPHP m n R) d
        ((∏ i ∈ I, rowSum i (insert h U)) * (X (a, h) * X (b, h))) := by
      refine hhole.mul_poly hne ?_
      have hd1 := totalDegree_prod_rowSum_le (R := R) I (insert h U)
      have hd2 : (X (a, h) * X (b, h) : MvPolynomial (Fin m × Fin n) R).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (MvPolynomial.totalDegree_X_le _) (MvPolynomial.totalDegree_X_le _))
      omega
    have h2 : DerivableInDeg (algFPHP m n R) d
        (rowSum b U * (X (a, h) * (∏ i ∈ I, rowSum i (insert h U) - ∏ i ∈ I, rowSum i U))) := by
      refine (ih haI (by omega)).mul_poly hne ?_
      have hd1 := totalDegree_rowSum_le (R := R) b U
      have hd2 : (X (a, h) *
          (∏ i ∈ I, rowSum (R := R) i (insert h U) - ∏ i ∈ I, rowSum i U)).totalDegree ≤
          I.card + 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans <| by
          have := MvPolynomial.totalDegree_X_le (R := R) (a, h)
          have := (MvPolynomial.totalDegree_sub _ _).trans <| max_le
            (totalDegree_prod_rowSum_le (R := R) I (insert h U))
            (totalDegree_prod_rowSum_le (R := R) I U)
          omega
      omega
    exact h1.add h2

/-- Multiplying `phi S' (insert h U) - phi S' U` by `X (a, h)` is PC-derivable in degree
`≤ U.card + 2` whenever `a ∉ S'` and `h ∉ U`. -/
private theorem derivable_X_mul_phi_insert_sub (hm : 0 < m) {d : ℕ}
    {a : Fin m} {S' : Finset (Fin m)} (ha : a ∉ S')
    {h : Fin n} {U : Finset (Fin n)} (hh : h ∉ U) (hd : U.card + 2 ≤ d) :
    DerivableInDeg (algFPHP m n R) d (X (a, h) * (phi S' (insert h U) - phi S' U)) := by
  have hne := algFPHP_has_low_deg (n := n) (d := d) (R := R) hm (by omega)
  have hdiff : X (a, h) * (phi (R := R) S' (insert h U) - phi S' U) =
      (∑ t ∈ Finset.range (U.card + 1),
        (-1 : R) ^ t • (X (a, h) * (elemSym S' (insert h U) t - elemSym S' U t))) +
      (-1 : R) ^ (U.card + 1) • (X (a, h) * elemSym S' (insert h U) (U.card + 1)) := by
    unfold phi
    rw [Finset.card_insert_of_notMem hh, Finset.sum_range_succ, add_sub_right_comm,
      ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => by rw [← smul_sub, mul_smul_comm]
    · rw [mul_smul_comm]
  rw [hdiff]
  refine (DerivableInDeg.sum hne _ _ fun t ht => ?_).add ?_
  · have ht_le : t ≤ U.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    refine DerivableInDeg.smul _ ?_
    have heq : X (a, h) * (elemSym (R := R) S' (insert h U) t - elemSym S' U t) =
        ∑ I ∈ S'.powersetCard t,
          X (a, h) * (∏ i ∈ I, rowSum i (insert h U) - ∏ i ∈ I, rowSum i U) := by
      unfold elemSym; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [heq]
    refine DerivableInDeg.sum hne _ _ fun I hI => ?_
    obtain ⟨hIS, hIc⟩ := Finset.mem_powersetCard.1 hI
    exact derivable_X_mul_prod_rowSum_sub hm hh I (fun h => ha (hIS h)) (by omega)
  · refine DerivableInDeg.smul _ ?_
    have hsplit : X (a, h) * elemSym (R := R) S' (insert h U) (U.card + 1) =
        (∑ I ∈ S'.powersetCard (U.card + 1),
          X (a, h) * (∏ i ∈ I, rowSum i (insert h U) - ∏ i ∈ I, rowSum i U)) +
        ∑ I ∈ S'.powersetCard (U.card + 1), X (a, h) * (∏ i ∈ I, rowSum i U) := by
      unfold elemSym
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => by ring
    rw [hsplit]
    refine (DerivableInDeg.sum hne _ _ fun I hI => ?_).add
      (DerivableInDeg.sum hne _ _ fun I hI => ?_)
    · obtain ⟨hIS, hIc⟩ := Finset.mem_powersetCard.1 hI
      exact derivable_X_mul_prod_rowSum_sub hm hh I (fun h => ha (hIS h)) (by omega)
    · obtain ⟨_, hIc⟩ := Finset.mem_powersetCard.1 hI
      refine (derivable_prod_rowSum_of_card_lt hm (by omega) (by omega)).mul_X (a, h) ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans <| by
        have := MvPolynomial.totalDegree_X_le (R := R) (a, h)
        have := totalDegree_prod_rowSum_le (R := R) I U
        omega

/-- Replacing `rowSum i (univ \ U)` by `1 - rowSum i U` across `i ∈ S` using pigeon axioms in
degree `≤ S.card`. -/
private theorem derivable_prod_one_sub_sub_prod_compl (hm : 0 < m) {d : ℕ} (hd1 : 1 ≤ d)
    (U : Finset (Fin n)) :
    ∀ (S : Finset (Fin m)), S.card ≤ d →
      DerivableInDeg (algFPHP m n R) d
        (∏ i ∈ S, (1 - rowSum i U) - ∏ i ∈ S, rowSum i (Finset.univ \ U)) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, Finset.prod_empty, sub_self]
    exact DerivableInDeg.zero (algFPHP_has_low_deg hm hd1)
  | @insert a S ha ih =>
    intro hd
    have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    have hne := algFPHP_has_low_deg (n := n) (R := R) hm (by omega)
    have hpig_eq : (1 - rowSum (R := R) a U) - rowSum a (Finset.univ \ U) =
        algPHPPigeonPoly a := by
      unfold rowSum algPHPPigeonPoly sumEqOnePoly
      rw [sub_sub, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    have hdecomp : (∏ i ∈ insert a S, (1 - rowSum (R := R) i U)) -
          ∏ i ∈ insert a S, rowSum i (Finset.univ \ U) =
        (∏ i ∈ S, (1 - rowSum i U)) * algPHPPigeonPoly a +
        rowSum a (Finset.univ \ U) *
          ((∏ i ∈ S, (1 - rowSum i U)) - ∏ i ∈ S, rowSum i (Finset.univ \ U)) := by
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← hpig_eq]
      ring
    rw [hdecomp]
    have hpig : DerivableInDeg (algFPHP m n R) d (algPHPPigeonPoly a) :=
      DerivableInDeg.mem (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP a))
        ((totalDegree_algPHPPigeonPoly_le a).trans (by omega))
    have h1 : DerivableInDeg (algFPHP m n R) d
        ((∏ i ∈ S, (1 - rowSum i U)) * algPHPPigeonPoly a) := by
      refine hpig.mul_poly hne ?_
      have hd1 : (∏ i ∈ S, (1 - rowSum (R := R) i U)).totalDegree ≤ S.card :=
        (totalDegree_finset_prod_le _ _).trans <|
          (Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_sub _ _).trans
              (max_le (by simp) (totalDegree_rowSum_le i U))).trans_eq (by simp)
      have hd2 := totalDegree_algPHPPigeonPoly_le (m := m) (n := n) (R := R) a
      omega
    have h2 : DerivableInDeg (algFPHP m n R) d
        (rowSum a (Finset.univ \ U) *
          ((∏ i ∈ S, (1 - rowSum i U)) - ∏ i ∈ S, rowSum i (Finset.univ \ U))) := by
      refine (ih (by omega)).mul_poly hne ?_
      have hd1 := totalDegree_rowSum_le (R := R) a (Finset.univ \ U)
      have hd2 : ((∏ i ∈ S, (1 - rowSum (R := R) i U)) -
          ∏ i ∈ S, rowSum i (Finset.univ \ U)).totalDegree ≤ S.card := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (totalDegree_prod_rowSum_le S _))
        exact (totalDegree_finset_prod_le _ _).trans <|
          (Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_sub _ _).trans
              (max_le (by simp) (totalDegree_rowSum_le i U))).trans_eq (by simp)
      omega
    exact h1.add h2

/-- Inductive descent: for `0 ≤ u ≤ n / 2`, every `phi S U` with `S.card = n + 1 - u` and
`U.card = u` is PC-derivable from `algFPHP m n R` in degree `≤ (n + 1) / 2 + 1`. -/
private theorem derivable_phi_descent (hnm : n < m) :
    ∀ k : ℕ, k ≤ n / 2 →
      ∀ (S : Finset (Fin m)) (U : Finset (Fin n)),
        S.card = n + 1 - (n / 2 - k) → U.card = n / 2 - k →
        DerivableInDeg (algFPHP m n R) ((n + 1) / 2 + 1) (phi S U) := by
  intro k
  induction k with
  | zero =>
    intro _ S U hSc hUc
    rw [Nat.sub_zero] at hSc hUc
    set d := (n + 1) / 2 + 1
    have hd1 : 1 ≤ d := by dsimp only [d]; omega
    have hSd : S.card = d := by dsimp only [d]; omega
    have hne := algFPHP_has_low_deg (m := m) (n := n) (d := d) (R := R) (by omega) hd1
    have hcompl_card : (Finset.univ \ U).card < S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hprod_compl : DerivableInDeg (algFPHP m n R) d (∏ i ∈ S, rowSum i (Finset.univ \ U)) :=
      derivable_prod_rowSum_of_card_lt (by omega) hcompl_card (by omega)
    have hdiff := derivable_prod_one_sub_sub_prod_compl (m := m) (n := n) (R := R) (by omega)
      hd1 U S (by omega)
    have hprod_one_sub : DerivableInDeg (algFPHP m n R) d (∏ i ∈ S, (1 - rowSum i U)) := by
      have heq : ∏ i ∈ S, (1 - rowSum (R := R) i U) =
          (∏ i ∈ S, (1 - rowSum i U) - ∏ i ∈ S, rowSum i (Finset.univ \ U)) +
          ∏ i ∈ S, rowSum i (Finset.univ \ U) := by ring
      rw [heq]; exact hdiff.add hprod_compl
    -- Subtract the tail `t ∈ (U.card, S.card]` of `prod_one_sub_rowSum` using hole collisions
    have htail_eq : ∏ i ∈ S, (1 - rowSum (R := R) i U) - phi S U =
        ∑ t ∈ Finset.Ico (U.card + 1) (S.card + 1), (-1 : R) ^ t • elemSym S U t := by
      rw [prod_one_sub_rowSum, phi]
      have hsplit : Finset.range (S.card + 1) =
          Finset.range (U.card + 1) ∪ Finset.Ico (U.card + 1) (S.card + 1) := by
        ext t
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (U.card + 1))
          (Finset.Ico (U.card + 1) (S.card + 1)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_range] at ht1
        rw [Finset.mem_Ico] at ht2
        omega
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    have htail : DerivableInDeg (algFPHP m n R) d
        (∑ t ∈ Finset.Ico (U.card + 1) (S.card + 1), (-1 : R) ^ t • elemSym S U t) := by
      refine DerivableInDeg.sum hne _ _ fun t ht => DerivableInDeg.smul _ ?_
      obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Ico.1 ht
      unfold elemSym
      refine DerivableInDeg.sum hne _ _ fun I hI => ?_
      have hIc := (Finset.mem_powersetCard.1 hI).2
      exact derivable_prod_rowSum_of_card_lt (by omega) (by omega) (by omega)
    have hphi_eq : phi (R := R) S U =
        (∏ i ∈ S, (1 - rowSum i U)) -
          ∑ t ∈ Finset.Ico (U.card + 1) (S.card + 1), (-1 : R) ^ t • elemSym S U t := by
      rw [← htail_eq]; ring
    rw [hphi_eq]
    exact hprod_one_sub.sub htail
  | succ k ih =>
    intro hk S U hSc hUc
    set u := n / 2 - (k + 1)
    set d := (n + 1) / 2 + 1
    have hu_succ : u + 1 = n / 2 - k := by dsimp only [u]; omega
    have hu_d : u + 2 ≤ d := by dsimp only [u, d]; omega
    have hd1 : 1 ≤ d := by dsimp only [d]; omega
    have hne := algFPHP_has_low_deg (m := m) (n := n) (d := d) (R := R) (by omega) hd1
    obtain ⟨a, haS⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    set S' := S.erase a
    have haS' : a ∉ S' := Finset.notMem_erase a S
    have hS'c : S'.card = n + 1 - (u + 1) := by
      rw [Finset.card_erase_of_mem haS]; omega
    -- Step 1: for every `h ∈ univ \ U`, derive `X (a, h) * phi S' U`
    have hX_phi : ∀ h ∈ (Finset.univ : Finset (Fin n)) \ U,
        DerivableInDeg (algFPHP m n R) d (X (a, h) * phi S' U) := by
      intro h hh
      have hhU : h ∉ U := (Finset.mem_sdiff.1 hh).2
      have hU'c : (insert h U).card = u + 1 := by rw [Finset.card_insert_of_notMem hhU, hUc]
      have hih_h : DerivableInDeg (algFPHP m n R) d (phi S' (insert h U)) :=
        ih (by omega) S' (insert h U) (by rwa [← hu_succ]) (by rwa [← hu_succ])
      have hmul_h : DerivableInDeg (algFPHP m n R) d (X (a, h) * phi S' (insert h U)) :=
        hih_h.mul_X (a, h) <| (MvPolynomial.totalDegree_mul _ _).trans <| by
          have hX : (X (a, h) : MvPolynomial (Fin m × Fin n) R).totalDegree ≤ 1 :=
            MvPolynomial.totalDegree_X_le (a, h)
          have hP : (phi (R := R) S' (insert h U)).totalDegree ≤ (insert h U).card :=
            totalDegree_phi_le S' (insert h U)
          omega
      have hdiff_h := derivable_X_mul_phi_insert_sub (m := m) (n := n) (d := d) (R := R)
        (by omega) haS' hhU (by omega)
      have heq : X (a, h) * phi (R := R) S' U =
          X (a, h) * phi S' (insert h U) - X (a, h) * (phi S' (insert h U) - phi S' U) := by ring
      rw [heq]
      exact hmul_h.sub hdiff_h
    -- Step 2: sum over `h ∉ U` to get `rowSum a (univ \ U) * phi S' U`
    have hcompl_phi : DerivableInDeg (algFPHP m n R) d
        (rowSum a (Finset.univ \ U) * phi S' U) := by
      unfold rowSum; rw [Finset.sum_mul]
      exact DerivableInDeg.sum hne _ _ hX_phi
    -- Step 3: add `algPHPPigeonPoly a * phi S' U` to get `(1 - rowSum a U) * phi S' U`
    have hpig_phi : DerivableInDeg (algFPHP m n R) d (algPHPPigeonPoly a * phi S' U) := by
      have hpig : DerivableInDeg (algFPHP m n R) d (algPHPPigeonPoly a) :=
        DerivableInDeg.mem (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP a))
          ((totalDegree_algPHPPigeonPoly_le a).trans (by dsimp only [d]; omega))
      rw [mul_comm]
      refine hpig.mul_poly hne ?_
      have hd1 := totalDegree_phi_le (R := R) S' U
      have hd2 := totalDegree_algPHPPigeonPoly_le (m := m) (n := n) (R := R) a
      omega
    have hone_sub : DerivableInDeg (algFPHP m n R) d ((1 - rowSum a U) * phi S' U) := by
      have heq : (1 - rowSum (R := R) a U) * phi S' U =
          algPHPPigeonPoly a * phi S' U + rowSum a (Finset.univ \ U) * phi S' U := by
        rw [← add_mul]
        congr 1
        unfold rowSum algPHPPigeonPoly sumEqOnePoly
        have hsum : (∑ j : Fin n, (X (a, j) : MvPolynomial (Fin m × Fin n) R)) =
            (∑ j ∈ U, X (a, j)) + ∑ j ∈ Finset.univ \ U, X (a, j) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ U)]
        rw [hsum]
        ring
      rw [heq]
      exact hpig_phi.add hcompl_phi
    -- Step 4: subtract the `(u + 1)`-pigeon collision term to obtain `phi S U`
    have hcoll : DerivableInDeg (algFPHP m n R) d (rowSum a U * elemSym S' U U.card) := by
      unfold elemSym; rw [Finset.mul_sum]
      refine DerivableInDeg.sum hne _ _ fun I hI => ?_
      obtain ⟨hIS', hIc⟩ := Finset.mem_powersetCard.1 hI
      have haI : a ∉ I := fun h => haS' (hIS' h)
      rw [← Finset.prod_insert (f := fun i => rowSum (R := R) i U) haI]
      exact derivable_prod_rowSum_of_card_lt (by omega)
        (by rw [Finset.card_insert_of_notMem haI, hIc]; omega)
        (by rw [Finset.card_insert_of_notMem haI, hIc]; omega)
    have hphi_eq : phi (R := R) S U =
        (1 - rowSum a U) * phi S' U -
          (-1 : R) ^ (U.card + 1) • (rowSum a U * elemSym S' U U.card) := by
      have h := one_sub_rowSum_mul_phi (R := R) haS' U
      rw [Finset.insert_erase haS] at h
      rw [h, add_sub_cancel_right]
    rw [hphi_eq]
    exact hone_sub.sub (hcoll.smul _)

/-- **Tight `⌈n / 2⌉ + 1` Polynomial Calculus degree upper bound for `algFPHP`** [Razborov1998],
[ImpagliazzoPudlakSgall1999]: over every commutative ring `R` (of any characteristic), whenever
`n < m`, `algFPHP m n R` has a Polynomial Calculus refutation of degree at most
`(n + 1) / 2 + 1 = ⌈n / 2⌉ + 1`. -/
theorem PC.refutableInDegree_algFPHP_ceil_half_succ {m n : ℕ} {R : Type*} [CommRing R]
    (hnm : n < m) :
    PC.RefutableInDegree (algFPHP m n R) ((n + 1) / 2 + 1) := by
  let S : Finset (Fin m) :=
    (Finset.univ : Finset (Fin (n + 1))).map ⟨Fin.castLE hnm, Fin.castLE_injective hnm⟩
  have hSc : S.card = n + 1 := by simp [S]
  have h1 := derivable_phi_descent (m := m) (n := n) (R := R) hnm (n / 2) le_rfl S ∅
    (by simpa only [Nat.sub_self, Nat.sub_zero] using hSc)
    (by simp only [Nat.sub_self, Finset.card_empty])
  rw [phi_empty] at h1
  exact h1

/-- **Exact Polynomial Calculus degree of `algFPHP`**: over every nontrivial commutative ring `R`,
for `1 ≤ n < m`, `algFPHP m n R` is PC-refutable in degree `d` if and only if
`(n + 1) / 2 + 1 ≤ d`. -/
theorem PC.refutableInDegree_algFPHP_iff {m n d : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (hn : 0 < n) (hnm : n < m) :
    PC.RefutableInDegree (algFPHP m n R) d ↔ (n + 1) / 2 + 1 ≤ d :=
  ⟨fun h => by
    by_contra hlt
    exact PC.not_refutableInDegree_algFPHP hn (by omega) h,
   fun hd => (PC.refutableInDegree_algFPHP_ceil_half_succ hnm).mono (fun _ hx => hx) hd⟩

/-- **Exact PC vs. Nullstellensatz factor-2 degree separation on `algFPHP`**: over every
commutative ring `R` in which `(n.factorial : R) ≠ 0`, for `2 ≤ n < m`, `algFPHP m n R` admits a
Polynomial Calculus refutation of degree `(n + 1) / 2 + 1 ≤ n` while admitting no Nullstellensatz
refutation of degree `≤ n` (`2 ≤ n` is exact: at `n = 1`, both PC and NS have degree `2`). -/
theorem PC.refutableInDegree_and_not_ns_refutableInDegree_algFPHP {m n : ℕ} {R : Type*}
    [CommRing R] (hn : 2 ≤ n) (hnm : n < m) (hfac : (n.factorial : R) ≠ 0) :
    (n + 1) / 2 + 1 ≤ n ∧
      PC.RefutableInDegree (algFPHP m n R) ((n + 1) / 2 + 1) ∧
      ¬ NS.RefutableInDegree (algFPHP m n R) n :=
  ⟨by omega,
   PC.refutableInDegree_algFPHP_ceil_half_succ hnm,
   NS.not_refutableInDegree_algFPHP_of_factorial_ne_zero (by omega) hfac⟩

end PCUpperBound

end Cslib.Logic.PL
