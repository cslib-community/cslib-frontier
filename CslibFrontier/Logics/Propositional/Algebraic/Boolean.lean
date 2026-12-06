/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Combination
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Invariant
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Nullstellensatz
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Positivstellensatz
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Refuting polynomial systems over the Boolean cube

A system of polynomial equations `f = 0`, `f ∈ F`, has a **Boolean solution** at a point
`x : σ → Bool` of the cube, read in `R` by `Cslib.BitString.bitPoint`, when every `f` vanishes
there (`Cslib.Logic.PL.Algebraic.IsBoolSolution`). Algebraic proof systems refute such a system by
adding the **Boolean axioms** `X i ^ 2 - X i` (`Cslib.Logic.PL.Algebraic.boolAxiom`) to the inputs
[BeameEtAl1996], [CleggEdmondsImpagliazzo1996]. Here they are a list of inputs,
`F ++ Cslib.Logic.PL.Algebraic.boolAxioms σ R`, for the Nullstellensatz and polynomial calculus
proofs `Cslib.Logic.PL.NS.IsProof` and `Cslib.Logic.PL.PC.IsProof` of
`CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof` and
`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof` (#2887).

* **Soundness**, over any nontrivial commutative ring: a refutation of `F ++ boolAxioms σ R`
  leaves `F` without Boolean solutions (`Cslib.Logic.PL.NS.IsProof.not_isBoolSolution`,
  `Cslib.Logic.PL.PC.IsProof.not_isBoolSolution`).
* **Completeness**, over a field: if every `f ∈ F` has total degree at most `D` in the `n`
  variables of a finite type `σ`, and `F` has no Boolean solution, then `F ++ boolAxioms σ R` has
  a Nullstellensatz refutation of degree at most `n + D`
  (`Cslib.Logic.PL.NS.refutableInDegree_of_forall_not_isBoolSolution`), and a polynomial calculus
  refutation of degree at most `max D (n + 1)`
  (`Cslib.Logic.PL.PC.refutableInDegree_of_forall_not_isBoolSolution_max`,
  Lemma 4.1 of [ImpagliazzoPudlakSgall1999]).

The proof of Nullstellensatz completeness picks, for every point `x` of the cube, an input `f x`
that does not vanish at `x`, and scales the indicator polynomial of `x` so that `∑ₓ gₓ f x` is `1`
on the cube. The Combinatorial Nullstellensatz
(`combinatorial_nullstellensatz_exists_linearCombination`) writes `1 - ∑ₓ gₓ f x` as a combination
of the Boolean axioms, with every product of degree at most `n + D`. For polynomial calculus,
reducing each line modulo `boolAxioms` to its multilinear extension after multiplying by one
coordinate factor `X i` or `1 - X i` at a time derives every `indicatorPoly x` within degree
`max D (n + 1)` without forming products of degree `n + D`, and summing the indicators yields `1`
(Lemma 4.1 of [ImpagliazzoPudlakSgall1999]).

## Main definitions

* `Cslib.Logic.PL.Algebraic.boolAxiom`, `Cslib.Logic.PL.Algebraic.boolAxioms`: the Boolean axioms.
* `Cslib.Logic.PL.Algebraic.IsBoolSolution`: a point of the cube at which every input vanishes.

## Main results

* `Cslib.Logic.PL.Algebraic.setOf_mem_boolAxioms`: the members of `boolAxioms σ R` are exactly
  the Boolean axioms `Cslib.Logic.PL.SOS.Psatz.booleanAxioms σ R` of Positivstellensatz
  refutations.
* `Cslib.Logic.PL.NS.IsProof.not_isBoolSolution`, `Cslib.Logic.PL.PC.IsProof.not_isBoolSolution`:
  soundness.
* `Cslib.Logic.PL.NS.refutableInDegree_of_forall_not_isBoolSolution`: completeness of
  Nullstellensatz in degree `card σ + D`.
* `Cslib.Logic.PL.PC.refutableInDegree_of_forall_not_isBoolSolution_max`: completeness of
  polynomial calculus in degree `max D (card σ + 1)` (Lemma 4.1 of [ImpagliazzoPudlakSgall1999]).
* `Cslib.Logic.PL.NS.refutableInDegree_iff`, `Cslib.Logic.PL.PC.refutableInDegree_iff`,
  `Cslib.Logic.PL.PC.refutableInDegree_max_iff`: refutability in degrees `card σ + D` and
  `max D (card σ + 1)` exactly when there is no Boolean solution.
* `Cslib.Logic.PL.NS.exists_refutableInDegree_iff`,
  `Cslib.Logic.PL.PC.exists_refutableInDegree_iff`: refutability in some degree exactly when
  there is no Boolean solution.

## References

* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower bounds on Hilbert's
  Nullstellensatz and propositional proofs*][BeameEtAl1996]
* [M. Clegg, J. Edmonds, R. Impagliazzo, *Using the Groebner basis algorithm to find proofs of
  unsatisfiability*][CleggEdmondsImpagliazzo1996]
* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
-/

public section

open MvPolynomial Cslib.BitString

namespace Cslib.Logic.PL

namespace Algebraic

variable {σ R : Type*} [CommRing R]

/-- The **Boolean axiom** `X i ^ 2 - X i` of the variable `i`, whose zeros are `0` and `1`. -/
@[expose] noncomputable def boolAxiom (i : σ) : MvPolynomial σ R := X i ^ 2 - X i

variable (σ R) in
/-- The list of the Boolean axioms of all variables of a finite type. -/
@[expose] noncomputable def boolAxioms [Fintype σ] : List (MvPolynomial σ R) :=
  Finset.univ.toList.map boolAxiom

/-- A point `x` of the cube is a **Boolean solution** of the system `f = 0`, `f ∈ F`, when every
`f ∈ F` vanishes at `x`, read in `R`. -/
@[expose] def IsBoolSolution (F : List (MvPolynomial σ R)) (x : σ → Bool) : Prop :=
  ∀ f ∈ F, eval (bitPoint x) f = 0

/-- The Boolean axioms vanish at every point of the cube. -/
@[simp] theorem eval_boolAxiom (x : σ → Bool) (i : σ) :
    eval (bitPoint x) (boolAxiom i : MvPolynomial σ R) = 0 := by
  rw [boolAxiom, map_sub, map_pow, eval_X, bitVal_pow _ two_ne_zero, sub_self]

/-- The members of `boolAxioms σ R` are the Boolean axioms. -/
theorem mem_boolAxioms [Fintype σ] {p : MvPolynomial σ R} :
    p ∈ boolAxioms σ R ↔ ∃ i, boolAxiom i = p := by
  simp [boolAxioms]

/-- The Boolean axiom of every variable is a member of `boolAxioms σ R`. -/
theorem boolAxiom_mem_boolAxioms [Fintype σ] (i : σ) :
    (boolAxiom i : MvPolynomial σ R) ∈ boolAxioms σ R :=
  mem_boolAxioms.2 ⟨i, rfl⟩

/-- The members of the list `boolAxioms σ R` form the set `SOS.Psatz.booleanAxioms σ R`, the
Boolean axioms that Positivstellensatz refutations take as equations: the two encodings of the
Boolean axioms agree. -/
theorem setOf_mem_boolAxioms [Fintype σ] :
    {p | p ∈ boolAxioms σ R} = SOS.Psatz.booleanAxioms σ R :=
  Set.ext fun _ => mem_boolAxioms.trans SOS.Psatz.mem_booleanAxioms.symm

/-- A Boolean axiom has total degree at most two. -/
theorem totalDegree_boolAxiom_le (i : σ) : (boolAxiom i : MvPolynomial σ R).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_monomial_le _ _).trans (by simp)))
  rw [X_pow_eq_monomial]
  exact (totalDegree_monomial_le _ _).trans (by simp)

/-- Over a nontrivial ring, a Boolean axiom is nonzero: its coefficient at `X i ^ 2` is `1`. -/
theorem boolAxiom_ne_zero [Nontrivial R] (i : σ) : (boolAxiom i : MvPolynomial σ R) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun p : MvPolynomial σ R => p.coeff (Finsupp.single i 2)) h
  simp [boolAxiom, coeff_X, coeff_X_pow, Finsupp.single_eq_single_iff] at this

/-- A system has a Boolean solution at `x` together with the Boolean axioms exactly when it has
one without them. -/
theorem isBoolSolution_append_boolAxioms [Fintype σ] (F : List (MvPolynomial σ R))
    (x : σ → Bool) : IsBoolSolution (F ++ boolAxioms σ R) x ↔ IsBoolSolution F x := by
  simp only [IsBoolSolution, List.mem_append, or_imp, forall_and, and_iff_left_iff_imp]
  exact fun _ _ hp => (mem_boolAxioms.1 hp).elim fun i hi => hi ▸ eval_boolAxiom x i

end Algebraic

open Algebraic

variable {σ R : Type*} [CommRing R] [Nontrivial R] [Fintype σ]

/-- **Soundness of Nullstellensatz.** A Nullstellensatz refutation of `F` together with the
Boolean axioms, over a nontrivial commutative ring, leaves `F` without Boolean solutions. -/
theorem NS.IsProof.not_isBoolSolution {F : List (MvPolynomial σ R)}
    {P : Fin (F ++ boolAxioms σ R).length → MvPolynomial σ R}
    (h : NS.IsProof (F ++ boolAxioms σ R) P 1) (x : σ → Bool) : ¬ IsBoolSolution F x :=
  fun hx => (h.exists_eval_ne_zero (bitPoint x)).elim fun f ⟨hf, hne⟩ =>
    hne ((isBoolSolution_append_boolAxioms F x).2 hx f hf)

/-- **Soundness of polynomial calculus.** A polynomial calculus refutation of `F` together with
the Boolean axioms, over a nontrivial commutative ring, leaves `F` without Boolean solutions. -/
theorem PC.IsProof.not_isBoolSolution {F ls : List (MvPolynomial σ R)}
    (h : PC.IsProof (F ++ boolAxioms σ R) ls) (h1 : 1 ∈ ls) (x : σ → Bool) :
    ¬ IsBoolSolution F x :=
  fun hx => (h.exists_eval_ne_zero h1 (bitPoint x)).elim fun f ⟨hf, hne⟩ =>
    hne ((isBoolSolution_append_boolAxioms F x).2 hx f hf)

/-- Soundness of Nullstellensatz, for refutability in some degree. -/
theorem NS.RefutableInDegree.not_isBoolSolution {F : List (MvPolynomial σ R)} {d : ℕ}
    (h : NS.RefutableInDegree (F ++ boolAxioms σ R) d) (x : σ → Bool) : ¬ IsBoolSolution F x :=
  let ⟨_, hP, _⟩ := h
  hP.not_isBoolSolution x

/-- Soundness of polynomial calculus, for refutability in some degree. -/
theorem PC.RefutableInDegree.not_isBoolSolution {F : List (MvPolynomial σ R)} {d : ℕ}
    (h : PC.RefutableInDegree (F ++ boolAxioms σ R) d) (x : σ → Bool) : ¬ IsBoolSolution F x :=
  let ⟨_, hls, h1, _⟩ := h
  hls.not_isBoolSolution h1 x

section Field

variable {K : Type*} [Field K]

omit [Fintype σ] in
private theorem prod_bool_eq_boolAxiom [DecidableEq K] (i : σ) :
    ∏ r ∈ ({0, 1} : Finset K), (X i - C r : MvPolynomial σ K) = boolAxiom i := by
  rw [Finset.prod_pair zero_ne_one, boolAxiom, C_0, C_1, sub_zero]
  ring

omit [Fintype σ] in
private theorem exists_bitPoint_eq [DecidableEq K] {z : σ → K}
    (hz : ∀ i, z i ∈ ({0, 1} : Finset K)) : ∃ x : σ → Bool, bitPoint x = z := by
  refine ⟨fun i => decide (z i = 1), funext fun i => ?_⟩
  rcases (by simpa using hz i : z i = 0 ∨ z i = 1) with h | h <;> simp [bitVal, h]

/-- **Completeness of Nullstellensatz.** Over a field, if every input has total degree at most `D`
in the finitely many variables `σ` and there is no Boolean solution, then the inputs together
with the Boolean axioms have a Nullstellensatz refutation of degree at most `card σ + D`. -/
theorem NS.refutableInDegree_of_forall_not_isBoolSolution {F : List (MvPolynomial σ K)} {D : ℕ}
    (hF : ∀ f ∈ F, f.totalDegree ≤ D) (h : ∀ x, ¬ IsBoolSolution F x) :
    NS.RefutableInDegree (F ++ boolAxioms σ K) (Fintype.card σ + D) := by
  classical
  have hk : ∀ x : σ → Bool, ∃ f ∈ F, eval (bitPoint x) f ≠ 0 := fun x => by
    simpa [IsBoolSolution] using h x
  choose f hfF hf using hk
  -- `g x * f x` is `1` at `x` and `0` at the other points of the cube
  let g : (σ → Bool) → MvPolynomial σ K :=
    fun x => C (eval (bitPoint x) (f x))⁻¹ * indicatorPoly x
  have hG : ∀ z : σ → K, (∀ i, z i ∈ ({0, 1} : Finset K)) →
      eval z (1 - ∑ x, f x * g x) = 0 := by
    intro z hz
    obtain ⟨y, rfl⟩ := exists_bitPoint_eq hz
    simp only [g, map_sub, map_one, map_sum, map_mul, eval_C, eval_indicatorPoly, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mul_inv_cancel₀ (hf y), sub_self]
  obtain ⟨b, hb, hbeq⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ => ({0, 1} : Finset K)) (fun _ => Finset.insert_nonempty _ _) _ hG
  simp only [prod_bool_eq_boolAxiom] at hb hbeq
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hbeq
  have hgdeg : ∀ x, (g x).totalDegree ≤ Fintype.card σ := fun x =>
    (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]; exact totalDegree_indicatorPoly_le x)
  have hGdeg : (1 - ∑ x, f x * g x).totalDegree ≤ Fintype.card σ + D :=
    (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega)
      ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ =>
        (totalDegree_mul _ _).trans (by have := hF _ (hfF x); have := hgdeg x; omega))))
  have hsum : ∑ t : (σ → Bool) ⊕ σ, Sum.elim f boolAxiom t * Sum.elim g b t = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hbeq ⊢
    rw [show ∑ i, boolAxiom i * b i = ∑ i, b i * boolAxiom i from
      Finset.sum_congr rfl fun i _ => mul_comm _ _, ← hbeq]
    ring
  have hmem : ∀ t ∈ (Finset.univ : Finset ((σ → Bool) ⊕ σ)),
      Sum.elim f boolAxiom t ∈ F ++ boolAxioms σ K := fun t _ =>
    Sum.casesOn t (fun x => List.mem_append_left _ (hfF x))
      fun i => List.mem_append_right _ (boolAxiom_mem_boolAxioms i)
  have hdeg : ∀ t ∈ (Finset.univ : Finset ((σ → Bool) ⊕ σ)), Sum.elim g b t ≠ 0 →
      (Sum.elim f boolAxiom t).totalDegree + (Sum.elim g b t).totalDegree ≤
        Fintype.card σ + D := by
    rintro (x | i) _ hne
    · have := hF _ (hfF x)
      have := hgdeg x
      simp only [Sum.elim_inl]; omega
    · simp only [Sum.elim_inr] at hne ⊢
      rw [← totalDegree_mul_of_isDomain (boolAxiom_ne_zero i) hne]
      exact (hb i).trans hGdeg
  obtain ⟨P, hP, hPd⟩ := NS.exists_isProof_of_sum Finset.univ _ _ hmem hdeg
  exact ⟨P, hsum ▸ hP, hPd⟩

/-- Over a field, inputs of total degree at most `D` in the variables `σ`, together with the
Boolean axioms, have a Nullstellensatz refutation of degree at most `card σ + D` exactly when
they have no Boolean solution. -/
theorem NS.refutableInDegree_iff {F : List (MvPolynomial σ K)} {D : ℕ}
    (hF : ∀ f ∈ F, f.totalDegree ≤ D) :
    NS.RefutableInDegree (F ++ boolAxioms σ K) (Fintype.card σ + D) ↔
      ∀ x, ¬ IsBoolSolution F x :=
  ⟨fun h x => h.not_isBoolSolution x, refutableInDegree_of_forall_not_isBoolSolution hF⟩

private theorem sum_indicatorPoly [DecidableEq σ] :
    (∑ a : σ → Bool, (indicatorPoly a : MvPolynomial σ K)) = 1 := by
  have h := Fintype.prod_sum (fun (i : σ) (b : Bool) =>
    if b then (X i : MvPolynomial σ K) else 1 - X i)
  simpa [indicatorPoly, Fintype.sum_bool] using h.symm

/-- Reducing a derived polynomial modulo `boolAxioms` to its multilinear extension stays within
degree `d` whenever `card σ ≤ d`. -/
private theorem pc_multilinear_reduce [DecidableEq σ] {F ls : List (MvPolynomial σ K)}
    {d : ℕ} (hd : Fintype.card σ ≤ d) (hls : PC.IsProof (F ++ boolAxioms σ K) ls)
    {p : MvPolynomial σ K} (hp : p ∈ ls) (hdeg : PC.degree ls ≤ d) :
    ∃ ls', PC.IsProof (F ++ boolAxioms σ K) ls' ∧
      multilinearExtension (fun x => eval (bitPoint x) p) ∈ ls' ∧ PC.degree ls' ≤ d := by
  classical
  set m := multilinearExtension (fun x => eval (bitPoint x) p)
  by_cases hq : p - m = 0
  · exact ⟨ls, hls, sub_eq_zero.1 hq ▸ hp, hdeg⟩
  have hvanish : ∀ z : σ → K, (∀ i, z i ∈ ({0, 1} : Finset K)) → eval z (p - m) = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := exists_bitPoint_eq hz
    simp [m, eval_multilinearExtension]
  obtain ⟨b, hb, hbeq⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ => ({0, 1} : Finset K)) (fun _ => Finset.insert_nonempty _ _) (p - m) hvanish
  simp only [prod_bool_eq_boolAxiom] at hb hbeq
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hbeq
  have hqdeg : (p - m).totalDegree ≤ d :=
    (totalDegree_sub _ _).trans (max_le (PC.degree_le_iff.1 hdeg p hp)
      ((totalDegree_multilinearExtension_le _).trans hd))
  have hsum : ∑ i : σ, boolAxiom i * b i = p - m := by
    rw [hbeq]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨P, hP, hPd⟩ := NS.exists_isProof_of_sum Finset.univ
    (fun i => (boolAxiom i : MvPolynomial σ K)) b
    (fun i _ => List.mem_append_right _ (boolAxiom_mem_boolAxioms i)) (fun i _ hbi => by
      rw [← totalDegree_mul_of_isDomain (boolAxiom_ne_zero i) hbi]
      exact (hb i).trans hqdeg)
  obtain ⟨lsq, hlsq, hqmem, -, hqdeg'⟩ := PC.exists_isProof_of_ns (hsum ▸ hP) hq le_rfl hPd
  have hcomb : C (1 : K) * p + C (-1 : K) * (p - m) = m := by simp
  refine ⟨m :: (ls ++ lsq), hcomb ▸ (hls.append hlsq).linear 1 (-1)
    (List.mem_append_left _ hp) (List.mem_append_right _ hqmem), List.mem_cons_self, ?_⟩
  rw [PC.degree_cons, max_le_iff, PC.degree_le_iff]
  exact ⟨(totalDegree_multilinearExtension_le _).trans hd,
    List.forall_mem_append.2 ⟨PC.degree_le_iff.1 hdeg, PC.degree_le_iff.1 hqdeg'⟩⟩

/-- Multiplying a derived polynomial `p` of degree at most `n` by `X i` or `1 - X i` stays within
degree `d` whenever `n + 1 ≤ d`. -/
private theorem pc_mul_coord {F ls : List (MvPolynomial σ K)} {d : ℕ}
    (hls : PC.IsProof (F ++ boolAxioms σ K) ls) {p : MvPolynomial σ K} (hp : p ∈ ls)
    (hdeg : PC.degree ls ≤ d) (hpdeg : p.totalDegree + 1 ≤ d) (i : σ) (b : Bool) :
    ∃ ls', PC.IsProof (F ++ boolAxioms σ K) ls' ∧
      (if b then X i * p else (1 - X i) * p) ∈ ls' ∧ PC.degree ls' ≤ d := by
  have hXpdeg : (X i * p).totalDegree ≤ d :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  cases b
  · have hsub : C (1 : K) * p + C (-1 : K) * (X i * p) = (1 - X i) * p := by
      simp only [map_one, one_mul, map_neg, neg_mul]; ring
    refine ⟨((1 - X i) * p) :: (X i * p) :: ls, ?_, List.mem_cons_self, ?_⟩
    · rw [← hsub]
      exact (hls.mulVar i hp).linear 1 (-1) (List.mem_cons_of_mem _ hp) List.mem_cons_self
    · rw [PC.degree_cons, PC.degree_cons, max_le_iff, max_le_iff]
      refine ⟨?_, hXpdeg, hdeg⟩
      rw [← hsub]
      exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega))
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hXpdeg)))
  · exact ⟨(X i * p) :: ls, hls.mulVar i hp, List.mem_cons_self,
      by rw [PC.degree_cons]; exact max_le hXpdeg hdeg⟩

/-- From an input `f ∈ F` of degree at most `D` that does not vanish at `a`, polynomial calculus
derives `indicatorPoly a` in degree at most `max D (card σ + 1)`. -/
private theorem pc_derive_indicator {F : List (MvPolynomial σ K)} {D : ℕ}
    {f : MvPolynomial σ K} (hf : f ∈ F) (hfdeg : f.totalDegree ≤ D) (a : σ → Bool)
    (hfa : eval (bitPoint a) f ≠ 0) :
    ∃ ls, PC.IsProof (F ++ boolAxioms σ K) ls ∧
      (indicatorPoly a : MvPolynomial σ K) ∈ ls ∧
      PC.degree ls ≤ max D (Fintype.card σ + 1) := by
  classical
  set d := max D (Fintype.card σ + 1)
  have hd : Fintype.card σ ≤ d := by omega
  have hstep : ∀ T : Finset σ, ∃ ls, PC.IsProof (F ++ boolAxioms σ K) ls ∧
      multilinearExtension (fun x =>
        eval (bitPoint x) f * ∏ i ∈ T, if a i then bitVal K (x i) else 1 - bitVal K (x i)) ∈ ls ∧
      PC.degree ls ≤ d := by
    intro T
    induction T using Finset.induction with
    | empty =>
      simpa using pc_multilinear_reduce hd
        (PC.IsProof.nil.mem (List.mem_append_left _ hf)) List.mem_cons_self
        (by
          simp only [PC.degree_cons, PC.degree_nil, Nat.zero_le, sup_of_le_left]
          exact hfdeg.trans (le_max_left _ _))
    | @insert i T hi ih =>
      obtain ⟨ls, hls, hmem, hdeg⟩ := ih
      have hpdeg := totalDegree_multilinearExtension_le (R := K) (fun x =>
        eval (bitPoint x) f * ∏ j ∈ T, if a j then bitVal K (x j) else 1 - bitVal K (x j))
      obtain ⟨ls', hls', hmem', hdeg'⟩ := pc_mul_coord hls hmem hdeg (by omega) i (a i)
      obtain ⟨ls'', hls'', hmem'', hdeg''⟩ := pc_multilinear_reduce hd hls' hmem' hdeg'
      refine ⟨ls'', hls'', ?_, hdeg''⟩
      convert hmem'' using 2
      ext x
      rw [Finset.prod_insert hi]
      cases a i <;> simp [eval_multilinearExtension] <;> ring
  obtain ⟨ls, hls, hmem, hdeg⟩ := hstep Finset.univ
  have heq : multilinearExtension (fun x =>
      eval (bitPoint x) f * ∏ i : σ, if a i then bitVal K (x i) else 1 - bitVal K (x i)) =
      C (eval (bitPoint a) f) * indicatorPoly a := by
    rw [multilinearExtension]
    refine (Finset.sum_eq_single a (fun b _ hba => ?_)
      (fun ha => absurd (Finset.mem_univ a) ha)).trans ?_
    · have h0 : (∏ i : σ, if a i then bitVal K (b i) else 1 - bitVal K (b i)) = 0 := by
        simpa [eval_indicatorPoly_apply, hba.symm] using eval_indicatorPoly (R := K) a b
      simp [h0]
    · have h1 : (∏ i : σ, if a i then bitVal K (a i) else 1 - bitVal K (a i)) = 1 := by
        simpa [eval_indicatorPoly_apply] using eval_indicatorPoly (R := K) a a
      simp [h1]
  rw [heq] at hmem
  have hscale : C (eval (bitPoint a) f)⁻¹ * (C (eval (bitPoint a) f) * indicatorPoly a) +
      C (0 : K) * (C (eval (bitPoint a) f) * indicatorPoly a) = indicatorPoly a := by
    simp [← mul_assoc, ← map_mul, inv_mul_cancel₀ hfa]
  refine ⟨indicatorPoly a :: ls, hscale ▸ hls.linear (eval (bitPoint a) f)⁻¹ 0 hmem hmem,
    List.mem_cons_self, ?_⟩
  rw [PC.degree_cons]
  exact max_le ((totalDegree_indicatorPoly_le a).trans hd) hdeg

/-- **Completeness of polynomial calculus in degree `max D (n + 1)`**
(Lemma 4.1 of [ImpagliazzoPudlakSgall1999]): over a field, if every
input in `F` has total degree at most `D` in the finitely many variables `σ` and there is no Boolean
solution, then `F ++ boolAxioms σ K` has a polynomial calculus refutation of degree at most
`max D (card σ + 1)`. -/
theorem PC.refutableInDegree_of_forall_not_isBoolSolution_max {F : List (MvPolynomial σ K)} {D : ℕ}
    (hF : ∀ f ∈ F, f.totalDegree ≤ D) (h : ∀ x, ¬ IsBoolSolution F x) :
    PC.RefutableInDegree (F ++ boolAxioms σ K) (max D (Fintype.card σ + 1)) := by
  classical
  have hk : ∀ a : σ → Bool, ∃ f ∈ F, eval (bitPoint a) f ≠ 0 := fun a => by
    simpa [IsBoolSolution] using h a
  choose f hfF hfa using hk
  choose ls hls hmem hdeg using fun a => pc_derive_indicator (hfF a) (hF _ (hfF a)) a (hfa a)
  have hsum : (∑ a : σ → Bool, C (1 : K) * (indicatorPoly a : MvPolynomial σ K)) = 1 := by
    simpa using sum_indicatorPoly (σ := σ) (K := K)
  obtain ⟨ls', hls', h1, -, hdeg'⟩ := PC.exists_isProof_sum Finset.univ
    (fun a : σ → Bool => (indicatorPoly a : MvPolynomial σ K)) (fun _ => (1 : K))
    (fun a => (indicatorPoly a : MvPolynomial σ K).support.card) (fun a => PC.size (ls a))
    (max D (Fintype.card σ + 1)) (fun _ _ => le_rfl)
    (fun a _ _ => ⟨ls a, hls a, hmem a, le_rfl, hdeg a⟩)
    (by rw [hsum]; exact one_ne_zero)
  exact ⟨ls', hls', hsum ▸ h1, hdeg'⟩

/-- **Completeness of polynomial calculus in degree `max D (card σ + 1)`**
(Lemma 4.1 of [ImpagliazzoPudlakSgall1999]): over a field, inputs of total degree at most `D` in the
variables `σ`, together with the Boolean axioms, have a polynomial calculus refutation of degree at
most `max D (card σ + 1)` exactly when they have no Boolean solution. -/
theorem PC.refutableInDegree_max_iff {F : List (MvPolynomial σ K)} {D : ℕ}
    (hF : ∀ f ∈ F, f.totalDegree ≤ D) :
    PC.RefutableInDegree (F ++ boolAxioms σ K) (max D (Fintype.card σ + 1)) ↔
      ∀ x, ¬ IsBoolSolution F x :=
  ⟨fun h x => h.not_isBoolSolution x, refutableInDegree_of_forall_not_isBoolSolution_max hF⟩

/-- **Completeness of polynomial calculus**, through the simulation of Nullstellensatz: over a
field, inputs of total degree at most `D` in the variables `σ`, together with the Boolean axioms,
have a polynomial calculus refutation of degree at most `card σ + D` exactly when they have no
Boolean solution. -/
theorem PC.refutableInDegree_iff {F : List (MvPolynomial σ K)} {D : ℕ}
    (hF : ∀ f ∈ F, f.totalDegree ≤ D) :
    PC.RefutableInDegree (F ++ boolAxioms σ K) (Fintype.card σ + D) ↔
      ∀ x, ¬ IsBoolSolution F x :=
  ⟨fun h x => h.not_isBoolSolution x,
    fun h => .of_ns (NS.refutableInDegree_of_forall_not_isBoolSolution hF h)⟩

/-- Over a field, inputs in finitely many variables, together with the Boolean axioms, are
refutable by Nullstellensatz in some degree exactly when they have no Boolean solution. -/
theorem NS.exists_refutableInDegree_iff {F : List (MvPolynomial σ K)} :
    (∃ d, NS.RefutableInDegree (F ++ boolAxioms σ K) d) ↔ ∀ x, ¬ IsBoolSolution F x :=
  ⟨fun ⟨_, h⟩ x => h.not_isBoolSolution x, fun h =>
    ⟨_, (refutableInDegree_iff (D := PC.degree F) (PC.degree_le_iff.1 le_rfl)).2 h⟩⟩

/-- Over a field, inputs in finitely many variables, together with the Boolean axioms, are
refutable by polynomial calculus in some degree exactly when they have no Boolean solution. -/
theorem PC.exists_refutableInDegree_iff {F : List (MvPolynomial σ K)} :
    (∃ d, PC.RefutableInDegree (F ++ boolAxioms σ K) d) ↔ ∀ x, ¬ IsBoolSolution F x :=
  ⟨fun ⟨_, h⟩ x => h.not_isBoolSolution x, fun h =>
    ⟨_, (refutableInDegree_iff (D := PC.degree F) (PC.degree_le_iff.1 le_rfl)).2 h⟩⟩

end Field

end Cslib.Logic.PL
