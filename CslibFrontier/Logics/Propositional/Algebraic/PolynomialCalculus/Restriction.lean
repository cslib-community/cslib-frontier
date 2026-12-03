/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.SubstituteOne
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# Restricting and multilinearizing polynomial calculus proofs

Two ways of lowering the degree of polynomial calculus proofs (`Cslib.Logic.PL.PC.IsProof`) in the
presence of the Boolean axioms `X i ^ 2 - X i`, as used by the size–degree tradeoff of Impagliazzo,
Pudlák and Sgall [ImpagliazzoPudlakSgall1999], and the facts about the polynomials derivable in a
given degree (`Cslib.Logic.PL.PC.derivable`) behind them.

* Substituting variables or constants for the variables maps proofs to proofs
  (`Cslib.Logic.PL.PC.IsProof.map_aeval`). Conversely, refutations of the two restrictions
  `x := 0` and `x := 1` of a system containing the Boolean axiom of `x` combine into a refutation
  of the system (`Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update`): if the inputs have degree
  at most `d`, the restriction `x := 0` is refutable in degree `d` and the restriction `x := 1` in
  degree `d + 1`, then the system is refutable in degree `d + 1`. This is Lemma 5.1 of the source,
  which credits it to [CleggEdmondsImpagliazzo1996]. The same holds with the roles of the two
  restrictions exchanged (`Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update_one`).
* A derivation whose monomials involve few distinct variables can be replaced by one of low degree
  (`Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt`): if every monomial of every line
  has fewer than `b` distinct variables, and the inputs and the target have degree at most `d`,
  then the target is derivable in degree `max b d`. This is Lemma 3.1 of the source, with `b + 1`
  for its `b`. Monomials divisible by an input that is a product of distinct variables need no bound
  (`Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt_or_prod_mem`): the source removes
  such monomials before applying its Lemma 3.1, in the proof of its Theorem 5.6.
* Substituting polynomials of total degree at most one for the variables does not raise the degree
  of a refutation (`Cslib.Logic.PL.PC.RefutableInDegree.aeval_of_totalDegree_le_one`): the
  substituted inputs only have to be derivable in that degree.
* In the presence of the Boolean axioms, two polynomials of degree at most `d` that agree on the
  cube differ by a polynomial derivable in degree `d`
  (`Cslib.Logic.PL.PC.sub_mem_derivable_of_forall_eval_bitPoint`).

Theorem numbers are those of the ECCC preprint TR97-042 of the source. Its coefficients form a
field; here they form a commutative ring (a commutative semiring for the substitution of variables
or constants).

## Main definitions

* `Cslib.Logic.PL.PC.derivable`: the submodule of the polynomials derivable in a given degree.

## Main results

* `Cslib.Logic.PL.PC.IsProof.map_aeval`: substitution of variables or constants.
* `Cslib.Logic.PL.PC.RefutableInDegree.aeval_of_totalDegree_le_one`: substitution of polynomials of
  degree at most one.
* `Cslib.Logic.PL.PC.sub_mem_derivable_of_forall_eval_bitPoint`: polynomials agreeing on the cube.
* `Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update`,
  `Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update_one`: combining the refutations of the two
  restrictions of a Boolean variable.
* `Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt`,
  `Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt_or_prod_mem`: degree reduction by
  multilinearization.

## References

* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
* [M. Clegg, J. Edmonds, R. Impagliazzo, *Using the Groebner basis algorithm to find proofs of
  unsatisfiability*][CleggEdmondsImpagliazzo1996]
-/

public section

namespace Cslib.Logic.PL.PC

open Finset MvPolynomial Cslib.Logic.PL.Algebraic

/-- Substituting a variable or a constant for every variable turns a proof from `F` into a proof
from the substituted inputs. -/
theorem IsProof.map_aeval {σ τ R : Type*} [CommSemiring R] {F ls : List (MvPolynomial σ R)}
    (h : IsProof F ls) {g : σ → MvPolynomial τ R} (hg : ∀ v, (∃ w, g v = X w) ∨ ∃ c, g v = C c) :
    IsProof (F.map (aeval g)) (ls.map (aeval g)) := by
  induction h with
  | nil => exact .nil
  | mem _ hp ih => exact ih.mem (List.mem_map_of_mem hp)
  | linear a b _ hp hq ih =>
    rw [List.map_cons, map_add, map_mul, map_mul, aeval_C, aeval_C, algebraMap_eq]
    exact ih.linear a b (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)
  | mulVar v _ hp ih =>
    rw [List.map_cons, map_mul, aeval_X]
    rcases hg v with ⟨w, hw⟩ | ⟨c, hc⟩
    · rw [hw]; exact ih.mulVar w (List.mem_map_of_mem hp)
    · rw [hc]
      simpa using ih.linear c 0 (List.mem_map_of_mem hp) (List.mem_map_of_mem hp)

variable {σ R : Type*} [CommRing R] {F : List (MvPolynomial σ R)} {d : ℕ}

/-! ### Polynomials derivable in a given degree -/

/-- The polynomials **derivable from `F` in degree `d`**: the lines of polynomial calculus proofs
from `F` of degree at most `d`, together with `0`. -/
def derivable (F : List (MvPolynomial σ R)) (d : ℕ) : Submodule R (MvPolynomial σ R) where
  carrier := {p | p = 0 ∨ ∃ ls, IsProof F ls ∧ p ∈ ls ∧ degree ls ≤ d}
  zero_mem' := .inl rfl
  add_mem' := by
    rintro p q (rfl | ⟨ls, hls, hp, hd⟩) hq
    · rwa [zero_add]
    rcases hq with rfl | ⟨ms, hms, hq, he⟩
    · rw [add_zero]
      exact .inr ⟨ls, hls, hp, hd⟩
    refine .inr ⟨(p + q) :: (ls ++ ms), ?_, List.mem_cons_self, ?_⟩
    · simpa using (hls.append hms).linear 1 1 (List.mem_append_left _ hp)
        (List.mem_append_right _ hq)
    · rw [degree_cons, degree_append]
      exact max_le ((totalDegree_add _ _).trans
        (max_le (degree_le_iff.1 hd p hp) (degree_le_iff.1 he q hq))) (max_le hd he)
  smul_mem' := by
    rintro a p (rfl | ⟨ls, hls, hp, hd⟩)
    · exact .inl (smul_zero a)
    refine .inr ⟨(a • p) :: ls, ?_, List.mem_cons_self, ?_⟩
    · simpa [smul_eq_C_mul] using hls.linear a 0 hp hp
    · rw [degree_cons]
      exact max_le ((totalDegree_smul_le _ _).trans (degree_le_iff.1 hd p hp)) hd

/-- A polynomial is derivable from `F` in degree `d` when it is `0` or a line of a proof from `F` of
degree at most `d`. -/
theorem mem_derivable {p : MvPolynomial σ R} :
    p ∈ derivable F d ↔ p = 0 ∨ ∃ ls, IsProof F ls ∧ p ∈ ls ∧ degree ls ≤ d :=
  Iff.rfl

/-- An input of degree at most `d` is derivable in degree `d`. -/
theorem mem_derivable_of_mem {f : MvPolynomial σ R} (hf : f ∈ F) (hd : f.totalDegree ≤ d) :
    f ∈ derivable F d :=
  .inr ⟨[f], IsProof.nil.mem hf, List.mem_cons_self, by simpa using hd⟩

/-- The polynomials derivable in degree `d` are closed under multiplication by a variable while the
degree stays at most `d`. -/
theorem X_mul_mem_derivable {v : σ} {p : MvPolynomial σ R} (hp : p ∈ derivable F d)
    (hd : (X v * p).totalDegree ≤ d) : X v * p ∈ derivable F d := by
  rcases hp with rfl | ⟨ls, hls, hp, hl⟩
  · rw [mul_zero]
    exact zero_mem _
  · exact .inr ⟨_, hls.mulVar v hp, List.mem_cons_self, by rw [degree_cons]; exact max_le hd hl⟩

/-- A derivable polynomial can be multiplied by any polynomial while the sum of the two degrees is
at most `d`. -/
theorem mul_mem_derivable {p r : MvPolynomial σ R} (hp : p ∈ derivable F d)
    (h : p.totalDegree + r.totalDegree ≤ d) : r * p ∈ derivable F d := by
  rw [r.as_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m hm => ?_
  obtain ⟨ls, hls, hmem, -, hd⟩ := exists_isProof_monomial_mul (List.mem_singleton_self p) m
  have hm' : m.degree ≤ r.totalDegree := le_totalDegree hm
  have := hls.mem_of_degree_le (d := d) (hd.trans (by omega)) (derivable F d)
    (fun f hf _ => List.mem_singleton.1 hf ▸ hp) (fun _ _ => X_mul_mem_derivable) _ hmem
  have eq : monomial m (r.coeff m) * p = r.coeff m • (monomial m 1 * p) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  exact eq ▸ Submodule.smul_mem _ _ this

private theorem exists_isProof_of_mem_derivable {f p : MvPolynomial σ R} (hf : f ∈ F)
    (hfd : f.totalDegree ≤ d) (hp : p ∈ derivable F d) :
    ∃ ls, IsProof F ls ∧ p ∈ ls ∧ degree ls ≤ d := by
  rcases hp with rfl | h
  · refine ⟨[0, f], ?_, List.mem_cons_self, by simpa using hfd⟩
    simpa using (IsProof.nil.mem hf).linear 0 0 List.mem_cons_self List.mem_cons_self
  · exact h

/-! ### Substituting polynomials of degree at most one -/

/-- **Substituting polynomials of degree at most one.** If `F` is refutable in degree `d`, every
`g v` has total degree at most one, and the substitution of every input of `F` of degree at most `d`
is derivable from `G` in degree `d`, then `G` is refutable in degree `d`. -/
theorem RefutableInDegree.aeval_of_totalDegree_le_one [Nontrivial R] {τ : Type*}
    {G : List (MvPolynomial τ R)} (h : RefutableInDegree F d) {g : σ → MvPolynomial τ R}
    (hg : ∀ v, (g v).totalDegree ≤ 1)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d → aeval g f ∈ derivable G d) : RefutableInDegree G d := by
  obtain ⟨ls, hls, h1, hd⟩ := h
  have := hls.mem_of_degree_le hd ((derivable G d).comap (aeval g).toLinearMap) hF
    (fun v p hp hpd => ?_) 1 h1
  · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_one] at this
    exact (mem_derivable.1 this).resolve_left one_ne_zero
  rcases eq_or_ne p 0 with rfl | hp0
  · rwa [mul_zero]
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply] at hp ⊢
  rw [map_mul, aeval_X]
  refine mul_mem_derivable hp ?_
  -- the variable raises the degree of the nonzero `p` by one
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.2 hp0)
    fun s => s.sum fun _ e => e
  have h2 : (Finsupp.single v 1 + m).degree ≤ (X v * p).totalDegree :=
    le_totalDegree (by rw [support_X_mul]; exact Finset.mem_map_of_mem _ hm)
  have h3 : p.totalDegree = m.degree := hmax
  rw [map_add, Finsupp.degree_single] at h2
  have h4 := totalDegree_aeval_le hg p
  have h5 := hg v
  omega

/-! ### Case analysis on a Boolean variable -/

section Restriction

variable [DecidableEq σ]

omit [DecidableEq σ] in
private theorem totalDegree_one_sub_X_le (x : σ) : (1 - X x : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le x))

/-- A polynomial is the sum of its restriction to `x := 0` and a multiple of `X x`. -/
private theorem exists_aeval_update_zero_add (x : σ) (p : MvPolynomial σ R) :
    p = aeval (Function.update X x 0) p +
      X x * ∑ m ∈ p.support with m x ≠ 0, monomial (m - Finsupp.single x 1) (p.coeff m) := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => arg 1; rw [p.as_sum]
  rw [map_sum, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h0 := aeval_update_X_C_monomial x (0 : R) m (p.coeff m)
  rw [C_0] at h0
  rw [h0]
  split_ifs with hm
  · have : monomial m (p.coeff m) = X x * monomial (m - Finsupp.single x 1) (p.coeff m) := by
      rw [X, monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hm))]
    rw [zero_pow hm, mul_zero, monomial_zero, zero_add, this]
  · rw [not_not] at hm
    rw [hm, pow_zero, mul_one, Finsupp.erase_of_notMem_support (by simpa using hm), add_zero]

/-- A polynomial and its restriction to `x := 1` differ by a multiple of `1 - X x` with a cofactor
of smaller degree. -/
private theorem exists_aeval_update_one_eq (x : σ) (p : MvPolynomial σ R) :
    ∃ r, aeval (Function.update X x 1) p = p + r * (1 - X x) ∧
      r.totalDegree ≤ p.totalDegree - 1 := by
  refine ⟨∑ m ∈ p.support, monomial (m.erase x) (p.coeff m) * ∑ i ∈ range (m x), X x ^ i, ?_, ?_⟩
  · conv_lhs => rw [p.as_sum, map_sum]
    conv_rhs => arg 1; rw [p.as_sum]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : monomial m (p.coeff m) = monomial (m.erase x) (p.coeff m) * X x ^ m x := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
    rw [aeval_update_X_one_monomial, hm]
    linear_combination monomial (m.erase x) (p.coeff m) *
      geom_sum_mul (X x : MvPolynomial σ R) (m x)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    rcases eq_or_ne (m x) 0 with h0 | h0
    · simp [h0]
    have hdeg : (m.erase x).degree + m x = m.degree := by
      conv_rhs => rw [← Finsupp.erase_add_single x m]
      rw [map_add, Finsupp.degree_single]
    have h1 : (monomial (m.erase x) (p.coeff m)).totalDegree ≤ (m.erase x).degree :=
      totalDegree_monomial_le _ _
    have h2 : (∑ i ∈ range (m x), (X x : MvPolynomial σ R) ^ i).totalDegree ≤ m x - 1 :=
      totalDegree_finsetSum_le fun i hi => by
        rw [X_pow_eq_monomial]
        refine (totalDegree_monomial_le _ _).trans ?_
        simpa using Nat.le_sub_one_of_lt (mem_range.1 hi)
    have h3 : m.degree ≤ p.totalDegree := le_totalDegree hm
    exact (totalDegree_mul _ _).trans (by omega)

private theorem one_sub_X_mul_aeval_update_zero_mem {x : σ} (hx : boolAxiom x ∈ F)
    {g : MvPolynomial σ R} (hg : g ∈ F) (hgd : g.totalDegree ≤ d) :
    (1 - X x) * aeval (Function.update X x 0) g ∈ derivable F (d + 1) := by
  have eq : (1 - X x) * aeval (Function.update X x 0) g = (1 - X x) * g +
      ∑ m ∈ g.support with m x ≠ 0,
        monomial (m - Finsupp.single x 1) (g.coeff m) * boolAxiom x := by
    rw [← Finset.sum_mul, boolAxiom]
    linear_combination (X x - 1 : MvPolynomial σ R) * exists_aeval_update_zero_add x g
  have h1 := totalDegree_one_sub_X_le (R := R) x
  rw [eq]
  refine add_mem (mul_mem_derivable (mem_derivable_of_mem hg (by omega)) (by omega))
    (Submodule.sum_mem _ fun m hm => ?_)
  rw [mem_filter] at hm
  have hdeg : (m - Finsupp.single x 1).degree + 1 ≤ d := by
    refine le_trans (le_of_eq ?_) ((le_totalDegree hm.1).trans hgd)
    change _ = m.degree
    conv_rhs => rw [← tsub_add_cancel_of_le
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hm.2))]
    rw [map_add, Finsupp.degree_single]
  have h2 := totalDegree_boolAxiom_le (R := R) x
  have h3 : (monomial (m - Finsupp.single x 1) (g.coeff m)).totalDegree ≤
      (m - Finsupp.single x 1).degree := totalDegree_monomial_le _ _
  exact mul_mem_derivable (mem_derivable_of_mem hx (by omega)) (by omega)

private theorem X_mul_aeval_update_one_mem {x : σ} (hx : boolAxiom x ∈ F)
    (hxd : (boolAxiom x : MvPolynomial σ R).totalDegree ≤ d) {g : MvPolynomial σ R} (hg : g ∈ F)
    (hgd : g.totalDegree ≤ d) : X x * aeval (Function.update X x 1) g ∈ derivable F (d + 1) := by
  obtain ⟨r, hr, hrd⟩ := exists_aeval_update_one_eq x g
  have eq : X x * aeval (Function.update X x 1) g = X x * g + -r * boolAxiom x := by
    rw [hr, boolAxiom]
    ring
  have h1 := totalDegree_X_le (R := R) x
  have h2 := totalDegree_boolAxiom_le (R := R) x
  rw [eq]
  refine add_mem (mul_mem_derivable (mem_derivable_of_mem hg (by omega)) (by omega))
    (mul_mem_derivable (mem_derivable_of_mem hx (by omega)) ?_)
  rw [totalDegree_neg]
  omega

/-- The common argument of the two forms of case analysis: the refutation at `x := a` derives the
literal `L`, with which every input of the restriction `x := a'` is derivable. -/
private theorem refutableInDegree_of_cases {x : σ} (hx : boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) {a a' L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1)
    (hlow : ∀ g ∈ F, L * aeval (Function.update X x a) g ∈ derivable F (d + 1))
    (hhigh : ∀ g ∈ F, ∃ r, aeval (Function.update X x a') g = g + r * L ∧ r.totalDegree ≤ d)
    (h₀ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x a))) d)
    (h₁ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x a')))
      (d + 1)) :
    RefutableInDegree F (d + 1) := by
  -- multiplying the refutation at `x := a` by `L` derives `L`
  have hlin : L ∈ derivable F (d + 1) := by
    obtain ⟨ls, hls, h1, hd⟩ := h₀
    have := hls.mem_of_degree_le hd ((derivable F (d + 1)).comap (LinearMap.mulLeft R L))
      (fun f hf _ => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        exact hlow g hg)
      (fun v q hq hv => by
        have eq : L * (X v * q) = X v * (L * q) := mul_left_comm _ _ _
        simp only [Submodule.mem_comap, LinearMap.mulLeft_apply] at hq ⊢
        rw [eq]
        refine X_mul_mem_derivable hq (eq ▸ (totalDegree_mul _ _).trans ?_)
        omega) 1 h1
    simpa using this
  -- with `L`, every input of the restriction to `x := a'` is derivable
  obtain ⟨ls, hls, h1, hd⟩ := h₁
  have hder := hls.mem_of_degree_le hd (derivable F (d + 1))
    (fun f hf _ => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      obtain ⟨r, hr, hrd⟩ := hhigh g hg
      have := hF g hg
      rw [hr]
      exact add_mem (mem_derivable_of_mem hg (by omega)) (mul_mem_derivable hlin (by omega)))
    (fun _ _ => X_mul_mem_derivable) 1 h1
  exact exists_isProof_of_mem_derivable hx ((hF _ hx).trans d.le_succ) hder

/-- **Case analysis on a Boolean variable** (Lemma 5.1 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999]). Suppose `F` contains the Boolean axiom of `x` and its inputs have
degree at most `d`. If the restriction of `F` to `x := 0` is refutable in degree `d` and the
restriction to `x := 1` in degree `d + 1`, then `F` is refutable in degree `d + 1`. -/
theorem RefutableInDegree.of_aeval_update {x : σ} (hx : boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d)
    (h₀ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x 0))) d)
    (h₁ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x 1)))
      (d + 1)) :
    RefutableInDegree F (d + 1) :=
  refutableInDegree_of_cases hx hF (totalDegree_one_sub_X_le x)
    (fun g hg => one_sub_X_mul_aeval_update_zero_mem hx hg (hF g hg))
    (fun g hg => by
      obtain ⟨r, hr, hrd⟩ := exists_aeval_update_one_eq x g
      exact ⟨r, hr, hrd.trans ((Nat.sub_le _ _).trans (hF g hg))⟩)
    h₀ h₁

/-- **Case analysis on a Boolean variable, roles exchanged**: the variant of Lemma 5.1 of the ECCC
preprint TR97-042 of [ImpagliazzoPudlakSgall1999] that the proof of its Theorem 5.6 also uses.
Suppose `F` contains the Boolean axiom of `x` and its inputs have degree at most `d`. If the
restriction of `F` to `x := 1` is refutable in degree `d` and the restriction to `x := 0` in degree
`d + 1`, then `F` is refutable in degree `d + 1`. -/
theorem RefutableInDegree.of_aeval_update_one {x : σ} (hx : boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d)
    (h₁ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x 1))) d)
    (h₀ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x 0)))
      (d + 1)) :
    RefutableInDegree F (d + 1) := by
  refine refutableInDegree_of_cases hx hF (totalDegree_X_le x)
    (fun g hg => X_mul_aeval_update_one_mem hx (hF _ hx) hg (hF g hg)) (fun g hg => ?_) h₁ h₀
  refine ⟨-∑ m ∈ g.support with m x ≠ 0, monomial (m - Finsupp.single x 1) (g.coeff m), ?_, ?_⟩
  · linear_combination -exists_aeval_update_zero_add x g
  rw [totalDegree_neg]
  refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ ((le_totalDegree (mem_filter.1 hm).1).trans (hF g hg))
  exact Finsupp.degree_mono tsub_le_self

end Restriction

/-! ### Multilinearization -/

/-- Some squarefree monomial that is an input divides the monomial. -/
private def DivisibleByInput (F : List (MvPolynomial σ R)) (m : σ →₀ ℕ) : Prop :=
  ∃ t ⊆ m.support, ∏ x ∈ t, X x ∈ F

open Classical in
/-- Remove the monomials divisible by a squarefree monomial input and replace every positive
exponent in the others by `1`, as a linear map. -/
private noncomputable def reduce (F : List (MvPolynomial σ R)) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun m =>
    if DivisibleByInput F m then 0 else monomial (m.mapRange (min · 1) (Nat.zero_min 1)) 1

open Classical in
private theorem reduce_monomial (m : σ →₀ ℕ) (a : R) :
    reduce F (monomial m a) =
      if DivisibleByInput F m then 0 else monomial (m.mapRange (min · 1) (Nat.zero_min 1)) a := by
  have h1 : reduce F (monomial m 1) =
      if DivisibleByInput F m then 0 else monomial (m.mapRange (min · 1) (Nat.zero_min 1)) 1 := by
    have := (basisMonomials σ R).constr_basis R (fun m : σ →₀ ℕ =>
      if DivisibleByInput F m then (0 : MvPolynomial σ R)
      else monomial (m.mapRange (min · 1) (Nat.zero_min 1)) 1) m
    rwa [coe_basisMonomials] at this
  have : monomial m a = a • monomial m 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, h1]
  split_ifs
  · exact smul_zero a
  · rw [smul_monomial, smul_eq_mul, mul_one]

private theorem support_mapRange_min_one (m : σ →₀ ℕ) :
    (m.mapRange (min · 1) (Nat.zero_min 1)).support = m.support := by
  ext i
  simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply]
  omega

private theorem degree_mapRange_min_one (m : σ →₀ ℕ) :
    (m.mapRange (min · 1) (Nat.zero_min 1)).degree = #m.support := by
  rw [Finsupp.degree_apply, support_mapRange_min_one, card_eq_sum_ones]
  refine sum_congr rfl fun i hi => ?_
  have := Finsupp.mem_support_iff.1 hi
  rw [Finsupp.mapRange_apply]
  omega

private theorem card_support_le_degree (m : σ →₀ ℕ) : #m.support ≤ m.degree := by
  rw [Finsupp.degree_apply, card_eq_sum_ones]
  exact sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

/-- Multiplying a monomial by one of its own variables changes it by a multiple of the Boolean
axiom of that variable. -/
private theorem X_mul_monomial_sub_mem {x : σ} {m : σ →₀ ℕ} (hx : m x ≠ 0)
    (hbool : boolAxiom x ∈ F) (hm : m.degree + 1 ≤ d) :
    X x * monomial m (1 : R) - monomial m 1 ∈ derivable F d := by
  have hn : m = Finsupp.single x 1 + (m - Finsupp.single x 1) :=
    (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hx))).symm
  have eq : X x * monomial m (1 : R) - monomial m 1 =
      monomial (m - Finsupp.single x 1) 1 * boolAxiom x := by
    have : monomial m (1 : R) = X x * monomial (m - Finsupp.single x 1) 1 := by
      conv_lhs => rw [hn, monomial_single_add, pow_one]
    rw [this, boolAxiom]
    ring
  have hdeg : m.degree = (m - Finsupp.single x 1).degree + 1 := by
    conv_lhs => rw [hn]
    rw [map_add, Finsupp.degree_single, Nat.add_comm]
  have h1 := totalDegree_boolAxiom_le (R := R) x
  have h2 : (monomial (m - Finsupp.single x 1) (1 : R)).totalDegree ≤
      (m - Finsupp.single x 1).degree := totalDegree_monomial_le _ _
  rw [eq]
  exact mul_mem_derivable (mem_derivable_of_mem hbool (by omega)) (by omega)

private theorem monomial_sub_mapRange_mem {m : σ →₀ ℕ} (hbool : ∀ x ∈ m.support, boolAxiom x ∈ F)
    (hm : m.degree ≤ d) :
    monomial m (1 : R) - monomial (m.mapRange (min · 1) (Nat.zero_min 1)) 1 ∈ derivable F d := by
  classical
  revert hbool hm
  rw [← Finsupp.toMultiset_toFinsupp m]
  induction Finsupp.toMultiset m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
    intro hbool hm
    set n := s.toFinsupp
    set cap : (σ →₀ ℕ) → σ →₀ ℕ := Finsupp.mapRange (min · 1) (Nat.zero_min 1) with hcap
    have hdeg : (Finsupp.single x 1 + n).degree = n.degree + 1 := by
      rw [map_add, Finsupp.degree_single, Nat.add_comm]
    have hsub : n.support ⊆ (Finsupp.single x 1 + n).support := fun i hi => by
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at hi ⊢
      omega
    specialize ih (fun i hi => hbool i (hsub hi)) (by omega)
    have hX : monomial (Finsupp.single x 1 + n) (1 : R) = X x * monomial n 1 := by
      rw [monomial_single_add, pow_one]
    have hstep : X x * (monomial n (1 : R) - monomial (cap n) 1) ∈ derivable F d := by
      refine X_mul_mem_derivable ih ((totalDegree_mul _ _).trans ?_)
      have h1 := totalDegree_X_le (R := R) x
      have h2 : (monomial n (1 : R) - monomial (cap n) 1).totalDegree ≤ n.degree :=
        (totalDegree_sub _ _).trans (max_le (totalDegree_monomial_le _ _)
          ((totalDegree_monomial_le _ _).trans ((degree_mapRange_min_one n).trans_le
            (card_support_le_degree n))))
      omega
    by_cases hx : n x = 0
    · have : cap (Finsupp.single x 1 + n) = Finsupp.single x 1 + cap n := by
        ext i
        simp only [hcap, Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      rw [this, monomial_single_add, monomial_single_add, pow_one, ← mul_sub]
      exact hstep
    · have : cap (Finsupp.single x 1 + n) = cap n := by
        ext i
        simp only [hcap, Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      have hsum : monomial (Finsupp.single x 1 + n) (1 : R) - monomial (cap n) 1 =
          X x * (monomial n 1 - monomial (cap n) 1) +
            (X x * monomial (cap n) 1 - monomial (cap n) 1) := by
        rw [hX]
        ring
      have hcapx : cap n x ≠ 0 := by
        simp only [hcap, Finsupp.mapRange_apply]
        omega
      have hcapn : (cap n).degree ≤ n.degree :=
        (degree_mapRange_min_one n).trans_le (card_support_le_degree n)
      rw [this, hsum]
      exact add_mem hstep (X_mul_monomial_sub_mem hcapx
        (hbool x (Finsupp.mem_support_iff.2 (by simp))) (by omega))

/-- **Polynomials agreeing on the cube.** Suppose `F` contains the Boolean axiom of every variable.
If `p` and `q` have total degree at most `d` and agree at every point of the cube, then `p - q` is
derivable from `F` in degree `d`. -/
theorem sub_mem_derivable_of_forall_eval_bitPoint (hbool : ∀ v, boolAxiom v ∈ F)
    {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : ∀ x : σ → Bool, eval (BitString.bitPoint x) p = eval (BitString.bitPoint x) q) :
    p - q ∈ derivable F d := by
  have hrd : (p - q).totalDegree ≤ d := (totalDegree_sub _ _).trans (max_le hp hq)
  have h0 (x : σ → Bool) : eval (BitString.bitPoint x) (p - q) = 0 := by
    rw [map_sub, h x, sub_self]
  generalize p - q = r at hrd h0 ⊢
  -- the multilinear form of `r` agrees with `r` on the cube, so it vanishes
  have key (x : σ → Bool) (m : σ →₀ ℕ) :
      eval (BitString.bitPoint x) (monomial (m.mapRange (min · 1) (Nat.zero_min 1)) (r.coeff m)) =
        eval (BitString.bitPoint x) (monomial m (r.coeff m)) := by
    simp only [eval_monomial, Finsupp.prod, support_mapRange_min_one, Finsupp.mapRange_apply,
      BitString.bitPoint]
    refine congrArg _ (prod_congr rfl fun i hi => ?_)
    have := Finsupp.mem_support_iff.1 hi
    rw [BitString.bitVal_pow _ (by omega : min (m i) 1 ≠ 0), BitString.bitVal_pow _ this]
  have hc : ∑ m ∈ r.support, monomial (m.mapRange (min · 1) (Nat.zero_min 1)) (r.coeff m) = 0 := by
    refine BitString.eq_zero_of_mem_restrictDegree_of_forall_eval_bitPoint ?_ fun x => ?_
    · refine Submodule.sum_mem _ fun m _ => (mem_restrictDegree _ _ _).2 fun s hs i => ?_
      rw [Finset.mem_singleton.1 (support_monomial_subset hs), Finsupp.mapRange_apply]
      exact min_le_right _ _
    rw [map_sum, sum_congr rfl fun m _ => key x m, ← map_sum, ← r.as_sum, h0]
  have : r = ∑ m ∈ r.support, r.coeff m •
      (monomial m 1 - monomial (m.mapRange (min · 1) (Nat.zero_min 1)) 1) := by
    simp only [smul_sub, smul_monomial, smul_eq_mul, mul_one, sum_sub_distrib, hc, sub_zero,
      ← r.as_sum]
  rw [this]
  exact Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
    (monomial_sub_mapRange_mem (fun v _ => hbool v) ((le_totalDegree hm).trans hrd))

/-- A monomial divisible by a squarefree monomial input is derivable in its degree. -/
private theorem monomial_mem_of_divisibleByInput {m : σ →₀ ℕ} (h : DivisibleByInput F m)
    (hm : m.degree ≤ d) : monomial m (1 : R) ∈ derivable F d := by
  classical
  obtain ⟨t, ht, hF⟩ := h
  set u : σ →₀ ℕ := ∑ x ∈ t, Finsupp.single x 1 with hu
  have hprod : (∏ x ∈ t, X x : MvPolynomial σ R) = monomial u 1 := by
    rw [hu, monomial_sum_one]
    rfl
  have hle : u ≤ m := fun y => by
    simp only [hu, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_ite_eq']
    split_ifs with hy
    · exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (ht hy))
    · exact Nat.zero_le _
  have hdeg : (m - u).degree + u.degree = m.degree := by
    rw [← map_add, tsub_add_cancel_of_le hle]
  have h1 : (∏ x ∈ t, X x : MvPolynomial σ R).totalDegree ≤ u.degree :=
    hprod ▸ totalDegree_monomial_le _ _
  have h2 : (monomial (m - u) (1 : R)).totalDegree ≤ (m - u).degree := totalDegree_monomial_le _ _
  have eq : monomial m (1 : R) = monomial (m - u) 1 * ∏ x ∈ t, X x := by
    rw [hprod, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hle]
  rw [eq]
  exact mul_mem_derivable (mem_derivable_of_mem hF (by omega)) (by omega)

private theorem sub_reduce_mem {p : MvPolynomial σ R}
    (hbool : ∀ m ∈ p.support, ∀ x ∈ m.support, boolAxiom x ∈ F) (hp : p.totalDegree ≤ d) :
    p - reduce F p ∈ derivable F d := by
  classical
  have : p - reduce F p =
      ∑ m ∈ p.support, p.coeff m • (monomial m 1 - reduce F (monomial m 1)) := by
    conv_lhs => rw [p.as_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [smul_sub, ← map_smul, smul_eq_mul, mul_one]
  rw [this]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have hmd : m.degree ≤ d := (le_totalDegree hm).trans hp
  rw [reduce_monomial]
  split_ifs with h
  · rw [sub_zero]
    exact monomial_mem_of_divisibleByInput h hmd
  · exact monomial_sub_mapRange_mem (hbool m hm) hmd

private theorem reduce_X_mul (v : σ) (p : MvPolynomial σ R) :
    reduce F (X v * reduce F p) = reduce F (X v * p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    have hsupp : (Finsupp.single v 1 + m.mapRange (min · 1) (Nat.zero_min 1)).support =
        (Finsupp.single v 1 + m).support := by
      ext i
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.mapRange_apply]
      omega
    have hcap : (Finsupp.single v 1 + m.mapRange (min · 1) (Nat.zero_min 1)).mapRange (min · 1)
        (Nat.zero_min 1) = (Finsupp.single v 1 + m).mapRange (min · 1) (Nat.zero_min 1) := by
      ext i
      simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
      omega
    have hX : ∀ n : σ →₀ ℕ, X v * monomial n a = monomial (Finsupp.single v 1 + n) a := fun n => by
      rw [X, monomial_mul_monomial, one_mul]
    rw [reduce_monomial m, hX]
    split_ifs with h
    · have h' : DivisibleByInput F (Finsupp.single v 1 + m) :=
        h.imp fun t ht => ⟨ht.1.trans (Finsupp.support_mono le_add_self), ht.2⟩
      rw [mul_zero, map_zero, reduce_monomial, ite_eq_left h']
    · have hiff : DivisibleByInput F (Finsupp.single v 1 + m.mapRange (min · 1) (Nat.zero_min 1)) ↔
          DivisibleByInput F (Finsupp.single v 1 + m) := by
        simp only [DivisibleByInput, hsupp]
      rw [hX, reduce_monomial, reduce_monomial, hcap]
      exact if_congr hiff rfl rfl
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]

private theorem exists_of_mem_support_X_mul_reduce {v : σ} {p : MvPolynomial σ R} {m : σ →₀ ℕ}
    (hm : m ∈ (X v * reduce F p).support) :
    ∃ n ∈ p.support, ¬ DivisibleByInput F n ∧
      m = Finsupp.single v 1 + n.mapRange (min · 1) (Nat.zero_min 1) := by
  classical
  rw [support_X_mul, mem_map] at hm
  obtain ⟨n', hn', rfl⟩ := hm
  rw [p.as_sum, map_sum] at hn'
  obtain ⟨n, hn, h⟩ := mem_biUnion.1 (support_sum hn')
  rw [reduce_monomial] at h
  split_ifs at h with hd
  · simp at h
  · exact ⟨n, hn, hd, by rw [mem_singleton.1 (support_monomial_subset h)]; rfl⟩

private theorem exists_mem_of_isProof {ls : List (MvPolynomial σ R)} (h : IsProof F ls)
    {p : MvPolynomial σ R} (hp : p ∈ ls) : ∃ f, f ∈ F := by
  induction h generalizing p with
  | nil => simp at hp
  | mem _ hf => exact ⟨_, hf⟩
  | linear _ _ _ hq _ ih => exact ih hq
  | mulVar _ _ hq ih => exact ih hq

/-- **Degree reduction modulo monomial inputs.** Suppose every monomial of every line of a proof
from `F` has fewer than `b` distinct variables or is divisible by a product `∏ x ∈ t, X x` of
distinct variables that is an input, `F` contains the Boolean axiom of every variable occurring in
a line, and the inputs and a line `g` have degree at most `d`. Then `g` has a derivation from `F`
of degree at most `max b d`. The proof of Theorem 5.6 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999] removes the monomials divisible by a monomial input and applies
Lemma 3.1 to the rest. -/
theorem IsProof.exists_degree_le_of_card_support_lt_or_prod_mem {ls : List (MvPolynomial σ R)}
    {g : MvPolynomial σ R} {b : ℕ} (h : IsProof F ls) (hg : g ∈ ls)
    (hb : ∀ p ∈ ls, ∀ m ∈ p.support, #m.support < b ∨ ∃ t ⊆ m.support, ∏ x ∈ t, X x ∈ F)
    (hbool : ∀ p ∈ ls, ∀ x ∈ p.vars, boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) (hgd : g.totalDegree ≤ d) :
    ∃ ms, IsProof F ms ∧ g ∈ ms ∧ degree ms ≤ max b d := by
  classical
  have hred : ∀ p ∈ ls, p.totalDegree ≤ max b d → p - reduce F p ∈ derivable F (max b d) :=
    fun p hp => sub_reduce_mem fun m hm x hx =>
      hbool p hp x ((mem_vars_iff_mem_support x).2 ⟨m, hm, hx⟩)
  -- the reduction of every line is derivable in low degree
  have key : ∀ ms, IsProof F ms → ms ⊆ ls → ∀ p ∈ ms, reduce F p ∈ derivable F (max b d) := by
    intro ms hms
    induction hms with
    | nil => simp
    | @mem ms p _ hp ih =>
      intro hsub
      obtain ⟨hpl, hsub⟩ := List.cons_subset.1 hsub
      refine List.forall_mem_cons.2 ⟨?_, ih hsub⟩
      have hpd := (hF p hp).trans (le_max_right b d)
      simpa using sub_mem (mem_derivable_of_mem hp hpd) (hred p hpl hpd)
    | linear a c _ hp hq ih =>
      intro hsub
      have ih := ih (List.cons_subset.1 hsub).2
      refine List.forall_mem_cons.2 ⟨?_, ih⟩
      simp only [C_mul', map_add, map_smul]
      exact add_mem (Submodule.smul_mem _ _ (ih _ hp)) (Submodule.smul_mem _ _ (ih _ hq))
    | @mulVar ms p v _ hp ih =>
      intro hsub
      obtain ⟨hline, hsub⟩ := List.cons_subset.1 hsub
      have ih := ih hsub
      refine List.forall_mem_cons.2 ⟨?_, ih⟩
      have hdeg : (X v * reduce F p).totalDegree ≤ b := Finset.sup_le fun m hm => by
        obtain ⟨n, hn, hnd, rfl⟩ := exists_of_mem_support_X_mul_reduce hm
        change (Finsupp.single v 1 + _ : σ →₀ ℕ).degree ≤ b
        rw [map_add, Finsupp.degree_single, degree_mapRange_min_one, Nat.add_comm]
        exact (hb p (hsub hp) n hn).resolve_right hnd
      have hmem := X_mul_mem_derivable (ih p hp) (hdeg.trans (le_max_left b d))
      have hbl : ∀ m ∈ (X v * reduce F p).support, ∀ x ∈ m.support, boolAxiom x ∈ F := by
        intro m hm x hx
        obtain ⟨n, hn, -, rfl⟩ := exists_of_mem_support_X_mul_reduce hm
        refine hbool _ hline x
          ((mem_vars_iff_mem_support x).2 ⟨Finsupp.single v 1 + n, ?_, ?_⟩)
        · rw [support_X_mul]
          exact mem_map_of_mem _ hn
        · simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.mapRange_apply] at hx ⊢
          omega
      rw [← reduce_X_mul]
      simpa using sub_mem hmem (sub_reduce_mem hbl (hdeg.trans (le_max_left b d)))
  have hgd' := hgd.trans (le_max_right b d)
  have hmem : g ∈ derivable F (max b d) := by
    simpa using add_mem (key ls h (List.Subset.refl _) g hg) (hred g hg hgd')
  obtain ⟨f, hf⟩ := exists_mem_of_isProof h hg
  exact exists_isProof_of_mem_derivable hf ((hF f hf).trans (le_max_right b d)) hmem

/-- **Degree reduction** (Lemma 3.1 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999], with `b + 1` for its `b`). Suppose every monomial of every line of a
proof from `F` has fewer than `b` distinct variables, `F` contains the Boolean axiom of every
variable occurring in a line, and the inputs and a line `g` have degree at most `d`. Then `g` has a
derivation from `F` of degree at most `max b d`. -/
theorem IsProof.exists_degree_le_of_card_support_lt {ls : List (MvPolynomial σ R)}
    {g : MvPolynomial σ R} {b : ℕ} (h : IsProof F ls) (hg : g ∈ ls)
    (hb : ∀ p ∈ ls, ∀ m ∈ p.support, #m.support < b)
    (hbool : ∀ p ∈ ls, ∀ x ∈ p.vars, boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) (hgd : g.totalDegree ≤ d) :
    ∃ ms, IsProof F ms ∧ g ∈ ms ∧ degree ms ≤ max b d :=
  h.exists_degree_le_of_card_support_lt_or_prod_mem hg
    (fun p hp m hm => .inl (hb p hp m hm)) hbool hF hgd

end Cslib.Logic.PL.PC
