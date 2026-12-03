/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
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
Pudlák and Sgall [ImpagliazzoPudlakSgall1999].

* Substituting variables or constants for the variables maps proofs to proofs
  (`Cslib.Logic.PL.PC.IsProof.map_aeval`). Conversely, refutations of the two restrictions
  `x := 0` and `x := 1` of a system containing the Boolean axiom of `x` combine into a refutation
  of the system (`Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update`): if the inputs have degree
  at most `d`, the restriction `x := 0` is refutable in degree `d` and the restriction `x := 1` in
  degree `d + 1`, then the system is refutable in degree `d + 1`. This is Lemma 5.1 of the source,
  which credits it to [CleggEdmondsImpagliazzo1996].
* A derivation whose monomials involve few distinct variables can be replaced by one of low degree
  (`Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt`): if every monomial of every line
  has fewer than `b` distinct variables, and the inputs and the target have degree at most `d`,
  then the target is derivable in degree `max b d`. This is Lemma 3.1 of the source, with `b + 1`
  for its `b`.

Theorem numbers are those of the ECCC preprint TR97-042 of the source. Its coefficients form a
field; here they form a commutative ring (a commutative semiring for the substitution lemma).

## Main results

* `Cslib.Logic.PL.PC.IsProof.map_aeval`: substitution of variables or constants.
* `Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update`: combining the refutations of the two
  restrictions of a Boolean variable.
* `Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt`: degree reduction by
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

/-- The lines of proofs from `F` of degree at most `d`, together with `0`. -/
private def derivable (F : List (MvPolynomial σ R)) (d : ℕ) : Submodule R (MvPolynomial σ R) where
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

private theorem mem_derivable_of_mem {f : MvPolynomial σ R} (hf : f ∈ F) (hd : f.totalDegree ≤ d) :
    f ∈ derivable F d :=
  .inr ⟨[f], IsProof.nil.mem hf, List.mem_cons_self, by simpa using hd⟩

private theorem X_mul_mem_derivable {v : σ} {p : MvPolynomial σ R} (hp : p ∈ derivable F d)
    (hd : (X v * p).totalDegree ≤ d) : X v * p ∈ derivable F d := by
  rcases hp with rfl | ⟨ls, hls, hp, hl⟩
  · rw [mul_zero]
    exact zero_mem _
  · exact .inr ⟨_, hls.mulVar v hp, List.mem_cons_self, by rw [degree_cons]; exact max_le hd hl⟩

private theorem mul_mem_derivable {p r : MvPolynomial σ R} (hp : p ∈ derivable F d)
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

/-- A polynomial and its restriction to `x := 1` differ by a multiple of `1 - X x` of no larger
degree. -/
private theorem exists_aeval_update_one_eq (x : σ) (p : MvPolynomial σ R) :
    ∃ r, aeval (Function.update X x 1) p = p + r * (1 - X x) ∧ r.totalDegree ≤ p.totalDegree := by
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
  · refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
    have hdeg : (m.erase x).degree + m x = m.degree := by
      conv_rhs => rw [← Finsupp.erase_add_single x m]
      rw [map_add, Finsupp.degree_single]
    refine (Nat.add_le_add (totalDegree_monomial_le _ _)
      (totalDegree_finsetSum_le (d := m x) fun i hi => ?_)).trans
        (hdeg.trans_le (le_totalDegree hm))
    rw [X_pow_eq_monomial]
    refine (totalDegree_monomial_le _ _).trans ?_
    simpa using (mem_range.1 hi).le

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

/-- **Case analysis on a Boolean variable** (Lemma 5.1 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999]). Suppose `F` contains the Boolean axiom of `x` and its inputs have
degree at most `d`. If the restriction of `F` to `x := 0` is refutable in degree `d` and the
restriction to `x := 1` in degree `d + 1`, then `F` is refutable in degree `d + 1`. -/
theorem RefutableInDegree.of_aeval_update {x : σ} (hx : boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d)
    (h₀ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x 0))) d)
    (h₁ : RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x 1)))
      (d + 1)) :
    RefutableInDegree F (d + 1) := by
  -- multiplying the refutation at `x := 0` by `1 - X x` derives `1 - X x`
  have hlin : 1 - X x ∈ derivable F (d + 1) := by
    obtain ⟨ls, hls, h1, hd⟩ := h₀
    have := hls.mem_of_degree_le hd ((derivable F (d + 1)).comap (LinearMap.mulLeft R (1 - X x)))
      (fun f hf _ => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        exact one_sub_X_mul_aeval_update_zero_mem hx hg (hF g hg))
      (fun v q hq hv => by
        have eq : (1 - X x) * (X v * q) = X v * ((1 - X x) * q) := mul_left_comm _ _ _
        simp only [Submodule.mem_comap, LinearMap.mulLeft_apply] at hq ⊢
        rw [eq]
        refine X_mul_mem_derivable hq (eq ▸ (totalDegree_mul _ _).trans ?_)
        have := totalDegree_one_sub_X_le (R := R) x
        omega) 1 h1
    simpa using this
  -- with `1 - X x`, every input of the restriction to `x := 1` is derivable
  obtain ⟨ls, hls, h1, hd⟩ := h₁
  have hder := hls.mem_of_degree_le hd (derivable F (d + 1))
    (fun f hf _ => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      obtain ⟨r, hr, hrd⟩ := exists_aeval_update_one_eq x g
      have := hF g hg
      have := totalDegree_one_sub_X_le (R := R) x
      rw [hr]
      exact add_mem (mem_derivable_of_mem hg (by omega)) (mul_mem_derivable hlin (by omega)))
    (fun _ _ => X_mul_mem_derivable) 1 h1
  exact exists_isProof_of_mem_derivable hx ((hF _ hx).trans d.le_succ) hder

end Restriction

/-! ### Multilinearization -/

/-- Replace every positive exponent by `1`, as a linear map. -/
private noncomputable def multilinearize : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  AddMonoidAlgebra.mapDomainLinearMap R R (Finsupp.mapRange (min · 1) (Nat.zero_min 1))

private theorem multilinearize_monomial (m : σ →₀ ℕ) (a : R) :
    multilinearize (monomial m a) = monomial (m.mapRange (min · 1) (Nat.zero_min 1)) a :=
  AddMonoidAlgebra.mapDomainLinearMap_single _ _ _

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

private theorem sub_multilinearize_mem {p : MvPolynomial σ R}
    (hbool : ∀ m ∈ p.support, ∀ x ∈ m.support, boolAxiom x ∈ F) (hp : p.totalDegree ≤ d) :
    p - multilinearize p ∈ derivable F d := by
  have : p - multilinearize p = ∑ m ∈ p.support,
      p.coeff m • (monomial m 1 - monomial (m.mapRange (min · 1) (Nat.zero_min 1)) 1) := by
    conv_lhs => rw [p.as_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [multilinearize_monomial, smul_sub, smul_monomial, smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.sum_mem _ fun m hm =>
    Submodule.smul_mem _ _ (monomial_sub_mapRange_mem (hbool m hm) ((le_totalDegree hm).trans hp))

private theorem multilinearize_X_mul (v : σ) (p : MvPolynomial σ R) :
    multilinearize (X v * multilinearize p) = multilinearize (X v * p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    simp only [multilinearize_monomial, X, monomial_mul_monomial, one_mul]
    congr 2
    ext i
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
    omega
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]

private theorem exists_of_mem_support_X_mul_multilinearize {v : σ} {p : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : m ∈ (X v * multilinearize p).support) :
    ∃ n ∈ p.support, m = Finsupp.single v 1 + n.mapRange (min · 1) (Nat.zero_min 1) := by
  classical
  rw [support_X_mul, mem_map] at hm
  obtain ⟨n', hn', rfl⟩ := hm
  obtain ⟨n, hn, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support hn')
  exact ⟨n, hn, rfl⟩

private theorem exists_mem_of_isProof {ls : List (MvPolynomial σ R)} (h : IsProof F ls)
    {p : MvPolynomial σ R} (hp : p ∈ ls) : ∃ f, f ∈ F := by
  induction h generalizing p with
  | nil => simp at hp
  | mem _ hf => exact ⟨_, hf⟩
  | linear _ _ _ hq _ ih => exact ih hq
  | mulVar _ _ hq ih => exact ih hq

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
    ∃ ms, IsProof F ms ∧ g ∈ ms ∧ degree ms ≤ max b d := by
  classical
  have hred : ∀ p ∈ ls, p.totalDegree ≤ max b d → p - multilinearize p ∈ derivable F (max b d) :=
    fun p hp => sub_multilinearize_mem fun m hm x hx =>
      hbool p hp x ((mem_vars_iff_mem_support x).2 ⟨m, hm, hx⟩)
  -- the multilinearization of every line is derivable in low degree
  have key : ∀ ms, IsProof F ms → ms ⊆ ls → ∀ p ∈ ms, multilinearize p ∈ derivable F (max b d) := by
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
      have hdeg : (X v * multilinearize p).totalDegree ≤ b := Finset.sup_le fun m hm => by
        obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_X_mul_multilinearize hm
        change (Finsupp.single v 1 + _ : σ →₀ ℕ).degree ≤ b
        rw [map_add, Finsupp.degree_single, degree_mapRange_min_one, Nat.add_comm]
        exact hb p (hsub hp) n hn
      have hmem := X_mul_mem_derivable (ih p hp) (hdeg.trans (le_max_left b d))
      have hbl : ∀ m ∈ (X v * multilinearize p).support, ∀ x ∈ m.support, boolAxiom x ∈ F := by
        intro m hm x hx
        obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_X_mul_multilinearize hm
        refine hbool _ hline x
          ((mem_vars_iff_mem_support x).2 ⟨Finsupp.single v 1 + n, ?_, ?_⟩)
        · rw [support_X_mul]
          exact mem_map_of_mem _ hn
        · simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.mapRange_apply] at hx ⊢
          omega
      rw [← multilinearize_X_mul]
      simpa using sub_mem hmem (sub_multilinearize_mem hbl (hdeg.trans (le_max_left b d)))
  have hgd' := hgd.trans (le_max_right b d)
  have hmem : g ∈ derivable F (max b d) := by
    simpa using add_mem (key ls h (List.Subset.refl _) g hg) (hred g hg hgd')
  obtain ⟨f, hf⟩ := exists_mem_of_isProof h hg
  exact exists_isProof_of_mem_derivable hf ((hF f hf).trans (le_max_right b d)) hmem

end Cslib.Logic.PL.PC
