/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Semantic
public import CslibFrontier.Logics.Propositional.Pigeonhole.Bit
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Degree
import Mathlib.Data.Nat.Prime.Basic

/-!
# The semantic degree of the bit pigeonhole principle

For `ℓ ≥ 5`, `n = 2 ^ ℓ` and every number `m` of pigeons, a semantic polynomial calculus
refutation over `ZMod 2` of the bit pigeonhole formula (`Cslib.Logic.PL.CNF.bitPigeonhole`) has
degree greater than `n / 6`
(`Cslib.Logic.PL.SemanticPC.two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole`). This is
Theorem 3.7 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026], which states the bound for all sufficiently
large `n = 2 ^ ℓ` and every `m > n`. For `m ≤ n` the formula is satisfiable, so there is nothing to
refute.

The hypothesis `ℓ ≥ 5` stands for "sufficiently large". At `ℓ = 0` the conclusion would be false
for `m ≥ 2`, since the formula then contains the empty clause and has a refutation of degree `0`.
At `ℓ = 1, 2` it would only say `d ≠ 0`. At `ℓ = 3, 4` it would say `d ≥ 2` and `d ≥ 3`, which
the argument below does not give.

## Proof

The first step is the report's: a semantic refutation of degree `d` becomes a polynomial calculus
refutation of degree about `3 d` (its Lemma 2.1,
`Cslib.Logic.PL.SemanticPC.RefutableInDegree.pc_refutableInDegree`). The rest differs. The report
measures the *pigeon degree* of this refutation and translates it to the functional pigeonhole
principle line by line (its Appendix A). Here the translation is a substitution in the formal
system: the bit `t` of the address of pigeon `i` becomes the sum of the variables `x (i, j)` over
the holes `j` whose bit `t` is set.

* The substituted polynomials have degree one, so they do not raise the degree of a refutation
  (`Cslib.Logic.PL.PC.RefutableInDegree.aeval_of_totalDegree_le_one`).
* Modulo the axioms of pigeon `i`, the product expressing that the address of `i` is `a` equals
  `x (i, a)`. So each substituted collision clause is derivable from the functional pigeonhole
  principle `Cslib.Logic.PL.Algebraic.algFPHP` in degree `2 ℓ + 1`, and so is each substituted
  Boolean axiom in degree `2`.
* Every refutation of the functional pigeonhole principle with `n` holes has degree at least
  `n / 2 + 1` (`Cslib.Logic.PL.Algebraic.le_of_pc_refutableInDegree_algFPHP`).

## Main results

* `Cslib.Logic.PL.SemanticPC.two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole`: the semantic
  degree lower bound.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Finset Cslib.BitString Cslib.Logic.PL.Algebraic Cslib.Logic.PL.PC

section Substitution

variable {m n ℓ d : ℕ} {R : Type*} [CommRing R]

/-- Two sums of variables of one pigeon multiply to the sum over the common holes, modulo the
functionality and Boolean axioms. -/
private theorem sum_X_mul_sum_X_sub_mem (i : Fin m) (s t : Finset (Fin n)) (hd : 2 ≤ d) :
    (∑ j ∈ s, X (i, j)) * (∑ j ∈ t, X (i, j)) - ∑ j ∈ s ∩ t, X (i, j) ∈
      derivable (algFPHP m n R) d := by
  have eq : (∑ j ∈ s, X (i, j)) * (∑ j ∈ t, X (i, j)) - ∑ j ∈ s ∩ t, X (i, j) =
      ∑ j ∈ s, ∑ j' ∈ t,
        (X (i, j) * X (i, j') - if j = j' then (X (i, j) : MvPolynomial _ R) else 0) := by
    simp only [sum_sub_distrib, sum_mul_sum, sum_ite_eq, sum_ite_mem]
  rw [eq]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun j' _ => ?_
  split_ifs with h
  · subst h
    have : (X (i, j) * X (i, j) - X (i, j) : MvPolynomial _ R) = boolAxiom (i, j) := by
      rw [boolAxiom, sq]
    rw [this]
    exact mem_derivable_of_mem (algPHP_sublist_algFPHP.subset (boolAxiom_mem_algPHP _))
      ((totalDegree_boolAxiom_le _).trans hd)
  · rw [sub_zero]
    exact mem_derivable_of_mem (algPHPFunctionalityAxiom_mem_algFPHP i h)
      ((totalDegree_X_mul_X_le _ _).trans hd)

/-- A product of factors, each equal to a sum of variables of the pigeon `i` over some holes up to
a multiple of the pigeon axiom, equals the sum over the set `S` of the holes common to all of them,
modulo the axioms of pigeon `i`. -/
private theorem prod_sub_sum_X_mem {κ : Type*} (i : Fin m) (T : Finset κ)
    (f : κ → MvPolynomial (Fin m × Fin n) R) (B : κ → Finset (Fin n)) (S : Finset (Fin n))
    (hS : ∀ j, j ∈ S ↔ ∀ t ∈ T, j ∈ B t)
    (hf : ∀ t, f t - ∑ j ∈ B t, X (i, j) = 0 ∨ f t - ∑ j ∈ B t, X (i, j) = algPHPPigeonPoly i)
    (hfd : ∀ t, (f t).totalDegree ≤ 1) (hd : #T + 1 ≤ d) (h2 : 2 ≤ d) :
    ∏ t ∈ T, f t - ∑ j ∈ S, X (i, j) ∈ derivable (algFPHP m n R) d := by
  have hpigeon : (algPHPPigeonPoly i : MvPolynomial (Fin m × Fin n) R) ∈
      derivable (algFPHP m n R) d :=
    mem_derivable_of_mem (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP i))
      ((totalDegree_algPHPPigeonPoly_le i).trans (by omega))
  have hsum (s : Finset (Fin n)) : (∑ j ∈ s, X (i, j) : MvPolynomial _ R).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => totalDegree_X_le _
  classical
  induction T using Finset.induction_on generalizing S with
  | empty =>
    obtain rfl : S = univ := eq_univ_of_forall fun j => (hS j).2 (by simp)
    simpa [algPHPPigeonPoly, sumEqOnePoly] using hpigeon
  | insert u T hu ih =>
    rw [card_insert_of_notMem hu] at hd
    set U : Finset (Fin n) := univ.filter fun j => ∀ t ∈ T, j ∈ B t with hU
    obtain rfl : S = B u ∩ U := by
      ext j
      simp [hS, hU]
    set E := ∑ j ∈ U, (X (i, j) : MvPolynomial _ R) with hE
    have eq : ∏ t ∈ insert u T, f t - ∑ j ∈ B u ∩ U, X (i, j) =
        f u * (∏ t ∈ T, f t - E) + (f u - ∑ j ∈ B u, X (i, j)) * E +
          ((∑ j ∈ B u, X (i, j)) * E - ∑ j ∈ B u ∩ U, X (i, j)) := by
      rw [prod_insert hu]
      ring
    rw [eq]
    refine add_mem (add_mem (mul_mem_derivable (ih U (by simp [hU]) (by omega)) ?_) ?_)
      (sum_X_mul_sum_X_sub_mem i _ _ h2)
    · have h1 : (∏ t ∈ T, f t).totalDegree ≤ #T :=
        (totalDegree_finsetProd_le fun t _ => hfd t).trans_eq (by simp)
      have h3 := (totalDegree_sub (∏ t ∈ T, f t) E).trans (max_le_max h1 (hsum _))
      have h4 := hfd u
      omega
    · rcases hf u with h | h <;> rw [h]
      · rw [zero_mul]
        exact zero_mem _
      · rw [mul_comm]
        refine mul_mem_derivable hpigeon ?_
        have h1 := totalDegree_algPHPPigeonPoly_le (n := n) (R := R) i
        have h3 : E.totalDegree ≤ 1 := hsum _
        omega

/-- The substitution of the proof: the bit `t` of the address of the pigeon `i` becomes the sum of
the variables of `i` over the holes whose bit `t` is set. -/
private noncomputable def addressBit (R : Type*) [CommRing R] (x : Fin m × Fin ℓ) :
    MvPolynomial (Fin m × Fin (2 ^ ℓ)) R :=
  ∑ j ∈ univ.filter (fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit x.2), X (x.1, j)

private theorem totalDegree_addressBit_le (x : Fin m × Fin ℓ) :
    (addressBit R x).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun _ _ => totalDegree_X_le _

/-- The factor of the substituted collision clause for the pigeon `i` and the bit `t`. -/
private noncomputable def addressFactor (R : Type*) [CommRing R] (i : Fin m) (a : Fin ℓ → Bool)
    (t : Fin ℓ) : MvPolynomial (Fin m × Fin (2 ^ ℓ)) R :=
  if a t then addressBit R (i, t) else 1 - addressBit R (i, t)

private theorem totalDegree_addressFactor_le (i : Fin m) (a : Fin ℓ → Bool) (t : Fin ℓ) :
    (addressFactor R i a t).totalDegree ≤ 1 := by
  unfold addressFactor
  split_ifs
  · exact totalDegree_addressBit_le _
  · exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_addressBit_le _))

/-- Modulo the axioms of the pigeon `i`, the product saying that its address is `a` is the variable
for the hole with the address `a`. -/
private theorem prod_addressFactor_sub_X_mem (i : Fin m) (a : Fin ℓ → Bool) (hd : ℓ + 1 ≤ d)
    (h2 : 2 ≤ d) :
    ∏ t, addressFactor R i a t - X (i, ⟨Nat.ofBits a, Nat.ofBits_lt_two_pow a⟩) ∈
      derivable (algFPHP m (2 ^ ℓ) R) d := by
  suffices ∏ t, addressFactor R i a t -
      ∑ j ∈ {(⟨Nat.ofBits a, Nat.ofBits_lt_two_pow a⟩ : Fin (2 ^ ℓ))}, X (i, j) ∈
        derivable (algFPHP m (2 ^ ℓ) R) d by rwa [sum_singleton] at this
  refine prod_sub_sum_X_mem i univ (addressFactor R i a)
    (fun t => univ.filter fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit t = a t) _ (fun j => ?_)
    (fun t => ?_) (totalDegree_addressFactor_le i a) (by simpa using hd) h2
  · simp only [mem_univ, mem_filter, true_and, forall_const, mem_singleton, Fin.ext_iff]
    refine ⟨fun h t => ?_, fun h => Nat.eq_of_testBit_eq fun t => ?_⟩
    · rw [h, Nat.testBit_ofBits_lt a t t.isLt]
    · rcases lt_or_ge t ℓ with ht | ht
      · rw [Nat.testBit_ofBits_lt a t ht]
        exact h ⟨t, ht⟩
      · rw [Nat.testBit_ofBits_ge a t ht]
        exact Nat.testBit_lt_two_pow (j.isLt.trans_le (Nat.pow_le_pow_right two_pos ht))
  · unfold addressFactor addressBit
    cases ht : a t
    · right
      rw [algPHPPigeonPoly, sumEqOnePoly,
        ← sum_filter_add_sum_filter_not univ fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit t]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true]
      ring
    · left
      simp

/-- Every substituted collision clause is derivable from the functional pigeonhole principle in
degree `2 ℓ + 1`. -/
private theorem aeval_addressBit_bitHoleClause_mem {i i' : Fin m} (h : i ≠ i') (a : Fin ℓ → Bool)
    (hd : 2 * ℓ + 1 ≤ d) (h2 : 2 ≤ d) :
    aeval (addressBit R) ((CNF.bitHoleClause i i' a).toBoolPoly R) ∈
      derivable (algFPHP m (2 ^ ℓ) R) d := by
  have hprod (c : Clause (Fin m × Fin ℓ)) :
      c.toBoolPoly R = (c.map fun l => 1 - l.truthPoly R).prod := by
    induction c with
    | nil => simp
    | cons l c ih => simp [ih]
  have hside (p : Fin m) : (((List.finRange ℓ).map fun t => ((p, t), !a t)).map
      fun l => aeval (addressBit R) (1 - Literal.truthPoly R l)).prod =
        ∏ t, addressFactor R p a t := by
    rw [List.map_map, Fin.prod_univ_def]
    refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
    cases ht : a t <;> simp [Literal.truthPoly, addressFactor, ht]
  have heq : aeval (addressBit R) ((CNF.bitHoleClause i i' a).toBoolPoly R) =
      (∏ t, addressFactor R i a t) * ∏ t, addressFactor R i' a t := by
    rw [hprod, map_list_prod, List.map_map, CNF.bitHoleClause, List.map_append, List.prod_append]
    exact congrArg₂ (· * ·) (hside i) (hside i')
  set j : Fin (2 ^ ℓ) := ⟨Nat.ofBits a, Nat.ofBits_lt_two_pow a⟩
  have eq : (∏ t, addressFactor R i a t) * ∏ t, addressFactor R i' a t =
      (∏ t, addressFactor R i' a t) * (∏ t, addressFactor R i a t - X (i, j)) +
        X (i, j) * (∏ t, addressFactor R i' a t - X (i', j)) + X (i, j) * X (i', j) := by
    ring
  have hP (p : Fin m) : (∏ t, addressFactor R p a t).totalDegree ≤ ℓ :=
    (totalDegree_finsetProd_le fun t _ => totalDegree_addressFactor_le p a t).trans_eq (by simp)
  have hPX (p : Fin m) : (∏ t, addressFactor R p a t - X (p, j)).totalDegree ≤ max ℓ 1 :=
    (totalDegree_sub _ _).trans (max_le_max (hP p) (totalDegree_X_le _))
  have hX (v : Fin m × Fin (2 ^ ℓ)) : (X v : MvPolynomial _ R).totalDegree ≤ 1 := totalDegree_X_le _
  rw [heq, eq]
  refine add_mem (add_mem
    (mul_mem_derivable (prod_addressFactor_sub_X_mem i a (by omega) h2) ?_)
    (mul_mem_derivable (prod_addressFactor_sub_X_mem i' a (by omega) h2) ?_))
    (mem_derivable_of_mem (algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP h j))
      ((totalDegree_X_mul_X_le _ _).trans h2))
  · have h1 := hPX i
    have h3 := hP i'
    omega
  · have h1 := hPX i'
    have h3 := hX (i, j)
    omega

/-- A polynomial calculus refutation of the bit pigeonhole formula with the Boolean axioms, of a
degree at least `2 ℓ + 1` and at least `2`, gives a refutation of the functional pigeonhole
principle with `2 ^ ℓ` holes of the same degree. -/
private theorem refutableInDegree_algFPHP_of_bitPigeonhole [Nontrivial R]
    (h : PC.RefutableInDegree
      ((CNF.bitPigeonhole m ℓ).toBoolPolys R ++ boolAxioms (Fin m × Fin ℓ) R) d)
    (hd : 2 * ℓ + 1 ≤ d) (h2 : 2 ≤ d) : PC.RefutableInDegree (algFPHP m (2 ^ ℓ) R) d := by
  refine h.aeval_of_totalDegree_le_one totalDegree_addressBit_le fun f hf _ => ?_
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    obtain ⟨i, i', a, hlt, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
    exact aeval_addressBit_bitHoleClause_mem hlt.ne a hd h2
  · obtain ⟨x, rfl⟩ := mem_boolAxioms.1 hf
    have : aeval (addressBit R) (boolAxiom x : MvPolynomial _ R) =
        addressBit R x * addressBit R x - addressBit R x := by
      rw [boolAxiom, map_sub, map_pow, aeval_X, sq]
    rw [this]
    have := sum_X_mul_sum_X_sub_mem (R := R) x.1
      (univ.filter fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit x.2)
      (univ.filter fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit x.2) h2
    rwa [inter_self] at this

end Substitution

namespace SemanticPC

/-- **The semantic degree of the bit pigeonhole principle** (Theorem 3.7 of
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026]). Let `ℓ ≥ 5` and `n = 2 ^ ℓ`, and let `m` be
arbitrary. A semantic polynomial calculus refutation over `ZMod 2`, of degree at most `d`, of the
clause polynomials of the bit pigeonhole formula has `n < 6 d`: there is none of degree at most
`n / 6`. -/
theorem two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole {m ℓ d : ℕ} (hℓ : 5 ≤ ℓ)
    (h : RefutableInDegree (evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ''
      {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}) d) :
    2 ^ ℓ < 6 * d := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have hexp (j : ℕ) (hj : 4 ≤ j) : 2 * j + 3 ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j _ ih => rw [pow_succ]; omega
  have hk := hexp k (by omega)
  have : Nontrivial (ZMod 2) := ⟨0, 1, by decide⟩
  -- a formal refutation of degree `max (3 d) (2 k + 2) + 1`
  have hpc := h.pc_refutableInDegree (e := max (3 * d) (2 * (k + 1))) (le_max_left _ _)
    fun g hg => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
      obtain ⟨i, i', a, -, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
      refine (Clause.totalDegree_toBoolPoly_le _).trans ?_
      rw [CNF.length_bitHoleClause]
      omega
  have := le_of_pc_refutableInDegree_algFPHP Nat.one_le_two_pow
    (refutableInDegree_algFPHP_of_bitPigeonhole hpc (by omega) (by omega))
  -- `2 ^ k` is not a multiple of three
  have h3 : ¬ 3 ∣ 2 ^ k := fun h => by
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  rw [pow_succ] at this ⊢
  have h4 : 3 * d ≠ 2 ^ k := fun h => h3 ⟨d, h.symm⟩
  omega

end SemanticPC

end Cslib.Logic.PL
