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
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Degree
import CslibFrontier.Tactic.TotalDegree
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

`two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole` keeps `ℓ ≥ 5`, the hypothesis of
registered Theorem 3.7. The argument below gives `2 ^ ℓ < 6 * d` for every `ℓ ≥ 1`. At `ℓ = 0`
the conclusion is false for `m ≥ 2`: the formula contains the empty clause and has a refutation
of degree `0`.

## Proof

A semantic refutation of degree `d` puts the constant `1` in the cube calculus in degree `3 d`
(`Cslib.Logic.PL.SemanticPC.RefutableInDegree.one_mem_cubeDerivable`). That derivation forces
`2 ^ ℓ ≤ 6 d`
(`Cslib.Logic.PL.SemanticPC.two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole`), and the
inequality is strict because `3` does not divide a power of two. Each collision clause is the
indicator of one address on `2 ℓ` coordinates, so a derivation of `1` in degree `e` already has
`2 ℓ ≤ e`. The bound then substitutes into the functional pigeonhole principle. The report
measures the *pigeon degree* of this refutation and translates it line by line (its Appendix A).
Here the translation is a substitution in the formal system: the bit `t` of the address of pigeon
`i` becomes the sum of the variables `x (i, j)` over the holes `j` whose bit `t` is set.

* The substituted polynomials have degree one, so they do not raise the degree of a refutation
  (`Cslib.Logic.PL.PC.RefutableInDegree.aeval_of_totalDegree_le_one`).
* Modulo the axioms of pigeon `i`, the product expressing that the address of `i` is `a` equals
  `x (i, a)`. So each substituted collision clause is derivable from the functional pigeonhole
  principle `Cslib.Logic.PL.Algebraic.algFPHP` in degree `2 ℓ + 1`, and so is each substituted
  Boolean axiom in degree `2`.
* Every refutation of the functional pigeonhole principle with `n` holes has degree at least
  `n / 2 + 1` (`Cslib.Logic.PL.Algebraic.le_of_pc_refutableInDegree_algFPHP`).

## Main results

* `Cslib.Logic.PL.SemanticPC.two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole`: if the
  constant `1` is cube-derivable from the bit pigeonhole clause polynomials in degree `e` and
  `1 ≤ ℓ`, then `2 ^ ℓ ≤ 2 e`.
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
    exact mem_derivable_of_mem (algPHPFunctionalityAxiom_mem_algFPHP i h) (by total_degree)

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
    · have h3 : (∏ t ∈ T, f t - E).totalDegree ≤ max #T 1 := by total_degree
      have h4 := hfd u
      omega
    · rcases hf u with h | h <;> rw [h]
      · rw [zero_mul]
        exact zero_mem _
      · rw [mul_comm]
        refine mul_mem_derivable hpigeon ?_
        have h1 := totalDegree_algPHPPigeonPoly_le (n := n) (R := R) i
        have h3 : E.totalDegree ≤ 1 := by total_degree
        omega

/-- The substitution of the proof: the bit `t` of the address of the pigeon `i` becomes the sum of
the variables of `i` over the holes whose bit `t` is set. -/
private noncomputable def addressBit (R : Type*) [CommRing R] (x : Fin m × Fin ℓ) :
    MvPolynomial (Fin m × Fin (2 ^ ℓ)) R :=
  ∑ j ∈ univ.filter (fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit x.2), X (x.1, j)

private theorem totalDegree_addressBit_le (x : Fin m × Fin ℓ) :
    (addressBit R x).totalDegree ≤ 1 := by
  total_degree [addressBit]

/-- The factor of the substituted collision clause for the pigeon `i` and the bit `t`. -/
private noncomputable def addressFactor (R : Type*) [CommRing R] (i : Fin m) (a : Fin ℓ → Bool)
    (t : Fin ℓ) : MvPolynomial (Fin m × Fin (2 ^ ℓ)) R :=
  if a t then addressBit R (i, t) else 1 - addressBit R (i, t)

private theorem totalDegree_addressFactor_le (i : Fin m) (a : Fin ℓ → Bool) (t : Fin ℓ) :
    (addressFactor R i a t).totalDegree ≤ 1 := by
  total_degree [addressFactor, addressBit]

/-- Modulo the axioms of the pigeon `i`, the product saying that its address is `a` is the variable
for the hole with the address `a`. -/
private theorem prod_addressFactor_sub_X_mem (i : Fin m) (a : Fin ℓ → Bool) (hd : ℓ + 1 ≤ d)
    (h2 : 2 ≤ d) :
    ∏ t, addressFactor R i a t - X (i, equivFin ℓ a) ∈
      derivable (algFPHP m (2 ^ ℓ) R) d := by
  suffices ∏ t, addressFactor R i a t - ∑ j ∈ {equivFin ℓ a}, X (i, j) ∈
      derivable (algFPHP m (2 ^ ℓ) R) d by rwa [sum_singleton] at this
  refine prod_sub_sum_X_mem i univ (addressFactor R i a)
    (fun t => univ.filter fun j : Fin (2 ^ ℓ) => (j : ℕ).testBit t = a t) _ (fun j => ?_)
    (fun t => ?_) (totalDegree_addressFactor_le i a) (by simpa using hd) h2
  · simp only [mem_univ, mem_filter, true_and, forall_const, mem_singleton]
    rw [← (equivFin ℓ).symm.injective.eq_iff, Equiv.symm_apply_apply, funext_iff]
    simp only [equivFin_symm_apply]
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
    simp only [Clause.toBoolPoly, Clause.toPoly, map_list_prod, List.map_map, Function.comp_def,
      aeval_X, Literal.truthPoly_negate]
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
  set j : Fin (2 ^ ℓ) := equivFin ℓ a
  have eq : (∏ t, addressFactor R i a t) * ∏ t, addressFactor R i' a t =
      (∏ t, addressFactor R i' a t) * (∏ t, addressFactor R i a t - X (i, j)) +
        X (i, j) * (∏ t, addressFactor R i' a t - X (i', j)) + X (i, j) * X (i', j) := by
    ring
  have hP (p : Fin m) : (∏ t, addressFactor R p a t).totalDegree ≤ ℓ := by
    total_degree [totalDegree_addressFactor_le]
  have hPX (p : Fin m) : (∏ t, addressFactor R p a t - X (p, j)).totalDegree ≤ max ℓ 1 := by
    total_degree
  rw [heq, eq]
  refine add_mem (add_mem
    (mul_mem_derivable (prod_addressFactor_sub_X_mem i a (by omega) h2) ?_)
    (mul_mem_derivable (prod_addressFactor_sub_X_mem i' a (by omega) h2) ?_))
    (mem_derivable_of_mem (algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP h j))
      (by total_degree))
  · have h1 := hPX i
    have h3 := hP i'
    omega
  · have h1 := hPX i'
    have h3 : (X (i, j) : MvPolynomial _ R).totalDegree ≤ 1 := by total_degree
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

private theorem xor_not_eq (a x : Bool) : (!a ^^ x) = a ↔ x = true := by
  cases a <;> cases x <;> decide

/-- A collision clause on `2 ℓ` coordinates is not a function of degree less than `2 ℓ`. -/
private theorem not_mem_lowDegree_bitHoleClause {m ℓ e : ℕ} {i i' : Fin m} (hlt : e < 2 * ℓ)
    (hii : i < i') (a : Fin ℓ → Bool) :
    evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) ∉
      lowDegree (ZMod 2) (Fin m × Fin ℓ) e := by
  classical
  intro hd
  let left : Finset (Fin m × Fin ℓ) := (univ : Finset (Fin ℓ)).image (Prod.mk i)
  let right : Finset (Fin m × Fin ℓ) := (univ : Finset (Fin ℓ)).image (Prod.mk i')
  let S := left ∪ right
  have hinj (p : Fin m) : Function.Injective (Prod.mk p : Fin ℓ → _) :=
    fun _ _ h => congrArg Prod.snd h
  have hdis : Disjoint left right := disjoint_left.2 fun v hv hv' => by
    obtain ⟨_, -, rfl⟩ := mem_image.1 hv
    obtain ⟨_, -, ht⟩ := mem_image.1 hv'
    exact hii.ne (congrArg Prod.fst ht).symm
  have hc (p : Fin m) : #((univ : Finset (Fin ℓ)).image (Prod.mk p)) = ℓ := by
    rw [card_image_of_injective _ (hinj p), card_univ, Fintype.card_fin]
  have hcard : #S = 2 * ℓ := by rw [card_union_of_disjoint hdis, hc i, hc i']; omega
  let f := evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
  let φ : (Fin m × Fin ℓ → Bool) → Fin m × Fin ℓ → Bool := fun x v => xor (!a v.2) (x v)
  have hφ (v) : (fun y => bitVal (ZMod 2) (φ y v)) ∈ lowDegree (ZMod 2) _ 1 := by
    cases ha : a v.2
    · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree v) using 1
      funext y; simp [φ, ha, bitVal_not]
    · convert bitVal_mem_lowDegree v using 1
      funext y; simp [φ, ha]
  have hcomp := comp_mem_lowDegree hφ hd
  have heq : (fun y => f (φ y)) = monomial (ZMod 2) S := by
    funext x
    unfold f
    rw [monomial_apply, evalCubeHom_apply, Clause.eval_toBoolPoly]
    by_cases hall : ∀ v ∈ S, x v = true
    · have heval : ¬ (CNF.bitHoleClause i i' a).eval (φ x) = true := by
        rw [CNF.eval_bitHoleClause]
        push Not
        exact ⟨funext fun t => (xor_not_eq _ _).2
            (hall _ (mem_union_left _ (mem_image.2 ⟨t, mem_univ _, rfl⟩))),
          funext fun t => (xor_not_eq _ _).2
            (hall _ (mem_union_right _ (mem_image.2 ⟨t, mem_univ _, rfl⟩)))⟩
      rw [Bool.eq_false_of_not_eq_true heval, ite_eq_right (by simp : ¬ false = true),
        ite_eq_left hall]
    · have heval : (CNF.bitHoleClause i i' a).eval (φ x) = true := by
        rw [CNF.eval_bitHoleClause]
        push Not at hall
        obtain ⟨v, hv, hvx⟩ := hall
        rcases mem_union.1 hv with hL | hR
        · obtain ⟨t, -, rfl⟩ := mem_image.1 hL
          exact Or.inl fun heq => hvx ((xor_not_eq (a t) (x (i, t))).1 (congrFun heq t))
        · obtain ⟨t, -, rfl⟩ := mem_image.1 hR
          exact Or.inr fun heq => hvx ((xor_not_eq (a t) (x (i', t))).1 (congrFun heq t))
      rw [heval, ite_eq_left rfl, ite_eq_right hall]
  rw [heq] at hcomp
  have : Nontrivial (ZMod 2) := ⟨0, 1, by decide⟩
  have hone : subsetMobius (fun T => monomial (ZMod 2) S fun v => decide (v ∈ T)) S = 1 :=
    (subsetMobius_monomial (R := ZMod 2) S S).trans (ite_eq_left rfl)
  exact one_ne_zero (hone.symm.trans (subsetMobius_eq_zero_of_mem_lowDegree hcomp (by omega)))

private theorem two_mul_le_of_one_mem_cubeDerivable_bitPigeonhole {m ℓ e : ℕ}
    (h : (1 : (Fin m × Fin ℓ → Bool) → ZMod 2) ∈ PC.cubeDerivable
      (evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ''
        {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}) e) : 2 * ℓ ≤ e := by
  by_contra hlt
  have : Nontrivial (ZMod 2) := ⟨0, 1, by decide⟩
  have hsub : PC.cubeDerivable (evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ''
      {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}) e ≤ ⊥ :=
    PC.cubeDerivable_le (fun f hf hd => by
      obtain ⟨g, hg, rfl⟩ := hf
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
      obtain ⟨i, i', a, hii, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
      exact absurd hd (not_mem_lowDegree_bitHoleClause (Nat.lt_of_not_ge hlt) hii a))
    (fun _ p hp _ => by
      simp only [Submodule.mem_bot] at hp ⊢
      simp [hp])
  have hzero : (1 : (Fin m × Fin ℓ → Bool) → ZMod 2) = 0 := by
    simpa [Submodule.mem_bot] using hsub h
  exact one_ne_zero hzero

/-- The constant `1`, derivable on the cube from the bit pigeonhole clause polynomials, forces
`2 ^ ℓ ≤ 2 e` whenever `1 ≤ ℓ`. A derivation in degree below `2 ℓ` is impossible: each clause is
the indicator of one address on `2 ℓ` coordinates. -/
theorem two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole {m ℓ e : ℕ} (hℓ : 1 ≤ ℓ)
    (h : (1 : (Fin m × Fin ℓ → Bool) → ZMod 2) ∈ PC.cubeDerivable
      (evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ''
        {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}) e) :
    2 ^ ℓ ≤ 2 * e := by
  have : Nontrivial (ZMod 2) := ⟨0, 1, by decide⟩
  have he := two_mul_le_of_one_mem_cubeDerivable_bitPigeonhole h
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have hG : ∀ g ∈ (CNF.bitPigeonhole m (k + 1)).toBoolPolys (ZMod 2), g.totalDegree ≤ e + 1 := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
    obtain ⟨_, _, _, -, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
    total_degree [Clause.totalDegree_toBoolPoly_le, CNF.length_bitHoleClause]
  have hdeg := le_of_pc_refutableInDegree_algFPHP (n := 2 ^ (k + 1)) Nat.one_le_two_pow
    (refutableInDegree_algFPHP_of_bitPigeonhole
      (PC.RefutableInDegree.of_one_mem_cubeDerivable hG h) (by omega) (by omega))
  have hhalf : 2 ^ k ≤ e := by
    rw [pow_succ] at hdeg
    have hdiv : (2 ^ k * 2 + 1) / 2 = 2 ^ k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 2),
        Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_add]
    rw [hdiv] at hdeg
    omega
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 hhalf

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
  have hbound := two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole (by omega)
    h.one_mem_cubeDerivable
  have h3 : ¬ 3 ∣ 2 ^ k := fun hdv => by
    have := Nat.prime_three.dvd_of_dvd_pow hdv
    omega
  rw [pow_succ, mul_comm] at hbound ⊢
  have h4 : 3 * d ≠ 2 ^ k := fun h => h3 ⟨d, h.symm⟩
  omega

end SemanticPC

end Cslib.Logic.PL
