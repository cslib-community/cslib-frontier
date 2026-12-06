/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Combination
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Tseitin
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Nullstellensatz
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic-2 Tseitin size upper bounds and PCR vs. Resolution separation

Over any commutative ring `R` of characteristic `2` (`[CharP R 2]`), the Boolean clause polynomials
of an odd-charged Tseitin formula sum identically to `1`
(`Cslib.Logic.PL.CNF.sum_tseitin_toBoolPoly_eq_one`). Counting monomials yields:

1. **Linear-size Nullstellensatz refutations (`char = 2`)**: simultaneous monomial size
   `≤ 2 ^ (2 * k) * |V|` and degree `≤ k` without Boolean axioms
   (`Cslib.Logic.PL.CNF.exists_ns_refutation_tseitinFormula_of_charP_two`), lifting directly to
   `NS.RefutableInSize` with Boolean axioms
   (`Cslib.Logic.PL.CNF.ns_refutableInSize_tseitinFormula_of_charP_two`).
2. **Quadratic-size `PCR` refutations (`char = 2`)**: translating each clause's Boolean polynomial
   under `rename (·, true)` into an `NS` combination of its twin-variable `PCR` polynomial and
   `PCR.complementAxiom`s yields a `PCR` refutation of monomial size `O(|V|²)` over every nontrivial
   `[CharP R 2]` ring (`Cslib.Logic.PL.CNF.pcr_refutableInSize_tseitinFormula_of_charP_two`).
3. **Unconditional exponential separation of `PCR(char = 2)` from `Resolution`**: combining the
   characteristic-2 `PCR` upper bound with the exponential Resolution lower bound on constant-degree
   Tseitin expanders (`Cslib.Logic.PL.Tseitin.exp_div_le_of_refutableInSize`) shows that no
   polynomial simulates `PCR(char = 2)` inside `Resolution`
   (`Cslib.Logic.PL.CNF.exists_tseitin_pcr_charTwo_vs_resolution_separation`), complementing
   `Cslib.Logic.PL.CNF.RefutableInSize.pcr_refutableInSize` (`PCR` polynomially simulates
   `Resolution`).

## Main results

* `Cslib.Logic.PL.CNF.exists_ns_rename_toBoolPoly_of_nodup`: translates a `Nodup` clause's
  positive-variable Boolean polynomial into a bounded-size/degree `NS` combination of `PCR`
  polynomials and complement axioms.
* `Cslib.Logic.PL.CNF.exists_ns_refutation_tseitinFormula_of_charP_two`: linear-size,
  bounded-degree `NS` refutation of odd-charged Tseitin formulas in characteristic `2` (without
  Boolean axioms).
* `Cslib.Logic.PL.CNF.ns_refutableInSize_tseitinFormula_of_charP_two`: linear `NS` refutation size
  in characteristic `2` (with Boolean axioms).
* `Cslib.Logic.PL.CNF.pcr_refutableInSize_tseitinFormula_of_charP_two`: quadratic `PCR` refutation
  size in characteristic `2`.
* `Cslib.Logic.PL.CNF.exists_tseitin_pcr_charTwo_vs_resolution_separation`: unconditional
  polynomial-vs-superpolynomial proof-size separation of `PCR(char = 2)` from `Resolution`.

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space complexity in propositional
  calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow — resolution made
  simple*][BenSassonWigderson2001]
-/

namespace Cslib.Logic.PL.CNF

universe u

open Finset MvPolynomial Cslib.Logic.PL.Algebraic

private theorem sum_fin_append_left {α M : Type*} [AddCommMonoid M] (F G : List α)
    (g : Fin (F ++ G).length → M)
    (hzero : ∀ j : Fin G.length,
      g (Fin.cast List.length_append.symm (Fin.natAdd F.length j)) = 0) :
    ∑ i : Fin (F ++ G).length, g i =
      ∑ j : Fin F.length, g (Fin.cast List.length_append.symm (Fin.castAdd G.length j)) := by
  rw [← Equiv.sum_comp (finCongr List.length_append.symm), Fin.sum_univ_add]
  simp only [finCongr_apply, Finset.sum_eq_zero fun j _ => hzero j, add_zero]

private theorem sum_fin_append_right {α M : Type*} [AddCommMonoid M] (F G : List α)
    (g : Fin (F ++ G).length → M)
    (hzero : ∀ j : Fin F.length,
      g (Fin.cast List.length_append.symm (Fin.castAdd G.length j)) = 0) :
    ∑ i : Fin (F ++ G).length, g i =
      ∑ j : Fin G.length, g (Fin.cast List.length_append.symm (Fin.natAdd F.length j)) := by
  rw [← Equiv.sum_comp (finCongr List.length_append.symm), Fin.sum_univ_add]
  simp only [finCongr_apply, Finset.sum_eq_zero fun j _ => hzero j, zero_add]

private theorem card_support_one_sub_X_le {σ R : Type*} [CommRing R] (v : σ) :
    (1 - X v : MvPolynomial σ R).support.card ≤ 2 := by
  classical
  have h1 : (1 : MvPolynomial σ R).support.card ≤ 1 :=
    (Finset.card_le_card support_monomial_subset).trans_eq (Finset.card_singleton _)
  have h2 : (-X v : MvPolynomial σ R).support.card ≤ 1 := by
    rw [MvPolynomial.support_neg, X]
    exact (Finset.card_le_card support_monomial_subset).trans_eq (Finset.card_singleton _)
  rw [sub_eq_add_neg]
  exact (Finset.card_le_card MvPolynomial.support_add).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))

private theorem card_support_toBoolPoly_le {V R : Type*} [CommRing R] (c : Clause V) :
    (c.toBoolPoly R).support.card ≤ 2 ^ c.length := by
  classical
  induction c with
  | nil =>
    rw [Clause.toBoolPoly_nil, List.length_nil, pow_zero]
    exact (Finset.card_le_card support_monomial_subset).trans_eq (Finset.card_singleton _)
  | cons l c ih =>
    rw [Clause.toBoolPoly_cons, List.length_cons, pow_succ']
    have hl : (1 - l.truthPoly R).support.card ≤ 2 := by
      obtain ⟨v, b⟩ := l
      cases b
      · have heq : (1 - Literal.truthPoly R (v, false) : MvPolynomial V R) = X v := by
          simp only [Literal.truthPoly, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
        rw [heq, X]
        exact ((Finset.card_le_card support_monomial_subset).trans_eq
          (Finset.card_singleton _)).trans (by omega)
      · have heq : (1 - Literal.truthPoly R (v, true) : MvPolynomial V R) = 1 - X v := by
          simp only [Literal.truthPoly, ↓reduceIte]
        rw [heq]
        exact card_support_one_sub_X_le v
    exact (card_support_mul_le _ _).trans (Nat.mul_le_mul hl ih)

/-- In characteristic `2`, a Tseitin formula with odd total charge and maximum vertex incidence `k`
has a simultaneous `NS` refutation of linear monomial size `≤ 2 ^ (2 * k) * |V|` and degree `≤ k`
(without Boolean axioms). -/
public theorem exists_ns_refutation_tseitinFormula_of_charP_two {V E R : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R] [CharP R 2]
    {ends : E → Sym2 V} {χ : V → Bool} {k : ℕ}
    (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k) (h : parityOn univ χ = true) :
    ∃ P, NS.IsProof ((tseitinFormula ends χ).toBoolPolys R) P 1 ∧
      NS.size ((tseitinFormula ends χ).toBoolPolys R) P ≤ 2 ^ (2 * k) * Fintype.card V ∧
      NS.degree ((tseitinFormula ends χ).toBoolPolys R) P ≤ k := by
  let s : Finset (Σ _ : V, Finset E) := univ.sigma fun v =>
    {A ∈ (Multigraph.incidence ends v).powerset |
      parityOn (Multigraph.incidence ends v) (fun i => decide (i ∈ A)) ≠ χ v}
  let f : (Σ _ : V, Finset E) → MvPolynomial E R := fun p =>
    (Clause.exclude (Multigraph.incidence ends p.1) fun i => decide (i ∈ p.2)).toBoolPoly R
  have hf : ∀ p ∈ s, f p ∈ (tseitinFormula ends χ).toBoolPolys R := fun p hp =>
    List.mem_map.2 ⟨_, mem_tseitinFormula.2
      ⟨p.1, List.mem_map.2 ⟨p.2, mem_toList.2 (mem_sigma.1 hp).2, rfl⟩⟩, rfl⟩
  have hd : ∀ p ∈ s, (f p).totalDegree ≤ k := fun p _ =>
    (Clause.totalDegree_toBoolPoly_le _).trans ((Clause.length_exclude _ _).trans_le (hk p.1))
  obtain ⟨P, hP, hsize, hdeg⟩ := NS.exists_isProof_of_unit_sum s f hf hd
  refine ⟨P, hP.trans (sum_tseitin_toBoolPoly_eq_one h), ?_, hdeg⟩
  have hbound : ∑ i : Fin ((tseitinFormula ends χ).toBoolPolys R).length,
      (((tseitinFormula ends χ).toBoolPolys R).get i).support.card ≤
      ((tseitinFormula ends χ).toBoolPolys R).length * 2 ^ k := by
    calc ∑ i : Fin ((tseitinFormula ends χ).toBoolPolys R).length,
          (((tseitinFormula ends χ).toBoolPolys R).get i).support.card
        ≤ ∑ _ : Fin ((tseitinFormula ends χ).toBoolPolys R).length, 2 ^ k := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨c, hc, heq⟩ := List.mem_map.1 (List.get_mem _ i)
          rw [← heq]
          exact (card_support_toBoolPoly_le c).trans
            (Nat.pow_le_pow_right two_pos (length_le_of_mem_tseitinFormula hk hc))
      _ = ((tseitinFormula ends χ).toBoolPolys R).length * 2 ^ k := by simp
  have hlen : ((tseitinFormula ends χ).toBoolPolys R).length ≤ Fintype.card V * 2 ^ k := by
    simpa [CNF.toBoolPolys] using length_tseitinFormula_le (χ := χ) hk
  calc NS.size ((tseitinFormula ends χ).toBoolPolys R) P
      ≤ ((tseitinFormula ends χ).toBoolPolys R).length * 2 ^ k := hsize.trans hbound
    _ ≤ (Fintype.card V * 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right _ hlen
    _ = 2 ^ (2 * k) * Fintype.card V := by
        rw [two_mul, pow_add]
        ring

/-- In characteristic `2`, a Tseitin formula with odd total charge and maximum vertex incidence `k`
has an `NS` refutation of linear monomial size `≤ 2 ^ (2 * k) * |V|`. -/
public theorem ns_refutableInSize_tseitinFormula_of_charP_two {V E R : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R] [CharP R 2]
    {ends : E → Sym2 V} {χ : V → Bool} {k : ℕ}
    (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k) (h : parityOn univ χ = true) :
    NS.RefutableInSize ((tseitinFormula ends χ).toBoolPolys R ++ boolAxioms E R)
      (2 ^ (2 * k) * Fintype.card V) := by
  obtain ⟨P, hP, hs, -⟩ := exists_ns_refutation_tseitinFormula_of_charP_two (R := R) hk h
  let F := (tseitinFormula ends χ).toBoolPolys R
  let G := boolAxioms E R
  let Q : Fin (F ++ G).length → MvPolynomial E R := fun i =>
    if hi : i.val < F.length then P ⟨i.val, hi⟩ else 0
  have hQ_left (j : Fin F.length) :
      Q (Fin.cast List.length_append.symm (Fin.castAdd G.length j)) = P j := by
    simp only [Q, Fin.val_cast, Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta]
  have hQ_right (j : Fin G.length) :
      Q (Fin.cast List.length_append.symm (Fin.natAdd F.length j)) = 0 := by
    simp only [Q, Fin.val_cast, Fin.val_natAdd, show ¬(F.length + j.val < F.length) by omega,
      ↓reduceDIte]
  have hget_left (j : Fin F.length) :
      (F ++ G).get (Fin.cast List.length_append.symm (Fin.castAdd G.length j)) = F.get j := by
    simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_castAdd, List.getElem_append_left j.isLt]
  refine ⟨Q, ?_, ?_⟩
  · change ∑ i : Fin (F ++ G).length, (F ++ G).get i * Q i = 1
    rw [sum_fin_append_left F G _ fun j => by rw [hQ_right, mul_zero]]
    exact (Finset.sum_congr rfl fun j _ => by rw [hget_left, hQ_left]).trans hP
  · change ∑ i : Fin (F ++ G).length, ((F ++ G).get i).support.card * (Q i).support.card ≤ _
    rw [sum_fin_append_left F G _ fun j => by rw [hQ_right, support_zero, card_empty, mul_zero]]
    exact (Finset.sum_congr rfl fun j _ => by rw [hget_left, hQ_left]).le.trans hs

private theorem sum_pcr_tail {V R M : Type*} [DecidableEq V] [Fintype V] [CommRing R]
    [AddCommMonoid M] (φ : CNF V) (Q : Fin (PCR.axioms V R).length → MvPolynomial (Literal V) R)
    (f : MvPolynomial (Literal V) R → MvPolynomial (Literal V) R → M) (hf0 : ∀ a, f a 0 = 0) :
    ∑ i : Fin (φ.toPCRPolys R).length,
      f ((φ.toPCRPolys R).get i)
        (if hi : φ.length ≤ i.val then
          Q ⟨i.val - φ.length, by have := i.isLt; simp [CNF.toPCRPolys] at this; omega⟩
        else 0) =
    ∑ j : Fin (PCR.axioms V R).length, f ((PCR.axioms V R).get j) (Q j) := by
  dsimp only [CNF.toPCRPolys]
  let F := φ.map (fun d => d.toPCRPoly R)
  have hF : F.length = φ.length := List.length_map _
  change ∑ i : Fin (F ++ PCR.axioms V R).length, _ = _
  rw [sum_fin_append_right F (PCR.axioms V R) _ fun j => by
    have hlt : ¬ φ.length ≤ j.val := by have := j.isLt; omega
    simp only [Fin.val_cast, Fin.val_castAdd, hlt, ↓reduceDIte, hf0]]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hge : φ.length ≤ F.length + j.val := by omega
  congr 1
  · simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_natAdd, F,
      List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · simp only [Fin.val_cast, Fin.val_natAdd, hge, ↓reduceDIte]
    exact congrArg Q (Fin.ext (by dsimp only; omega))

private theorem exists_ns_rename_cons_neg {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R]
    (v : V) {d : Clause V} (hl : (v, false) ∉ d)
    {Q : Fin (PCR.axioms V R).length → MvPolynomial (Literal V) R}
    (heq : rename (fun u : V => (u, true)) (d.toBoolPoly R) =
      d.toPCRPoly R + ∑ i, (PCR.axioms V R).get i * Q i)
    (hQs : NS.size (PCR.axioms V R) Q ≤ 3 * d.length * 2 ^ d.length)
    (hQd : NS.degree (PCR.axioms V R) Q ≤ d.length) :
    ∃ Q',
      rename (fun u : V => (u, true)) (Clause.toBoolPoly R ((v, false) :: d)) =
        Clause.toPCRPoly ((v, false) :: d) R + ∑ i, (PCR.axioms V R).get i * Q' i ∧
      NS.size (PCR.axioms V R) Q' ≤ 3 * ((v, false) :: d).length * 2 ^ ((v, false) :: d).length ∧
      NS.degree (PCR.axioms V R) Q' ≤ ((v, false) :: d).length := by
  have hQd' := NS.degree_le_iff.1 hQd
  rw [Clause.toBoolPoly_cons, map_mul, Clause.toPCRPoly_cons_of_not_mem hl, List.length_cons]
  have hl_eq : rename (fun u : V => (u, true)) (1 - Literal.truthPoly R (v, false)) =
      X (v, true) := by simp [Literal.truthPoly]
  rw [hl_eq, heq, mul_add, Finset.mul_sum]
  refine ⟨fun i => X (v, true) * Q i, ?_, ?_, ?_⟩
  · simp only [Std.Sat.Literal.negate, Bool.not_false]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hsz : NS.size (PCR.axioms V R) (fun i => X (v, true) * Q i) ≤
        NS.size (PCR.axioms V R) Q := by
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
      rw [X]
      exact card_support_monomial_mul_le _ _ _
    calc NS.size (PCR.axioms V R) (fun i => X (v, true) * Q i)
        ≤ 3 * d.length * 2 ^ d.length := hsz.trans hQs
      _ ≤ 3 * (d.length + 1) * 2 ^ (d.length + 1) := by
          rw [pow_succ]
          nlinarith [Nat.one_le_pow d.length 2 two_pos]
  · refine NS.degree_le_iff.2 fun i hi => ?_
    have hQi : Q i ≠ 0 := fun h => hi (by simp [h])
    have hX : (X (v, true) : MvPolynomial (Literal V) R).totalDegree ≤ 1 :=
      (totalDegree_monomial_le _ _).trans (by simp)
    have hm := totalDegree_mul (X (v, true)) (Q i)
    have := hQd' i hQi
    omega

private theorem ns_size_cons_pos_le {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R]
    (v : V) (d : Clause V) (Q : Fin (PCR.axioms V R).length → MvPolynomial (Literal V) R)
    {j₀ : Fin (PCR.axioms V R).length} (hj₀ : (PCR.axioms V R).get j₀ = PCR.complementAxiom v) :
    NS.size (PCR.axioms V R)
        (fun i => (1 - X (v, true)) * Q i + if i = j₀ then -(Clause.toPCRPoly d R) else 0) ≤
      2 * NS.size (PCR.axioms V R) Q + 3 := by
  classical
  let Q' : Fin (PCR.axioms V R).length → MvPolynomial (Literal V) R := fun i =>
    (1 - X (v, true)) * Q i + if i = j₀ then -(Clause.toPCRPoly d R) else 0
  change ∑ i, ((PCR.axioms V R).get i).support.card * (Q' i).support.card ≤ _
  have h1Xc : (1 - X (v, true) : MvPolynomial (Literal V) R).support.card ≤ 2 :=
    card_support_one_sub_X_le (v, true)
  have hpt : ∀ i, ((PCR.axioms V R).get i).support.card * (Q' i).support.card ≤
      2 * (((PCR.axioms V R).get i).support.card * (Q i).support.card) +
      ((PCR.axioms V R).get i).support.card *
        (if i = j₀ then -(Clause.toPCRPoly d R) else 0).support.card := fun i => by
    have hq' : (Q' i).support.card ≤ 2 * (Q i).support.card +
        (if i = j₀ then -(Clause.toPCRPoly d R) else 0).support.card :=
      (Finset.card_le_card MvPolynomial.support_add).trans
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right
            ((card_support_mul_le _ _).trans (Nat.mul_le_mul_right _ h1Xc)) _))
    calc ((PCR.axioms V R).get i).support.card * (Q' i).support.card
        ≤ ((PCR.axioms V R).get i).support.card * (2 * (Q i).support.card +
            (if i = j₀ then -(Clause.toPCRPoly d R) else 0).support.card) :=
          Nat.mul_le_mul_left _ hq'
      _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine Nat.add_le_add_left ?_ _
  rw [Finset.sum_eq_single j₀]
  · simp only [↓reduceIte, hj₀, MvPolynomial.support_neg]
    exact (Nat.mul_le_mul (PCR.card_support_complementAxiom_le v)
      (Clause.card_support_toPCRPoly_le d)).trans (by norm_num)
  · intro i _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

private theorem ns_degree_cons_pos_le {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R]
    (v : V) (d : Clause V) {Q : Fin (PCR.axioms V R).length → MvPolynomial (Literal V) R}
    (hQd : NS.degree (PCR.axioms V R) Q ≤ d.length)
    {j₀ : Fin (PCR.axioms V R).length} (hj₀ : (PCR.axioms V R).get j₀ = PCR.complementAxiom v) :
    NS.degree (PCR.axioms V R)
        (fun i => (1 - X (v, true)) * Q i + if i = j₀ then -(Clause.toPCRPoly d R) else 0) ≤
      d.length + 1 := by
  classical
  have hQd' := NS.degree_le_iff.1 hQd
  refine NS.degree_le_iff.2 fun i hi => ?_
  have h1Xd : (1 - X (v, true) : MvPolynomial (Literal V) R).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans
      (max_le (by simp) ((totalDegree_monomial_le _ _).trans (by simp)))
  have hadd := totalDegree_add ((1 - X (v, true)) * Q i)
    (if i = j₀ then -(Clause.toPCRPoly d R) else 0)
  have hpart1 : ((PCR.axioms V R).get i).totalDegree + ((1 - X (v, true)) * Q i).totalDegree ≤
      d.length + 1 ∨ (1 - X (v, true)) * Q i = 0 := by
    by_cases hQi : Q i = 0
    · exact Or.inr (by simp [hQi])
    · left
      have hm := totalDegree_mul (1 - X (v, true)) (Q i)
      have := hQd' i hQi
      omega
  by_cases hij : i = j₀
  · subst hij
    have hcdeg := PCR.totalDegree_complementAxiom_le (R := R) v
    have hddeg := (Clause.totalDegree_toPCRPoly_le (R := R) d).trans (List.toFinset_card_le d)
    rcases hpart1 with h1 | h0
    · rw [hj₀] at h1 ⊢
      have hnegd : (-(Clause.toPCRPoly d R)).totalDegree ≤ d.length := by simpa using hddeg
      have hq'd : ((1 - X (v, true)) * Q i + -(Clause.toPCRPoly d R)).totalDegree ≤
          max (((1 - X (v, true)) * Q i).totalDegree) ((-(Clause.toPCRPoly d R)).totalDegree) := by
        simpa using hadd
      simp only [↓reduceIte]
      omega
    · simp only [h0, zero_add, ↓reduceIte, hj₀, totalDegree_neg]
      omega
  · simp only [hij, ↓reduceIte, add_zero] at hi ⊢
    rcases hpart1 with h1 | h0
    · exact h1
    · exact absurd h0 hi

private theorem exists_ns_rename_cons_pos {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R]
    (v : V) {d : Clause V} (hl : (v, true) ∉ d)
    {Q : Fin (PCR.axioms V R).length → MvPolynomial (Literal V) R}
    (heq : rename (fun u : V => (u, true)) (d.toBoolPoly R) =
      d.toPCRPoly R + ∑ i, (PCR.axioms V R).get i * Q i)
    (hQs : NS.size (PCR.axioms V R) Q ≤ 3 * d.length * 2 ^ d.length)
    (hQd : NS.degree (PCR.axioms V R) Q ≤ d.length) :
    ∃ Q',
      rename (fun u : V => (u, true)) (Clause.toBoolPoly R ((v, true) :: d)) =
        Clause.toPCRPoly ((v, true) :: d) R + ∑ i, (PCR.axioms V R).get i * Q' i ∧
      NS.size (PCR.axioms V R) Q' ≤ 3 * ((v, true) :: d).length * 2 ^ ((v, true) :: d).length ∧
      NS.degree (PCR.axioms V R) Q' ≤ ((v, true) :: d).length := by
  classical
  rw [Clause.toBoolPoly_cons, map_mul, Clause.toPCRPoly_cons_of_not_mem hl, List.length_cons]
  have hl_eq : rename (fun u : V => (u, true)) (1 - Literal.truthPoly R (v, true)) =
      1 - X (v, true) := by simp [Literal.truthPoly]
  have h1X : (1 - X (v, true) : MvPolynomial (Literal V) R) =
      X (v, false) - PCR.complementAxiom v := by
    simp only [PCR.complementAxiom]
    ring
  obtain ⟨j₀, hj₀⟩ := List.get_of_mem (PCR.complementAxiom_mem_axioms (R := R) v)
  let Q' : Fin (PCR.axioms V R).length → MvPolynomial (Literal V) R := fun i =>
    (1 - X (v, true)) * Q i + if i = j₀ then -(Clause.toPCRPoly d R) else 0
  refine ⟨Q', ?_, ?_, ns_degree_cons_pos_le v d hQd hj₀⟩
  · rw [hl_eq, heq, mul_add, Finset.mul_sum]
    have hterm : (1 - X (v, true)) * Clause.toPCRPoly d R =
        X (v, false) * Clause.toPCRPoly d R +
          PCR.complementAxiom v * -(Clause.toPCRPoly d R) := by
      rw [h1X]
      ring
    simp only [Std.Sat.Literal.negate, Bool.not_true, Q', mul_add, Finset.sum_add_distrib]
    have hsing : ∑ i, (PCR.axioms V R).get i * (if i = j₀ then -(Clause.toPCRPoly d R) else 0) =
        PCR.complementAxiom v * -(Clause.toPCRPoly d R) := by
      rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte, hj₀]
      · intro i _ hne
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ j₀) h
    rw [hterm, hsing]
    have hre : ∑ i, (1 - X (v, true)) * ((PCR.axioms V R).get i * Q i) =
        ∑ i, (PCR.axioms V R).get i * ((1 - X (v, true)) * Q i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hre]
    ring
  · calc NS.size (PCR.axioms V R) Q'
        ≤ 2 * NS.size (PCR.axioms V R) Q + 3 := ns_size_cons_pos_le v d Q hj₀
      _ ≤ 2 * (3 * d.length * 2 ^ d.length) + 3 := Nat.add_le_add_right
            (Nat.mul_le_mul_left 2 hQs) 3
      _ ≤ 3 * (d.length + 1) * 2 ^ (d.length + 1) := by
          rw [pow_succ]
          nlinarith [Nat.one_le_pow d.length 2 two_pos]

private theorem exists_ns_rename_toBoolPoly_aux {V R : Type*} [DecidableEq V] [Fintype V]
    [CommRing R] (d : Clause V) (hnd : d.Nodup) :
    ∃ (Q : Fin (PCR.axioms V R).length → MvPolynomial (Literal V) R),
      rename (fun v : V => (v, true)) (d.toBoolPoly R) =
        d.toPCRPoly R + ∑ i, (PCR.axioms V R).get i * Q i ∧
      NS.size (PCR.axioms V R) Q ≤ 3 * d.length * 2 ^ d.length ∧
      NS.degree (PCR.axioms V R) Q ≤ d.length := by
  induction d with
  | nil =>
    exact ⟨fun _ => 0, by simp, by simp [NS.size], by simp [NS.degree]⟩
  | cons l d ih =>
    obtain ⟨hl, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨Q, heq, hQs, hQd⟩ := ih hnd'
    obtain ⟨v, b⟩ := l
    cases b
    · exact exists_ns_rename_cons_neg v hl heq hQs hQd
    · exact exists_ns_rename_cons_pos v hl heq hQs hQd

/-- Expressing `rename (·, true) (c.toBoolPoly R)` as a small `NS` combination of `c.toPCRPoly R`
and `PCR.complementAxiom`s, for any clause `c` with `c.Nodup`. -/
public theorem exists_ns_rename_toBoolPoly_of_nodup {V R : Type*} [DecidableEq V] [Fintype V]
    [CommRing R] {φ : CNF V} {c : Clause V} (hc : c ∈ φ) (hnodup : c.Nodup) :
    ∃ P, NS.IsProof (φ.toPCRPolys R) P (rename (fun v : V => (v, true)) (c.toBoolPoly R)) ∧
      NS.size (φ.toPCRPolys R) P ≤ (3 * c.length + 1) * 2 ^ c.length ∧
      NS.degree (φ.toPCRPolys R) P ≤ c.length := by
  classical
  obtain ⟨Q, heq, hQs, hQd⟩ := exists_ns_rename_toBoolPoly_aux (R := R) c hnodup
  obtain ⟨j₀, hj₀⟩ := List.get_of_mem hc
  have hlen_pcr : (φ.toPCRPolys R).length = φ.length + (PCR.axioms V R).length := by
    simp [CNF.toPCRPolys]
  let i₀ : Fin (φ.toPCRPolys R).length := ⟨j₀.val, by have := j₀.isLt; omega⟩
  have hi₀ : (φ.toPCRPolys R).get i₀ = c.toPCRPoly R := by
    have hlt : j₀.val < (φ.map (fun d => d.toPCRPoly R)).length := by simp [j₀.isLt]
    simp only [i₀, CNF.toPCRPolys, List.get_eq_getElem, List.getElem_append_left hlt,
      List.getElem_map]
    exact congrArg (fun d : Clause V => d.toPCRPoly R) (by simpa [List.get_eq_getElem] using hj₀)
  let tailQ : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R := fun i =>
    if hi : φ.length ≤ i.val then
      Q ⟨i.val - φ.length, by have := i.isLt; omega⟩
    else 0
  let P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R := fun i =>
    (if i = i₀ then 1 else 0) + tailQ i
  refine ⟨P, ?_, ?_, ?_⟩
  · change ∑ i, (φ.toPCRPolys R).get i * P i = _
    simp only [P, mul_add, Finset.sum_add_distrib]
    have hfirst : ∑ i, (φ.toPCRPolys R).get i * (if i = i₀ then 1 else 0) = c.toPCRPoly R := by
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, mul_one, hi₀]
      · intro i _ hne
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    rw [hfirst, sum_pcr_tail φ Q (· * ·) mul_zero, heq]
  · have hsum_le : NS.size (φ.toPCRPolys R) P ≤
        (c.toPCRPoly R).support.card + NS.size (PCR.axioms V R) Q := by
      change ∑ i, ((φ.toPCRPolys R).get i).support.card * (P i).support.card ≤ _
      have hpt (i : Fin (φ.toPCRPolys R).length) :
          ((φ.toPCRPolys R).get i).support.card * (P i).support.card ≤
            ((φ.toPCRPolys R).get i).support.card *
              (if i = i₀ then (1 : MvPolynomial (Literal V) R) else 0).support.card +
            ((φ.toPCRPolys R).get i).support.card * (tailQ i).support.card := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _
          ((Finset.card_le_card MvPolynomial.support_add).trans (Finset.card_union_le _ _))
      refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
      rw [Finset.sum_add_distrib]
      refine Nat.add_le_add ?_ (le_of_eq <| sum_pcr_tail φ Q
        (fun a b => a.support.card * b.support.card) (fun _ => by simp))
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, hi₀]
        have h1c : (1 : MvPolynomial (Literal V) R).support.card ≤ 1 :=
          (Finset.card_le_card support_monomial_subset).trans_eq (Finset.card_singleton _)
        simpa using Nat.mul_le_mul_left _ h1c
      · intro i _ hne
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    have h2pos : 1 ≤ 2 ^ c.length := Nat.one_le_pow _ _ two_pos
    calc NS.size (φ.toPCRPolys R) P
        ≤ (c.toPCRPoly R).support.card + NS.size (PCR.axioms V R) Q := hsum_le
      _ ≤ 1 + 3 * c.length * 2 ^ c.length := Nat.add_le_add (Clause.card_support_toPCRPoly_le c) hQs
      _ ≤ (3 * c.length + 1) * 2 ^ c.length := by
          rw [add_mul, one_mul]
          omega
  · refine NS.degree_le_iff.2 fun i hi => ?_
    by_cases hii₀ : i = i₀
    · subst hii₀
      have hi0_lt : i₀.val < φ.length := j₀.isLt
      simp only [P, tailQ, ↓reduceIte, show ¬ φ.length ≤ i₀.val by omega, ↓reduceDIte, add_zero,
        totalDegree_one, hi₀]
      exact (Clause.totalDegree_toPCRPoly_le c).trans (List.toFinset_card_le c)
    · by_cases hge : φ.length ≤ i.val
      · have hPi : P i = Q ⟨i.val - φ.length, by omega⟩ := by simp [P, tailQ, hii₀, hge]
        have hget : (φ.toPCRPolys R).get i = (PCR.axioms V R).get ⟨i.val - φ.length, by omega⟩ := by
          simp only [List.get_eq_getElem]
          simp only [CNF.toPCRPolys]
          rw [List.getElem_append_right (by simp [hge])]
          simp only [List.length_map]
        rw [hPi] at hi ⊢
        rw [hget]
        exact NS.degree_le_iff.1 hQd _ hi
      · exact absurd (by simp [P, tailQ, hii₀, hge]) hi

private theorem ns_sum_proof_size_degree {κ σ R : Type*} [CommSemiring R]
    {F : List (MvPolynomial σ R)} (s : Finset κ)
    (P : s → Fin F.length → MvPolynomial σ R) (q : κ → MvPolynomial σ R) {d : ℕ}
    (hP : ∀ p : s, NS.IsProof F (P p) (q p.val)) (hPd : ∀ p : s, NS.degree F (P p) ≤ d) :
    let Q : Fin F.length → MvPolynomial σ R := fun i => ∑ p ∈ s.attach, P p i
    NS.IsProof F Q (∑ p ∈ s, q p) ∧
      NS.size F Q ≤ ∑ p ∈ s.attach, NS.size F (P p) ∧
      NS.degree F Q ≤ d := by
  classical
  intro Q
  refine ⟨?_, ?_, ?_⟩
  · change ∑ i, F.get i * ∑ p ∈ s.attach, P p i = ∑ p ∈ s, q p
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ p ∈ s.attach, ∑ i, F.get i * P p i
        = ∑ p ∈ s.attach, q p.val := Finset.sum_congr rfl fun p _ => hP p
      _ = ∑ p ∈ s, q p := Finset.sum_attach s q
  · change ∑ i, (F.get i).support.card * (∑ p ∈ s.attach, P p i).support.card ≤ _
    have hpt (i : Fin F.length) :
        (F.get i).support.card * (∑ p ∈ s.attach, P p i).support.card ≤
          ∑ p ∈ s.attach, (F.get i).support.card * (P p i).support.card := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _
        ((Finset.card_le_card MvPolynomial.support_sum).trans Finset.card_biUnion_le)
    refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
    rw [Finset.sum_comm]
    rfl
  · refine NS.degree_le_iff.2 fun i hi => ?_
    obtain ⟨m, hm, hdeg⟩ :=
      (Q i).support.exists_mem_eq_sup (support_nonempty.2 hi) (fun m => m.sum fun _ e => e)
    obtain ⟨p, -, hmp⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    have hpne : P p i ≠ 0 := support_nonempty.1 ⟨m, hmp⟩
    have htot : (Q i).totalDegree = m.sum fun _ e => e := hdeg
    have h1 := le_totalDegree hmp
    have h2 := NS.degree_le_iff.1 (hPd p) i hpne
    omega

/-- In characteristic `2`, a Tseitin formula with odd total charge and maximum vertex incidence `k`
has a `PCR` refutation of quadratic monomial size `O(|V|²)`. -/
public theorem pcr_refutableInSize_tseitinFormula_of_charP_two {V E R : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R] [Nontrivial R] [CharP R 2]
    {ends : E → Sym2 V} {χ : V → Bool} {k : ℕ}
    (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k) (h : parityOn univ χ = true) :
    PC.RefutableInSize ((tseitinFormula ends χ).toPCRPolys R)
      (((3 * k + 1) * 2 ^ (2 * k) * Fintype.card V) ^ 2 +
        (k + 1) * ((3 * k + 1) * 2 ^ (2 * k) * Fintype.card V)) := by
  classical
  let φ := tseitinFormula ends χ
  let s : Finset (Σ _ : V, Finset E) := univ.sigma fun v =>
    {A ∈ (Multigraph.incidence ends v).powerset |
      parityOn (Multigraph.incidence ends v) (fun i => decide (i ∈ A)) ≠ χ v}
  let cl : (Σ _ : V, Finset E) → Clause E := fun p =>
    Clause.exclude (Multigraph.incidence ends p.1) fun i => decide (i ∈ p.2)
  have hcl_mem : ∀ p ∈ s, cl p ∈ φ := fun p hp =>
    mem_tseitinFormula.2 ⟨p.1, List.mem_map.2 ⟨p.2, mem_toList.2 (mem_sigma.1 hp).2, rfl⟩⟩
  have hcl_nodup : ∀ p : Σ _ : V, Finset E, (cl p).Nodup := fun p => by
    unfold cl Clause.exclude
    exact (Finset.nodup_toList _).map fun _ _ heq => congrArg Prod.fst heq
  have hcl_len : ∀ p : Σ _ : V, Finset E, (cl p).length ≤ k := fun p =>
    (Clause.length_exclude _ _).trans_le (hk p.1)
  choose P hP hPs hPd using fun p : s =>
    exists_ns_rename_toBoolPoly_of_nodup (R := R) (hcl_mem p.val p.property) (hcl_nodup p.val)
  obtain ⟨hQproof, hQsize_sum, hQdeg⟩ := ns_sum_proof_size_degree s P
    (fun p => rename (fun e : E => (e, true)) ((cl p).toBoolPoly R)) hP
    (fun p => (hPd p).trans (hcl_len p.val))
  have hQone : NS.IsProof (φ.toPCRPolys R) (fun i => ∑ p ∈ s.attach, P p i) 1 := by
    refine hQproof.trans ?_
    rw [← map_sum, sum_tseitin_toBoolPoly_eq_one h, map_one]
  have hscard : s.card ≤ Fintype.card V * 2 ^ k := by
    rw [Finset.card_sigma]
    calc ∑ v : V, #{A ∈ (Multigraph.incidence ends v).powerset |
            parityOn (Multigraph.incidence ends v) (fun i => decide (i ∈ A)) ≠ χ v}
        ≤ ∑ v : V, #(Multigraph.incidence ends v).powerset :=
          Finset.sum_le_sum fun v _ => Finset.card_filter_le _ _
      _ = ∑ v : V, 2 ^ #(Multigraph.incidence ends v) := by simp
      _ ≤ ∑ _ : V, 2 ^ k := Finset.sum_le_sum fun v _ => Nat.pow_le_pow_right two_pos (hk v)
      _ = Fintype.card V * 2 ^ k := by simp
  have hQsize : NS.size (φ.toPCRPolys R) (fun i => ∑ p ∈ s.attach, P p i) ≤
      (3 * k + 1) * 2 ^ (2 * k) * Fintype.card V := by
    calc NS.size (φ.toPCRPolys R) (fun i => ∑ p ∈ s.attach, P p i)
        ≤ ∑ p ∈ s.attach, NS.size (φ.toPCRPolys R) (P p) := hQsize_sum
      _ ≤ ∑ _ ∈ s.attach, (3 * k + 1) * 2 ^ k := Finset.sum_le_sum fun p _ =>
          (hPs p).trans (Nat.mul_le_mul (by have := hcl_len p.val; omega)
            (Nat.pow_le_pow_right two_pos (hcl_len p.val)))
      _ = s.card * ((3 * k + 1) * 2 ^ k) := by simp
      _ ≤ (Fintype.card V * 2 ^ k) * ((3 * k + 1) * 2 ^ k) := Nat.mul_le_mul_right _ hscard
      _ = (3 * k + 1) * 2 ^ (2 * k) * Fintype.card V := by
          rw [two_mul, pow_add]
          ring
  obtain ⟨ls, hls, h1, hls_size, -⟩ := PC.exists_isProof_of_ns hQone one_ne_zero hQsize hQdeg
  exact ⟨ls, hls, h1, hls_size⟩

private theorem exists_poly_lt_exp (n₀ : ℕ) {C : ℝ} (hC : 0 < C) (a b : ℕ) (p : Polynomial ℕ) :
    ∃ n ≥ n₀, ((p.eval (a * n ^ 2 + b * n) : ℕ) : ℝ) < Real.exp ((n : ℝ) / C) := by
  let S : ℕ := ∑ i ∈ p.support, p.coeff i
  let K : ℝ := (S * (a + b + 1) ^ p.natDegree : ℕ)
  have hr : 1 < Real.exp (1 / C) := Real.one_lt_exp_iff.2 (div_pos one_pos hC)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (eventually_mul_add_one_pow_lt_pow K (2 * p.natDegree) hr)
  refine ⟨max N n₀, le_max_right _ _, ?_⟩
  set n := max N n₀
  have hle_nat : p.eval (a * n ^ 2 + b * n) ≤
      S * (a + b + 1) ^ p.natDegree * (n + 1) ^ (2 * p.natDegree) := by
    rw [Polynomial.eval_eq_sum]
    have hx : a * n ^ 2 + b * n + 1 ≤ (a + b + 1) * (n + 1) ^ 2 := by nlinarith
    have hpow : ∀ i ∈ p.support, (a * n ^ 2 + b * n) ^ i ≤
        ((a + b + 1) * (n + 1) ^ 2) ^ p.natDegree := fun i hi =>
      (Nat.pow_le_pow_left (Nat.le_succ _) i).trans <|
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Polynomial.le_natDegree_of_mem_supp i hi)).trans
          (Nat.pow_le_pow_left hx _)
    calc ∑ i ∈ p.support, p.coeff i * (a * n ^ 2 + b * n) ^ i
        ≤ ∑ i ∈ p.support, p.coeff i * ((a + b + 1) * (n + 1) ^ 2) ^ p.natDegree :=
          Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hpow i hi)
      _ = S * ((a + b + 1) * (n + 1) ^ 2) ^ p.natDegree := (Finset.sum_mul _ _ _).symm
      _ = S * (a + b + 1) ^ p.natDegree * (n + 1) ^ (2 * p.natDegree) := by
          rw [mul_pow, ← pow_mul, mul_assoc]
  have hle_real : ((p.eval (a * n ^ 2 + b * n) : ℕ) : ℝ) ≤
      K * ((n : ℝ) + 1) ^ (2 * p.natDegree) := by
    dsimp only [K]
    exact_mod_cast hle_nat
  have hexp : Real.exp (1 / C) ^ n = Real.exp ((n : ℝ) / C) := by
    rw [← Real.exp_natCast_mul, mul_one_div]
  exact hle_real.trans_lt (hexp ▸ hN n (le_max_left _ _))

/-- **Unconditional exponential separation between `PCR` in characteristic `2` and `Resolution`**:
while `PCR` polynomially simulates `Resolution` (`CNF.RefutableInSize.pcr_refutableInSize`), no
polynomial simulates `PCR(char = 2)` inside `Resolution` on constant-width CNFs
[AlekhnovichBenSassonRazborovWigderson2002] [BenSassonWigderson2001]. -/
public theorem exists_tseitin_pcr_charTwo_vs_resolution_separation (p : Polynomial ℕ) :
    ∃ (m : ℕ) (φ : CNF (Fin m)) (s₂ : ℕ),
      (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      (∀ (R : Type u) [CommRing R] [Nontrivial R] [CharP R 2],
        PC.RefutableInSize (φ.toPCRPolys R) s₂) ∧
      (∀ s, φ.RefutableInSize s → p.eval s₂ < s) := by
  obtain ⟨n, hn, hlt⟩ := exists_poly_lt_exp 4392000 (C := ((960 * 36000 ^ 2 : ℕ) : ℝ))
    (by positivity) ((361 * 2 ^ 240) ^ 2) (121 * (361 * 2 ^ 240)) p
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, -, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  have hodd : parityOn univ χ = true := by
    cases h : parityOn univ χ
    · exact absurd ((satisfiable_tseitinFormula_iff hG).2 h) hunsat
    · rfl
  let s₂ := (361 * 2 ^ 240 * n) ^ 2 + 121 * (361 * 2 ^ 240 * n)
  have hs₂ : s₂ = (361 * 2 ^ 240) ^ 2 * n ^ 2 + 121 * (361 * 2 ^ 240) * n := by
    dsimp only [s₂]
    ring
  refine ⟨m, tseitinFormula ends χ, s₂, hw, hunsat,
    fun R _ _ _ => by
      simpa [s₂, Fintype.card_fin] using
        pcr_refutableInSize_tseitinFormula_of_charP_two (R := R) hdeg hodd,
    fun s hs => ?_⟩
  have hres := Tseitin.exp_div_le_of_refutableInSize hn hm hG hdeg he hs
  have hlt' : ((p.eval s₂ : ℕ) : ℝ) < Real.exp ((n : ℝ) / (960 * 36000 ^ 2)) := by
    rw [hs₂]
    rwa [show ((960 * 36000 ^ 2 : ℕ) : ℝ) = 960 * 36000 ^ 2 by norm_num] at hlt
  exact_mod_cast lt_of_lt_of_le hlt' hres

end Cslib.Logic.PL.CNF
