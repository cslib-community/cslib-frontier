/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Complexity
public import Cslib.Computability.Circuit.Composition
public import Mathlib.Algebra.MvPolynomial.Variables

import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-!
# Polynomial Multiplication Circuit Transfer and Straight-Line Composition

This module develops the core algebraic-complexity transfer lemmas for univariate polynomial
multiplication `Cslib.Circuits.Arithmetic.polyMulComplexity` over fields of characteristic zero and
sets up straight-line polynomial lists (`Cslib.Circuits.Arithmetic.IsArithSLPFrom`) bridging
`Cslib.Circuits.ComputedWithin` and multi-output arithmetic circuits.

## Main definitions

* `Cslib.Circuits.Arithmetic.arithCircuitSize`: minimum arithmetic circuit node count `L(f)`
  computing a multivariate polynomial `f`.
* `Cslib.Circuits.Arithmetic.polyMulTarget`, `Cslib.Circuits.Arithmetic.polyMulComplexity`:
  univariate degree-`m` polynomial multiplication target map and its minimal gate count `M(m)`.
* `Cslib.Circuits.Arithmetic.IsArithSLPFrom`: straight-line list of multivariate polynomials
  starting from `n` input variables.

## Main results

* `Cslib.Circuits.Arithmetic.two_mul_add_one_le_polyMulComplexity`: linear lower bound
  $2m + 1 \le M(m)$ over any nontrivial commutative semiring.
* `Cslib.Circuits.Arithmetic.exists_circuit_polyMulTarget_algebra`: algebra transfer of optimal
  degree-$m$ multiplication circuits over a characteristic-zero field $F$ to every commutative
  $F$-algebra.
* `Cslib.Circuits.Arithmetic.IsArithSLPFrom.extend_circuit`,
  `Cslib.Circuits.Arithmetic.IsArithSLPFrom.toCircuit`,
  `Cslib.Circuits.Arithmetic.IsArithSLPFrom.extend_aeval_computedWithin`: prefix-preserving circuit
  composition and affine-evaluation transfer for straight-line polynomial lists.
* `Cslib.Circuits.Arithmetic.polyMulComplexity_le_add_one`,
  `Cslib.Circuits.Arithmetic.polyMulComplexity_two_mul_add_one`,
  `Cslib.Circuits.Arithmetic.polyMulComplexity_two_mul`: monotonicity and doubling bounds
  $M(m_1) \le M(m_2) + 1$, $M(2m + 1) \le 6 M(m)$, and $M(2m) \le 7 M(m)$.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits
open scoped BigOperators


/-! ### Arithmetic circuit size and polynomial multiplication complexity -/

private lemma exists_computedWithin {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    ∃ s : ℕ, ComputedWithin f s := by
  classical
  have hterm (m : σ →₀ ℕ) :
      ∃ s : ℕ, ComputedWithin (MvPolynomial.monomial m (f.coeff m)) s := by
    have hpow (v : σ) : ∀ e : ℕ, ∃ s : ℕ, ComputedWithin
        ((MvPolynomial.X v : MvPolynomial σ R) ^ e) s := by
      intro e
      induction e with
      | zero => exact ⟨1, by simpa using computedWithin_C (σ := σ) (1 : R)⟩
      | succ e ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨s + 1 + 1, by rw [pow_succ]; exact hs.mul (computedWithin_X v)⟩
    choose sp hsp using fun v : m.support ↦ hpow v.val (m v.val)
    let S := (Finset.univ : Finset m.support).sup sp + 1
    have hprod : ComputedWithin
        (∏ v ∈ m.support, (MvPolynomial.X v : MvPolynomial σ R) ^ m v)
        (m.support.card * (S + 1) + 1) := by
      refine ComputedWithin.prod m.support (s := S) fun v hv ↦ ?_
      exact (hsp ⟨v, hv⟩).mono ((Finset.le_sup (Finset.mem_univ (⟨v, hv⟩ : m.support))).trans
        (Nat.le_succ _))
    refine ⟨1 + (m.support.card * (S + 1) + 1) + 1, ?_⟩
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    exact (computedWithin_C (f.coeff m)).mul hprod
  choose st hst using hterm
  let B := f.support.sup st + 1
  refine ⟨f.support.card * (B + 1) + 1, ?_⟩
  conv_lhs => rw [f.as_sum]
  exact ComputedWithin.sum f.support (s := B) fun m hm ↦
    (hst m).mono ((Finset.le_sup hm).trans (Nat.le_succ _))

/-- Arithmetic circuit node complexity $L(f)$ of a multivariate polynomial `f : MvPolynomial σ R`:
the minimum node count `s` (inputs plus gates) of an arithmetic circuit over `R` computing `f`
(`Cslib.Circuits.ComputedWithin f s`). -/
noncomputable def arithCircuitSize {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) : ℕ :=
  sInf {s : ℕ | ComputedWithin f s}

/-- `arithCircuitSize f` is achieved by a witness of `ComputedWithin f (arithCircuitSize f)`. -/
theorem exists_computedWithin_arithCircuitSize {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) :
    ComputedWithin f (arithCircuitSize f) := by
  have hne : {s : ℕ | ComputedWithin f s}.Nonempty := exists_computedWithin f
  exact Nat.sInf_mem hne

/-- Every `ComputedWithin f s` bound yields `arithCircuitSize f ≤ s`. -/
theorem arithCircuitSize_le_of_computedWithin {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {s : ℕ} (h : ComputedWithin f s) :
    arithCircuitSize f ≤ s :=
  Nat.sInf_le h

/-- Every polynomial has positive arithmetic circuit node complexity (`1 ≤ L(f)`). -/
theorem one_le_arithCircuitSize {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    1 ≤ arithCircuitSize f :=
  (exists_computedWithin_arithCircuitSize f).pos

/-- The number of active variables `f.vars.card` is bounded by `arithCircuitSize f`. -/
theorem card_vars_le_arithCircuitSize {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) :
    f.vars.card ≤ arithCircuitSize f := by
  classical
  obtain ⟨n, x, c, hs, rfl⟩ := exists_computedWithin_arithCircuitSize f
  have hcard : (MvPolynomial.rename x (c.polynomial 0)).vars.card ≤ n := by
    calc
      (MvPolynomial.rename x (c.polynomial 0)).vars.card
        ≤ ((c.polynomial 0).vars.image x).card := Finset.card_le_card (MvPolynomial.vars_rename x _)
      _ ≤ (Finset.univ.image x).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  exact hcard.trans (Nat.le_trans (Nat.le_add_right n _) hs)


/-- Bilinear coefficient map multiplying two degree-`≤ m` univariate polynomials over `F`. -/
@[expose] def polyMulTarget (F : Type*) [CommSemiring F] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → F) : Fin (2 * m + 1) → F :=
  fun k ↦ ∑ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      (fun p ↦ p.1.val + p.2.val = k.val),
    ab ⟨ij.1.val, by omega⟩ * ab ⟨m + 1 + ij.2.val, by omega⟩

/-- Expansion of `polyMulTarget F m ab k` as a sum over index pairs summing to `k`. -/
private theorem polyMulTarget_eq_sum (F : Type*) [CommSemiring F] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → F) (k : Fin (2 * m + 1)) : polyMulTarget F m ab k =
      ∑ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
        (fun p ↦ p.1.val + p.2.val = k.val),
      ab ⟨ij.1.val, by omega⟩ * ab ⟨m + 1 + ij.2.val, by omega⟩ := rfl

private lemma exists_computes_polyMulTarget (F : Type*) [CommSemiring F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧
      c.size ≤ 2 * (m + 1) ^ 2 := by
  let S (k : Fin (2 * m + 1)) : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter (fun p ↦ p.1.val + p.2.val = k.val)
  have hout (k : Fin (2 * m + 1)) :
      ∃ ck : Circuit (arithSignature F) (2 * (m + 1)) 1,
        (∀ ab, ck.eval (arithInterpretation F) ab 0 = polyMulTarget F m ab k) ∧
        ck.size ≤ 2 * (S k).card := by
    have hne : (S k).Nonempty := by
      by_cases hkm : k.val ≤ m
      · exact ⟨(⟨k.val, by omega⟩, ⟨0, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      · exact ⟨(⟨m, by omega⟩, ⟨k.val - m, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    have hlist : ∀ l : List (Fin (m + 1) × Fin (m + 1)), l ≠ [] →
        ∃ cl : Circuit (arithSignature F) (2 * (m + 1)) 1,
          (∀ ab, cl.eval (arithInterpretation F) ab 0 =
            (l.map fun p ↦ ab ⟨p.1.val, by omega⟩ * ab ⟨m + 1 + p.2.val, by omega⟩).sum) ∧
          cl.size ≤ 2 * l.length := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons p ps ih =>
        intro _
        let cmul : Circuit (arithSignature F) (2 * (m + 1)) 1 :=
          Circuit.oneGate (σ := arithSignature F) .mul
            ![⟨p.1.val, by omega⟩, ⟨m + 1 + p.2.val, by omega⟩]
        rcases ps with _ | ⟨q, qs⟩
        · refine ⟨cmul, fun ab ↦ ?_, by change 1 ≤ 2 * 1; decide⟩
          simp [cmul, Circuit.eval_oneGate, arithInterpretation]
        · obtain ⟨cps, hcps, hsps⟩ := ih (List.cons_ne_nil q qs)
          let cadd := (Circuit.oneGate (σ := arithSignature F) .add _root_.id).comp
            (cmul.append cps)
          refine ⟨cadd, fun ab ↦ ?_, ?_⟩
          · rw [List.map_cons, List.sum_cons, ← hcps ab]
            rw [show cadd.eval (arithInterpretation F) ab 0 =
              cmul.eval (arithInterpretation F) ab 0 + cps.eval (arithInterpretation F) ab 0 by
                rw [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append]; rfl]
            simp [cmul, Circuit.eval_oneGate, arithInterpretation]
          · change (1 + cps.size) + 1 ≤ 2 * (qs.length + 2)
            simp only [List.length_cons] at hsps
            omega
    obtain ⟨cl, hcl, hsl⟩ := hlist (S k).toList hne.toList_ne_nil
    refine ⟨cl, fun ab ↦ ?_, ?_⟩
    · rw [hcl ab, Finset.sum_map_toList]
      rfl
    · simpa [Finset.length_toList] using hsl
  choose cs hcs hsz using hout
  have hpi : ∀ r : ℕ, (hr : r ≤ 2 * m + 1) →
      ∃ cr : Circuit (arithSignature F) (2 * (m + 1)) r,
        (∀ ab (j : Fin r), cr.eval (arithInterpretation F) ab j =
          polyMulTarget F m ab ⟨j.val, by omega⟩) ∧
        cr.size ≤ ∑ j : Fin r, 2 * (S ⟨j.val, by omega⟩).card := by
    intro r
    induction r with
    | zero => intro _; exact ⟨Circuit.wiring _ Fin.elim0, fun _ j ↦ j.elim0, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨cr, hcr, hsr⟩ := ih (by omega)
      refine ⟨cr.append (cs ⟨r, hr⟩), fun ab j ↦ ?_, ?_⟩
      · rw [Circuit.eval_append]
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
        · simp [hcr ab i]
        · fin_cases i
          simpa using hcs ⟨r, hr⟩ ab
      · rw [Circuit.size_append, Fin.sum_univ_castSucc]
        exact Nat.add_le_add hsr (hsz ⟨r, hr⟩)
  obtain ⟨c, hc, hs⟩ := hpi (2 * m + 1) le_rfl
  refine ⟨c, fun ab ↦ funext fun j ↦ hc ab j, hs.trans ?_⟩
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left 2 ?_
  have hsum_S : (∑ k : Fin (2 * m + 1), (S k).card) = (m + 1) ^ 2 := by
    have hdisj : ∀ k₁ ∈ (Finset.univ : Finset (Fin (2 * m + 1))),
        ∀ k₂ ∈ (Finset.univ : Finset (Fin (2 * m + 1))), k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) := by
      intro k₁ _ k₂ _ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
      exact hne (Fin.ext (by omega))
    have hunion : Finset.univ.biUnion S =
        (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, S, iff_true]
      exact ⟨⟨p.1.val + p.2.val, by omega⟩, rfl⟩
    have hcard := (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hunion)
    simpa [sq] using hcard
  exact hsum_S.le

/-- Univariate degree-$m$ polynomial multiplication complexity $M(m)$ over `F`: the minimum gate
count of an arithmetic circuit over `F` computing `polyMulTarget F m`, plus `1` when `F` is
subsingleton so `1 ≤ M(m)` holds uniformly; over any nontrivial `F`, the minimum gate count itself
is already at least `1`. -/
@[expose] noncomputable def polyMulComplexity (F : Type*) [CommSemiring F] (m : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
    c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}

/-- Over any nontrivial commutative semiring `F`, multiplying degree-$m$ polynomials requires at
least one arithmetic gate (`1 ≤ M(m)`). -/
theorem one_le_polyMulComplexity (F : Type*) [CommSemiring F] [Nontrivial F] (m : ℕ) :
    1 ≤ polyMulComplexity F m := by
  obtain ⟨c₀, hc₀, _⟩ := exists_computes_polyMulTarget F m
  have hne : {s : ℕ | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}.Nonempty :=
    ⟨c₀.size, c₀, hc₀, rfl⟩
  obtain ⟨c, hc, hsize⟩ := Nat.sInf_mem hne
  rw [polyMulComplexity, ← hsize]
  by_contra hlt
  have hz : c.size = 0 := by omega
  cases c with
  | @mk sz prog outs =>
    dsimp only at hz
    subst hz
    cases prog
    rcases houts0 : outs 0 with i | j
    · have heval (ab : Fin (2 * (m + 1)) → F) :
          ab i = ab ⟨0, by omega⟩ * ab ⟨m + 1, by omega⟩ := by
        have h0 := congrFun (hc ab) 0
        have hfilt : ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
            (fun p ↦ p.1.val + p.2.val = (0 : Fin (2 * m + 1)).val)) = {(0, 0)} := by
          ext p
          rw [Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff,
            Fin.val_zero, Fin.val_zero]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨Finset.mem_univ _, by omega⟩⟩
        change Program.empty.trace (arithInterpretation F) ab (outs 0) =
          polyMulTarget F m ab 0 at h0
        rw [houts0, polyMulTarget, hfilt, Finset.sum_singleton] at h0
        exact h0
      by_cases hi0 : i.val = 0
      · have h := heval (fun t ↦ if t.val = 0 then 1 else 0); simp [hi0] at h
      · by_cases him : i.val = m + 1
        · have h := heval (fun t ↦ if t.val = m + 1 then 1 else 0); simp [him] at h
        · have h := heval (fun t ↦ if t.val = 0 ∨ t.val = m + 1 then 1 else 0)
          simp [hi0, him] at h
    · exact j.elim0

/-- Schoolbook multiplication bounds `polyMulComplexity F m` by `2 * (m + 1) ^ 2 = O(m^2)`. -/
theorem polyMulComplexity_le (F : Type*) [CommSemiring F] (m : ℕ) :
    polyMulComplexity F m ≤ 2 * (m + 1) ^ 2 := by
  obtain ⟨c, hc, hs⟩ := exists_computes_polyMulTarget F m
  exact (Nat.sInf_le (s := {s | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
    c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}) ⟨c, hc, rfl⟩).trans hs


/-! ### Linear lower bound and algebra transfer for `polyMulComplexity` -/

private lemma circuit_eval_eq {σ : Signature} {n q : ℕ} {U : Type*}
    (c : Circuit σ n q) (i : Interpretation σ U) (x : Fin n → U) (k : Fin q) :
    c.eval i x k = c.program.trace i x (c.outputs k) := rfl

/-- `polyMulTarget A m ab k` is the `k`-th coefficient of the product of the two degree-`≤ m`
polynomials encoded by `ab`. -/
theorem polyMulTarget_eq_coeff_mul {A : Type*} [CommSemiring A] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → A) (k : Fin (2 * m + 1)) :
    polyMulTarget A m ab k =
      ((∑ i : Fin (m + 1), Polynomial.monomial i.val (ab ⟨i.val, by omega⟩)) *
       (∑ j : Fin (m + 1), Polynomial.monomial j.val (ab ⟨m + 1 + j.val, by omega⟩))).coeff
         k.val := by
  classical
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Polynomial.monomial_mul_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  rw [← Finset.sum_product']
  rw [polyMulTarget_eq_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.1.val + p.2.val = k.val <;> simp [h]

private lemma exists_polyMulTarget_min (F : Type*) [CommSemiring F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧
      c.size = polyMulComplexity F m := by
  classical
  have hne : {s : ℕ | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}.Nonempty := by
    have hex : ∀ k : Fin (2 * m + 1),
        ∃ ck : Circuit (arithSignature F) (2 * (m + 1)) 1,
          ∀ ab, ck.eval (arithInterpretation F) ab 0 = polyMulTarget F m ab k := by
      intro k
      let S : Finset (Fin (m + 1) × Fin (m + 1)) :=
        Finset.univ.filter fun p ↦ p.1.val + p.2.val = k.val
      have hlist : ∀ l : List (Fin (m + 1) × Fin (m + 1)),
          ∃ cl : Circuit (arithSignature F) (2 * (m + 1)) 1,
            ∀ ab, cl.eval (arithInterpretation F) ab 0 =
              (l.map fun p ↦ ab ⟨p.1.val, by omega⟩ * ab ⟨m + 1 + p.2.val, by omega⟩).sum := by
        intro l
        induction l with
        | nil =>
          exact ⟨Circuit.oneGate (σ := arithSignature F) (.const 0) Fin.elim0,
            fun ab ↦ by simp [Circuit.eval_oneGate, arithInterpretation]⟩
        | cons p ps ih =>
          obtain ⟨cps, hcps⟩ := ih
          let cmul : Circuit (arithSignature F) (2 * (m + 1)) 1 :=
            Circuit.oneGate (σ := arithSignature F) .mul
              ![⟨p.1.val, by omega⟩, ⟨m + 1 + p.2.val, by omega⟩]
          let cadd := (Circuit.oneGate (σ := arithSignature F) .add _root_.id).comp
            (cmul.append cps)
          refine ⟨cadd, fun ab ↦ ?_⟩
          rw [List.map_cons, List.sum_cons, ← hcps ab]
          rw [show cadd.eval (arithInterpretation F) ab 0 =
              cmul.eval (arithInterpretation F) ab 0 + cps.eval (arithInterpretation F) ab 0 by
            rw [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append]; rfl]
          simp [cmul, Circuit.eval_oneGate, arithInterpretation]
      obtain ⟨cl, hcl⟩ := hlist S.toList
      exact ⟨cl, fun ab ↦ by rw [hcl ab, Finset.sum_map_toList]; rfl⟩
    choose cs hcs using hex
    have hpi : ∀ r (hr : r ≤ 2 * m + 1),
        ∃ cr : Circuit (arithSignature F) (2 * (m + 1)) r,
          ∀ ab (j : Fin r), cr.eval (arithInterpretation F) ab j =
            polyMulTarget F m ab ⟨j.val, by omega⟩ := by
      intro r
      induction r with
      | zero => intro _; exact ⟨Circuit.wiring _ Fin.elim0, fun _ j ↦ j.elim0⟩
      | succ r ih =>
        intro hr
        obtain ⟨cr, hcr⟩ := ih (by omega)
        refine ⟨cr.append (cs ⟨r, hr⟩), fun ab j ↦ ?_⟩
        rw [Circuit.eval_append]
        refine Fin.addCases (fun i ↦ by simp [hcr ab i]) (fun i ↦ ?_) j
        fin_cases i; simpa using hcs ⟨r, hr⟩ ab
    obtain ⟨c, hc⟩ := hpi (2 * m + 1) le_rfl
    exact ⟨c.size, c, fun ab ↦ funext fun j ↦ hc ab j, rfl⟩
  exact Nat.sInf_mem hne

/-- Over any nontrivial commutative semiring `F`, multiplying two degree-`m` polynomials requires at
least `2 * m + 1` arithmetic gates (`2 * m + 1 ≤ polyMulComplexity F m`). -/
theorem two_mul_add_one_le_polyMulComplexity (F : Type*) [CommSemiring F] [Nontrivial F] (m : ℕ) :
    2 * m + 1 ≤ polyMulComplexity F m := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m
  rw [← hsize]
  have hgate : ∀ k : Fin (2 * m + 1), ∃ j : Fin c.size, c.outputs k = .gate j := by
    intro k
    rcases hout : c.outputs k with r | j
    · exfalso
      have hbad (ab : Fin (2 * (m + 1)) → F) (h1 : ab r = 1)
          (h0 : ∀ p : Fin (m + 1) × Fin (m + 1),
            ab ⟨p.1.val, by omega⟩ * ab ⟨m + 1 + p.2.val, by omega⟩ = 0) : False := by
        have hev := congrFun (hc ab) k
        rw [circuit_eval_eq, hout, Program.trace_input, h1, polyMulTarget_eq_sum,
          Finset.sum_eq_zero fun p _ ↦ h0 p] at hev
        exact one_ne_zero hev
      by_cases hr : r.val < m + 1
      · exact hbad (fun i ↦ if i.val < m + 1 then 1 else 0) (by simp [hr]) fun p ↦ by
          simp [show ¬ m + 1 + p.2.val < m + 1 by omega]
      · exact hbad (fun i ↦ if i.val < m + 1 then 0 else 1) (by simp [hr]) fun p ↦ by
          simp [p.1.isLt]
    · exact ⟨j, rfl⟩
  choose f hf using hgate
  have hinj : Function.Injective f := by
    intro k₁ k₂ hEq
    by_contra hne
    have hout_eq : c.outputs k₁ = c.outputs k₂ := by rw [hf k₁, hf k₂, hEq]
    let aIdx : ℕ := min k₁.val m
    let bIdx : ℕ := k₁.val - aIdx
    let ab : Fin (2 * (m + 1)) → F := fun i ↦
      if i.val = aIdx ∨ i.val = m + 1 + bIdx then 1 else 0
    have heq_val : polyMulTarget F m ab k₁ = polyMulTarget F m ab k₂ := by
      rw [← congrFun (hc ab) k₁, ← congrFun (hc ab) k₂, circuit_eval_eq, circuit_eval_eq, hout_eq]
    have hk1_val : polyMulTarget F m ab k₁ = 1 := by
      rw [polyMulTarget_eq_sum]
      rw [Finset.sum_eq_single (⟨aIdx, by omega⟩, ⟨bIdx, by omega⟩)]
      · simp [ab]
      · intro p hp hne_p
        have hsum := (Finset.mem_filter.mp hp).2
        have hp1 : p.1.val ≠ aIdx ∨ p.2.val ≠ bIdx := by
          by_contra h; push Not at h; apply hne_p
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        have h1 : p.1.val ≠ m + 1 + bIdx := by omega
        have h2 : m + 1 + p.2.val ≠ aIdx := by omega
        rcases hp1 with h | h
        · simp only [ab, h, h1, or_self, ↓reduceIte, zero_mul]
        · have h3 : m + 1 + p.2.val ≠ m + 1 + bIdx := by omega
          simp only [ab, h2, h3, or_self, ↓reduceIte, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩) hnot
    have hk2_val : polyMulTarget F m ab k₂ = 0 := by
      rw [polyMulTarget_eq_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hsum := (Finset.mem_filter.mp hp).2
      have hne_pair : p.1.val ≠ aIdx ∨ p.2.val ≠ bIdx := by
        by_contra h; push Not at h; apply hne; exact Fin.ext (by omega)
      have h1 : p.1.val ≠ m + 1 + bIdx := by omega
      have h2 : m + 1 + p.2.val ≠ aIdx := by omega
      rcases hne_pair with h | h
      · simp only [ab, h, h1, or_self, ↓reduceIte, zero_mul]
      · have h3 : m + 1 + p.2.val ≠ m + 1 + bIdx := by omega
        simp only [ab, h2, h3, or_self, ↓reduceIte, mul_zero]
    rw [hk1_val, hk2_val] at heq_val
    exact one_ne_zero heq_val
  simpa using Fintype.card_le_of_injective f hinj

/-- Over a field `F` of characteristic zero, an optimal degree-`m` polynomial multiplication circuit
computes formal polynomial multiplication over every commutative `F`-algebra `A`. -/
theorem exists_circuit_polyMulTarget_algebra (F : Type*) [Field F] [CharZero F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.size = polyMulComplexity F m ∧
      ∀ {A : Type*} [CommSemiring A] [Algebra F A] (ab : Fin (2 * (m + 1)) → A),
        c.eval (arithInterpretationWith F (algebraMap F A)) ab = polyMulTarget A m ab := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m
  have hpoly : ∀ k : Fin (2 * m + 1),
      c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X k =
        polyMulTarget (MvPolynomial (Fin (2 * (m + 1))) F) m MvPolynomial.X k := by
    intro k
    let P := c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X k
    let Q := polyMulTarget (MvPolynomial (Fin (2 * (m + 1))) F) m MvPolynomial.X k
    suffices h : P - Q = 0 from sub_eq_zero.mp h
    by_contra hne
    let S : Finset F := (Finset.range ((P - Q).totalDegree + 1)).image (Nat.cast : ℕ → F)
    have hcard : (P - Q).totalDegree < S.card := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_self _
    obtain ⟨ab, _, hab⟩ := MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hne hcard
    apply hab
    rw [map_sub, sub_eq_zero]
    have hP : MvPolynomial.eval ab P = c.eval (arithInterpretation F) ab k := by
      simpa [P, arithInterpretation] using
        c.eval_arithInterpretationWith_mvPolynomial id ab k
    have hQ : MvPolynomial.eval ab Q = polyMulTarget F m ab k := by
      simp only [Q, polyMulTarget_eq_sum, map_sum, map_mul, MvPolynomial.eval_X]
    rw [hP, hQ, congrFun (hc ab) k]
  refine ⟨c, hsize, fun {A} _ _ ab ↦ funext fun k ↦ ?_⟩
  have hmap := c.map_eval_arith (MvPolynomial.aeval ab).toRingHom MvPolynomial.C MvPolynomial.X k
  have hcompC : ((MvPolynomial.aeval ab).toRingHom ∘
      (MvPolynomial.C : F → MvPolynomial (Fin (2 * (m + 1))) F)) = algebraMap F A := by
    funext a; simp
  have hcompX : ((MvPolynomial.aeval ab).toRingHom ∘
      (MvPolynomial.X : Fin (2 * (m + 1)) → MvPolynomial (Fin (2 * (m + 1))) F)) = ab := by
    funext i; simp
  rw [hcompC, hcompX] at hmap
  rw [← hmap, hpoly k]
  simp only [polyMulTarget_eq_sum, map_sum, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X]

/-! ### Straight-line polynomial list builder (`IsArithSLPFrom`) -/

/-- `IsArithSLPFrom n x L` asserts that `L` is a straight-line list of polynomials in
`MvPolynomial σ F` whose first `n` entries are the input variables `X (x i)` and every subsequent
entry is a constant, sum, or product of two earlier entries. -/
@[expose] def IsArithSLPFrom {F : Type*} [CommSemiring F] {σ : Type*}
    (n : ℕ) (x : Fin n → σ) (L : List (MvPolynomial σ F)) : Prop :=
  n ≤ L.length ∧
  (∀ (i : Fin n) (hi : i.val < L.length), L[i.val] = MvPolynomial.X (x i)) ∧
  ∀ k (hk : k < L.length), n ≤ k →
    (∃ a : F, L[k] = MvPolynomial.C a) ∨
    (∃ i : ℕ, ∃ hi : i < k, ∃ j : ℕ, ∃ hj : j < k, L[k] = L[i]'(hi.trans hk) + L[j]'(hj.trans hk)) ∨
    (∃ i : ℕ, ∃ hi : i < k, ∃ j : ℕ, ∃ hj : j < k, L[k] = L[i]'(hi.trans hk) * L[j]'(hj.trans hk))

/-- Every prefix of input variables `(List.finRange n).map (fun i ↦ X (x i))` is a valid
`IsArithSLPFrom n x` of length `n`. -/
theorem isArithSLPFrom_inputs {F : Type*} [CommSemiring F] {σ : Type*}
    (n : ℕ) (x : Fin n → σ) :
    IsArithSLPFrom n x
      ((List.finRange n).map fun i ↦ (MvPolynomial.X (x i) : MvPolynomial σ F)) := by
  refine ⟨by simp, fun i _ ↦ by simp, fun k hk hge ↦ ?_⟩
  simp only [List.length_map, List.length_finRange] at hk; omega

/-- Every variable `X (x i)` belongs to any `IsArithSLPFrom n x L`. -/
theorem mem_of_isArithSLPFrom_input {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (i : Fin n) :
    MvPolynomial.X (x i) ∈ L := by
  have hi : i.val < L.length := lt_of_lt_of_le i.isLt hL.1
  rw [← hL.2.1 i hi]
  exact List.getElem_mem hi

private lemma isArithSLPFrom_append_singleton {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (P : MvPolynomial σ F)
    (hP : (∃ a : F, P = MvPolynomial.C a) ∨
      (∃ i : ℕ, ∃ hi : i < L.length, ∃ j : ℕ, ∃ hj : j < L.length, P = L[i] + L[j]) ∨
      (∃ i : ℕ, ∃ hi : i < L.length, ∃ j : ℕ, ∃ hj : j < L.length, P = L[i] * L[j])) :
    IsArithSLPFrom n x (L ++ [P]) := by
  have hlen := hL.1
  refine ⟨by simp; omega, fun i _ ↦ ?_, fun k hk hge ↦ ?_⟩
  · have hi : i.val < L.length := lt_of_lt_of_le i.isLt hlen
    rw [List.getElem_append_left hi]
    exact hL.2.1 i hi
  · simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [List.getElem_append_left hlt]
      rcases hL.2.2 k hlt hge with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨a, ha⟩
      · refine Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left (hi.trans hlt), List.getElem_append_left (hj.trans hlt)]
        exact hij
      · refine Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left (hi.trans hlt), List.getElem_append_left (hj.trans hlt)]
        exact hij
    · rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rcases hP with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨a, ha⟩
      · refine Or.inr (Or.inl ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left hi, List.getElem_append_left hj]; exact hij
      · refine Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩)
        rw [List.getElem_append_left hi, List.getElem_append_left hj]; exact hij

/-- Append a constant `C a` to an `IsArithSLPFrom`. -/
theorem IsArithSLPFrom.extend_const {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (a : F) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧
      MvPolynomial.C a ∈ L' :=
  ⟨L ++ [MvPolynomial.C a], isArithSLPFrom_append_singleton hL _ (Or.inl ⟨a, rfl⟩),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the sum `P + Q` of two elements already in `L`. -/
theorem IsArithSLPFrom.extend_add {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧ P + Q ∈ L' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ
  exact ⟨L ++ [L[i] + L[j]],
    isArithSLPFrom_append_singleton hL _ (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩)),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the product `P * Q` of two elements already in `L`. -/
theorem IsArithSLPFrom.extend_mul {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧ P * Q ∈ L' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ
  exact ⟨L ++ [L[i] * L[j]],
    isArithSLPFrom_append_singleton hL _ (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the difference `P - Q` of two elements already in `L` (`3` gates over a ring). -/
theorem IsArithSLPFrom.extend_sub {F : Type*} [CommRing F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 3 ∧ P - Q ∈ L' := by
  obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := hL.extend_const (-1 : F)
  obtain ⟨L₂, hL₂, hp₂, hl₂, hneg⟩ := hL₁.extend_mul hm₁ (hp₁.subset hQ)
  obtain ⟨L₃, hL₃, hp₃, hl₃, hsum⟩ := hL₂.extend_add (hp₂.subset (hp₁.subset hP)) hneg
  have heq : P + MvPolynomial.C (-1 : F) * Q = P - Q := by simp [sub_eq_add_neg]
  exact ⟨L₃, hL₃, hp₁.trans (hp₂.trans hp₃), by omega, heq ▸ hsum⟩

/-- Execute an arbitrary arithmetic circuit `c : Circuit (arithSignature F) p q` on inputs
`inp : Fin p → MvPolynomial σ F` already present in `L`, appending exactly `c.size` entries. -/
theorem IsArithSLPFrom.extend_circuit {F : Type*} [CommSemiring F] {σ : Type*}
    {n p q : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (c : Circuit (arithSignature F) p q) (inp : Fin p → MvPolynomial σ F)
    (hinp : ∀ i, inp i ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + c.size ∧
      ∀ j : Fin q, c.eval (arithInterpretationWith F MvPolynomial.C) inp j ∈ L' := by
  have hprog : ∀ {g : ℕ} (prog : Program (arithSignature F) p g),
      ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + g ∧
        ∀ w : Wire p g, prog.trace (arithInterpretationWith F MvPolynomial.C) inp w ∈ L' := by
    intro g prog
    induction prog with
    | empty =>
      refine ⟨L, hL, List.prefix_refl L, by simp, fun w ↦ ?_⟩
      cases w with
      | input i => simpa using hinp i
      | gate j => exact j.elim0
    | @gate g prog line ih =>
      obtain ⟨L₁, hL₁, hp₁, hl₁, htr₁⟩ := ih
      rcases line with ⟨op, wires⟩
      cases op with
      | const a =>
        obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
        refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun w ↦ ?_⟩
        cases w using Wire.lastCases with
        | castSucc w' => rw [Program.trace_gate_castSucc]; exact hp₂.subset (htr₁ w')
        | last =>
          rw [Program.trace_gate_last]
          simpa [arithInterpretationWith] using hca
      | add =>
        obtain ⟨L₂, hL₂, hp₂, hl₂, hadd⟩ := hL₁.extend_add (htr₁ (wires 0)) (htr₁ (wires 1))
        refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun w ↦ ?_⟩
        cases w using Wire.lastCases with
        | castSucc w' => rw [Program.trace_gate_castSucc]; exact hp₂.subset (htr₁ w')
        | last =>
          rw [Program.trace_gate_last]
          simpa [arithInterpretationWith] using hadd
      | mul =>
        obtain ⟨L₂, hL₂, hp₂, hl₂, hmul⟩ := hL₁.extend_mul (htr₁ (wires 0)) (htr₁ (wires 1))
        refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun w ↦ ?_⟩
        cases w using Wire.lastCases with
        | castSucc w' => rw [Program.trace_gate_castSucc]; exact hp₂.subset (htr₁ w')
        | last =>
          rw [Program.trace_gate_last]
          simpa [arithInterpretationWith] using hmul
  obtain ⟨L', hL', hp, hl, htr⟩ := hprog c.program
  exact ⟨L', hL', hp, hl, fun j ↦ htr (c.outputs j)⟩

/-- Convert an `IsArithSLPFrom n x L` into a multi-output `Circuit (arithSignature F) n q` of
exact gate count `L.length - n` computing any `q` target polynomials in `L`. -/
theorem IsArithSLPFrom.toCircuit {F : Type*} [CommSemiring F] {σ : Type*}
    {n q : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (out : Fin q → MvPolynomial σ F) (hout : ∀ j, out j ∈ L) :
    ∃ c : Circuit (arithSignature F) n q,
      c.size = L.length - n ∧
      ∀ j : Fin q, MvPolynomial.rename x (c.polynomial j) = out j := by
  classical
  have hL_len := hL.1
  have hbuild : ∀ (g : ℕ) (hg : n + g ≤ L.length),
      ∃ prog : Program (arithSignature F) n g,
        ∀ k (hk : k < n + g),
          let w : Wire n g := if h : k < n then .input ⟨k, h⟩ else .gate ⟨k - n, by omega⟩
          MvPolynomial.rename x
            (prog.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X w) =
            L[k]'(lt_of_lt_of_le hk hg) := by
    intro g
    induction g with
    | zero =>
      intro hg
      refine ⟨.empty, fun k hk ↦ ?_⟩
      simp only [Nat.add_zero] at hk
      simp only [hk, ↓reduceDIte, Program.trace_input, MvPolynomial.rename_X]
      exact (hL.2.1 ⟨k, hk⟩ (lt_of_lt_of_le hk hL_len)).symm
    | succ g ih =>
      intro hg
      obtain ⟨prog, htr⟩ := ih (by omega)
      have hkn : n ≤ n + g := by omega
      have hlt : n + g < L.length := by omega
      let hwire (idx : ℕ) (hidx : idx < n + g) : Wire n g :=
        if h : idx < n then .input ⟨idx, h⟩ else .gate ⟨idx - n, by omega⟩
      have hline : ∃ line : Line (arithSignature F) n g,
          MvPolynomial.rename x
            (arithInterpretationWith F MvPolynomial.C line.op
              fun a ↦ prog.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X
                (line.wires a)) =
            L[n + g]'hlt := by
        rcases hL.2.2 (n + g) hlt hkn with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
        · refine ⟨⟨.const a, Fin.elim0⟩, ?_⟩
          simp [arithInterpretationWith, ha]
        · refine ⟨⟨.add, ![hwire i hi, hwire j hj]⟩, ?_⟩
          simp only [arithInterpretationWith, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, map_add, hij, hwire]
          rw [htr i hi, htr j hj]
        · refine ⟨⟨.mul, ![hwire i hi, hwire j hj]⟩, ?_⟩
          simp only [arithInterpretationWith, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, map_mul, hij, hwire]
          rw [htr i hi, htr j hj]
      obtain ⟨line, hline_eq⟩ := hline
      refine ⟨prog.gate line, fun k hk ↦ ?_⟩
      have hk' : k < n + g + 1 := hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt' | rfl
      · by_cases hkn' : k < n
        · simp only [hkn', ↓reduceDIte, Program.trace_input, MvPolynomial.rename_X]
          exact (hL.2.1 ⟨k, hkn'⟩ (lt_of_lt_of_le hkn' hL_len)).symm
        · have hkn_lt : k - n < g := by omega
          have hcast : (Wire.gate (⟨k - n, by omega⟩ : Fin (g + 1)) : Wire n (g + 1)) =
              Wire.castSucc (Wire.gate ⟨k - n, hkn_lt⟩) := rfl
          simp only [hkn', ↓reduceDIte, hcast, Program.trace_gate_castSucc]
          simpa [hkn'] using htr k hlt'
      · have hnot : ¬ n + g < n := by omega
        have hlast : (⟨n + g - n, by omega⟩ : Fin (g + 1)) = Fin.last g := Fin.ext (by simp)
        change MvPolynomial.rename x
          ((prog.gate line).trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X
            (if h : n + g < n then .input ⟨n + g, h⟩ else .gate ⟨n + g - n, by omega⟩)) =
          L[n + g]'hlt
        simp only [hnot, ↓reduceDIte, hlast, Program.trace_gate_last]
        exact hline_eq
  obtain ⟨prog, htr⟩ := hbuild (L.length - n) (by omega)
  have hidx : ∀ j : Fin q, ∃ k : ℕ, ∃ hk : k < L.length, L[k]'hk = out j := fun j ↦
    List.getElem_of_mem (hout j)
  choose idx hidx_lt hidx_eq using hidx
  let outWire : Fin q → Wire n (L.length - n) := fun j ↦
    if h : idx j < n then .input ⟨idx j, h⟩ else .gate ⟨idx j - n, by have := hidx_lt j; omega⟩
  refine ⟨⟨prog, outWire⟩, rfl, fun j ↦ ?_⟩
  have hlt' : idx j < n + (L.length - n) := by have := hidx_lt j; omega
  simpa [outWire, Circuit.polynomial, circuit_eval_eq, hidx_eq j] using htr (idx j) hlt'

/-- Every polynomial `P ∈ L` in an `IsArithSLPFrom n x L` satisfies `ComputedWithin P L.length`
and hence `arithCircuitSize P ≤ L.length`. -/
theorem IsArithSLPFrom.computedWithin {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P : MvPolynomial σ F} (hP : P ∈ L) :
    ComputedWithin P L.length := by
  obtain ⟨c, hsz, hc⟩ := hL.toCircuit (fun _ : Fin 1 ↦ P) (fun _ ↦ hP)
  exact ⟨n, x, c, by have := hL.1; omega, hc 0⟩

/-- Substituting any `n` polynomials already present in `L` into a `ComputedWithin P s` polynomial
on `Fin n` appends at most `s` entries to `L`. -/
theorem IsArithSLPFrom.extend_aeval_computedWithin {F : Type*} [CommSemiring F] {σ : Type*}
    {n m : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P : MvPolynomial (Fin m) F} {s : ℕ} (hP : ComputedWithin P s)
    (sub : Fin m → MvPolynomial σ F) (hsub : ∀ j, sub j ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + s ∧
      MvPolynomial.aeval sub P ∈ L' := by
  obtain ⟨l, hl_steps, k₀, hk₀, hlk₀⟩ := hP.exists_steps
  have hrec : ∀ t ≤ s, ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + t ∧
      ∀ k < t, MvPolynomial.aeval sub (l k) ∈ L' := by
    intro t
    induction t with
    | zero => exact fun _ ↦ ⟨L, hL, List.prefix_refl L, le_rfl, fun _ h ↦ by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨L₁, hL₁, hp₁, hl₁, hmem₁⟩ := ih (by omega)
      have hnew : ∃ L₂, IsArithSLPFrom n x L₂ ∧ L₁ <+: L₂ ∧ L₂.length ≤ L₁.length + 1 ∧
          MvPolynomial.aeval sub (l t) ∈ L₂ := by
        rcases hl_steps t (by omega) with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ |
            ⟨i, hi, j, hj, hij⟩
        · exact ⟨L₁, hL₁, List.prefix_refl L₁, by omega,
            by rw [hi, MvPolynomial.aeval_X]; exact hp₁.subset (hsub i)⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
          exact ⟨L₂, hL₂, hp₂, by omega, by rw [ha, MvPolynomial.aeval_C]; exact hca⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hadd⟩ := hL₁.extend_add (hmem₁ i hi) (hmem₁ j hj)
          exact ⟨L₂, hL₂, hp₂, by omega, by rw [hij, map_add]; exact hadd⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hmul⟩ := hL₁.extend_mul (hmem₁ i hi) (hmem₁ j hj)
          exact ⟨L₂, hL₂, hp₂, by omega, by rw [hij, map_mul]; exact hmul⟩
      obtain ⟨L₂, hL₂, hp₂, hl₂, hmt⟩ := hnew
      refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hp₂.subset (hmem₁ k hlt)
      · exact hmt
  obtain ⟨L', hL', hp', hl', hmem'⟩ := hrec s le_rfl
  exact ⟨L', hL', hp', hl', hlk₀ ▸ hmem' k₀ hk₀⟩

/-! ### Monotonicity and doubling bounds for `polyMulComplexity` -/

/-- Monotonicity of `polyMulComplexity` up to one constant-zero gate:
`polyMulComplexity F m₁ ≤ polyMulComplexity F m₂ + 1` whenever `m₁ ≤ m₂`. -/
theorem polyMulComplexity_le_add_one (F : Type*) [CommSemiring F] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    polyMulComplexity F m₁ ≤ polyMulComplexity F m₂ + 1 := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m₂
  let g0 : Circuit (arithSignature F) (2 * (m₁ + 1)) 1 :=
    Circuit.oneGate (σ := arithSignature F) (.const 0) Fin.elim0
  let pad : Circuit (arithSignature F) (2 * (m₁ + 1)) (2 * (m₂ + 1)) :=
    { program := g0.program
      outputs := fun i ↦
        if h1 : i.val < m₁ + 1 then .input ⟨i.val, by omega⟩
        else if h2 : m₂ + 1 ≤ i.val ∧ i.val < m₂ + 1 + (m₁ + 1) then
          .input ⟨m₁ + 1 + (i.val - (m₂ + 1)), by omega⟩
        else .gate ⟨0, by simp [g0]⟩ }
  let proj : Circuit (arithSignature F) (2 * m₂ + 1) (2 * m₁ + 1) :=
    Circuit.wiring (σ := arithSignature F)
      (fun k : Fin (2 * m₁ + 1) ↦ (⟨k.val, by omega⟩ : Fin (2 * m₂ + 1)))
  let c₁ : Circuit (arithSignature F) (2 * (m₁ + 1)) (2 * m₁ + 1) := (proj.comp c).comp pad
  have hcomp : c₁.Computes (arithInterpretation F) (polyMulTarget F m₁) := by
    intro ab
    funext k
    simp only [c₁, Circuit.eval_comp, proj, Circuit.eval_wiring, Function.comp_apply]
    rw [congrFun (hc (pad.eval (arithInterpretation F) ab)) ⟨k.val, by omega⟩]
    have hpad : ∀ i : Fin (2 * (m₂ + 1)),
        pad.eval (arithInterpretation F) ab i =
          if h1 : i.val < m₁ + 1 then ab ⟨i.val, by omega⟩
          else if h2 : m₂ + 1 ≤ i.val ∧ i.val < m₂ + 1 + (m₁ + 1) then
            ab ⟨m₁ + 1 + (i.val - (m₂ + 1)), by omega⟩
          else 0 := by
      intro i
      rw [circuit_eval_eq]
      dsimp only [pad]
      split_ifs
      · simp
      · simp
      · change g0.eval (arithInterpretation F) ab 0 = 0
        simp [g0, Circuit.eval_oneGate, arithInterpretation, arithInterpretationWith]
    rw [polyMulTarget_eq_coeff_mul, polyMulTarget_eq_coeff_mul]
    have hpoly_eq (f : Fin (m₂ + 1) → F) (g : Fin (m₁ + 1) → F)
        (hfg : ∀ i : Fin (m₂ + 1),
          f i = if hi : i.val < m₁ + 1 then g ⟨i.val, hi⟩ else 0) :
        (∑ i : Fin (m₂ + 1), Polynomial.monomial i.val (f i)) =
          ∑ i : Fin (m₁ + 1), Polynomial.monomial i.val (g i) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
      change (∑ i : Fin (m₂ + 1), Polynomial.monomial i.val (f i)).coeff d =
        (∑ i : Fin (m₁ + 1), Polynomial.monomial i.val (g i)).coeff d
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hfg]
      by_cases hd : d < m₁ + 1
      · rw [Finset.sum_eq_single ⟨d, by omega⟩, Finset.sum_eq_single ⟨d, hd⟩]
        · simp [hd]
        · exact fun b _ hbd ↦ by simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
        · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
        · exact fun b _ hbd ↦ by simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
        · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · exact fun b _ ↦ by simp [show b.val ≠ d by omega]
        · intro b _
          by_cases hbd : b.val = d
          · simp [hbd, hd]
          · simp [hbd]
    have hA := hpoly_eq (fun i ↦ pad.eval (arithInterpretation F) ab ⟨i.val, by omega⟩)
      (fun i ↦ ab ⟨i.val, by omega⟩) fun i ↦ by
        rw [hpad]
        by_cases hi : i.val < m₁ + 1
        · simp [hi]
        · simp [hi, show ¬ m₂ < i.val by omega]
    have hB := hpoly_eq (fun j ↦ pad.eval (arithInterpretation F) ab ⟨m₂ + 1 + j.val, by omega⟩)
      (fun j ↦ ab ⟨m₁ + 1 + j.val, by omega⟩) fun j ↦ by
        rw [hpad]
        by_cases hj : j.val < m₁ + 1
        · simp [hj, show ¬ m₂ + 1 + j.val < m₁ + 1 by omega,
            show m₂ + 1 ≤ m₂ + 1 + j.val ∧ m₂ + 1 + j.val < m₂ + 1 + (m₁ + 1) by omega]
        · simp [hj, show ¬ m₂ + 1 + j.val < m₁ + 1 by omega]
    rw [hA, hB]
  refine Nat.sInf_le ⟨c₁, hcomp, ?_⟩
  simp only [c₁, Circuit.size_comp, proj, Circuit.size_wiring, hsize, pad, g0, Circuit.size_oneGate]
  omega

/-- Monotonicity of `polyMulComplexity`: `M(m₁) ≤ 2 * M(m₂)` whenever `m₁ ≤ m₂` over a nontrivial
semiring. -/
theorem polyMulComplexity_le_two_mul (F : Type*) [CommSemiring F] [Nontrivial F]
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    polyMulComplexity F m₁ ≤ 2 * polyMulComplexity F m₂ := by
  have h1 := polyMulComplexity_le_add_one F h
  have h2 := one_le_polyMulComplexity F m₂
  omega

private theorem IsArithSLPFrom.extend_add_family {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {k : ℕ} (a b : Fin k → MvPolynomial σ F) (ha : ∀ j, a j ∈ L) (hb : ∀ j, b j ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + k ∧
      ∀ j : Fin k, a j + b j ∈ L' := by
  induction k with
  | zero => exact ⟨L, hL, List.prefix_refl L, by omega, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨La, hLa, hpa, hla, hma⟩ := ih (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc)
      (fun j ↦ ha j.castSucc) (fun j ↦ hb j.castSucc)
    obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ :=
      hLa.extend_add (hpa.subset (ha (Fin.last k))) (hpa.subset (hb (Fin.last k)))
    refine ⟨Lb, hLb, hpa.trans hpb, by omega, Fin.lastCases hmb fun j ↦ hpb.subset (hma j)⟩

/-- Doubling bound for polynomial multiplication over a characteristic-zero field:
`polyMulComplexity F (2 * m + 1) ≤ 6 * polyMulComplexity F m`. -/
theorem polyMulComplexity_two_mul_add_one (F : Type*) [Field F] [CharZero F] (m : ℕ) :
    polyMulComplexity F (2 * m + 1) ≤ 6 * polyMulComplexity F m := by
  classical
  obtain ⟨c, hc_sz, hc_alg⟩ := exists_circuit_polyMulTarget_algebra F m
  let N := 2 * (2 * m + 2)
  let R := MvPolynomial (Fin N) F
  let L₀ : List R := (List.finRange N).map fun i ↦ MvPolynomial.X i
  have hL₀ : IsArithSLPFrom N id L₀ := isArithSLPFrom_inputs N id
  have hmemX (i : Fin N) : (MvPolynomial.X i : R) ∈ L₀ := mem_of_isArithSLPFrom_input hL₀ i
  let mkInp (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ N) (hb : bOff + m + 1 ≤ N) :
      Fin (2 * (m + 1)) → R := fun i ↦
    if hi : i.val < m + 1 then MvPolynomial.X ⟨aOff + i.val, by omega⟩
    else MvPolynomial.X ⟨bOff + (i.val - (m + 1)), by omega⟩
  have hmkInp {aOff bOff : ℕ} {ha : aOff + m + 1 ≤ N} {hb : bOff + m + 1 ≤ N} :
      ∀ i, mkInp aOff bOff ha hb i ∈ L₀ := fun i ↦ by
    dsimp only [mkInp]
    split_ifs <;> exact hmemX _
  let inp00 := mkInp 0 (2 * m + 2) (by omega) (by omega)
  let inp01 := mkInp 0 (3 * m + 3) (by omega) (by omega)
  let inp10 := mkInp (m + 1) (2 * m + 2) (by omega) (by omega)
  let inp11 := mkInp (m + 1) (3 * m + 3) (by omega) (by omega)
  obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ :=
    hL₀.extend_circuit c inp00 (hmkInp (ha := by omega) (hb := by omega))
  obtain ⟨L₂, hL₂, hp₂, hl₂, hm₂⟩ :=
    hL₁.extend_circuit c inp01 (fun i ↦ hp₁.subset (hmkInp (ha := by omega) (hb := by omega) i))
  obtain ⟨L₃, hL₃, hp₃, hl₃, hm₃⟩ :=
    hL₂.extend_circuit c inp10
      (fun i ↦ hp₂.subset (hp₁.subset (hmkInp (ha := by omega) (hb := by omega) i)))
  obtain ⟨L₄, hL₄, hp₄, hl₄, hm₄⟩ :=
    hL₃.extend_circuit c inp11
      (fun i ↦ hp₃.subset (hp₂.subset (hp₁.subset (hmkInp (ha := by omega) (hb := by omega) i))))
  let P00 := polyMulTarget R m inp00
  let P01 := polyMulTarget R m inp01
  let P10 := polyMulTarget R m inp10
  let P11 := polyMulTarget R m inp11
  have hP {inp : Fin (2 * (m + 1)) → R} {L' : List R} (hp : L' <+: L₄)
      (hm : ∀ j : Fin (2 * m + 1),
        c.eval (arithInterpretationWith F (algebraMap F R)) inp j ∈ L')
      (j : Fin (2 * m + 1)) : polyMulTarget R m inp j ∈ L₄ := by
    have h1 := hm j
    rw [hc_alg] at h1
    exact hp.subset h1
  have hP00 (j : Fin (2 * m + 1)) : P00 j ∈ L₄ := hP (hp₂.trans (hp₃.trans hp₄)) hm₁ j
  have hP01 (j : Fin (2 * m + 1)) : P01 j ∈ L₄ := hP (hp₃.trans hp₄) hm₂ j
  have hP10 (j : Fin (2 * m + 1)) : P10 j ∈ L₄ := hP hp₄ hm₃ j
  have hP11 (j : Fin (2 * m + 1)) : P11 j ∈ L₄ := hP (List.prefix_refl L₄) hm₄ j
  -- Combine `P00, P01, P10, P11` in `4 * m + 1` additions via three family-addition steps.
  obtain ⟨L₅a, hL₅a, hp₅a, hl₅a, hm₅a⟩ := hL₄.extend_add_family P01 P10 hP01 hP10
  obtain ⟨L₅b, hL₅b, hp₅b, hl₅b, hm₅b⟩ := hL₅a.extend_add_family
    (fun j : Fin m ↦ P00 ⟨m + 1 + j.val, by omega⟩)
    (fun j : Fin m ↦ P01 ⟨j.val, by omega⟩ + P10 ⟨j.val, by omega⟩)
    (fun j ↦ hp₅a.subset (hP00 _)) (fun j ↦ hm₅a ⟨j.val, by omega⟩)
  obtain ⟨L₅, hL₅, hp₅, hl₅, hm₅⟩ := hL₅b.extend_add_family
    (fun j : Fin m ↦ P01 ⟨m + 1 + j.val, by omega⟩ + P10 ⟨m + 1 + j.val, by omega⟩)
    (fun j : Fin m ↦ P11 ⟨j.val, by omega⟩)
    (fun j ↦ hp₅b.subset (hm₅a ⟨m + 1 + j.val, by omega⟩))
    (fun j ↦ hp₅b.subset (hp₅a.subset (hP11 _)))
  let slice (off : ℕ) (h : off + m + 1 ≤ N) : Polynomial R :=
    ∑ i : Fin (m + 1), Polynomial.monomial i.val (MvPolynomial.X ⟨off + i.val, by omega⟩)
  have hslice_coeff (off : ℕ) (h : off + m + 1 ≤ N) (d : ℕ) :
      (slice off h).coeff d =
        if hd : d < m + 1 then MvPolynomial.X ⟨off + d, by omega⟩ else 0 := by
    simp only [slice, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hd : d < m + 1
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp [hd]
      · exact fun b _ hbd ↦ by simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    · simp only [hd, ↓reduceDIte]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]
  have hsplit (off : ℕ) (h : off + 2 * m + 2 ≤ N) :
      (∑ i : Fin (2 * m + 2),
        Polynomial.monomial i.val (MvPolynomial.X ⟨off + i.val, by omega⟩ : R)) =
      slice off (by omega) + Polynomial.X ^ (m + 1) * slice (off + m + 1) (by omega) := by
    ext d
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_monomial, hslice_coeff]
    by_cases hd : d < 2 * m + 2
    · rw [Finset.sum_eq_single ⟨d, hd⟩]
      · by_cases hdm : d < m + 1
        · simp [hdm, show ¬ m + 1 ≤ d by omega]
        · simp [hdm, show m + 1 ≤ d by omega, show d - (m + 1) < m + 1 by omega,
            show off + m + 1 + (d - (m + 1)) = off + d by omega]
      · exact fun b _ hbd ↦ by simp [show b.val ≠ d from fun he ↦ hbd (Fin.ext he)]
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero fun b _ ↦ by simp [show b.val ≠ d by omega]]
      simp [show ¬ d < m + 1 by omega, show ¬ d - (m + 1) < m + 1 by omega]
  have hcoeff_mk (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ N) (hb : bOff + m + 1 ≤ N)
      (j : Fin (2 * m + 1)) :
      polyMulTarget R m (mkInp aOff bOff ha hb) j =
        (slice aOff ha * slice bOff hb).coeff j.val := by
    rw [polyMulTarget_eq_coeff_mul]
    refine congrArg (fun p : Polynomial R ↦ p.coeff j.val) (congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun i _ ↦ by dsimp only [mkInp]; rw [dite_eq_left i.isLt])
      (Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [mkInp]
        rw [dite_eq_right (show ¬ m + 1 + i.val < m + 1 by omega)]
        exact congrArg (Polynomial.monomial i.val)
          (congrArg MvPolynomial.X (Fin.ext (by dsimp; omega)))))
  have hmul_zero (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ N) (hb : bOff + m + 1 ≤ N)
      (d : ℕ) (hd : 2 * m < d) : (slice aOff ha * slice bOff hb).coeff d = 0 := by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hs := Finset.mem_antidiagonal.mp hp
    by_cases h1 : m < p.1
    · rw [hslice_coeff aOff ha, dite_eq_right (by omega), zero_mul]
    · rw [hslice_coeff bOff hb, dite_eq_right (by omega), mul_zero]
  have hout_mem : ∀ k : Fin (2 * (2 * m + 1) + 1),
      polyMulTarget R (2 * m + 1) MvPolynomial.X k ∈ L₅ := by
    let Alo := slice 0 (by omega)
    let Ahi := slice (m + 1) (by omega)
    let Blo := slice (2 * m + 2) (by omega)
    let Bhi := slice (3 * m + 3) (by omega)
    have hA_split : (∑ i : Fin (2 * m + 2),
          Polynomial.monomial i.val (MvPolynomial.X ⟨i.val, by omega⟩ : R)) =
        Alo + Polynomial.X ^ (m + 1) * Ahi := by
      simpa only [Nat.zero_add] using hsplit 0 (by omega)
    have hB_split : (∑ j : Fin (2 * m + 2),
          Polynomial.monomial j.val (MvPolynomial.X ⟨2 * m + 2 + j.val, by omega⟩ : R)) =
        Blo + Polynomial.X ^ (m + 1) * Bhi := by
      simpa only [show 2 * m + 2 + m + 1 = 3 * m + 3 by omega] using hsplit (2 * m + 2) (by omega)
    have hexpand : (Alo + Polynomial.X ^ (m + 1) * Ahi) * (Blo + Polynomial.X ^ (m + 1) * Bhi) =
        Alo * Blo + Polynomial.X ^ (m + 1) * (Alo * Bhi + Ahi * Blo) +
          Polynomial.X ^ (2 * m + 2) * (Ahi * Bhi) := by
      rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, pow_add]
      ring
    intro k
    rw [polyMulTarget_eq_coeff_mul, hA_split, hB_split, hexpand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    by_cases h1 : k.val ≤ m
    · have heq := (hcoeff_mk 0 (2 * m + 2) (by omega) (by omega) ⟨k.val, by omega⟩).symm
      simpa [show ¬ m + 1 ≤ k.val by omega, show ¬ 2 * m + 2 ≤ k.val by omega, Alo, Blo, heq]
        using hp₅.subset (hp₅b.subset (hp₅a.subset (hP00 ⟨k.val, by omega⟩)))
    · by_cases h2 : k.val ≤ 2 * m
      · have hmem := hp₅.subset (hm₅b ⟨k.val - (m + 1), by omega⟩)
        simpa [P00, P01, P10, inp00, inp01, inp10, hcoeff_mk, show m + 1 ≤ k.val by omega,
          show ¬ 2 * m + 2 ≤ k.val by omega, show m + 1 + (k.val - (m + 1)) = k.val by omega,
          Alo, Ahi, Blo, Bhi] using hmem
      · by_cases h3 : k.val = 2 * m + 1
        · have hmem := hp₅.subset (hp₅b.subset (hm₅a ⟨m, by omega⟩))
          simpa [P01, P10, inp01, inp10, hcoeff_mk, hmul_zero 0 (2 * m + 2) _ _ k.val (by omega),
            show m + 1 ≤ k.val by omega, show ¬ 2 * m + 2 ≤ k.val by omega,
            show k.val - (m + 1) = m by omega, Alo, Ahi, Blo, Bhi] using hmem
        · by_cases h4 : k.val ≤ 3 * m + 1
          · have hmem := hm₅ ⟨k.val - (2 * m + 2), by omega⟩
            simpa [P01, P10, P11, inp01, inp10, inp11, hcoeff_mk,
              hmul_zero 0 (2 * m + 2) _ _ k.val (by omega),
              show m + 1 ≤ k.val by omega, show 2 * m + 2 ≤ k.val by omega,
              show m + 1 + (k.val - (2 * m + 2)) = k.val - (m + 1) by omega,
              Alo, Ahi, Blo, Bhi] using hmem
          · have hmem := hp₅.subset (hp₅b.subset (hp₅a.subset
              (hP11 ⟨k.val - (2 * m + 2), by omega⟩)))
            simpa [P11, inp11, hcoeff_mk, hmul_zero 0 (2 * m + 2) _ _ k.val (by omega),
              hmul_zero 0 (3 * m + 3) _ _ (k.val - (m + 1)) (by omega),
              hmul_zero (m + 1) (2 * m + 2) _ _ (k.val - (m + 1)) (by omega),
              show m + 1 ≤ k.val by omega, show 2 * m + 2 ≤ k.val by omega,
              Alo, Ahi, Blo, Bhi] using hmem
  obtain ⟨cBig, hcBig_sz, hcBig_poly⟩ := hL₅.toCircuit _ hout_mem
  have hcomp : cBig.Computes (arithInterpretation F) (polyMulTarget F (2 * m + 1)) := by
    intro ab
    funext k
    have hp := hcBig_poly k
    simp only [MvPolynomial.rename_id, AlgHom.id_apply] at hp
    have hev := cBig.eval_arithInterpretationWith_mvPolynomial id ab k
    change MvPolynomial.eval ab (cBig.polynomial k) = cBig.eval (arithInterpretation F) ab k at hev
    rw [← hev, hp]
    simp only [polyMulTarget_eq_sum, map_sum, map_mul, MvPolynomial.eval_X]
  have hsz_le : cBig.size ≤ 6 * polyMulComplexity F m := by
    have hL₀_len : L₀.length = N := by simp [L₀]
    have h2m : 2 * m + 1 ≤ polyMulComplexity F m := two_mul_add_one_le_polyMulComplexity F m
    omega
  exact (Nat.sInf_le (s := {s | ∃ c : Circuit (arithSignature F) (2 * (2 * m + 1 + 1))
      (2 * (2 * m + 1) + 1), c.Computes (arithInterpretation F) (polyMulTarget F (2 * m + 1)) ∧
      c.size = s}) ⟨cBig, hcomp, rfl⟩).trans hsz_le

/-- Doubling bound for polynomial multiplication over a characteristic-zero field:
`polyMulComplexity F (2 * m) ≤ 7 * polyMulComplexity F m`. -/
theorem polyMulComplexity_two_mul (F : Type*) [Field F] [CharZero F] (m : ℕ) :
    polyMulComplexity F (2 * m) ≤ 7 * polyMulComplexity F m := by
  have h1 := polyMulComplexity_le_add_one F (show 2 * m ≤ 2 * m + 1 by omega)
  have h2 := polyMulComplexity_two_mul_add_one F m
  have h3 := one_le_polyMulComplexity F m
  omega

end Cslib.Circuits.Arithmetic
