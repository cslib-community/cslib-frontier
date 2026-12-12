/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.BooleanAnalysis.OrDegree
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Foundations.Data.Finsupp.SumLeTwo
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.TotalDegree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Degree at most 2 does not weakly represent `OR` on 21 variables over `ZMod 6`

A step of [TardosBarrington1998], §3. That section records that the argument of the paper
makes 21 variables impossible for a quadratic weak representation of `OR` modulo 6, by
constructing sets of size at most `s₁ = 5`, `s₂ = 7` and `s₃ = 9`. The theorem here is that
step for an arbitrary index type: at most 20 coordinates.

It is not the paper's `Ω(log n)` bound, tracked in
[#14022](https://github.com/cslib-community/cslib-frontier/issues/14022), and not the ad hoc
refinement in the same section that improves the first block from 5 to 3 and the variable
count from 20 to 18. That refinement is tracked in
[#13965](https://github.com/cslib-community/cslib-frontier/issues/13965).

## Main definitions

* `Cslib.Circuits.Boolean.Mod6.WeaklyRepresentsOR`: the value at the origin differs from the
  value at every nonempty Boolean point.

## Main results

* `Cslib.Circuits.Boolean.Mod6.card_le_of_weakOR_mod6_deg_two`: a polynomial over `ZMod 6` of
  total degree at most 2 that weakly represents `OR` has at most 20 variables.

## References

* [G. Tardos and D. A. Mix Barrington, *A lower bound on the mod 6 degree of the OR
  function*][TardosBarrington1998]
-/

public section

namespace Cslib.Circuits.Boolean.Mod6

open Finset MvPolynomial Cslib.BitString

variable {ι : Type*} [DecidableEq ι]

/-- `P` weakly represents `OR`: its value at the origin differs from its value at every
nonempty Boolean point. The point of `V` is `1` on `V` and `0` elsewhere. -/
abbrev WeaklyRepresentsOR {κ : Type*} [DecidableEq κ] {R : Type*} [CommSemiring R]
    (P : MvPolynomial κ R) : Prop :=
  ∀ V : Finset κ, V ≠ ∅ →
    eval (fun i => if i ∈ V then (1 : R) else 0) P ≠ eval (fun _ => (0 : R)) P

/-- The Boolean point of a set, as bits in `R`. -/
private abbrev pt {R : Type*} [Zero R] [One R] (V : Finset ι) : ι → R :=
  fun i => bitVal R (decide (i ∈ V))

private lemma pt_empty {R : Type*} [CommRing R] :
    (pt (∅ : Finset ι) : ι → R) = fun _ => 0 := by
  funext i
  simp [pt, bitVal]

omit [DecidableEq ι] in
/-- A value modulo `m * n` vanishes exactly when both Chinese-remainder components do. -/
private theorem zmod_mul_eq_zero_iff {m n : ℕ} (h : m.Coprime n)
    (x : ZMod (m * n)) :
    x = 0 ↔ (ZMod.cast x : ZMod m) = 0 ∧ (ZMod.cast x : ZMod n) = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hm, hn⟩
    apply (ZMod.chineseRemainder h).injective
    rw [map_zero]
    ext
    · simpa [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.fst_zmod_cast] using hm
    · simpa [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.snd_zmod_cast] using hn

/-- The Boolean point of `x` on the coordinates of `S`, as a subset of `ι`. -/
private def liftedPoint (S : Finset ι) (x : {i // i ∈ S} → Bool) : Finset ι :=
  (supportEquiv x).map ⟨Subtype.val, Subtype.val_injective⟩

private lemma liftedPoint_eq_empty_iff (S : Finset ι) (x : {i // i ∈ S} → Bool) :
    liftedPoint S x = ∅ ↔ ¬ ∃ i, x i = true := by
  simp [liftedPoint, map_eq_empty, supportEquiv_apply, filter_eq_empty_iff, not_exists]

private lemma mem_liftedPoint {S : Finset ι} {x : {i // i ∈ S} → Bool} {i : ι} (hi : i ∈ S) :
    i ∈ liftedPoint S x ↔ x ⟨i, hi⟩ = true := by
  constructor
  · intro hiV
    rw [liftedPoint, mem_map] at hiV
    obtain ⟨s, hs, hsval⟩ := hiV
    have hseq : s = ⟨i, hi⟩ := Subtype.ext hsval
    rw [mem_supportEquiv] at hs
    simpa [hseq] using hs
  · intro hx
    rw [liftedPoint, mem_map]
    exact ⟨⟨i, hi⟩, by rw [mem_supportEquiv]; exact hx, rfl⟩

private lemma eval_subcube_coord {p : ℕ} {S : Finset ι} (x : {i // i ∈ S} → Bool) (i : ι) :
    eval (bitPoint x) (if hi : i ∈ S then (X ⟨i, hi⟩ : MvPolynomial _ (ZMod p)) else 0) =
      pt (liftedPoint S x) i := by
  by_cases hi : i ∈ S
  · simp only [hi, dite_true, eval_X, bitPoint, pt, bitVal]
    cases hxi : x ⟨i, hi⟩ <;> simp [hxi, mem_liftedPoint hi]
  · have hnot : i ∉ liftedPoint S x := by
      intro hiV
      obtain ⟨s, _, hs⟩ := mem_map.mp hiV
      exact hi (hs.symm ▸ s.property)
    simp [hi, pt, bitVal, hnot]

private lemma eval_prod_indicator {p : ℕ} [Fact p.Prime] {k : ℕ} (V : Finset ι)
    (f : Fin k → MvPolynomial ι (ZMod p)) :
    eval (pt V) (∏ j, (1 - (f j) ^ (p - 1))) =
      if ∀ j, eval (pt V) (f j) = 0 then (1 : ZMod p) else 0 := by
  simp only [map_prod]
  by_cases hall : ∀ j, eval (pt V) (f j) = 0
  · rw [ite_eq_left hall]
    refine prod_eq_one fun j _ => ?_
    rw [eval_sub, map_one, eval_pow, ZMod.pow_card_sub_one, ite_eq_right (not_not_intro (hall j))]
    ring
  · obtain ⟨j0, hj0⟩ := not_forall.mp hall
    have hzero : eval (pt V) (1 - (f j0) ^ (p - 1)) = 0 := by
      rw [eval_sub, map_one, eval_pow, ZMod.pow_card_sub_one, ite_eq_left hj0, sub_self]
    rw [prod_eq_zero (mem_univ j0) hzero, ite_eq_right hall]

/-- On the subcube of `S`, `1 - ∏ (1 - f^(p-1))` agrees with `OR` after the variables
outside `S` are sent to `0`. -/
private lemma eval_subcube_commonZero {p : ℕ} [Fact p.Prime] {k : ℕ}
    (S : Finset ι) (f : Fin k → MvPolynomial ι (ZMod p))
    (h : ∀ V ⊆ S, (∀ j, eval (pt V) (f j) = 0) ↔ V = ∅) :
    ∀ x : {i // i ∈ S} → Bool,
      eval (bitPoint x) (aeval (fun i => if hi : i ∈ S then X ⟨i, hi⟩ else 0)
        ((1 : MvPolynomial ι (ZMod p)) - ∏ j, (1 - (f j) ^ (p - 1)))) =
        bitVal (ZMod p) (decide (∃ i, x i = true)) := by
  intro x
  let V : Finset ι := liftedPoint S x
  let g : ι → MvPolynomial {i // i ∈ S} (ZMod p) :=
    fun i => if hi : i ∈ S then X ⟨i, hi⟩ else 0
  rw [← aeval_eq_eval, comp_aeval_apply (f := g) (aeval (bitPoint x))]
  simp only [aeval_eq_eval]
  have harg : (fun i => eval (bitPoint x) (g i)) = pt V := by
    funext i
    exact eval_subcube_coord x i
  rw [harg]
  have hprod := eval_prod_indicator (p := p) V f
  have hiff := h V (by
    intro i hi
    have hi' : i ∈ liftedPoint S x := by simpa [V] using hi
    rw [liftedPoint, mem_map] at hi'
    obtain ⟨s, _, hs⟩ := hi'
    exact hs.symm ▸ s.property)
  have hQ : eval (pt V) (1 - ∏ j, (1 - (f j) ^ (p - 1))) =
      if V = ∅ then 0 else 1 := by
    by_cases hall : ∀ j, eval (pt V) (f j) = 0
    · rw [eval_sub, map_one, hprod, ite_eq_left hall, hiff.mp hall]
      simp
    · have hne : V ≠ ∅ := fun hempty => hall (hiff.mpr hempty)
      rw [eval_sub, map_one, hprod, ite_eq_right hall]
      simp [hne]
  rw [hQ]
  by_cases hex : ∃ i, x i = true
  · have hne : V ≠ ∅ := by
      intro hempty
      exact (liftedPoint_eq_empty_iff S x).mp (by simpa [V] using hempty) hex
    rw [ite_eq_right hne]
    simp [hex, bitVal]
  · have hempty : V = ∅ :=
      (liftedPoint_eq_empty_iff S x).mpr (by simpa using hex)
    rw [ite_eq_left hempty]
    simp [hex, bitVal]

/-- If the only Boolean point of `S` at which every `f j` vanishes is the origin, then
`|S| ≤ ∑ j, (p - 1) * (f j).totalDegree`. -/
private theorem card_le_of_commonBooleanZero {p : ℕ} [Fact p.Prime] {k : ℕ}
    (S : Finset ι) (f : Fin k → MvPolynomial ι (ZMod p))
    (h : ∀ V ⊆ S, (∀ j, eval (pt V) (f j) = 0) ↔ V = ∅) :
    S.card ≤ ∑ j : Fin k, (p - 1) * (f j).totalDegree := by
  let Q : MvPolynomial ι (ZMod p) := 1 - ∏ j, (1 - (f j) ^ (p - 1))
  have hQdeg : Q.totalDegree ≤ ∑ j : Fin k, (p - 1) * (f j).totalDegree := by
    total_degree
  let g : ι → MvPolynomial {i // i ∈ S} (ZMod p) :=
    fun i => if hi : i ∈ S then X ⟨i, hi⟩ else 0
  have hdegR : (aeval g Q).totalDegree ≤ Q.totalDegree := by
    total_degree
  have hcard := card_le_totalDegree_of_eval_eq_or (p := aeval g Q) (by
    simpa [g, Q] using eval_subcube_commonZero S f h)
  have hcoe : Fintype.card {i // i ∈ S} = S.card := Fintype.card_coe S
  rw [hcoe] at hcard
  exact hcard.trans (hdegR.trans hQdeg)

/-- A common Boolean zero on `S` exists once the degree bound is smaller than `|S|`. -/
private theorem exists_commonBooleanZero {p : ℕ} [Fact p.Prime] {k : ℕ}
    (S : Finset ι) (f : Fin k → MvPolynomial ι (ZMod p))
    (h0 : ∀ j, eval (pt (∅ : Finset ι)) (f j) = 0)
    (hcard : ∑ j : Fin k, (p - 1) * (f j).totalDegree < S.card) :
    ∃ V ⊆ S, V.Nonempty ∧ ∀ j, eval (pt V) (f j) = 0 := by
  by_contra hnone
  have hiff : ∀ V ⊆ S, (∀ j, eval (pt V) (f j) = 0) ↔ V = ∅ := by
    intro V hV
    constructor
    · intro hz
      by_contra hne
      exact hnone ⟨V, hV, nonempty_of_ne_empty hne, hz⟩
    · rintro rfl
      exact h0
  have hle := card_le_of_commonBooleanZero S f hiff
  omega

/-- Polarization `P(X + a) - P(X) - (P(a) - P(0))`. For total degree at most 2 this is
degree at most 1 and additive in `a`. -/
private noncomputable def polarize {R : Type*} [CommRing R] (a : ι → R)
    (P : MvPolynomial ι R) : MvPolynomial ι R :=
  shift a P - P - C (eval a P - eval (fun _ => (0 : R)) P)

omit [DecidableEq ι] in
private lemma polarize_add {R : Type*} [CommRing R] (a : ι → R)
    (P Q : MvPolynomial ι R) :
    polarize a (P + Q) = polarize a P + polarize a Q := by
  simp only [polarize, map_add, map_sub, sub_sub]
  abel

omit [DecidableEq ι] in
private lemma polarize_finsetSum {R : Type*} [CommRing R] (a : ι → R)
    (s : Finset (ι →₀ ℕ)) (c : (ι →₀ ℕ) → R) :
    polarize a (∑ m ∈ s, monomial m (c m)) =
      ∑ m ∈ s, polarize a (monomial m (c m)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polarize, shift]
  | @insert m s hm ih => rw [sum_insert hm, sum_insert hm, polarize_add, ih]

omit [DecidableEq ι] in
private lemma polarize_const {R : Type*} [CommRing R] (a : ι → R) (c : R) :
    polarize a (C c) = 0 := by
  simp [polarize, shift]

omit [DecidableEq ι] in
private lemma polarize_X {R : Type*} [CommRing R] (a : ι → R) (i : ι) (c : R) :
    polarize a (C c * X i) = 0 := by
  have hexp : aeval (fun t => X t + C (a t)) (C c * X i) = C c * (X i + C (a i)) := by
    simp [map_mul, aeval_X]
  rw [polarize, shift, hexp]
  simp [eval_mul, eval_C, eval_X, C_mul]
  ring

omit [DecidableEq ι] in
private lemma polarize_X_mul {R : Type*} [CommRing R] (a : ι → R) {i j : ι}
    (c : R) : polarize a (C c * X i * X j) = C (c * a j) * X i + C (c * a i) * X j := by
  have hexp : aeval (fun t => X t + C (a t)) (C c * X i * X j) =
      C c * (X i + C (a i)) * (X j + C (a j)) := by
    simp [map_mul, aeval_X]
  rw [polarize, shift, hexp]
  simp [eval_mul, eval_C, eval_X, C_mul, mul_add, add_mul, mul_assoc, add_comm, add_left_comm]
  ring

omit [DecidableEq ι] in
private lemma monomial_pair {R : Type*} [CommSemiring R] (c : R) (i j : ι) :
    monomial (Finsupp.single i 1 + Finsupp.single j 1) c = C c * X i * X j := by
  have hc : c = c * (1 : R) := (mul_one c).symm
  rw [hc, ← monomial_mul_monomial, ← C_mul_X_eq_monomial, ← C_mul_X_eq_monomial]
  simp

omit [DecidableEq ι] in
private lemma totalDegree_polarize_monomial {R : Type*} [CommRing R] (a : ι → R)
    (s : ι →₀ ℕ) (c : R) (hs : s.sum (fun _ e => e) ≤ 2) :
    (polarize a (monomial s c)).totalDegree ≤ 1 := by
  rcases Finsupp.eq_zero_or_single_or_add_single_of_sum_le_two hs with hs0 | hs1 | hsPair
  · simp [hs0, polarize_const, totalDegree_zero]
  · obtain ⟨i, rfl⟩ := hs1
    simp [← C_mul_X_eq_monomial, polarize_X, totalDegree_zero]
  · obtain ⟨i, j, rfl⟩ := hsPair
    rw [monomial_pair, polarize_X_mul a]
    total_degree

omit [DecidableEq ι] in
private lemma polarize_monomial_add {R : Type*} [CommRing R] (a b : ι → R)
    (s : ι →₀ ℕ) (c : R) (hs : s.sum (fun _ e => e) ≤ 2) :
    polarize (fun i => a i + b i) (monomial s c) =
      polarize a (monomial s c) + polarize b (monomial s c) := by
  rcases Finsupp.eq_zero_or_single_or_add_single_of_sum_le_two hs with hs0 | hs1 | hsPair
  · simp [hs0, polarize_const]
  · obtain ⟨i, rfl⟩ := hs1
    simp [← C_mul_X_eq_monomial, polarize_X]
  · obtain ⟨i, j, rfl⟩ := hsPair
    rw [monomial_pair]
    simp only [polarize_X_mul, map_add, mul_add, add_mul, C_mul, add_assoc, add_left_comm,
      add_comm]

omit [DecidableEq ι] in
private lemma totalDegree_polarize {R : Type*} [CommRing R] (a : ι → R)
    (P : MvPolynomial ι R) (hdeg : P.totalDegree ≤ 2) :
    (polarize a P).totalDegree ≤ 1 := by
  conv_lhs => rw [P.as_sum]
  rw [polarize_finsetSum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  exact totalDegree_polarize_monomial a s (P.coeff s) ((le_totalDegree hs).trans hdeg)

omit [DecidableEq ι] in
private lemma eval_polarize_zero {R : Type*} [CommRing R] (a : ι → R) (P : MvPolynomial ι R) :
    eval (fun _ => (0 : R)) (polarize a P) = 0 := by
  have hshift : eval (fun _ => (0 : R)) (shift a P) = eval a P := by
    simpa [zero_add] using eval_shift a (fun _ => (0 : R)) P
  rw [polarize, eval_sub, eval_sub, eval_C, hshift]
  abel

omit [DecidableEq ι] in
private lemma polarize_fun_add {R : Type*} [CommRing R] (a b : ι → R)
    (P : MvPolynomial ι R) (hdeg : P.totalDegree ≤ 2) :
    polarize (fun i => a i + b i) P = polarize a P + polarize b P := by
  have hsum : P = ∑ m ∈ P.support, monomial m (P.coeff m) := P.as_sum
  rw [hsum, polarize_finsetSum, polarize_finsetSum, polarize_finsetSum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  exact polarize_monomial_add a b s (P.coeff s) ((le_totalDegree hs).trans hdeg)

private lemma pt_disjoint_add {R : Type*} [CommRing R] {A T : Finset ι} (h : Disjoint A T) :
    (pt (A ∪ T) : ι → R) = fun i => pt T i + pt A i := by
  funext i
  by_cases hiT : i ∈ T <;> by_cases hiA : i ∈ A
  · exact (disjoint_left.mp h hiA hiT).elim
  · simp [pt, bitVal, hiT, hiA, mem_union]
  · simp [pt, bitVal, hiT, hiA, mem_union]
  · simp [pt, bitVal, hiT, hiA, mem_union]

private lemma polarize_biUnion {R : Type*} [CommRing R] {k : ℕ} (P : MvPolynomial ι R)
    (hdeg : P.totalDegree ≤ 2) (B : Fin k → Finset ι)
    (hBB : Pairwise fun i j => Disjoint (B i) (B j)) (V : Finset (Fin k)) :
    polarize (pt (V.biUnion B)) P = ∑ i ∈ V, polarize (pt (B i)) P := by
  induction V using Finset.induction with
  | empty =>
    rw [biUnion_empty, pt_empty]
    simp [polarize, shift, map_zero, aeval_X_left_apply, eval_zero']
  | @insert i V hi ih =>
    have hdis : Disjoint (B i) (V.biUnion B) := by
      rw [disjoint_biUnion_right]
      exact fun j hj => hBB (Ne.symm (ne_of_mem_of_not_mem hj hi))
    have hpt : (pt ((insert i V).biUnion B) : ι → R) =
        fun t => pt (V.biUnion B) t + pt (B i) t := by
      rw [biUnion_insert, union_comm, pt_disjoint_add hdis.symm]
      funext t
      ring
    rw [hpt, polarize_fun_add _ _ P hdeg, ih, sum_insert hi, add_comm]

/-- One more block. `B` are pairwise disjoint sets on which every union already vanishes, and
`U` is disjoint from all of them. A fresh nonempty `C ⊆ U` keeps every such union at zero. -/
private lemma exists_block_step {k : ℕ} (P : MvPolynomial ι (ZMod 3))
    (hdeg : P.totalDegree ≤ 2) (B : Fin k → Finset ι) (U : Finset ι)
    (hBU : ∀ i, Disjoint (B i) U)
    (hBB : Pairwise fun i j => Disjoint (B i) (B j))
    (hcard : 4 + 2 * k < U.card)
    (hvanish : ∀ V : Finset (Fin k), eval (pt (V.biUnion B)) P = 0) :
    ∃ C ⊆ U, C.Nonempty ∧ ∀ V : Finset (Fin k), eval (pt (V.biUnion B ∪ C)) P = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let L : Fin k → MvPolynomial ι (ZMod 3) := fun i => polarize (pt (B i)) P
  let f : Fin (k + 1) → MvPolynomial ι (ZMod 3) := Fin.cons P L
  have hdegL (i : Fin k) : (L i).totalDegree ≤ 1 := totalDegree_polarize _ _ hdeg
  have h0 : ∀ j, eval (pt (∅ : Finset ι)) (f j) = 0 := by
    intro j
    cases j using Fin.cases with
    | zero => simpa [f, Fin.cons_zero, biUnion_empty] using hvanish ∅
    | succ i =>
      simp only [f, Fin.cons_succ, L, pt_empty]
      exact eval_polarize_zero (pt (B i)) P
  have hsum : ∑ j : Fin (k + 1), (3 - 1) * (f j).totalDegree ≤ 4 + 2 * k := by
    rw [Fin.sum_univ_succ]
    have hP : (3 - 1) * (f 0).totalDegree ≤ 4 := by
      have hdeg0 : (f 0).totalDegree ≤ 2 := by simpa [f, Fin.cons_zero] using hdeg
      omega
    have hrest : ∑ i : Fin k, (3 - 1) * (f i.succ).totalDegree ≤ 2 * k := by
      have hterm (i : Fin k) : (3 - 1) * (f i.succ).totalDegree ≤ 2 := by
        have hLi : (f i.succ).totalDegree ≤ 1 := by simp [f, L, Fin.cons_succ, hdegL i]
        omega
      refine (sum_le_sum fun i _ => hterm i).trans ?_
      simp [sum_const, card_univ]
      omega
    omega
  obtain ⟨C, hC, hne, hall⟩ := exists_commonBooleanZero U f h0 (by omega)
  have hPC : eval (pt C) P = 0 := by simpa [f, Fin.cons_zero] using hall 0
  have hLC (i : Fin k) : eval (pt C) (L i) = 0 := by
    simpa [f, L, Fin.cons_succ] using hall i.succ
  refine ⟨C, hC, hne, fun V => ?_⟩
  have hdis : Disjoint (V.biUnion B) C := by
    rw [disjoint_biUnion_left]
    intro i _
    exact (hBU i).mono_right hC
  have hpt : eval (pt (V.biUnion B ∪ C)) P =
      eval (pt C) P + eval (pt C) (polarize (pt (V.biUnion B)) P) +
        (eval (pt (V.biUnion B)) P - eval (pt (∅ : Finset ι)) P) := by
    have hfun := pt_disjoint_add (R := ZMod 3) hdis
    rw [polarize, hfun, pt_empty, eval_sub, eval_sub, eval_C, eval_shift]
    abel
  rw [hpt, polarize_biUnion P hdeg B hBB, map_sum, hPC, hvanish V]
  have hempty : eval (pt (∅ : Finset ι)) P = 0 := by
    simpa [biUnion_empty] using hvanish ∅
  rw [hempty, sub_self, add_zero, zero_add]
  exact sum_eq_zero fun i _ => hLC i

private lemma vanish_snoc {k : ℕ} (B : Fin k → Finset ι) (C : Finset ι)
    (P : MvPolynomial ι (ZMod 3))
    (hprev : ∀ V : Finset (Fin k), eval (pt (V.biUnion B)) P = 0)
    (hnew : ∀ V : Finset (Fin k), eval (pt (V.biUnion B ∪ C)) P = 0)
    (W : Finset (Fin (k + 1))) :
    eval (pt (W.biUnion (Fin.snoc B C))) P = 0 := by
  let V : Finset (Fin k) := univ.filter fun i => (i.castSucc : Fin (k + 1)) ∈ W
  have hEq : W.biUnion (Fin.snoc B C) =
      V.biUnion B ∪ (if Fin.last k ∈ W then C else ∅) := by
    ext x
    simp only [mem_biUnion, mem_union]
    constructor
    · rintro ⟨i, hi, hix⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · refine Or.inl ⟨j, mem_filter.mpr ⟨mem_univ _, hi⟩, ?_⟩
        simpa [Fin.snoc_castSucc] using hix
      · simp only [Fin.snoc_last] at hix
        simp [hi, hix]
    · rintro (⟨j, hj, hjx⟩ | hx)
      · exact ⟨j.castSucc, (mem_filter.mp hj).right, by simpa [Fin.snoc_castSucc] using hjx⟩
      · by_cases hlast : Fin.last k ∈ W
        · rw [ite_eq_left hlast] at hx
          exact ⟨Fin.last k, hlast, by simpa [Fin.snoc_last] using hx⟩
        · rw [ite_eq_right hlast] at hx
          exact (notMem_empty _ hx).elim
  by_cases hlast : Fin.last k ∈ W
  · rw [hEq, ite_eq_left hlast]
    exact hnew V
  · rw [hEq, ite_eq_right hlast, union_empty]
    exact hprev V

private lemma castHom_pt {n m : ℕ} (h : m ∣ n) (V : Finset ι) :
    ZMod.castHom h (ZMod m) ∘ pt V = (pt V : ι → ZMod m) := by
  funext i
  simp [pt, Function.comp_apply, map_bitVal]

private lemma eval_map_castHom {n m : ℕ} (h : m ∣ n) (V : Finset ι)
    (P : MvPolynomial ι (ZMod n)) :
    eval (pt V) (map (ZMod.castHom h (ZMod m)) P) =
      ZMod.castHom h (ZMod m) (eval (pt V) P) := by
  rw [eval_map, ← castHom_pt h V, ← eval₂_comp]

private lemma weakOR_mod6_components (P : MvPolynomial ι (ZMod 6))
    (h : ∀ V : Finset ι, eval (pt V) P = 0 ↔ V = ∅) :
    (∀ V, (eval (pt V) (map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) P) = 0 ∧
        eval (pt V) (map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) P) = 0) ↔ V = ∅) ∧
      (map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) P).totalDegree ≤ P.totalDegree ∧
      (map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) P).totalDegree ≤ P.totalDegree := by
  refine ⟨fun V => ?_, totalDegree_map_le _ P, totalDegree_map_le _ P⟩
  constructor
  · intro h0
    rw [eval_map_castHom, eval_map_castHom, ZMod.castHom_apply, ZMod.castHom_apply] at h0
    have hz := (zmod_mul_eq_zero_iff (m := 2) (n := 3) (by decide) (eval (pt V) P)).mpr h0
    exact (h V).mp hz
  · rintro rfl
    have hzero : eval (pt (∅ : Finset ι)) P = 0 := (h ∅).mpr rfl
    constructor
    · rw [eval_map_castHom, hzero, map_zero]
    · rw [eval_map_castHom, hzero, map_zero]

/-- The coordinates selected by a set of blocks. -/
private def unionBlocks (S : Fin 3 → Finset ι) (V : Finset (Fin 3)) : Finset ι :=
  V.biUnion S

private lemma unionBlocks_nonempty (S : Fin 3 → Finset ι) (hne : ∀ k, (S k).Nonempty)
    {V : Finset (Fin 3)} (hV : V.Nonempty) : (unionBlocks S V).Nonempty := by
  obtain ⟨k, hk⟩ := hV
  obtain ⟨i, hi⟩ := hne k
  exact ⟨i, mem_biUnion.mpr ⟨k, hk, hi⟩⟩

/-- Send a coordinate to the variable of the unique block that contains it. -/
private noncomputable def blockOf {R : Type*} [CommSemiring R]
    (S : Fin 3 → Finset ι) (i : ι) : MvPolynomial (Fin 3) R :=
  ∑ k : Fin 3, if i ∈ S k then X k else 0

private lemma totalDegree_blockOf {R : Type*} [CommRing R]
    (S : Fin 3 → Finset ι) (i : ι) : (blockOf (R := R) S i).totalDegree ≤ 1 := by
  total_degree [blockOf]

private lemma eval_blockOf {R : Type*} [CommRing R] {S : Fin 3 → Finset ι}
    (hdisj : Pairwise fun a b => Disjoint (S a) (S b))
    (V : Finset (Fin 3)) (i : ι) :
    eval (pt V) (blockOf (R := R) S i) = pt (unionBlocks S V) i := by
  have hterm (k : Fin 3) :
      eval (pt V) (if i ∈ S k then X k else 0) =
        if i ∈ S k then pt V k else (0 : R) := by
    by_cases hik : i ∈ S k
    · simp [hik, eval_X]
    · simp [hik]
  unfold blockOf
  rw [map_sum]
  refine Eq.trans (sum_congr rfl fun k _ => hterm k) ?_
  by_cases hex : ∃ k, i ∈ S k
  · obtain ⟨k, hk⟩ := hex
    have huniq : ∀ k', i ∈ S k' → k' = k := by
      intro k' hk'
      by_contra hne
      exact (disjoint_left.mp (hdisj hne) hk') hk
    rw [sum_eq_single k]
    · have hkV : k ∈ V ↔ i ∈ unionBlocks S V := by
        constructor
        · intro hkv
          exact mem_biUnion.mpr ⟨k, hkv, hk⟩
        · intro hiU
          obtain ⟨k', hk', hik'⟩ := mem_biUnion.mp hiU
          exact huniq k' hik' ▸ hk'
      have hbool : decide (k ∈ V) = decide (i ∈ unionBlocks S V) :=
        decide_eq_decide.mpr hkV
      simp [hk, pt, bitVal, hbool]
    · intro k' _ hne
      have hnot : i ∉ S k' := fun hik' => hne (huniq k' hik')
      simp [hnot]
    · intro hknot
      exact (hknot (mem_univ k)).elim
  · have hex' : ∀ k, i ∉ S k := by simpa using hex
    simp [hex', pt, bitVal, unionBlocks, mem_biUnion]

private lemma eval_restrictBlocks {R : Type*} [CommRing R] {S : Fin 3 → Finset ι}
    (hdisj : Pairwise fun a b => Disjoint (S a) (S b))
    (V : Finset (Fin 3)) (P : MvPolynomial ι R) :
    eval (pt V) (aeval (blockOf (R := R) S) P) = eval (pt (unionBlocks S V)) P := by
  rw [← aeval_eq_eval, comp_aeval_apply (f := blockOf (R := R) S) (aeval (pt V))]
  simp only [aeval_eq_eval]
  have harg : (fun i => eval (pt V) (blockOf (R := R) S i)) = pt (unionBlocks S V) := by
    funext i
    exact eval_blockOf hdisj V i
  rw [harg]

omit [DecidableEq ι] in
private lemma pairwise_snoc {k : ℕ} (B : Fin k → Finset ι) (C : Finset ι)
    (hBB : Pairwise fun i j => Disjoint (B i) (B j)) (hBC : ∀ i, Disjoint (B i) C) :
    Pairwise fun i j => Disjoint ((Fin.snoc B C : Fin (k + 1) → Finset ι) i)
      ((Fin.snoc B C : Fin (k + 1) → Finset ι) j) := by
  intro a b hab
  rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · simpa [Fin.snoc_castSucc] using hBB (fun h => hab (congrArg Fin.castSucc h))
    · simpa [Fin.snoc_castSucc, Fin.snoc_last] using hBC a'
  · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · simpa [Fin.snoc_castSucc, Fin.snoc_last] using (hBC b').symm
    · exact (hab rfl).elim

omit [DecidableEq ι] in
private lemma snoc_disjoint {k : ℕ} (B : Fin k → Finset ι) (C U : Finset ι)
    (hB : ∀ i, Disjoint (B i) U) (hC : Disjoint C U) :
    ∀ i, Disjoint ((Fin.snoc B C : Fin (k + 1) → Finset ι) i) U := by
  intro i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simpa [Fin.snoc_castSucc] using hB j
  · simpa [Fin.snoc_last] using hC

omit [DecidableEq ι] in
private lemma snoc_nonempty {k : ℕ} (B : Fin k → Finset ι) (C : Finset ι)
    (hB : ∀ i, (B i).Nonempty) (hC : C.Nonempty) :
    ∀ i, ((Fin.snoc B C : Fin (k + 1) → Finset ι) i).Nonempty := by
  intro i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simpa [Fin.snoc_castSucc] using hB j
  · simpa [Fin.snoc_last] using hC

private lemma no_mod2_on_three_blocks
    (P2 : MvPolynomial ι (ZMod 2)) (P3 : MvPolynomial ι (ZMod 3))
    (hdeg : P2.totalDegree ≤ 2)
    (hjoint : ∀ V : Finset ι, (eval (pt V) P2 = 0 ∧ eval (pt V) P3 = 0) ↔ V = ∅)
    (S : Fin 3 → Finset ι) (hne : ∀ k, (S k).Nonempty)
    (hdisj : Pairwise fun a b => Disjoint (S a) (S b))
    (hzero : ∀ V : Finset (Fin 3), eval (pt (unionBlocks S V)) P3 = 0) : False := by
  let Q : MvPolynomial (Fin 3) (ZMod 2) := aeval (blockOf S) P2
  have hdegQ : Q.totalDegree ≤ 2 := by
    simpa [Q] using
      (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun i => totalDegree_blockOf S i)
        P2).trans hdeg
  have hcard : Fintype.card (Fin 3) ≤ Q.totalDegree := by
    refine card_le_totalDegree_of_eval_eq_or fun x => ?_
    have hpt : (bitPoint x : Fin 3 → ZMod 2) = pt (supportEquiv x) := by
      funext i
      simp [bitPoint, pt]
    rw [hpt]
    have hrest : eval (pt (supportEquiv x)) Q =
        eval (pt (unionBlocks S (supportEquiv x))) P2 := by
      simpa [Q] using eval_restrictBlocks (R := ZMod 2) hdisj (supportEquiv x) P2
    rw [hrest]
    by_cases hex : ∃ i, x i = true
    · have hmem : (supportEquiv x).Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, (mem_supportEquiv x i).mpr hi⟩
      have hne0 : eval (pt (unionBlocks S (supportEquiv x))) P2 ≠ 0 :=
        fun hz => (unionBlocks_nonempty S hne hmem).ne_empty ((hjoint _).mp ⟨hz, hzero _⟩)
      simpa [bitVal, hex] using ZMod.eq_one_of_ne_zero hne0
    · have hempty : supportEquiv x = ∅ := by
        rw [supportEquiv_apply, filter_eq_empty_iff]
        intro i _
        simpa using not_exists.mp hex i
      simpa [hempty, unionBlocks, bitVal, hex] using ((hjoint ∅).mpr rfl).left
  simp at hcard
  omega

private theorem no_oneSided_mod6_deg_two [Fintype ι]
    (P : MvPolynomial ι (ZMod 6)) (hdeg : P.totalDegree ≤ 2)
    (hOR : ∀ V : Finset ι, eval (pt V) P = 0 ↔ V = ∅)
    (h21 : 21 ≤ Fintype.card ι) : False := by
  rcases weakOR_mod6_components P hOR with ⟨hjoint, hdegP2, hdegP3⟩
  let P2 := map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) P
  let P3 := map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) P
  have hdeg2 : P2.totalDegree ≤ 2 := hdegP2.trans hdeg
  have hdeg3 : P3.totalDegree ≤ 2 := hdegP3.trans hdeg
  have h0 : eval (pt (∅ : Finset ι)) P3 = 0 := ((hjoint ∅).mpr rfl).right
  obtain ⟨Pool, -, hPool⟩ :=
    exists_subset_card_eq (s := (univ : Finset ι)) (n := 21) (by simpa using h21)
  obtain ⟨A, hAsub, hAc⟩ := exists_subset_card_eq (s := Pool) (n := 5) (by omega)
  let Rest : Finset ι := Pool \ A
  have hRestc : Rest.card = 16 := by
    change (Pool \ A).card = 16
    rw [card_sdiff, inter_eq_left.mpr hAsub, hPool, hAc]
  obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (s := Rest) (n := 7) (by omega)
  let U : Finset ι := Rest \ T
  have hUc : U.card = 9 := by
    change (Rest \ T).card = 9
    rw [card_sdiff, inter_eq_left.mpr hTsub, hRestc, hTc]
  have hAT : Disjoint A T :=
    disjoint_left.mpr fun i hiA hiT => (mem_sdiff.mp (hTsub hiT)).right hiA
  have hAU : Disjoint A U := (disjoint_sdiff (s := A) (t := Pool)).mono_right (by simp [U, Rest])
  have hTU : Disjoint T U := by simpa [U] using (disjoint_sdiff : Disjoint T (Rest \ T))
  let B0 : Fin 0 → Finset ι := Fin.elim0
  have hvan0 : ∀ V : Finset (Fin 0), eval (pt (V.biUnion B0)) P3 = 0 :=
    fun V => by simpa [B0, eq_empty_of_isEmpty V] using h0
  have hBB0 : Pairwise fun i j => Disjoint (B0 i) (B0 j) := fun i => i.elim0
  obtain ⟨S1, hS1, hS1ne, hnew1⟩ := exists_block_step P3 hdeg3 B0 A
    (fun i => i.elim0) hBB0 (by omega) hvan0
  have hvan1 := vanish_snoc B0 S1 P3 hvan0 hnew1
  let B1 : Fin 1 → Finset ι := Fin.snoc B0 S1
  have hB1T := snoc_disjoint B0 S1 T (fun i => i.elim0) (hAT.mono_left hS1)
  have hBB1 := pairwise_snoc B0 S1 hBB0 (fun i => i.elim0)
  obtain ⟨S2, hS2, hS2ne, hnew2⟩ := exists_block_step P3 hdeg3 B1 T hB1T hBB1
    (by omega) hvan1
  have hvan2 := vanish_snoc B1 S2 P3 hvan1 hnew2
  let B2 : Fin 2 → Finset ι := Fin.snoc B1 S2
  have hB1U := snoc_disjoint B0 S1 U (fun i => i.elim0) (hAU.mono_left hS1)
  have hB2U := snoc_disjoint B1 S2 U hB1U (hTU.mono_left hS2)
  have hB1S2 := snoc_disjoint B0 S1 S2 (fun i => i.elim0)
    ((hAT.mono_left hS1).mono_right hS2)
  have hBB2 := pairwise_snoc B1 S2 hBB1 hB1S2
  obtain ⟨S3, hS3, hS3ne, hnew3⟩ := exists_block_step P3 hdeg3 B2 U hB2U hBB2
    (by omega) hvan2
  have hvan3 := vanish_snoc B2 S3 P3 hvan2 hnew3
  let S : Fin 3 → Finset ι := Fin.snoc B2 S3
  have hneB1 := snoc_nonempty B0 S1 (fun i => i.elim0) hS1ne
  have hneB2 := snoc_nonempty B1 S2 hneB1 hS2ne
  have hneS := snoc_nonempty B2 S3 hneB2 hS3ne
  have hdisj := pairwise_snoc B2 S3 hBB2 (fun i => (hB2U i).mono_right hS3)
  have hzero : ∀ V, eval (pt (unionBlocks S V)) P3 = 0 :=
    fun V => by simpa [unionBlocks, S] using hvan3 V
  exact no_mod2_on_three_blocks P2 P3 hdeg2 hjoint S hneS hdisj hzero

private lemma oneSided_of_weak {R : Type*} [CommRing R] (P : MvPolynomial ι R)
    (hW : WeaklyRepresentsOR P) :
    ∀ V, eval (pt V) (P - C (eval (fun _ => (0 : R)) P)) = 0 ↔ V = ∅ := by
  intro V
  have hpt (W : Finset ι) : pt W = fun i => if i ∈ W then (1 : R) else 0 := by
    funext i
    by_cases hi : i ∈ W <;> simp [pt, bitVal, hi]
  constructor
  · intro hz
    by_contra hne
    rw [eval_sub, eval_C, hpt V] at hz
    exact hW V hne (sub_eq_zero.mp hz)
  · rintro rfl
    rw [eval_sub, eval_C, pt_empty, sub_self]

/-- A step of [TardosBarrington1998], §3: a degree-at-most-2 polynomial over `ZMod 6` that
weakly represents `OR` uses at most 20 variables.

The same section records that the argument produces sets of size at most 5, 7 and 9, so 21
variables are impossible. This is a step of that argument, not the paper's `Ω(log n)` bound,
tracked in [#14022](https://github.com/cslib-community/cslib-frontier/issues/14022), and not the
ad hoc refinement to 18 variables tracked in
[#13965](https://github.com/cslib-community/cslib-frontier/issues/13965). -/
theorem card_le_of_weakOR_mod6_deg_two [Fintype ι] (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ 2) (hW : WeaklyRepresentsOR P) : Fintype.card ι ≤ 20 := by
  by_contra hgt
  have h21 : 21 ≤ Fintype.card ι := by omega
  refine no_oneSided_mod6_deg_two (P - C (eval (fun _ => (0 : ZMod 6)) P)) ?_
    (oneSided_of_weak P hW) h21
  total_degree [hdeg]

/-- `1 + X 0 ^ 2 + X 1 + X 2 + X 3 + X 4` is nonzero at the origin, has total degree 2, and
weakly represents `OR` on five coordinates over `ZMod 6`. -/
private example :
    let P : MvPolynomial (Fin 5) (ZMod 6) := 1 + X 0 ^ 2 + X 1 + X 2 + X 3 + X 4
    eval (fun _ => (0 : ZMod 6)) P ≠ 0 ∧ P.totalDegree = 2 ∧ WeaklyRepresentsOR P := by
  intro P
  have hbit (b : ZMod 6) (hb : b = 0 ∨ b = 1) : b ^ 2 = b := by
    rcases hb with rfl | rfl <;> simp
  have hdeg : P.totalDegree = 2 := by
    let Q : MvPolynomial (Fin 5) (ZMod 6) := 1 + X 1 + X 2 + X 3 + X 4
    have hQ : Q.totalDegree ≤ 1 := by
      unfold Q
      total_degree
    have hP : P = Q + X 0 ^ 2 := by
      simp [P, Q, add_left_comm, add_comm]
    have hle : P.totalDegree ≤ 2 := by
      rw [hP]
      unfold Q
      total_degree
      total_degree
    have hrest : Q.coeff (Finsupp.single 0 2) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      have hsum :
          ∑ i ∈ (Finsupp.single (0 : Fin 5) 2).support, Finsupp.single (0 : Fin 5) 2 i = 2 := by
        simp
      omega
    have hmem : Finsupp.single (0 : Fin 5) 2 ∈ P.support := by
      rw [mem_support_iff, hP, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hrest, zero_add,
        coeff_X_pow]
      simp only [Fin.isValue, ↓reduceIte, ne_eq]
      decide
    have hge : 2 ≤ P.totalDegree := by
      have hs : (Finsupp.single (0 : Fin 5) 2).sum (fun _ e => e) = 2 := by simp
      exact hs ▸ le_totalDegree hmem
    omega
  refine ⟨?_, hdeg, ?_⟩
  · have hzero : eval (fun _ => (0 : ZMod 6)) P = 1 := by simp [P]
    rw [hzero]
    decide
  · intro V hV
    have hpt (i : Fin 5) :
        (if i ∈ V then (1 : ZMod 6) else 0) = 0 ∨ (if i ∈ V then (1 : ZMod 6) else 0) = 1 := by
      by_cases hi : i ∈ V <;> simp [hi]
    have heval :
        eval (fun i => if i ∈ V then (1 : ZMod 6) else 0) P = 1 + (V.card : ZMod 6) := by
      have hsum : (V.card : ZMod 6) =
          (if (0 : Fin 5) ∈ V then 1 else 0) + (if (1 : Fin 5) ∈ V then 1 else 0) +
            (if (2 : Fin 5) ∈ V then 1 else 0) + (if (3 : Fin 5) ∈ V then 1 else 0) +
            (if (4 : Fin 5) ∈ V then 1 else 0) := by
        rw [show (V.card : ZMod 6) = ∑ i : Fin 5, if i ∈ V then (1 : ZMod 6) else 0 by simp,
          Fin.sum_univ_five]
      simp only [P, eval_add, eval_pow, eval_X, map_one]
      rw [hbit _ (hpt 0), hsum]
      abel
    have hzero : eval (fun _ : Fin 5 => (0 : ZMod 6)) P = 1 := by simp [P]
    rw [heval, hzero]
    exact fun hz => (by decide : ∀ W : Finset (Fin 5), W ≠ ∅ → (W.card : ZMod 6) ≠ 0) V hV
      (by simpa [add_left_inj] using hz)

/-- The zero polynomial takes the same value at the origin and at `{0}`. -/
private example : ¬ WeaklyRepresentsOR (0 : MvPolynomial (Fin 2) (ZMod 6)) := by
  intro h
  have hzero := h {0} (by simp)
  simp at hzero

end Cslib.Circuits.Boolean.Mod6
