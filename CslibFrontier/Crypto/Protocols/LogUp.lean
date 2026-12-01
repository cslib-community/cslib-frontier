/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import CslibFrontier.Probability.PMF.PolynomialAgreement
import Mathlib.Algebra.Polynomial.Roots

/-!
# Grand-product multiset check and LogUp logarithmic-derivative lookup argument

This file formalizes two algebraic primitives used in modern polynomial IOPs and SNARKs to check
permutation and lookup relations:

1. **Grand-product multiset / permutation check** (`grandProdPoly`), following Bayer and Groth
   (EUROCRYPT 2012) and Gabizon, Williamson, and Ciobotaru (*PLONK*, ePrint 2019/953): encoding
   a list `a` as the monic polynomial `∏ x ∈ a, (X + C x)` yields an exact characterization of
   multiset equality (`grandProdPoly_eq_iff`), and evaluation at a uniformly random challenge `γ`
   over a finite integral domain rejects distinct multisets except with probability at most
   `max a.length b.length / |F|` (`toOuterMeasure_grandProd_eval_eq_le`).

2. **LogUp logarithmic-derivative lookup argument**, following Ulrich Haböck (*Multivariate lookups
   based on logarithmic derivatives*, IACR ePrint 2022/1530): for a witness list `f`, a
   duplicate-free table `t`, and multiplicities `m : Fin t.length → ℕ`, the lookup relation
   (`∀ x ∈ f, x ∈ t` and `∀ j, m j = f.count t[j]`) reduces to the rational-function identity
   `∑ x ∈ f, (X + C x)⁻¹ = ∑ j, m j * (X + C t[j])⁻¹` in `RatFunc F` (`logUp_complete_ratFunc`,
   `logUp_complete_eval`). Over a prime field `ZMod q`, clearing denominators shows that soundness
   holds unconditionally in `RatFunc (ZMod q)` once `f.length < q` and `∀ j, m j < q` prevent
   characteristic-`q` wraparound (`logUp_sound_zmod`), and a uniformly random challenge `β : ZMod q`
   avoiding all poles falsely accepts an invalid lookup witness with probability at most
   `((f.toFinset ∪ t.toFinset).card - 1) / q` (`toOuterMeasure_logUp_eval_eq_le`).

## Scope

This module formalizes the univariate algebraic identities, characteristic-guard soundness, and
concrete Schwartz–Zippel challenge soundness of the grand-product and LogUp arguments toward
issue `#5829`. Polynomial commitment schemes, IOP compilation, sumcheck over the boolean
hypercube (cf. `Cslib.Interactive.Sumcheck`), and zero-knowledge blinding are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.LogUp.grandProdPoly`: the grand-product polynomial `∏ x ∈ a, (X + C x)`.
* `Cslib.Crypto.Protocols.LogUp.logUpWitnessRat`,
  `Cslib.Crypto.Protocols.LogUp.logUpTableRat`: the witness and multiplicity-weighted table sums
  in `RatFunc F`.
* `Cslib.Crypto.Protocols.LogUp.logUpWitnessEval`,
  `Cslib.Crypto.Protocols.LogUp.logUpTableEval`: the corresponding field evaluations at a random
  challenge `β : F`.

## Main results

* `Cslib.Crypto.Protocols.LogUp.grandProdPoly_eq_iff`: exact characterization of multiset
  equality via `grandProdPoly`.
* `Cslib.Crypto.Protocols.LogUp.toOuterMeasure_grandProd_eval_eq_le`: Schwartz–Zippel soundness
  bound `max a.length b.length / |F|` for the grand-product check.
* `Cslib.Crypto.Protocols.LogUp.logUp_complete_ratFunc`,
  `Cslib.Crypto.Protocols.LogUp.logUp_complete_eval`: completeness in `RatFunc F` and at any
  challenge `β : F`.
* `Cslib.Crypto.Protocols.LogUp.logUp_sound_ratFunc`,
  `Cslib.Crypto.Protocols.LogUp.logUp_sound_zmod`: rational-function soundness and full membership
  plus multiplicity recovery over `ZMod q` under `f.length < q` and `∀ j, m j < q`.
* `Cslib.Crypto.Protocols.LogUp.toOuterMeasure_logUp_eval_eq_le`: concrete challenge-soundness
  bound `((f.toFinset ∪ t.toFinset).card - 1) / q` over uniform `β : ZMod q`.
-/

public section

namespace Cslib.Crypto.Protocols.LogUp

open Polynomial Probability
open scoped BigOperators ENNReal

section GrandProduct

variable {F : Type*}

/-- The grand-product polynomial `∏ x ∈ a, (X + C x)` encoding the multiset of entries of `a`. -/
@[expose]
noncomputable def grandProdPoly [CommRing F] (a : List F) : F[X] :=
  (a.map (fun x => X + C x)).prod

/-- Evaluating `grandProdPoly a` at `γ` computes the shifted grand product `∏ x ∈ a, (γ + x)`. -/
theorem grandProdPoly_eval [CommRing F] (a : List F) (γ : F) :
    (grandProdPoly a).eval γ = (a.map (fun x => γ + x)).prod := by
  rw [grandProdPoly, eval_list_prod]
  simp [List.map_map, Function.comp_def]

private lemma grandProdPoly_monic [CommRing F] (a : List F) : (grandProdPoly a).Monic := by
  induction a with
  | nil => simp [grandProdPoly]
  | cons x xs ih =>
      change ((X + C x) * grandProdPoly xs).Monic
      exact (monic_X_add_C x).mul ih

private lemma grandProdPoly_natDegree [CommRing F] [Nontrivial F] (a : List F) :
    (grandProdPoly a).natDegree = a.length := by
  induction a with
  | nil => simp [grandProdPoly]
  | cons x xs ih =>
      have hmon : Monic (X + C x) := monic_X_add_C x
      have hne : grandProdPoly xs ≠ 0 := (grandProdPoly_monic xs).ne_zero
      change ((X + C x) * grandProdPoly xs).natDegree = (x :: xs).length
      rw [hmon.natDegree_mul' hne, natDegree_X_add_C, ih]
      simp [Nat.add_comm]

private lemma grandProdPoly_roots [CommRing F] [IsDomain F] (a : List F) :
    (grandProdPoly a).roots = (Multiset.ofList a).map Neg.neg := by
  classical
  induction a with
  | nil => simp [grandProdPoly]
  | cons x xs ih =>
      have hne₁ : X + C x ≠ 0 := X_add_C_ne_zero x
      have hne₂ : grandProdPoly xs ≠ 0 := (grandProdPoly_monic xs).ne_zero
      change ((X + C x) * grandProdPoly xs).roots = Multiset.map Neg.neg (Multiset.ofList (x :: xs))
      rw [roots_mul (mul_ne_zero hne₁ hne₂), ih]
      have hroot : (X + C x).roots = {-x} := by
        rw [show X + C x = X - C (-x) by simp [sub_neg_eq_add], roots_X_sub_C]
      rw [hroot]
      simp

/-- Two lists define the same grand-product polynomial over an integral domain if and only if they
have the same multiset of entries. -/
theorem grandProdPoly_eq_iff [CommRing F] [IsDomain F] (a b : List F) :
    grandProdPoly a = grandProdPoly b ↔ Multiset.ofList a = Multiset.ofList b := by
  constructor
  · intro h
    have hroots : (grandProdPoly a).roots = (grandProdPoly b).roots := congrArg roots h
    rw [grandProdPoly_roots, grandProdPoly_roots] at hroots
    exact Multiset.map_injective neg_injective hroots
  · intro h
    have hperm : a.Perm b := Multiset.coe_eq_coe.mp h
    exact (hperm.map (fun x => X + C x)).prod_eq

/-- **Grand-product soundness:** for distinct multisets `a` and `b` over a finite integral domain
`F`, a uniformly random challenge `γ : F` equates their shifted grand products with probability
at most `max a.length b.length / |F|`. -/
theorem toOuterMeasure_grandProd_eval_eq_le [CommRing F] [IsDomain F] [Fintype F]
    {a b : List F} (hne : Multiset.ofList a ≠ Multiset.ofList b) :
    (PMF.uniformOfFintype F).toOuterMeasure
      {γ | (a.map (fun x => γ + x)).prod = (b.map (fun x => γ + x)).prod} ≤
      ((max a.length b.length : ℕ) : ℝ≥0∞) / Fintype.card F := by
  exact PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq (R := F)
    (p := grandProdPoly a) (q := grandProdPoly b) (d := max a.length b.length)
    ((grandProdPoly_eq_iff a b).not.mpr hne)
    (by rw [grandProdPoly_natDegree]; exact le_max_left _ _)
    (by rw [grandProdPoly_natDegree]; exact le_max_right _ _)
    (S := {γ | (a.map (fun x => γ + x)).prod = (b.map (fun x => γ + x)).prod})
    (fun γ hγ => by
      rw [grandProdPoly_eval, grandProdPoly_eval]
      exact hγ)

end GrandProduct

section LogUp

/-- The witness logarithmic-derivative sum `∑ x ∈ f, (X + C x)⁻¹` in `RatFunc F`. -/
@[expose]
noncomputable def logUpWitnessRat {F : Type*} [Field F] (f : List F) : RatFunc F :=
  (f.map (fun x => (RatFunc.X + RatFunc.C x)⁻¹)).sum

/-- The multiplicity-weighted table logarithmic-derivative sum `∑ j, m j * (X + C t[j])⁻¹` in
`RatFunc F`. -/
@[expose]
noncomputable def logUpTableRat {F : Type*} [Field F] (t : List F) (m : Fin t.length → ℕ) :
    RatFunc F :=
  ∑ j : Fin t.length, ((m j : ℕ) : RatFunc F) * (RatFunc.X + RatFunc.C t[j])⁻¹

/-- Evaluating the witness logarithmic-derivative sum at challenge `β : F`. -/
@[expose]
def logUpWitnessEval {F : Type*} [Field F] (f : List F) (β : F) : F :=
  (f.map (fun x => (β + x)⁻¹)).sum

/-- Evaluating the multiplicity-weighted table logarithmic-derivative sum at challenge `β : F`. -/
@[expose]
def logUpTableEval {F : Type*} [Field F] (t : List F) (m : Fin t.length → ℕ) (β : F) : F :=
  ∑ j : Fin t.length, (m j : F) * (β + t[j])⁻¹

private lemma list_map_sum_eq_sum_count {F R : Type*} [Semiring R] [DecidableEq F]
    (f t : List F) (ht : t.Nodup) (hf : ∀ x ∈ f, x ∈ t) (φ : F → R) :
    (f.map φ).sum = ∑ j : Fin t.length, (f.count t[j] : R) * φ t[j] := by
  induction f with
  | nil => simp
  | cons x xs ih =>
      have hx : x ∈ t := hf x List.mem_cons_self
      obtain ⟨idx, hidx, hj₀_val⟩ := List.mem_iff_getElem.mp hx
      let j₀ : Fin t.length := ⟨idx, hidx⟩
      have hj₀ : t[j₀] = x := hj₀_val
      have hxs : ∀ y ∈ xs, y ∈ t := fun y hy => hf y (List.mem_cons_of_mem x hy)
      have hcount : ∀ j : Fin t.length,
          ((x :: xs).count t[j] : R) =
            (xs.count t[j] : R) + if j = j₀ then 1 else 0 := by
        intro j
        have hiff : t[j] = x ↔ j = j₀ := by
          constructor
          · intro h
            exact Fin.ext (ht.getElem_inj_iff.mp (h.trans hj₀.symm))
          · intro h
            subst h
            exact hj₀
        rw [List.count_cons]
        by_cases hj : j = j₀
        · have heq : x = t[(j : ℕ)] := (hiff.mpr hj).symm
          simp [hj, heq]
        · have hne : x ≠ t[(j : ℕ)] := fun h => hj (hiff.mp h.symm)
          simp [hj, hne]
      simp only [List.map_cons, List.sum_cons, ih hxs]
      have hsplit :
          (∑ j : Fin t.length, ((x :: xs).count t[j] : R) * φ t[j]) =
            (∑ j : Fin t.length, (xs.count t[j] : R) * φ t[j]) +
              (∑ j : Fin t.length, (if j = j₀ then (1 : R) else 0) * φ t[j]) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcount j, add_mul]
      rw [hsplit]
      have hite :
          (∑ j : Fin t.length, (if j = j₀ then (1 : R) else 0) * φ t[j]) = φ x := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hj
          simp [hj]
        · intro h
          exact False.elim (h (Finset.mem_univ j₀))
      rw [hite, add_comm]

/-- **LogUp completeness (`RatFunc`):** if `t` is duplicate-free, every witness element lies in
`t`, and `m j = f.count t[j]` for every `j`, then the witness and table sums are identically equal
in `RatFunc F`. -/
theorem logUp_complete_ratFunc {F : Type*} [Field F] [DecidableEq F] {f t : List F}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (hmem : ∀ x ∈ f, x ∈ t)
    (hm : ∀ j : Fin t.length, m j = f.count t[j]) :
    logUpWitnessRat f = logUpTableRat t m := by
  unfold logUpWitnessRat logUpTableRat
  rw [list_map_sum_eq_sum_count f t ht hmem (fun x => (RatFunc.X + RatFunc.C x)⁻¹)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm j]

/-- **LogUp completeness (field evaluation):** under the same hypotheses, the witness and table
sums agree at every challenge `β : F`. -/
theorem logUp_complete_eval {F : Type*} [Field F] [DecidableEq F] {f t : List F}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (hmem : ∀ x ∈ f, x ∈ t)
    (hm : ∀ j : Fin t.length, m j = f.count t[j]) (β : F) :
    logUpWitnessEval f β = logUpTableEval t m β := by
  unfold logUpWitnessEval logUpTableEval
  rw [list_map_sum_eq_sum_count f t ht hmem (fun x => (β + x)⁻¹)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm j]

section Soundness

private def logUpCoeff {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) (a : F) : F :=
  (f.count a : F) - ∑ j : Fin t.length, if t[j] = a then (m j : F) else 0

private noncomputable def logUpClearedPoly {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) : F[X] :=
  let S : Finset F := f.toFinset ∪ t.toFinset
  ∑ a ∈ S, C (logUpCoeff f t m a) * ∏ b ∈ S.erase a, (X + C b)

private lemma list_map_sum_eq_finset_count {F R : Type*} [Semiring R] [DecidableEq F]
    (l : List F) (S : Finset F) (hl : ∀ x ∈ l, x ∈ S) (φ : F → R) :
    (l.map φ).sum = ∑ a ∈ S, (l.count a : R) * φ a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : x ∈ S := hl x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ∈ S := fun y hy => hl y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.sum_cons, ih hxs]
      have hsplit :
          (∑ a ∈ S, ((x :: xs).count a : R) * φ a) =
            (∑ a ∈ S, (xs.count a : R) * φ a) +
              (∑ a ∈ S, (if a = x then (1 : R) else 0) * φ a) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [List.count_cons]
        by_cases ha : a = x
        · simp [ha, add_mul]
        · have hne : x ≠ a := fun h => ha h.symm
          simp [ha, hne]
      rw [hsplit]
      have hite :
          (∑ a ∈ S, (if a = x then (1 : R) else 0) * φ a) = φ x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro a _ ha
          simp [ha]
        · intro h
          exact False.elim (h hx)
      rw [hite, add_comm]

private lemma sum_fin_eq_finset_sum_ite {F R : Type*} [CommRing R] [DecidableEq F]
    (t : List F) (m : Fin t.length → ℕ) (S : Finset F) (ht : ∀ y ∈ t, y ∈ S) (φ : F → R) :
    (∑ j : Fin t.length, (m j : R) * φ t[j]) =
      ∑ a ∈ S, (∑ j : Fin t.length, if t[j] = a then (m j : R) else 0) * φ a := by
  have hrewrite :
      (∑ a ∈ S, (∑ j : Fin t.length, if t[j] = a then (m j : R) else 0) * φ a) =
        ∑ a ∈ S, ∑ j : Fin t.length, (if t[j] = a then (m j : R) * φ a else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmem : t[(j : ℕ)] ∈ S := ht t[(j : ℕ)] (List.getElem_mem _)
  rw [Finset.sum_eq_single t[(j : ℕ)]]
  · simp
  · intro a _ ha
    rw [ite_eq_right_iff]
    intro h
    exact absurd h.symm ha
  · intro h
    exact False.elim (h hmem)

private lemma logUpClearedPoly_eval_neg {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) {a₀ : F} (ha₀ : a₀ ∈ f.toFinset ∪ t.toFinset) :
    (logUpClearedPoly f t m).eval (-a₀) =
      logUpCoeff f t m a₀ * ∏ b ∈ (f.toFinset ∪ t.toFinset).erase a₀, (-a₀ + b) := by
  let S : Finset F := f.toFinset ∪ t.toFinset
  change (evalRingHom (-a₀))
      (∑ a ∈ S, C (logUpCoeff f t m a) * ∏ b ∈ S.erase a, (X + C b)) = _
  rw [map_sum]
  rw [Finset.sum_eq_single a₀]
  · simp [coe_evalRingHom, eval_prod, S]
  · intro a _ hne
    have ha₀_mem : a₀ ∈ S.erase a := Finset.mem_erase.mpr ⟨hne.symm, ha₀⟩
    have hprod : (∏ b ∈ S.erase a, (X + C b)).eval (-a₀) = 0 := by
      rw [eval_prod]
      refine Finset.prod_eq_zero ha₀_mem ?_
      simp
    simp [coe_evalRingHom, hprod]
  · intro h
    exact False.elim (h ha₀)

private lemma logUpClearedPoly_natDegree_le {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) :
    (logUpClearedPoly f t m).natDegree ≤ (f.toFinset ∪ t.toFinset).card - 1 := by
  let S : Finset F := f.toFinset ∪ t.toFinset
  change (∑ a ∈ S, C (logUpCoeff f t m a) * ∏ b ∈ S.erase a, (X + C b)).natDegree ≤ S.card - 1
  refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  have hsum : (∑ b ∈ S.erase a, (X + C b).natDegree) = (S.erase a).card := by
    have hcongr : (∑ b ∈ S.erase a, (X + C b).natDegree) = ∑ _b ∈ S.erase a, 1 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      exact natDegree_X_add_C b
    rw [hcongr]
    simp
  rw [hsum, Finset.card_erase_of_mem ha]

private lemma logUpClearedPoly_ratFunc_eq {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) :
    (logUpWitnessRat f - logUpTableRat t m) *
        algebraMap F[X] (RatFunc F) (∏ b ∈ f.toFinset ∪ t.toFinset, (X + C b)) =
      algebraMap F[X] (RatFunc F) (logUpClearedPoly f t m) := by
  let S : Finset F := f.toFinset ∪ t.toFinset
  have hfS : ∀ x ∈ f, x ∈ S := fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
  have htS : ∀ y ∈ t, y ∈ S := fun y hy => Finset.mem_union_right _ (List.mem_toFinset.mpr hy)
  have hW : logUpWitnessRat f =
      ∑ a ∈ S, RatFunc.C (f.count a : F) * (RatFunc.X + RatFunc.C a)⁻¹ := by
    unfold logUpWitnessRat
    rw [list_map_sum_eq_finset_count f S hfS (fun x => (RatFunc.X + RatFunc.C x)⁻¹)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have hT : logUpTableRat t m =
      ∑ a ∈ S, RatFunc.C (∑ j : Fin t.length, if t[j] = a then (m j : F) else 0) *
        (RatFunc.X + RatFunc.C a)⁻¹ := by
    unfold logUpTableRat
    have hcast :
        (∑ j : Fin t.length, ((m j : ℕ) : RatFunc F) * (RatFunc.X + RatFunc.C t[j])⁻¹) =
          ∑ j : Fin t.length, (m j : RatFunc F) * (RatFunc.X + RatFunc.C t[j])⁻¹ := rfl
    rw [hcast, sum_fin_eq_finset_sum_ite t m S htS (fun x => (RatFunc.X + RatFunc.C x)⁻¹)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hCsum :
        (∑ j : Fin t.length, if t[j] = a then (m j : RatFunc F) else 0) =
          RatFunc.C (∑ j : Fin t.length, if t[j] = a then (m j : F) else 0) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hCsum]
  rw [hW, hT, ← Finset.sum_sub_distrib, Finset.sum_mul]
  change (∑ a ∈ S, (RatFunc.C (f.count a : F) * (RatFunc.X + RatFunc.C a)⁻¹ -
      RatFunc.C (∑ j : Fin t.length, if t[j] = a then (m j : F) else 0) *
        (RatFunc.X + RatFunc.C a)⁻¹) *
      algebraMap F[X] (RatFunc F) (∏ b ∈ S, (X + C b))) =
    algebraMap F[X] (RatFunc F) (∑ a ∈ S, C (logUpCoeff f t m a) * ∏ b ∈ S.erase a, (X + C b))
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hne : RatFunc.X + RatFunc.C a ≠ 0 := by
    have hpoly : X + C a ≠ 0 := X_add_C_ne_zero a
    have halg : algebraMap F[X] (RatFunc F) (X + C a) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hpoly
    simpa [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using halg
  have hprod :
      algebraMap F[X] (RatFunc F) (∏ b ∈ S, (X + C b)) =
        (RatFunc.X + RatFunc.C a) *
          algebraMap F[X] (RatFunc F) (∏ b ∈ S.erase a, (X + C b)) := by
    rw [← Finset.mul_prod_erase S (fun b => X + C b) ha, map_mul]
    simp [map_add]
  rw [← sub_mul, ← map_sub, show (f.count a : F) -
      ∑ j : Fin t.length, (if t[j] = a then (m j : F) else 0) = logUpCoeff f t m a from rfl]
  rw [hprod, mul_assoc, ← mul_assoc (RatFunc.X + RatFunc.C a)⁻¹ (RatFunc.X + RatFunc.C a)]
  rw [inv_mul_cancel₀ hne, one_mul]
  simp [map_mul]

private lemma logUpClearedPoly_eval_eq {F : Type*} [Field F] [DecidableEq F]
    (f t : List F) (m : Fin t.length → ℕ) (β : F)
    (hβ : ∀ a ∈ f.toFinset ∪ t.toFinset, β + a ≠ 0) :
    (logUpWitnessEval f β - logUpTableEval t m β) *
        (∏ b ∈ f.toFinset ∪ t.toFinset, (β + b)) =
      (logUpClearedPoly f t m).eval β := by
  let S : Finset F := f.toFinset ∪ t.toFinset
  have hfS : ∀ x ∈ f, x ∈ S := fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
  have htS : ∀ y ∈ t, y ∈ S := fun y hy => Finset.mem_union_right _ (List.mem_toFinset.mpr hy)
  have hW : logUpWitnessEval f β = ∑ a ∈ S, (f.count a : F) * (β + a)⁻¹ := by
    unfold logUpWitnessEval
    exact list_map_sum_eq_finset_count f S hfS (fun x => (β + x)⁻¹)
  have hT : logUpTableEval t m β =
      ∑ a ∈ S, (∑ j : Fin t.length, if t[j] = a then (m j : F) else 0) * (β + a)⁻¹ := by
    unfold logUpTableEval
    exact sum_fin_eq_finset_sum_ite t m S htS (fun x => (β + x)⁻¹)
  rw [hW, hT, ← Finset.sum_sub_distrib, Finset.sum_mul]
  change (∑ a ∈ S, ((f.count a : F) * (β + a)⁻¹ -
      (∑ j : Fin t.length, if t[j] = a then (m j : F) else 0) * (β + a)⁻¹) *
      ∏ b ∈ S, (β + b)) =
    (evalRingHom β) (∑ a ∈ S, C (logUpCoeff f t m a) * ∏ b ∈ S.erase a, (X + C b))
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← sub_mul]
  change logUpCoeff f t m a * (β + a)⁻¹ * ∏ b ∈ S, (β + b) = _
  rw [← Finset.mul_prod_erase S (fun b => β + b) ha]
  rw [mul_assoc, ← mul_assoc (β + a)⁻¹ (β + a), inv_mul_cancel₀ (hβ a ha), one_mul]
  simp [coe_evalRingHom, eval_prod]

private lemma logUpCoeff_eq_zero_of_clearedPoly_eq_zero {F : Type*} [Field F] [DecidableEq F]
    {f t : List F} {m : Fin t.length → ℕ} (hzero : logUpClearedPoly f t m = 0) :
    ∀ a ∈ f.toFinset ∪ t.toFinset, logUpCoeff f t m a = 0 := by
  intro a ha
  have heval : (logUpClearedPoly f t m).eval (-a) = 0 := by rw [hzero, eval_zero]
  rw [logUpClearedPoly_eval_neg f t m ha] at heval
  rcases mul_eq_zero.mp heval with hc | hprod
  · exact hc
  · rw [Finset.prod_eq_zero_iff] at hprod
    rcases hprod with ⟨b, hb, hba⟩
    have hne : b ≠ a := (Finset.mem_erase.mp hb).left
    exact False.elim (hne (by linear_combination hba))

private lemma logUpCoeff_eq_zero_of_nodup {F : Type*} [Field F] [DecidableEq F]
    {f t : List F} {m : Fin t.length → ℕ} (ht : t.Nodup)
    (hzero : ∀ a ∈ f.toFinset ∪ t.toFinset, logUpCoeff f t m a = 0) :
    (∀ j : Fin t.length, (m j : F) = (f.count t[j] : F)) ∧
      (∀ x ∈ f, x ∉ t → (f.count x : F) = 0) := by
  constructor
  · intro j
    have hmem : t[j] ∈ f.toFinset ∪ t.toFinset :=
      Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _))
    have hc := hzero t[j] hmem
    unfold logUpCoeff at hc
    have hsum : (∑ k : Fin t.length, if t[k] = t[j] then (m k : F) else 0) = (m j : F) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        have hne : t[(k : ℕ)] ≠ t[(j : ℕ)] := fun h => hk (Fin.ext (ht.getElem_inj_iff.mp h))
        rw [ite_eq_right_iff]
        intro h
        exact absurd h hne
      · intro h
        exact False.elim (h (Finset.mem_univ j))
    rw [hsum, sub_eq_zero] at hc
    exact hc.symm
  · intro x hx hnt
    have hmem : x ∈ f.toFinset ∪ t.toFinset :=
      Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
    have hc := hzero x hmem
    unfold logUpCoeff at hc
    have hsum : (∑ j : Fin t.length, if t[j] = x then (m j : F) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : t[(j : ℕ)] ≠ x := fun h => hnt (h ▸ List.getElem_mem _)
      rw [ite_eq_right_iff]
      intro h
      exact absurd h hne
    rw [hsum, sub_zero] at hc
    exact hc

/-- **LogUp rational-function soundness:** over any field `F` and duplicate-free table `t`, if
the LogUp identity holds in `RatFunc F`, then every table entry's multiplicity agrees modulo
`char F` with its witness count and every out-of-table witness entry has zero multiplicity modulo
`char F`. -/
theorem logUp_sound_ratFunc {F : Type*} [Field F] [DecidableEq F] {f t : List F}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (heq : logUpWitnessRat f = logUpTableRat t m) :
    (∀ j : Fin t.length, (m j : F) = (f.count t[j] : F)) ∧
      (∀ x ∈ f, x ∉ t → (f.count x : F) = 0) := by
  have hpoly : logUpClearedPoly f t m = 0 := by
    apply RatFunc.algebraMap_injective F
    rw [← logUpClearedPoly_ratFunc_eq, heq, sub_self, zero_mul, map_zero]
  exact logUpCoeff_eq_zero_of_nodup ht (logUpCoeff_eq_zero_of_clearedPoly_eq_zero hpoly)

private lemma zmod_natCast_eq_zero_iff_lt {q n : ℕ} [Fact (Nat.Prime q)] (hn : n < q) :
    ((n : ℕ) : ZMod q) = 0 ↔ n = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨fun hdvd => Nat.eq_zero_of_dvd_of_lt hdvd hn, fun h0 => by subst h0; exact dvd_zero q⟩

private lemma zmod_natCast_eq_iff_lt {q a b : ℕ} [Fact (Nat.Prime q)] (ha : a < q) (hb : b < q) :
    ((a : ℕ) : ZMod q) = ((b : ℕ) : ZMod q) ↔ a = b := by
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval
  · intro h
    subst h
    rfl

/-- **LogUp characteristic-guarded soundness (`ZMod q`):** over a prime field `ZMod q`, if `t` is
duplicate-free, `f.length < q`, `∀ j, m j < q`, and the LogUp identity holds in `RatFunc (ZMod q)`,
then every witness element lies in `t` and every multiplicity equals `f.count t[j]`. -/
theorem logUp_sound_zmod {q : ℕ} [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (hf : f.length < q) (hm : ∀ j : Fin t.length, m j < q)
    (heq : logUpWitnessRat f = logUpTableRat t m) :
    (∀ x ∈ f, x ∈ t) ∧ (∀ j : Fin t.length, m j = f.count t[j]) := by
  obtain ⟨hmult, hout⟩ := logUp_sound_ratFunc ht heq
  constructor
  · intro x hx
    by_contra hnt
    have hcast : ((f.count x : ℕ) : ZMod q) = 0 := hout x hx hnt
    have hlt : f.count x < q := lt_of_le_of_lt (List.count_le_length) hf
    have hzero : f.count x = 0 := (zmod_natCast_eq_zero_iff_lt hlt).mp hcast
    exact Nat.ne_of_gt (List.count_pos_iff.mpr hx) hzero
  · intro j
    have hlt : f.count t[j] < q := lt_of_le_of_lt (List.count_le_length) hf
    exact (zmod_natCast_eq_iff_lt (hm j) hlt).mp (hmult j)

/-- **LogUp concrete random-challenge soundness:** for a duplicate-free table `t` over `ZMod q`
with characteristic guards `f.length < q` and `∀ j, m j < q`, if the lookup witness is invalid
(either an out-of-table entry exists or a multiplicity disagrees), then a uniformly random
challenge `β : ZMod q` avoiding all witness and table poles falsely accepts with probability at most
`((f.toFinset ∪ t.toFinset).card - 1) / q`. -/
theorem toOuterMeasure_logUp_eval_eq_le {q : ℕ} [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    {m : Fin t.length → ℕ} (ht : t.Nodup) (hf : f.length < q) (hm : ∀ j : Fin t.length, m j < q)
    (hinvalid : (∃ x ∈ f, x ∉ t) ∨ (∃ j : Fin t.length, m j ≠ f.count t[j])) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
      {β : ZMod q | (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
        logUpWitnessEval f β = logUpTableEval t m β} ≤
      (((f.toFinset ∪ t.toFinset).card - 1 : ℕ) : ℝ≥0∞) / q := by
  have hpoly_ne : logUpClearedPoly f t m ≠ 0 := by
    intro hzero
    obtain ⟨hmult, hout⟩ :=
      logUpCoeff_eq_zero_of_nodup ht (logUpCoeff_eq_zero_of_clearedPoly_eq_zero hzero)
    rcases hinvalid with ⟨x, hx, hnt⟩ | ⟨j, hj⟩
    · have hlt : f.count x < q := lt_of_le_of_lt (List.count_le_length) hf
      have hc0 : f.count x = 0 := (zmod_natCast_eq_zero_iff_lt hlt).mp (hout x hx hnt)
      exact Nat.ne_of_gt (List.count_pos_iff.mpr hx) hc0
    · have hlt : f.count t[j] < q := lt_of_le_of_lt (List.count_le_length) hf
      exact hj ((zmod_natCast_eq_iff_lt (hm j) hlt).mp (hmult j))
  have hbound :=
    PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq (R := ZMod q)
      (p := logUpClearedPoly f t m) (q := 0) hpoly_ne
      (logUpClearedPoly_natDegree_le f t m) (by simp)
      (S := {β : ZMod q | (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
        logUpWitnessEval f β = logUpTableEval t m β})
      (fun β hβ => by
        rcases hβ with ⟨hβf, hβt, heq⟩
        have hβS : ∀ a ∈ f.toFinset ∪ t.toFinset, β + a ≠ 0 := by
          intro a ha
          rcases Finset.mem_union.mp ha with haf | hat
          · exact hβf a (List.mem_toFinset.mp haf)
          · exact hβt a (List.mem_toFinset.mp hat)
        rw [← logUpClearedPoly_eval_eq f t m β hβS, heq, sub_self, zero_mul, eval_zero])
  simpa [ZMod.card] using hbound

end Soundness

end LogUp

end Cslib.Crypto.Protocols.LogUp
