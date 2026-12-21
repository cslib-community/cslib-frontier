/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Deleting one marked block

One agreement makes the product of the prediction errors zero. Expand that product
and move the term with no predictions to the other side. Each remaining term uses
at least one prediction, so we can delete the first marked block and pad later marks.
This only requires a prefix OR and a choice between adjacent inputs.
-/

namespace Cslib.Circuits.Frontier.Compiler.Prediction

variable {X : Type*} {k d : ℕ}

/-- Whether a marked coordinate occurs before position `q`. -/
@[expose] public def seen (g : Fin k → Bool) (q : ℕ) : Bool :=
  decide (∃ i, i.val < q ∧ g i = true)

/-- All predictions used before position `q` are true. -/
@[expose] public def good (p g : Fin k → Bool) (q : ℕ) : Bool :=
  decide (∀ i, i.val < q → g i = true → p i = true)

public theorem seen_succ (g : Fin k → Bool) (i : Fin k) :
    seen g (i.val + 1) = (seen g i.val || g i) := by
  have e (j : Fin k) : j.val < i.val + 1 ↔ j.val < i.val ∨ j = i := by lia
  apply Bool.eq_iff_iff.mpr
  simp [seen, e, or_and_right, exists_or]

public theorem good_succ (p g : Fin k → Bool) (i : Fin k) :
    good p g (i.val + 1) = (good p g i.val && (!g i || p i)) := by
  have e (j : Fin k) : j.val < i.val + 1 ↔ j.val < i.val ∨ j = i := by lia
  apply Bool.eq_iff_iff.mpr
  simp [good, e, or_imp, forall_and]

/-- Drop the first mark and substitute an accepting block at every later mark. -/
@[expose] public def eraseFirst (pad : X) (x : Fin (d + 1) → X)
    (g : Fin (d + 1) → Bool) (j : Fin d) : X :=
  if seen g (j.val + 1) then if g j.succ then pad else x j.succ else x j.castSucc

private theorem erase_prod {R : Type*} [CommRing R] (pad : X) (f : X → R) (hf : f pad = 1)
    (x : Fin (d + 1) → X) (g : Fin (d + 1) → Bool) (hs : seen g (d + 1) = true) :
    (∏ j, f (eraseFirst pad x g j)) = ∏ i, if g i then 1 else f (x i) := by
  let s := Finset.univ.filter (fun i => g i = true)
  have h : s.Nonempty := by
    obtain ⟨i, _, hi⟩ := of_decide_eq_true hs
    exact ⟨i, by simp [s, hi]⟩
  let a := s.min' h
  have ha : g a = true := (Finset.mem_filter.mp (s.min'_mem h)).2
  have le (i) (hi : g i = true) : a ≤ i := s.min'_le i (by simp [s, hi])
  rw [Fin.prod_univ_succAbove _ a, ite_eq_left ha, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : a ≤ j.castSucc
  · have he : seen g (j.val + 1) = true := decide_eq_true ⟨a, Nat.lt_succ_of_le hj, ha⟩
    rw [Fin.succAbove_of_le_castSucc _ _ hj]
    simp [eraseFirst, he, apply_ite f, hf]
  · have hn (i) (hi : i.val < j.val + 1) : g i ≠ true :=
      fun hg => hj ((le i hg).trans (Nat.le_of_lt_succ hi))
    have he : seen g (j.val + 1) ≠ true := by
      simpa [seen] using hn
    rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge hj)]
    simp [eraseFirst, he, hn j.castSucc (by simp)]

/-- The first coordinate absorbs the overall minus sign in inclusion-exclusion. -/
@[expose] public def maskSign (R : Type*) [CommRing R] (i : Fin (d + 1)) (b : Bool) : R :=
  let v : R := if b then -1 else 1
  if i = 0 then -v else v

variable (R : Type*) [CommRing R] (f : X → Bool) (pad : X)
  (x : Fin (d + 1) → X) (p : Fin (d + 1) → Bool)

private def term (i : Fin (d + 1)) (b : Bool) : R :=
  if b then -(if p i then 1 else 0) else if f (x i) then 1 else 0

private theorem mask_term (hf : f pad = true) (g : Fin (d + 1) → Bool) :
    (∏ i, maskSign R i (g i)) *
      (if seen g (d + 1) && good p g (d + 1) then
        ∏ j, if f (eraseFirst pad x g j) then (1 : R) else 0
      else 0) =
      (if g = (fun _ => false) then ∏ i, if f (x i) then (1 : R) else 0 else 0) -
        ∏ i, term R f x p i (g i) := by
  by_cases h : g = fun _ => false
  · simp [h, seen, term]
  have hs : seen g (d + 1) = true := by
    by_contra hn
    apply h
    funext i
    exact Bool.eq_false_iff.mpr fun hi => hn (decide_eq_true ⟨i, i.isLt, hi⟩)
  simp only [hs, Bool.true_and, ite_eq_right h, zero_sub]
  by_cases hg : good p g (d + 1) = true
  · have e : (∏ i, maskSign R i (g i)) = -∏ i, if g i then (-1 : R) else 1 := by
      simp [Fin.prod_univ_succ, maskSign]
    rw [ite_eq_left hg, erase_prod pad (fun a => if f a then (1 : R) else 0)
      (by simp [hf]) x g hs, e, neg_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hi : g i with
    | false => simp [term]
    | true => simp [term, of_decide_eq_true hg i i.isLt hi]
  · rw [ite_eq_right hg, mul_zero, eq_comm, neg_eq_zero]
    obtain ⟨i, hi, he⟩ : ∃ i, g i = true ∧ p i = false := by simpa [good] using hg
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [term, hi, he])

/-- One correct prediction suffices to replace a product of `d + 1` evaluations by
a signed sum of products of `d` evaluations on adjacent selections. -/
public theorem sum_eraseFirst (hf : f pad = true) (hp : ∃ i, p i = f (x i)) :
    (∑ g : Fin (d + 1) → Bool, (∏ i, maskSign R i (g i)) *
      if seen g (d + 1) && good p g (d + 1) then
        ∏ j, if f (eraseFirst pad x g j) then (1 : R) else 0
      else 0) = ∏ i, if f (x i) then (1 : R) else 0 := by
  simp only [mask_term R f pad x p hf, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Fintype.prod_sum]
  obtain ⟨i, hi⟩ := hp
  rw [Finset.prod_eq_zero (f := fun j => ∑ b, term R f x p j b) (Finset.mem_univ i)
    (by simp [term, hi]), sub_zero]

end Cslib.Circuits.Frontier.Compiler.Prediction
