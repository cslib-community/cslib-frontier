/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import Mathlib.Tactic.Linarith

/-!
# Difference Lemma for `(out, bad)` Boolean Distributions

Bounds the difference between the `true` probabilities of the first marginals of two distributions
on `Bool x Bool` that assign equal mass to every `(o, false)` outcome.

## Main results

* `Cslib.Probability.PMF.abs_fst_sub_le_of_eq_on_false`: difference bound in terms of the second
  marginal's `true` probability.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Difference lemma for two `(out, bad)` distributions agreeing whenever `bad = false`. -/
theorem abs_fst_sub_le_of_eq_on_false (p q : PMF (Bool × Bool))
    (h : ∀ o : Bool, p (o, false) = q (o, false)) :
    |(p.map Prod.fst true).toReal - (q.map Prod.fst true).toReal| ≤
      (q.map Prod.snd true).toReal := by
  have hsum (r : PMF (Bool × Bool)) :
      (r (true, true)).toReal + (r (false, true)).toReal +
        (r (true, false)).toReal + (r (false, false)).toReal = 1 := by
    have ht : ∑ x : Bool × Bool, (r x).toReal = 1 := by
      have h1 : (∑ x : Bool × Bool, r x).toReal = 1 := by
        rw [show (∑ x : Bool × Bool, r x) = 1 by simpa [tsum_fintype] using r.tsum_coe,
          ENNReal.toReal_one]
      have h2 := ENNReal.toReal_sum (s := (Finset.univ : Finset (Bool × Bool)))
        (fun x _ => PMF.apply_ne_top r x)
      exact h2.symm.trans h1
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at ht
    linarith
  have hfst (r : PMF (Bool × Bool)) :
      (r.map Prod.fst true).toReal = (r (true, true)).toReal + (r (true, false)).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Bool.true_eq, ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, add_zero]
    exact ENNReal.toReal_add (PMF.apply_ne_top r (true, true)) (PMF.apply_ne_top r (true, false))
  have hsnd (r : PMF (Bool × Bool)) :
      (r.map Prod.snd true).toReal = (r (true, true)).toReal + (r (false, true)).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Bool.true_eq, ↓reduceIte, Bool.false_eq_true, Finset.sum_ite_eq', Finset.mem_univ,
      add_zero]
    exact ENNReal.toReal_add (PMF.apply_ne_top r (true, true)) (PMF.apply_ne_top r (false, true))
  have h1 := congrArg ENNReal.toReal (h true)
  have h2 := congrArg ENNReal.toReal (h false)
  have hsumP := hsum p
  have hsumQ := hsum q
  have hnn : ∀ r : PMF (Bool × Bool), ∀ x, 0 ≤ (r x).toReal := fun _ _ => ENNReal.toReal_nonneg
  rw [hfst p, hfst q, hsnd q, h1]
  rw [h1, h2] at hsumP
  have hd : (p (true, true)).toReal + (p (false, true)).toReal =
      (q (true, true)).toReal + (q (false, true)).toReal := by linarith
  rw [abs_le]
  constructor <;> linarith [hnn p (true, true), hnn p (false, true), hnn q (true, true),
    hnn q (false, true)]

end Cslib.Probability.PMF
