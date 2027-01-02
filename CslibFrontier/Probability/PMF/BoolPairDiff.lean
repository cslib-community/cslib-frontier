/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Marginal
import Mathlib.Tactic.Linarith

/-!
# Difference Lemma for `(out, bad)` Product Distributions

Bounds the difference between the first-marginal probabilities at any outcome `a : α` of two
distributions on `α × Bool` that assign equal mass to every `(o, false)` outcome.

## Main results

* `Cslib.Probability.PMF.abs_fst_sub_le_of_eq_on_false`: difference bound in terms of the second
  marginal's `true` probability.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Difference lemma for two `(out, bad)` distributions agreeing whenever `bad = false`. -/
theorem abs_fst_sub_le_of_eq_on_false {α : Type*} (p q : PMF (α × Bool)) (a : α)
    (h : ∀ o : α, p (o, false) = q (o, false)) :
    |(p.map Prod.fst a).toReal - (q.map Prod.fst a).toReal| ≤
      (q.map Prod.snd true).toReal := by
  have hfst (r : PMF (α × Bool)) : r.map Prod.fst a = r (a, true) + r (a, false) := by
    rw [PMF.map_apply, tsum_prod', tsum_eq_single a]
    · simp
    · intro x hx
      simp [Ne.symm hx]
  have hle (r : PMF (α × Bool)) : r (a, true) ≤ r.map Prod.snd true := by
    classical
    rw [PMF.map_apply]
    have h0 := le_tsum (f := fun x : α × Bool => if true = x.2 then r x else 0) (a, true)
    simpa using h0
  have hfalse : p.map Prod.snd false = q.map Prod.snd false := by
    simp only [PMF.map_apply, tsum_prod', tsum_bool]
    exact tsum_congr fun x => by simp [h x]
  have hsnd : p.map Prod.snd true = q.map Prod.snd true := by
    have hsum (r : PMF (α × Bool)) : r.map Prod.snd true + r.map Prod.snd false = 1 := by
      simpa [tsum_bool] using (r.map Prod.snd).tsum_coe
    exact (ENNReal.add_left_inj (PMF.apply_ne_top _ _)).mp
      ((hsum p).trans ((hfalse ▸ hsum q).symm))
  have h1 :
      (p.map Prod.fst a).toReal ≤ (q.map Prod.fst a).toReal + (q.map Prod.snd true).toReal := by
    have hle' : p.map Prod.fst a ≤ q.map Prod.fst a + q.map Prod.snd true := by
      calc p.map Prod.fst a = p (a, true) + q (a, false) := by rw [hfst p, h a]
        _ ≤ p.map Prod.snd true + (q (a, true) + q (a, false)) :=
          add_le_add (hle p) le_add_self
        _ = q.map Prod.fst a + q.map Prod.snd true := by rw [hfst q, hsnd, add_comm]
    exact ENNReal.toReal_le_add hle' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have h2 :
      (q.map Prod.fst a).toReal ≤ (p.map Prod.fst a).toReal + (q.map Prod.snd true).toReal := by
    have hle' : q.map Prod.fst a ≤ p.map Prod.fst a + q.map Prod.snd true := by
      calc q.map Prod.fst a = q (a, true) + p (a, false) := by rw [hfst q, h a]
        _ ≤ q.map Prod.snd true + (p (a, true) + p (a, false)) :=
          add_le_add (hle q) le_add_self
        _ = p.map Prod.fst a + q.map Prod.snd true := by rw [hfst p, add_comm]
    exact ENNReal.toReal_le_add hle' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Cslib.Probability.PMF
