/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Balanced Boolean predicate on a finite type

Defines a canonical balanced Boolean predicate `halfPred` splitting a finite type `a` via
`Fintype.equivFin a` into halves of size `|a| / 2` and `|a| - |a| / 2`, and computes the exact
collision probability on two independent uniform draws directly in the reals.
-/

namespace Cslib.Probability.PMF

/-- Balanced Boolean predicate splitting a finite type `a` into halves of cardinality `|a| / 2`
and `|a| - |a| / 2` via `Fintype.equivFin`. -/
@[expose] public noncomputable def halfPred (α : Type*) [Fintype α] (x : α) : Bool :=
  decide ((Fintype.equivFin α x).val < Fintype.card α / 2)

/-- Exactly `|a| / 2` elements of `a` satisfy `halfPred a x = true`. -/
public theorem card_halfPred_true (α : Type*) [Fintype α] :
    (Finset.univ.filter fun x : α => halfPred α x = true).card = Fintype.card α / 2 := by
  have hle : Fintype.card α / 2 ≤ Fintype.card α := Nat.div_le_self _ _
  have hbij : (Finset.univ.filter fun x : α => halfPred α x = true).card =
      (Finset.range (Fintype.card α / 2)).card :=
    Finset.card_bij (fun x _ => (Fintype.equivFin α x).val)
      (fun x hx => Finset.mem_range.mpr (by simpa [halfPred] using hx))
      (fun _ _ _ _ h => (Fintype.equivFin α).injective (Fin.ext h))
      fun k hk => ⟨(Fintype.equivFin α).symm ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hle⟩,
        by simpa [halfPred] using Finset.mem_range.mp hk,
        by simp⟩
  rw [hbij, Finset.card_range]

/-- Probability that two independent uniform draws from `a` agree under `halfPred a`, computed
directly in the reals. -/
public theorem uniformOfFintype_halfPred_beq_toReal {α : Type*} [Fintype α] [Nonempty α] :
    (((PMF.uniformOfFintype α).bind fun x =>
      (PMF.uniformOfFintype α).bind fun y =>
        PMF.pure (halfPred α y == halfPred α x)) true).toReal =
      (((Fintype.card α / 2 : ℕ) : ℝ) ^ 2 +
        ((Fintype.card α - Fintype.card α / 2 : ℕ) : ℝ) ^ 2) /
        (Fintype.card α : ℝ) ^ 2 := by
  have htrue := card_halfPred_true α
  have hfalse : (Finset.univ.filter fun x : α => halfPred α x = false).card =
      Fintype.card α - Fintype.card α / 2 := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset α)) (p := fun x => halfPred α x = true)
    have hneg : Finset.univ.filter (fun x : α => ¬halfPred α x = true) =
        Finset.univ.filter (fun x : α => halfPred α x = false) := by
      ext x
      cases halfPred α x <;> simp
    rw [hneg, htrue, Finset.card_univ] at htot
    omega
  have hrow (b : Bool) : ∑ y : α, ((PMF.pure (halfPred α y == b) true).toReal) =
      if b then ((Fintype.card α / 2 : ℕ) : ℝ)
      else ((Fintype.card α - Fintype.card α / 2 : ℕ) : ℝ) := by
    have hterm (y : α) : (PMF.pure (halfPred α y == b) true).toReal =
        if halfPred α y = b then (1 : ℝ) else 0 := by
      cases halfPred α y <;> cases b <;> simp [PMF.pure_apply]
    simp_rw [hterm, Finset.sum_boole]
    cases b <;> simp [htrue, hfalse]
  rw [uniformOfFintype_bind_apply_toReal]
  simp_rw [uniformOfFintype_bind_apply_toReal, hrow, ← Finset.sum_div]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, htrue]
  have hcomp : (Finset.univ.filter fun x : α => ¬halfPred α x = true).card =
      Fintype.card α - Fintype.card α / 2 := by
    simpa only [Bool.not_eq_true] using hfalse
  rw [hcomp, ← sq, ← sq, div_div, ← sq]

end Cslib.Probability.PMF
