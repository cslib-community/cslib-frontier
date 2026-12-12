/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Division and remainder of unary counters

A quotient/remainder loop scans the unary dividend and captures the divisor. One invariant
proves its arithmetic specification and the linear bound on encoded intermediate states,
including divisor zero. The fixed-divisor interface follows by composition.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.unary_divMod`: compute quotient and remainder.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_div`, `.unary_mod`: project either result.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_div_const`: division by a fixed natural.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_div'`, `.unary_mod'`: composition rules for
  `fun_prop` on plain certificates.

## References

The machine realization uses the invariant-based loop calculus in `PolyTime.Iteration`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Compute both quotient and remainder with a runtime unary divisor. Division by zero returns
`(0, dividend)`, matching Lean's conventions. All intermediate counters have linear size. -/
theorem unary_divMod : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2))
    (encProd encUnary encUnary) (encProd encUnary encUnary) := by
  let step (divisor : ℕ) (state : ℕ × ℕ) :=
    if state.2 + 1 == divisor then (state.1 + 1, 0) else (state.1, state.2 + 1)
  have hstep : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => step p.1 p.2)
      (encProd encUnary (encProd encUnary encUnary)) (encProd encUnary encUnary) := by
    have hdiv : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1)
        (encProd encUnary (encProd encUnary encUnary)) encUnary :=
      fst encUnary (encProd encUnary encUnary)
    have hq : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1)
        (encProd encUnary (encProd encUnary encUnary)) encUnary :=
      (fst encUnary encUnary).comp (snd encUnary (encProd encUnary encUnary))
    have hr : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2)
        (encProd encUnary (encProd encUnary encUnary)) encUnary :=
      (snd encUnary encUnary).comp (snd encUnary (encProd encUnary encUnary))
    exact ite' (unary_beq (unary_add' hr (const 1)) hdiv)
      ((unary_add' hq (const 1)).prod (const 0))
      (hq.prod (unary_add' hr (const 1)))
  have hbound : PolyBounded (fun p : ℕ × ℕ => (encProd encUnary encUnary p).length)
      (fun p => 3 * p.1 + 1) :=
    polyBounded (unary_add' (unary_mul' (const 3) (fst encUnary encUnary)) (const 1))
  obtain ⟨hefficient, hspec⟩ := iterateWith_spec (par := Prod.snd) (count := Prod.fst)
    (init := fun _ => (0, 0)) (encIn := encProd encUnary encUnary)
    (snd encUnary encUnary) (fst encUnary encUnary) (const (0, 0)) hstep
    (fun p i state => i = p.2 * state.1 + state.2 ∧ state.1 ≤ i ∧
      (p.2 = 0 → state.1 = 0) ∧ (0 < p.2 → state.2 < p.2))
    (fun _ => ⟨by simp only [Nat.mul_zero, Nat.add_zero], Nat.le_refl 0, fun _ => rfl, id⟩)
    (fun p i state _ h => by
      dsimp only [step]
      split <;> rename_i htest
      · have heq : state.2 + 1 = p.2 := beq_iff_eq.mp htest
        refine ⟨?_, by omega, fun hz => by omega, fun hpos => hpos⟩
        dsimp only
        rw [Nat.mul_add_one, h.1, Nat.add_assoc, heq, Nat.add_zero]
      · have hne : state.2 + 1 ≠ p.2 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr htest)
        refine ⟨by rw [h.1, Nat.add_assoc], by omega, h.2.2.1, fun hpos => ?_⟩
        have := h.2.2.2 hpos
        omega)
    (size := fun p => 3 * p.1 + 1) hbound (fun _ i state hi h => by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      have hrem : state.2 ≤ i := h.1 ▸ Nat.le_add_left _ _
      have hq : state.1 ≤ i := h.2.1
      omega)
  have hresult (p : ℕ × ℕ) : (step p.2)^[p.1] (0, 0) = (p.1 / p.2, p.1 % p.2) := by
    have h := hspec p
    have hquot : ((step p.2)^[p.1] (0, 0)).1 = p.1 / p.2 := by
      rcases Nat.eq_zero_or_pos p.2 with hzero | hpos
      · simpa only [hzero, Nat.div_zero] using h.2.2.1 hzero
      · symm
        refine Nat.div_eq_of_lt_le ?_ ?_
        · exact (Nat.mul_comm _ _).le.trans ((Nat.le_add_right _ _).trans h.1.symm.le)
        · exact h.1.le.trans_lt ((Nat.add_lt_add_left (h.2.2.2 hpos) _).trans_eq
            (by rw [Nat.add_one_mul, Nat.mul_comm _ p.2]))
    refine Prod.ext hquot ?_
    have h1 := h.1
    rw [hquot] at h1
    exact Nat.add_left_cancel (h1.symm.trans (Nat.div_add_mod p.1 p.2).symm)
  simpa only [hresult] using hefficient

/-- Division of two unary counters. -/
@[fun_prop]
theorem unary_div : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
    (encProd encUnary encUnary) encUnary := unary_divMod.fst'

/-- Remainder of two unary counters. -/
@[fun_prop]
theorem unary_mod : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
    (encProd encUnary encUnary) encUnary := unary_divMod.snd'

/-- Division by a fixed natural is a special case of runtime unary division. -/
@[fun_prop]
theorem unary_div_const (divisor : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n / divisor) encUnary encUnary :=
  unary_div.comp (id'.prod (const divisor))

end Turing.MultiTapeTM.ComputableInPolyTime

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Divide two computed unary naturals with the same full input context. -/
@[fun_prop]
theorem unary_div' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encUnary)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => left a / right a) input encUnary :=
  unary_div.comp (hleft.prod hright)

/-- Take the remainder of two computed unary naturals with the same full input context. -/
@[fun_prop]
theorem unary_mod' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encUnary)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => left a % right a) input encUnary :=
  unary_mod.comp (hleft.prod hright)

end Turing.MultiTapeTM.ComputableInPolyTime
