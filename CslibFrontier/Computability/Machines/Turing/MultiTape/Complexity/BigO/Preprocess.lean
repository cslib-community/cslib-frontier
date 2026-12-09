/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Tactic.NatBound

/-!
# Polynomial-time preprocessing of exponential bounds

A computation within time `2 ^ E` times a polynomial in the length of its input and within
polynomial space keeps bounds of this form when its input is first computed by a polynomial-time
map: the map takes polynomial time, and the length of its value is polynomial in the length of the
original input, so the polynomial factors compose
(`Turing.MultiTapeTM.ComputableInO.comp_polyTime`). Subexponential counters on encoded instances
thereby transfer along polynomial-time reductions from other encodings.

## Main results

* `Turing.MultiTapeTM.ComputableInO.comp_polyTime`: polynomial-time preprocessing keeps a time
  bound `2 ^ E` times a polynomial and a polynomial space bound.
-/

public section

namespace Turing.MultiTapeTM

variable {α β γ : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
  {encOut : γ ↪ List Bool}

/-- **Polynomial-time preprocessing keeps a time bound `2 ^ E` times a polynomial.** If `f` runs,
on the values of a polynomial-time map `g`, within time `2 ^ E a` times a polynomial in the length
of `g a` and within space polynomial in that length, then `f ∘ g` runs within time `2 ^ E a` times
a polynomial in the length of `a`, and within polynomial space. -/
theorem ComputableInO.comp_polyTime {f : β → γ} {g : α → β} {T S : β → ℕ} {E : α → ℕ}
    {e b : ℕ} (hf : ComputableInO f encMid encOut T S) (hg : ComputableInPolyTime g encIn encMid)
    (hT : ∀ a, T (g a) ≤ 2 ^ E a * ((encMid (g a)).length + 1) ^ e)
    (hS : ∀ a, S (g a) ≤ ((encMid (g a)).length + 1) ^ b) :
    ∃ e' b' : ℕ, ComputableInO (fun a => f (g a)) encIn encOut
      (fun a => 2 ^ E a * ((encIn a).length + 1) ^ e')
      (fun a => ((encIn a).length + 1) ^ b') := by
  obtain ⟨d, e₀, hdeg⟩ := hg.exists_degree
  obtain ⟨c, hlen⟩ := hdeg.2
  refine ⟨d + e₀ * e, d + e₀ * b, (hf.comp hdeg.inO).mono ((c + 1) ^ e + (c + 1) ^ b + 1)
    (fun a => ?_) (fun a => ?_)⟩
  all_goals
    have hM : (encMid (g a)).length + 1 ≤ (c + 1) * ((encIn a).length + 1) ^ e₀ := by
      nat_bound [hlen a]
  · nat_bound [hT a]
  · nat_bound [hS a]

end Turing.MultiTapeTM
