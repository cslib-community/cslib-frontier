/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.AFA

/-!
# AFA without negations

An AFA is *without negations* [Yu1997, §2.3.3] if each function `g q a` is built from `∧` and
`∨` only, i.e. is a monotone Boolean function of the vector of results. Yu's Theorem 2.10 states
that every AFA with state set `Q` has an equivalent AFA without negations with at most `2|Q|`
states.

## Main definitions

* `AFA.IsMonotone`: every `g q a` is monotone (the negation-free AFA of the chapter).
* `AFA.dualRail`: the AFA on `σ × Bool` whose state `(q, b)` computes whether `q` computes `b`.

## Main results

* `AFA.accepts_dualRail`, `AFA.dualRail_isMonotone`, `AFA.exists_isMonotone_accepts_eq`:
  [Yu1997, §2.3.3, Theorem 2.10].

## Implementation notes

The state `(q, true)` computes the result of `q` and `(q, false)` its negation. Reading `a`, the
state `(q, b)` checks that some vector `v` with `g q a v = b` is *witnessed*: every `p ∈ v` has
`(p, true)` true and every `p ∉ v` has `(p, false)` true. This is monotone in the vector of
`σ × Bool`. On consistent vectors (exactly one of `(p, true)`, `(p, false)` is true for each `p`)
the only witnessed `v` is the vector of `A` itself, so the result is that of `A`.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §2.3.3][Yu1997]
-/

public section

universe u v

namespace AFA

variable {α : Type u} {σ : Type v} (A : AFA α σ)

/-- An AFA *without negations* [Yu1997, §2.3.3]: every transition function `g q a` is monotone in
the vector of results. -/
@[expose] def IsMonotone : Prop :=
  ∀ q a (u u' : Set σ), u ⊆ u' → A.g q a u → A.g q a u'

/-- The negation-free AFA of [Yu1997, Theorem 2.10]: the state `(q, b)` computes whether `q`
computes `b`. -/
@[expose] def dualRail : AFA α (σ × Bool) where
  start := (A.start, true)
  accept := {x | (x.1 ∈ A.accept) = x.2}
  g x a U := ∃ v : Set σ, (A.g x.1 a v ↔ x.2 = true) ∧ (∀ p ∈ v, (p, true) ∈ U) ∧
    ∀ p ∉ v, (p, false) ∈ U

theorem dualRail_isMonotone : A.dualRail.IsMonotone := by
  rintro x a U U' hUU' ⟨v, hv, h1, h2⟩
  exact ⟨v, hv, fun p hp => hUU' (h1 p hp), fun p hp => hUU' (h2 p hp)⟩

/-- The vectors of `A.dualRail` encode those of `A` with both polarities. -/
theorem evalVec_dualRail (w : List α) :
    A.dualRail.evalVec w A.dualRail.accept = {x | (x.1 ∈ A.evalVec w A.accept) = x.2} := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    ext ⟨q, b⟩
    simp only [mem_evalVec_cons, ih, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      have : v = A.evalVec w A.accept := by
        ext p
        by_cases hp : p ∈ v
        · simpa [hp] using h1 p hp
        · simpa [hp] using h2 p hp
      subst this
      cases b <;> simpa using hv
    · intro h
      refine ⟨A.evalVec w A.accept, ?_, fun p hp => by simpa using hp,
        fun p hp => by simpa using hp⟩
      cases b <;> simpa [eq_comm] using h

theorem accepts_dualRail : A.dualRail.accepts = A.accepts := by
  ext w
  rw [mem_accepts, mem_accepts, evalVec_dualRail]
  simp [dualRail]

/-- **Removing negations** [Yu1997, §2.3.3, Theorem 2.10]: every AFA with state set `σ` has an
equivalent AFA without negations on `σ × Bool`, i.e. with twice as many states. -/
theorem exists_isMonotone_accepts_eq :
    ∃ B : AFA α (σ × Bool), B.IsMonotone ∧ B.accepts = A.accepts :=
  ⟨A.dualRail, A.dualRail_isMonotone, A.accepts_dualRail⟩

end AFA

end
