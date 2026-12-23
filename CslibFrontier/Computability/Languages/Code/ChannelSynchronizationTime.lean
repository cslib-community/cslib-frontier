/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelSynchronization

/-!
# Remark 4.1 over channels that depend on time

[JurgensenKonstantinidis1997, Remark 4.1, p. 538] states that, under the hypotheses of
Definition 4.4, a right `(γ, *)`-decodable code makes `(x)(w')` `γ`-admissible for `(u)(w)`.
The module ChannelSynchronization proves this for channels that ignore the times of instances
(`Channel.IsRightDecodable.isAdmissibleFor`). This file shows that the hypothesis on times
cannot simply be dropped: stationarity, acceptance of every input, `𝒫₀` and `𝒫₃` do not
suffice.

The channel `Channel.delayedOn z` outputs every input unchanged at its own time and, when the
input is `z`, also one time unit late. Over `Bool` with `z = 00`, the code `{0}` is
`(γ, *)`-correcting and right `(γ, *)`-decodable with every delay, but `0` received one time
unit late for the input `0 0` with the factorization `(0)(0)` does not make `(0)(0)`
admissible, since a single `0` is never delayed.

This channel violates `𝒫₁` and `𝒫₂`, so it is not a P-channel, and this file does not refute
Remark 4.1 for P-channels; whether the remark holds for P-channels whose relation depends on
time remains open here.

## Main definitions

* `Channel.delayedOn z`: identical transmission, and transmission of `z` one time unit late.

## Main results

* `Channel.exists_not_isAdmissibleFor_of_isRightDecodable`: a stationary channel that accepts
  every input and satisfies `𝒫₀` and `𝒫₃`, a `(γ, *)`-correcting code that is right
  `(γ, *)`-decodable with every delay, and data satisfying the hypotheses of Remark 4.1 for which
  its conclusion fails.
* `Channel.not_hasAdmissibleFactorizations_delayedOn`,
  `Channel.not_isContextIndependent_delayedOn`: the channel violates `𝒫₁` and `𝒫₂`.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §4.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

namespace Channel

variable {α : Type*}

/-- The channel that outputs every input unchanged at the time it was sent and, when the input
is `z`, also unchanged one time unit later. -/
def delayedOn (z : List α) : Channel α := fun y' y =>
  y'.schema = y.schema ∧ (y'.pos = y.pos ∨ (y'.pos = y.pos + 1 ∧ y.schema = .fin z))

theorem delayedOn_atTime_iff {z : List α} {y y' : WordSchema α} {n n' : ℤ} :
    delayedOn z (y'.atTime n') (y.atTime n) ↔
      y' = y ∧ (y = .fin [] ∨ n' = n ∨ (n' = n + 1 ∧ y = .fin z)) := by
  rcases y with ((_ | ⟨a, w⟩) | s) <;> rcases y' with ((_ | ⟨b, w'⟩) | s') <;>
    simp [delayedOn, WordSchema.atTime]

@[simp]
theorem outputs_delayedOn (z : List α) (y : WordSchema α) : (delayedOn z).outputs y = {y} := by
  ext y'
  refine ⟨fun ⟨n, n', h⟩ => (delayedOn_atTime_iff.mp h).1, fun h => ⟨0, 0, ?_⟩⟩
  exact delayedOn_atTime_iff.mpr ⟨h, .inr (.inl rfl)⟩

theorem isStationary_delayedOn (z : List α) : (delayedOn z).IsStationary := by
  intro y y' n n'
  simp only [delayedOn_atTime_iff]
  grind

theorem forall_exists_output_delayedOn (z : List α) (y : WordInstance α) :
    ∃ y', delayedOn z y' y :=
  ⟨y, rfl, .inl rfl⟩

theorem preservesFiniteness_delayedOn (z : List α) : (delayedOn z).PreservesFiniteness := by
  intro y y' h
  simp_all

theorem emptyToEmpty_delayedOn (z : List α) : (delayedOn z).EmptyToEmpty :=
  fun _ _ => delayedOn_atTime_iff.mpr ⟨rfl, .inl rfl⟩

theorem isCorrecting_delayedOn_iff {z : List α} {K : Set (List α)} :
    (delayedOn z).IsCorrecting K ↔ IsUniquelyDecodable K := by
  simp [IsCorrecting]

/-- `delayedOn [a, a]` violates `𝒫₁`: the output `a a` received one time unit late for the input
`a a` has no factorization that is admissible for `(a)(a)`, as `a` is never delayed. -/
theorem not_hasAdmissibleFactorizations_delayedOn [Inhabited α] (a : α) :
    ¬(delayedOn [a, a]).HasAdmissibleFactorizations := by
  intro h
  obtain ⟨φ', -, -, -, hb⟩ := h (.fin [a, a]) (.fin [a, a]) (by simp) {[a]} (by simp)
    (.fin [[a], [a]]) (by simp [WordSchema.Forall]) (by simp) rfl
  have := hb 0 1 (delayedOn_atTime_iff.mpr ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩) 0 (some 1)
    ⟨Nat.one_pos, by simp⟩
  simp [WordSchema.segment, WordSchema.flatten, delayedOn_atTime_iff] at this

/-- `delayedOn [a, a]` violates `𝒫₂`: `a a` may be delayed, but `a a a` may not. -/
theorem not_isContextIndependent_delayedOn (a : α) :
    ¬(delayedOn [a, a]).IsContextIndependent := by
  intro h
  have := h [] (.fin [a, a]) (.fin [a, a]) (.fin [a]) 0 1 (.inl trivial)
    (delayedOn_atTime_iff.mpr ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩)
  simp [WordSchema.fin_append_fin, delayedOn_atTime_iff] at this

/-- Over `delayedOn [0, 0]`, the code `{0}` is right `(γ, *)`-decodable with every delay. -/
theorem isRightDecodable_delayedOn (d : ℕ) :
    (delayedOn [false, false]).IsRightDecodable {[false]} d := by
  intro w _ w' x y u hu u' hu' v _ _ hxw _ hA
  obtain rfl : u = [false] := hu
  obtain rfl : u' = [false] := hu'
  have hx : WordSchema.fin x ∈ (delayedOn [false, false]).outputs (.fin [false]) := by
    simpa using hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp)
  obtain rfl : x = [false] := by simpa using hx
  refine ⟨rfl, ?_⟩
  simpa using hxw

/-- **Remark 4.1 needs more than stationarity, `𝒫₀` and `𝒫₃`.** There are a stationary channel
`γ` over `Bool` that accepts every input and satisfies `𝒫₀` and `𝒫₃`, a `(γ, *)`-correcting code
`K` that is right `(γ, *)`-decodable with every delay, and data satisfying the hypotheses of
[JurgensenKonstantinidis1997, Remark 4.1, p. 538] for which `(x)(w')` is not `γ`-admissible for
`(u)(w)`. The channel is `delayedOn [0, 0]`, which violates `𝒫₁` and `𝒫₂`
(`not_hasAdmissibleFactorizations_delayedOn`, `not_isContextIndependent_delayedOn`); the code is
`{0}`, and `d = 0`, `v = y = λ` and `u = u' = x = w = w' = 0`. -/
theorem exists_not_isAdmissibleFor_of_isRightDecodable :
    ∃ γ : Channel Bool, γ.IsStationary ∧ (∀ i, ∃ i', γ i' i) ∧ γ.PreservesFiniteness ∧
      γ.EmptyToEmpty ∧ ∃ K : Set (List Bool), γ.IsCorrecting K ∧ (∀ d, γ.IsRightDecodable K d) ∧
        ∃ (w w' x y u u' : List Bool) (v : List (List Bool)), .fin w ∈ finMessages K ∧ u ∈ K ∧
          u' ∈ K ∧ (∀ z ∈ v, z ∈ K) ∧ .fin (x ++ w') ∈ γ.outputs (.fin (u' ++ w)) ∧
            y <+: w' ∧ γ.IsAdmissibleFor [x, y] [u, v.flatten] ∧
              ¬γ.IsAdmissibleFor [x, w'] [u, w] := by
  refine ⟨delayedOn [false, false], isStationary_delayedOn _, forall_exists_output_delayedOn _,
    preservesFiniteness_delayedOn _, emptyToEmpty_delayedOn _, {[false]},
    isCorrecting_delayedOn_iff.mpr (IsUniquelyDecodable.singleton (by decide)),
    isRightDecodable_delayedOn, [false], [false], [false], [], [false], [false], [],
    ⟨[[false]], by simp, rfl⟩, rfl, rfl, by simp, by simp, List.nil_prefix, ?_, ?_⟩
  · refine ⟨by simp, rfl, fun n n' h s p hb => ?_⟩
    obtain rfl : n' = n := by simpa [delayedOn_atTime_iff] using h
    rcases p with _ | p
    · exact hb.elim
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (s = 0 ∧ p = 1) ∨ (s = 1 ∧ p = 1) ∨
        (s = 0 ∧ p = 2) := by
          simp only [WordSchema.IsBlock, List.length_cons, List.length_nil] at hb; omega
    all_goals simp [WordSchema.segment, WordSchema.flatten, delayedOn_atTime_iff]
  · rintro ⟨-, -, hb⟩
    have := hb 0 1 (delayedOn_atTime_iff.mpr ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩) 0 (some 1)
      ⟨by decide, by decide⟩
    simp [WordSchema.segment, WordSchema.flatten, delayedOn_atTime_iff] at this

end Channel

end Cslib.Language
