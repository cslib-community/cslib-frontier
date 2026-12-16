/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
public import CslibFrontier.Computability.Languages.ContextualGrammar.Hierarchy
import Mathlib.Data.Set.Finite.Basic

/-!
# Right prolongation

The *right prolongation* `rp(L₁, L₂)` [Ehrenfeucht, Păun, and Rozenberg, Section 2.6]
[EhrenfeuchtPaunRozenberg1997] is the smallest language containing `L₁` such that whenever
`x₁x₂` is in it, `x₂` is nonempty, and `x₂a ∈ L₂` for a letter `a`, also `x₁x₂a` is in it.

## Main results

* `Cslib.HasExternalBoundedStep.rightProlongation`,
  `Cslib.IsContextualLanguage.external_rightProlongation`: `ECC` is closed under right
  prolongation (Theorem 2.4, the `ECC` part).
* `Cslib.Language.not_isContextualLanguage_withoutChoice_rightProlongation`:
  `rp({a, b}, {aa, bb}) = a⁺ ∪ b⁺`, so `IC` and `EC` are not closed under right prolongation
  (Theorem 2.4, the `IC`, `EC` part).
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

namespace Language

/-- Membership in the right prolongation of `L₁` with respect to `L₂`. -/
inductive RightProlongation (L₁ L₂ : _root_.Language T) : List T → Prop
  /-- Every word of `L₁` is in the right prolongation. -/
  | base {x : List T} : x ∈ L₁ → RightProlongation L₁ L₂ x
  /-- A nonempty suffix `x₂` of a word `x₁x₂` may be prolonged by `a` when `x₂a ∈ L₂`. -/
  | step {x₁ x₂ : List T} {a : T} : RightProlongation L₁ L₂ (x₁ ++ x₂) → x₂ ≠ [] →
      x₂ ++ [a] ∈ L₂ → RightProlongation L₁ L₂ (x₁ ++ x₂ ++ [a])

/-- The right prolongation `rp(L₁, L₂)`. -/
def rightProlongation (L₁ L₂ : _root_.Language T) : _root_.Language T :=
  {w | RightProlongation L₁ L₂ w}

end Language

/-- **Theorem 2.4, `ECC` part** [EhrenfeuchtPaunRozenberg1997]: the right prolongation of a
language with the EBS property, with respect to any language, has the EBS property. -/
theorem HasExternalBoundedStep.rightProlongation {L₁ : _root_.Language T}
    (h : HasExternalBoundedStep L₁) (L₂ : _root_.Language T) :
    HasExternalBoundedStep (Language.rightProlongation L₁ L₂) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨max p 1, fun w hw hlen => ?_⟩
  cases hw with
  | base hx =>
    obtain ⟨y, hy, u, v, rfl, hpos, hle⟩ := hp w hx (by omega)
    exact ⟨y, .base hy, u, v, rfl, hpos, by omega⟩
  | @step x₁ x₂ a hx _ _ =>
    exact ⟨x₁ ++ x₂, hx, [], [a], by simp, by simp, by simp⟩

/-- **Theorem 2.4, `ECC` part** [EhrenfeuchtPaunRozenberg1997]: over a finite alphabet, the
family `ECC` is closed under right prolongation (with respect to arbitrary languages). -/
theorem IsContextualLanguage.external_rightProlongation [Finite T] {L₁ : _root_.Language T}
    (h : IsContextualLanguage .external (fun _ => True) L₁) (L₂ : _root_.Language T) :
    IsContextualLanguage .external (fun _ => True) (Language.rightProlongation L₁ L₂) :=
  isContextualLanguage_external_iff_hasExternalBoundedStep.mpr
    ((isContextualLanguage_external_iff_hasExternalBoundedStep.mp h).rightProlongation L₂)

namespace Language

/-- `rp({a, b}, {aa, bb}) = a⁺ ∪ b⁺`. -/
theorem rightProlongation_pair (a b : T) :
    rightProlongation {w | w = [a] ∨ w = [b]} {w | w = [a, a] ∨ w = [b, b]} =
      positivePower a + positivePower b := by
  ext w
  constructor
  · intro hw
    induction hw with
    | base hx =>
      rcases hx with rfl | rfl
      exacts [.inl ⟨0, rfl⟩, .inr ⟨0, rfl⟩]
    | @step x₁ x₂ c _ hne hmem ih =>
      -- `x₂c ∈ {aa, bb}` forces `x₂ = [d]` and `c = d`, with `d` the last letter of `x₁x₂`.
      have key : ∀ d : T, x₂ ++ [c] = [d, d] → x₁ ++ x₂ ∈ (positivePower a + positivePower b) →
          x₁ ++ x₂ ++ [c] ∈ (positivePower a + positivePower b) := by
        intro d hd hx
        obtain ⟨rfl, rfl⟩ : x₂ = [d] ∧ c = d := by
          rcases x₂ with _ | ⟨e, _ | ⟨f, x₂⟩⟩
          · simp at hd
          · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hd
            exact ⟨by rw [hd.1], hd.2.1⟩
          · simp at hd
        have hlast : ∀ e n, x₁ ++ [c] = List.replicate (n + 1) e →
            x₁ ++ [c] ++ [c] = List.replicate (n + 1 + 1) e := by
          intro e n he
          have hce : c = e := by
            have : c ∈ List.replicate (n + 1) e := by rw [← he]; simp
            exact List.eq_of_mem_replicate this
          rw [he, hce, List.replicate_succ' (n := n + 1)]
        rcases hx with ⟨n, hn⟩ | ⟨n, hn⟩
        · exact .inl ⟨n + 1, hlast a n hn⟩
        · exact .inr ⟨n + 1, hlast b n hn⟩
      rcases hmem with hd | hd
      exacts [key a hd ih, key b hd ih]
  · have hrep : ∀ (c : T), [c] ∈ ({w | w = [a] ∨ w = [b]} : _root_.Language T) →
        [c, c] ∈ ({w | w = [a, a] ∨ w = [b, b]} : _root_.Language T) → ∀ n,
        List.replicate (n + 1) c ∈
          rightProlongation {w | w = [a] ∨ w = [b]} {w | w = [a, a] ∨ w = [b, b]} := by
      intro c h1 h2 n
      induction n with
      | zero => exact .base h1
      | succ n ih =>
        have := RightProlongation.step (x₁ := List.replicate n c) (x₂ := [c]) (a := c)
          (by rwa [← List.replicate_succ']) (by simp) h2
        rwa [← List.replicate_succ', ← List.replicate_succ'] at this
    rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact hrep a (.inl rfl) (.inl rfl) n
    · exact hrep b (.inr rfl) (.inr rfl) n

/-- **Theorem 2.4, `IC`, `EC` part** [EhrenfeuchtPaunRozenberg1997]: for `a ≠ b`, the finite
language `{a, b}` is a contextual language without choice in either mode, but its right
prolongation with respect to `{aa, bb}`, which is `a⁺ ∪ b⁺`, is not. -/
theorem not_isContextualLanguage_withoutChoice_rightProlongation (m : ContextualMode)
    {a b : T} (hab : a ≠ b) :
    IsContextualLanguage m (· = ⊤) {w | w = [a] ∨ w = [b]} ∧
      ¬ IsContextualLanguage m (· = ⊤)
        (rightProlongation {w | w = [a] ∨ w = [b]} {w | w = [a, a] ∨ w = [b, b]}) := by
  refine ⟨IsContextualLanguage.of_finite ?_, ?_⟩
  · refine ((Set.finite_singleton [a]).union (Set.finite_singleton [b])).subset ?_
    rintro w (rfl | rfl)
    exacts [.inl rfl, .inr rfl]
  · rw [rightProlongation_pair]
    exact not_isContextualLanguage_withoutChoice_positivePower_add hab m

end Language

end Cslib
