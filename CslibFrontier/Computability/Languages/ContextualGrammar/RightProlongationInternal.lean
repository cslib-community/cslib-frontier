/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.RightProlongation
public import CslibFrontier.Computability.Languages.ContextualGrammar.Hierarchy

/-!
# Internal contextual languages are not closed under right prolongation

The `ICC` part of Theorem 2.4 [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997]:
`ICC` is not closed under right prolongation. The witness here differs from the Handbook's: the
language `{a} ∪ {aⁿbⁿ | n ≥ 1}` is in `ICC(FIN)`, and its right prolongation with respect to
`{aa}` is `a⁺ ∪ {aⁿbⁿ | n ≥ 1}`, which is not in `ICC` (proof of Theorem 2.1).

## Main results

* `Cslib.Language.not_isContextualLanguage_internal_rightProlongation`: Theorem 2.4, `ICC` part.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

namespace Language

/-- The language `{a} ∪ {aⁿbⁿ | n ≥ 1}`. -/
def singletonAddBalancedPower (a b : T) : _root_.Language T :=
  {[a]} + balancedPower a b

/-- `{a} ∪ {aⁿbⁿ | n ≥ 1}` is in `ICC(FIN)`: add the axiom `a`, to which no rule applies, to
`balancedPowerGrammar a b`. -/
theorem isContextualLanguage_internal_finite_singletonAddBalancedPower (a b : T) :
    IsContextualLanguage .internal (Set.Finite (α := List T)) (singletonAddBalancedPower a b) := by
  let G : ContextualGrammar T :=
    ⟨[a] :: (balancedPowerGrammar a b).axioms, (balancedPowerGrammar a b).rules⟩
  have hD : ∀ w, G.Derives .internal [a] w → w = [a] := by
    intro w h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      obtain ⟨p, x, s, hu, r, hr, hsel, -⟩ := G.internalStep_iff.mp hstep
      obtain rfl : r = ⟨{[a, b]}, ⟨[a], [b]⟩⟩ := List.mem_singleton.mp hr
      obtain rfl : x = [a, b] := hsel
      have := congrArg List.length hu
      simp only [List.length_cons, List.length_nil, List.length_append] at this
      omega
  refine ⟨G, fun _ hr => (List.mem_singleton.mp hr).symm ▸ Set.finite_singleton [a, b], ?_⟩
  ext w
  rw [singletonAddBalancedPower, ← language_balancedPowerGrammar a b]
  constructor
  · rintro ⟨ax, hax, hder⟩
    rcases List.mem_cons.mp hax with rfl | hax
    · exact (_root_.Language.mem_add _ _ _).mpr (.inl (hD w hder))
    · exact (_root_.Language.mem_add _ _ _).mpr (.inr ⟨ax, hax, hder⟩)
  · intro hw
    rcases (_root_.Language.mem_add _ _ _).mp hw with hw | ⟨ax, hax, hder⟩
    · exact ⟨[a], List.mem_cons_self, (show w = [a] from hw) ▸ .refl⟩
    · exact ⟨ax, List.mem_cons_of_mem _ hax, hder⟩

/-- For `a ≠ b`, `rp({a} ∪ {aⁿbⁿ | n ≥ 1}, {aa}) = a⁺ ∪ {aⁿbⁿ | n ≥ 1}`: a word may be
prolonged by `a` exactly when it ends with `a`. -/
theorem rightProlongation_singletonAddBalancedPower {a b : T} (hab : a ≠ b) :
    rightProlongation (singletonAddBalancedPower a b) ({[a, a]} : _root_.Language T) =
      positivePower a + balancedPower a b := by
  ext w
  constructor
  · intro hw
    change RightProlongation _ _ w at hw
    induction hw with
    | base hx =>
      rcases (_root_.Language.mem_add _ _ _).mp hx with hx | hx
      · exact (_root_.Language.mem_add _ _ _).mpr (.inl ⟨0, hx⟩)
      · exact (_root_.Language.mem_add _ _ _).mpr (.inr hx)
    | @step x₁ x₂ c _ hne hmem ih =>
      have hx₂ : x₂ ++ [c] = [a, a] := hmem
      obtain ⟨rfl, hc⟩ : x₂ = [a] ∧ c = a := by
        rcases x₂ with _ | ⟨d, _ | ⟨e, t⟩⟩
        · exact absurd rfl hne
        · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hx₂
          exact ⟨by rw [hx₂.1], hx₂.2⟩
        · have := congrArg List.length hx₂
          simp only [List.cons_append, List.length_cons, List.length_append,
            List.length_nil] at this
          omega
      subst c
      rcases (_root_.Language.mem_add _ _ _).mp ih with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact (_root_.Language.mem_add _ _ _).mpr
          (.inl ⟨n + 1, by rw [List.replicate_succ' (n := n + 1), ← hn]⟩)
      · have := congrArg List.getLast? hn
        rw [List.getLast?_concat, List.replicate_succ' (n := n) (a := b), ← List.append_assoc,
          List.getLast?_concat] at this
        exact absurd (Option.some.inj this) hab
  · intro hw
    change RightProlongation _ _ w
    have hpow : ∀ n, RightProlongation (singletonAddBalancedPower a b)
        ({[a, a]} : _root_.Language T) (List.replicate (n + 1) a) := by
      intro n
      induction n with
      | zero => exact .base ((_root_.Language.mem_add _ _ _).mpr (.inl rfl))
      | succ n ih =>
        have h := RightProlongation.step (x₁ := List.replicate n a) (x₂ := [a]) (a := a)
          (by rwa [← List.replicate_succ']) (List.cons_ne_nil _ _) rfl
        rwa [← List.replicate_succ', ← List.replicate_succ'] at h
    rcases (_root_.Language.mem_add _ _ _).mp hw with ⟨n, rfl⟩ | hw
    · exact hpow n
    · exact .base ((_root_.Language.mem_add _ _ _).mpr (.inr hw))

/-- **Theorem 2.4, `ICC` part** [EhrenfeuchtPaunRozenberg1997]: for distinct letters `a, b`,
`{a} ∪ {aⁿbⁿ | n ≥ 1}` is in `ICC(FIN)`, but its right prolongation with respect to `{aa}` is not
in `ICC`. -/
theorem not_isContextualLanguage_internal_rightProlongation {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .internal (Set.Finite (α := List T)) (singletonAddBalancedPower a b) ∧
      ¬ IsContextualLanguage .internal (fun _ => True)
        (rightProlongation (singletonAddBalancedPower a b) ({[a, a]} : _root_.Language T)) := by
  refine ⟨isContextualLanguage_internal_finite_singletonAddBalancedPower a b, ?_⟩
  rw [rightProlongation_singletonAddBalancedPower hab]
  exact not_isContextualLanguage_internal_positivePower_add_balancedPower hab

end Language

end Cslib
