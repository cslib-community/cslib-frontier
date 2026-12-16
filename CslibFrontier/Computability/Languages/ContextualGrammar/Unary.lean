/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
public import CslibFrontier.Computability.Languages.Lyndon
import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Data.Set.Finite.List

import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# One-letter internal contextual languages

Theorem 2.2 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997]: a one-letter
language is regular iff it is an internal contextual language with choice (the proof is left to
the reader in the Handbook).

## Main results

* `Cslib.IsContextualLanguage.isRegular_of_unary`: every one-letter internal contextual language,
  with any selectors, is regular.
* `Cslib.isRegular_iff_isContextualLanguage_internal_of_unary`: Theorem 2.2.

## Proof

A rule with selector `S` applies to `aⁿ` iff `aʲ ∈ S` for some `j ≤ n`, and then adds the length
`k` of its context. With `M` above all axiom lengths and all least such `j`, and `K` above all
`k`, every length `n ≥ M` of the language is `n₀ + s`, where `n₀ ∈ [M, M + K)` is a length of the
language and `s` is a sum of context lengths; conversely, all such sums are lengths of the
language. So the language is a finite language plus a finite language times the Kleene closure
of a finite language.
-/

public section

namespace Cslib

variable {T : Type*}

private theorem finite_unary_lt (a : T) (M : ℕ) (P : ℕ → Prop) :
    Set.Finite {w : List T | ∃ n, P n ∧ n < M ∧ w = List.replicate n a} := by
  refine ((Set.finite_lt_nat M).image fun n => List.replicate n a).subset ?_
  rintro _ ⟨n, -, hn, rfl⟩
  exact ⟨n, hn, rfl⟩

/-- **Theorem 2.2** (`⇒`) [EhrenfeuchtPaunRozenberg1997]: every internal contextual language with
any selectors whose words use only the letter `a` is regular. -/
theorem IsContextualLanguage.isRegular_of_unary {F : _root_.Language T → Prop}
    {L : _root_.Language T} {a : T} (hL : IsContextualLanguage .internal F L)
    (hunary : ∀ w ∈ L, ∀ t ∈ w, t = a) : L.IsRegular := by
  classical
  obtain ⟨G, -, rfl⟩ := hL
  have hrep : ∀ w ∈ G.language .internal, w = List.replicate w.length a :=
    fun w hw => List.eq_replicate_iff.mpr ⟨rfl, hunary w hw⟩
  -- the data of the rules
  let J : ContextualRule T → Prop := fun r => ∃ j, List.replicate j a ∈ r.selector
  let jr : ContextualRule T → ℕ := fun r => if h : J r then Nat.find h else 0
  let kr : ContextualRule T → ℕ := fun r => (r.context.left ++ r.context.right).length
  let M := (G.axioms.map List.length).sum + (G.rules.map jr).sum + 1
  let K := (G.rules.map kr).sum + 1
  have hjM : ∀ r ∈ G.rules, jr r < M := fun r hr => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := jr) hr)
    omega
  have hkK : ∀ r ∈ G.rules, kr r < K := fun r hr => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := kr) hr)
    omega
  -- (F1) a step from `aⁿ` adds the length of a context of an applicable rule
  have hF1 : ∀ u v, u ∈ G.language .internal → v ∈ G.language .internal →
      G.InternalStep u v → ∃ r ∈ G.rules, J r ∧ jr r ≤ u.length ∧
        v.length = u.length + kr r := by
    intro u v hu _ hstep
    obtain ⟨p, x, s, rfl, r, hr, hx, rfl⟩ := G.internalStep_iff.mp hstep
    have hxa : x = List.replicate x.length a := List.eq_replicate_iff.mpr ⟨rfl, fun t ht =>
      hunary _ hu t (by simp [ht])⟩
    have hJ : J r := ⟨x.length, hxa ▸ hx⟩
    refine ⟨r, hr, hJ, ?_, ?_⟩
    · have : jr r ≤ x.length := by
        simp only [jr, hJ, ↓reduceDIte]
        exact Nat.find_min' hJ (hxa ▸ hx)
      simp only [List.length_append]
      omega
    · simp only [kr, WordContext.adjoin, List.length_append]
      omega
  -- (F2) an applicable rule adds the length of its context
  have hF2 : ∀ n, List.replicate n a ∈ G.language .internal → ∀ r ∈ G.rules, J r →
      jr r ≤ n → List.replicate (n + kr r) a ∈ G.language .internal := by
    intro n hn r hr hJ hjn
    have hsel : List.replicate (jr r) a ∈ r.selector := by
      simp only [jr, hJ, ↓reduceDIte]
      exact Nat.find_spec hJ
    have hv := G.mem_language_of_step (m := .internal) hn (G.internalStep_iff.mpr
      ⟨[], List.replicate (jr r) a, List.replicate (n - jr r) a, by
        rw [List.nil_append, List.replicate_append_replicate, Nat.add_sub_cancel' hjn],
        r, hr, hsel, rfl⟩)
    have hlen : ([] ++ r.context.adjoin (List.replicate (jr r) a) ++
        List.replicate (n - jr r) a).length = n + kr r := by
      simp only [kr, WordContext.adjoin, List.nil_append, List.length_append,
        List.length_replicate]
      omega
    rw [hrep _ hv, hlen] at hv
    exact hv
  -- the languages of the decomposition
  let Lsmall : _root_.Language T :=
    {w | ∃ n, List.replicate n a ∈ G.language .internal ∧ n < M ∧ w = List.replicate n a}
  let Lstart : _root_.Language T :=
    {w | ∃ n, (List.replicate n a ∈ G.language .internal ∧ M ≤ n) ∧ n < M + K ∧
      w = List.replicate n a}
  let Kc : _root_.Language T := {w | ∃ r ∈ G.rules, J r ∧ w = List.replicate (kr r) a}
  have hKc : ∀ w ∈ Kc, ∃ n, w = List.replicate n a := by
    rintro _ ⟨r, -, -, rfl⟩
    exact ⟨_, rfl⟩
  have hKcfin : Set.Finite (α := List T) Kc := by
    refine ((List.finite_toSet G.rules).image fun r => List.replicate (kr r) a).subset ?_
    rintro _ ⟨r, hr, -, rfl⟩
    exact ⟨r, hr, rfl⟩
  have hdecomp : G.language .internal = Lsmall + Lstart * KStar.kstar Kc := by
    ext w
    constructor
    · intro hw
      obtain ⟨n, rfl⟩ : ∃ n, w = List.replicate n a := ⟨_, hrep w hw⟩
      by_cases hsmall : n < M
      · exact (_root_.Language.mem_add _ _ _).mpr (.inl ⟨n, hw, hsmall, rfl⟩)
      refine (_root_.Language.mem_add _ _ _).mpr (.inr ?_)
      have key : ∀ v ∈ G.language .internal, M ≤ v.length → ∃ n₀ s,
          (List.replicate n₀ a ∈ G.language .internal ∧ M ≤ n₀) ∧ n₀ < M + K ∧
          s ∈ AddSubmonoid.closure {m | List.replicate m a ∈ Kc} ∧ v.length = n₀ + s := by
        intro v hv
        refine G.language_ind (m := .internal) (P := fun v => v ∈ G.language .internal →
          M ≤ v.length → ∃ n₀ s, (List.replicate n₀ a ∈ G.language .internal ∧ M ≤ n₀) ∧
            n₀ < M + K ∧ s ∈ AddSubmonoid.closure {m | List.replicate m a ∈ Kc} ∧
              v.length = n₀ + s) ?_ ?_ hv hv
        · intro x hx _ hlen
          have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hx)
          omega
        · intro u v hu hstep ih hv hlen
          obtain ⟨r, hr, hJ, -, hvlen⟩ := hF1 u v hu hv hstep
          have hkc : kr r ∈ AddSubmonoid.closure {m | List.replicate m a ∈ Kc} :=
            AddSubmonoid.subset_closure ⟨r, hr, hJ, rfl⟩
          by_cases hu' : M ≤ u.length
          · obtain ⟨n₀, s, hn₀, hlt, hs, hus⟩ := ih hu hu'
            exact ⟨n₀, s + kr r, hn₀, hlt, add_mem hs hkc, by omega⟩
          · have := hkK r hr
            refine ⟨v.length, 0, ⟨?_, hlen⟩, by omega, zero_mem _, by omega⟩
            rw [← hrep v hv]
            exact hv
      obtain ⟨n₀, s, hn₀, hlt, hs, hlen⟩ := key _ hw (by simp only [List.length_replicate]; omega)
      rw [List.length_replicate] at hlen
      rw [hlen, List.replicate_add]
      exact ⟨_, ⟨n₀, hn₀, hlt, rfl⟩, _,
        (Language.mem_kstar_iff_of_unary hKc).mpr ⟨s, hs, rfl⟩, rfl⟩
    · intro hw
      rcases (_root_.Language.mem_add _ _ _).mp hw with ⟨n, hn, -, rfl⟩ | hw
      · exact hn
      obtain ⟨_, ⟨n₀, ⟨hn₀, hM⟩, -, rfl⟩, y, hy, rfl⟩ := hw
      obtain ⟨s, hs, rfl⟩ := (Language.mem_kstar_iff_of_unary hKc).mp hy
      change List.replicate n₀ a ++ List.replicate s a ∈ _
      rw [List.replicate_append_replicate]
      clear hy hw
      induction hs using AddSubmonoid.closure_induction generalizing n₀ with
      | mem m hm =>
        obtain ⟨r, hr, hJ, hrm⟩ := hm
        have : m = kr r := by simpa using congrArg List.length hrm
        subst this
        exact hF2 n₀ hn₀ r hr hJ ((hjM r hr).le.trans hM)
      | zero => simpa using hn₀
      | add x y _ _ ihx ihy =>
        rw [← Nat.add_assoc]
        exact ihy (n₀ + x) (ihx n₀ hn₀ hM) (by omega)
  rw [hdecomp]
  refine Language.IsRegular.add (Language.IsRegular.of_finite ?_)
    (Language.IsRegular.mul (Language.IsRegular.of_finite ?_)
      (Language.IsRegular.kstar (Language.IsRegular.of_finite hKcfin)))
  · exact finite_unary_lt a M _
  · refine (finite_unary_lt a (M + K) (fun n => List.replicate n a ∈ G.language .internal ∧
      M ≤ n)).subset ?_
    rintro _ ⟨n, hn, hlt, rfl⟩
    exact ⟨n, hn, hlt, rfl⟩

/-- **Theorem 2.2** [EhrenfeuchtPaunRozenberg1997]: over a finite alphabet, a language whose
words use only the letter `a` is regular iff it is an internal contextual language with choice.
The forward direction is `REG ⊆ ICC` (Lemma 2.10). -/
theorem isRegular_iff_isContextualLanguage_internal_of_unary [Finite T]
    {L : _root_.Language T} {a : T} (hunary : ∀ w ∈ L, ∀ t ∈ w, t = a) :
    L.IsRegular ↔ IsContextualLanguage .internal (fun _ => True) L :=
  ⟨isContextualLanguage_internal_of_isRegular, fun h => h.isRegular_of_unary hunary⟩

end Cslib
