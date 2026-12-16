/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
public import CslibFrontier.Computability.Languages.ContextualGrammar.Hierarchy
public import CslibFrontier.Computability.Languages.ContextualGrammar.Mix
public import CslibFrontier.Computability.Languages.ScatteredSubword
import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Order.BigOperators.Group.List

public import CslibFrontier.Computability.Languages.LanguageHom

/-!
# External contextual languages under shuffle, concatenation and Kleene closure

By [Ehrenfeucht, Păun, and Rozenberg, Theorem 2.3, Figure 2][EhrenfeuchtPaunRozenberg1997], none
of the contextual language families is closed under shuffle. For the external families: `{aa}`
and `b⁺` are external contextual languages without choice, but their shuffle `b*ab*ab*` with at
least one `b` contains the words `abᴺa`, which cannot be shortened by removing a bounded prefix and
suffix without losing an `a`.

## Main results

* `Cslib.Language.not_isContextualLanguage_external_shuffle`: `EC` and `ECC` are not closed
  under shuffle.
* `Cslib.Language.not_isContextualLanguage_external_balancedPower_mul`: `EC` is not closed under
  concatenation.
* `Cslib.Language.not_isContextualLanguage_external_kstar_balancedPower`: `EC` and `ECC` are not
  closed under Kleene closure.
* `Cslib.Language.not_isContextualLanguage_external_substImage`: `EC` and `ECC` are not closed
  under substitution.
* `Cslib.Language.not_isContextualLanguage_internal_withoutChoice_substImage`: neither is `IC`.
* `Cslib.Language.not_isContextualLanguage_internal_withoutChoice_kstar`: `IC` is not closed under
  Kleene closure (`{ab}*`).
-/

public section

namespace Cslib.Language

variable {T : Type*}

/-- **Theorem 2.3, Figure 2** (shuffle, `EC`, `ECC`) [EhrenfeuchtPaunRozenberg1997]: for
letters `a ≠ b`, the languages `{aa}` and `b⁺` are external contextual languages without choice,
but their shuffle is not an external contextual language with any choice. -/
theorem not_isContextualLanguage_external_shuffle {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .external (· = ⊤) ({[a, a]} : _root_.Language T) ∧
      IsContextualLanguage .external (· = ⊤) (positivePower b) ∧
      ∀ F : _root_.Language T → Prop, ¬ IsContextualLanguage .external F
        (shuffle {[a, a]} (positivePower b)) := by
  classical
  refine ⟨IsContextualLanguage.of_finite (Set.finite_singleton _),
    isContextualLanguage_withoutChoice_positivePower b .external, fun F hF => ?_⟩
  refine not_hasExternalBoundedStep_of_count (c := a) (k := 2) ?_ ?_ hF.hasExternalBoundedStep
  · rintro w ⟨u, hu, v, ⟨n, rfl⟩, hw⟩
    rw [show u = [a, a] from hu] at hw
    rw [hw.perm.count_eq]
    simp [List.count_replicate, hab.symm]
  · intro N
    refine ⟨a :: List.replicate (N + 1) b ++ [a],
      ⟨[a, a], rfl, List.replicate (N + 1) b, ⟨N, rfl⟩, ?_⟩, ?_, rfl, ?_⟩
    · exact .cons_left a (IsShuffle.append_right [a] _)
    · simp only [List.cons_append, List.length_cons, List.length_append, List.length_replicate,
        List.length_nil]
      omega
    · rw [List.getLast?_append_of_ne_nil _ (by simp)]
      rfl

/-- **Theorem 2.3, Figure 2** (concatenation, `EC`) [EhrenfeuchtPaunRozenberg1997]: for
distinct letters `a, b, c`, the languages `{aⁿbⁿ | n ≥ 1}` and `{c}` are external contextual
languages without choice, but their concatenation is not an external contextual language with
any choice: removing a bounded prefix and suffix from `aᵖ⁺¹bᵖ⁺¹c` cannot keep it in the
language. -/
theorem not_isContextualLanguage_external_balancedPower_mul {a b c : T} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    IsContextualLanguage .external (· = ⊤) (balancedPower a b) ∧
      IsContextualLanguage .external (· = ⊤) ({[c]} : _root_.Language T) ∧
      ∀ F : _root_.Language T → Prop, ¬ IsContextualLanguage .external F
        (balancedPower a b * {[c]}) := by
  classical
  refine ⟨isContextualLanguage_external_withoutChoice_balancedPower a b,
    IsContextualLanguage.of_finite (Set.finite_singleton _), fun F hF => ?_⟩
  obtain ⟨p, hp⟩ := hF.hasExternalBoundedStep
  obtain ⟨_, ⟨_, ⟨n, rfl⟩, z, hz, rfl⟩, u, v, hx, hpos, hle⟩ :=
    hp (List.replicate (p + 1) a ++ List.replicate (p + 1) b ++ [c])
      ⟨_, ⟨p, rfl⟩, [c], rfl, rfl⟩ (by simp; omega)
  rw [show z = [c] from hz] at hx
  have hv : v = [] := by
    by_contra hv
    have hc := congrArg (List.count c) hx
    have hlast : v.getLast? = some c := by
      have := congrArg List.getLast? hx
      rw [List.getLast?_append_of_ne_nil _ hv] at this
      simpa using this.symm
    have := List.count_pos_iff.mpr (List.mem_of_getLast? hlast)
    simp [List.count_replicate, hac, hbc] at hc
    omega
  subst hv
  rw [List.append_nil] at hx
  beta_reduce at hx
  simp only [List.append_nil] at hpos hle
  have hu : u = List.replicate u.length a := by
    have := congrArg (List.take u.length) hx
    rw [List.take_left' rfl,
      List.take_append_of_le_length (by simp; omega),
      List.take_append_of_le_length (by simp; omega), List.take_replicate] at this
    rw [Nat.min_eq_left (by omega)] at this
    exact this.symm
  have ha := congrArg (List.count a) hx
  have hb := congrArg (List.count b) hx
  rw [hu] at ha hb
  simp [List.count_replicate, hab, hab.symm] at ha hb
  omega

/-- Every prefix of a word of `{aⁿbⁿ | n ≥ 1}*` has at least as many `a`s as `b`s. -/
private theorem kstar_balancedPower_take [DecidableEq T] {a b : T} (hab : a ≠ b)
    {w : List T} (hw : w ∈ KStar.kstar (balancedPower a b)) (k : ℕ) :
    (w.take k).count b ≤ (w.take k).count a := by
  obtain ⟨S, rfl, hS⟩ := _root_.Language.mem_kstar.mp hw
  clear hw
  induction S generalizing k with
  | nil => simp
  | cons s S ih =>
    obtain ⟨n, rfl⟩ := hS _ List.mem_cons_self
    have := ih (k - (n + 1 + (n + 1))) (fun y hy => hS y (List.mem_cons_of_mem _ hy))
    simp only [List.flatten_cons, List.take_append, List.take_replicate, List.count_append,
      List.count_replicate, List.length_append, List.length_replicate, beq_iff_eq, hab,
      hab.symm, ite_true, ite_false] at this ⊢
    omega

/-- Every word of `{aⁿbⁿ | n ≥ 1}*` has as many `a`s as `b`s. -/
private theorem kstar_balancedPower_count [DecidableEq T] {a b : T} (hab : a ≠ b) {w : List T}
    (hw : w ∈ KStar.kstar (balancedPower a b)) : w.count b = w.count a := by
  obtain ⟨S, rfl, hS⟩ := _root_.Language.mem_kstar.mp hw
  clear hw
  induction S with
  | nil => simp
  | cons s S ih =>
    obtain ⟨n, rfl⟩ := hS _ List.mem_cons_self
    have := ih (fun y hy => hS y (List.mem_cons_of_mem _ hy))
    simp only [List.flatten_cons, List.count_append, List.count_replicate, beq_iff_eq, hab,
      hab.symm, ite_true, ite_false]
    omega

/-- **Theorem 2.3, Figure 2** (Kleene closure, `EC`, `ECC`) [EhrenfeuchtPaunRozenberg1997]: for
`a ≠ b`, `{aⁿbⁿ | n ≥ 1}` is an external contextual language without choice, but its Kleene
closure is not an external contextual language with any choice: removing a bounded prefix and
suffix from `aᵖ⁺¹bᵖ⁺¹aᵖ⁺¹bᵖ⁺¹` either unbalances the word or leaves a prefix with more `b`s than
`a`s. -/
theorem not_isContextualLanguage_external_kstar_balancedPower {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .external (· = ⊤) (balancedPower a b) ∧
      ∀ F : _root_.Language T → Prop, ¬ IsContextualLanguage .external F
        (KStar.kstar (balancedPower a b)) := by
  classical
  refine ⟨isContextualLanguage_external_withoutChoice_balancedPower a b, fun F hF => ?_⟩
  obtain ⟨p, hp⟩ := hF.hasExternalBoundedStep
  obtain ⟨w, hw⟩ : ∃ w : List T, w = List.replicate (p + 1) a ++ List.replicate (p + 1) b :=
    ⟨_, rfl⟩
  have hwmem : w ∈ balancedPower a b := by rw [hw]; exact ⟨p, rfl⟩
  have hwlen : w.length = p + 1 + (p + 1) := by simp [hw]
  obtain ⟨y, hy, u, v, hx, hpos, hle⟩ := hp (w ++ w)
    (_root_.Language.mem_kstar.mpr ⟨[w, w], by simp, by simp [hwmem]⟩) (by simp [hwlen]; omega)
  simp only [List.length_append] at hpos hle
  have hlen := congrArg List.length hx
  simp only [hwlen, List.length_append] at hlen
  have hu : u = List.replicate u.length a := by
    have := congrArg (List.take u.length) hx
    rw [List.append_assoc u, List.take_left' rfl, List.take_append_of_le_length (by omega),
      hw, List.take_append_of_le_length (by simp; omega), List.take_replicate,
      Nat.min_eq_left (by omega)] at this
    exact this.symm
  have hv : v = List.replicate v.length b := by
    have := congrArg (fun l => (List.take v.length l.reverse).reverse) hx
    simp only [List.reverse_append] at this
    rw [List.take_left' List.length_reverse, List.reverse_reverse,
      List.take_append_of_le_length (by simp; omega), hw, List.reverse_append,
      List.reverse_replicate, List.take_append_of_le_length (by simp; omega),
      List.take_replicate, Nat.min_eq_left (by omega), List.reverse_replicate] at this
    exact this.symm
  have hca := congrArg (List.count a) hx
  have hcb := congrArg (List.count b) hx
  rw [hu, hv] at hca hcb
  have hy' := kstar_balancedPower_count hab hy
  simp only [hw, List.count_append, List.count_replicate, beq_iff_eq, hab, hab.symm, ite_true,
    ite_false] at hca hcb
  -- The prefix of length `2p + 2` of `u ++ y ++ v` is `w`.
  have eL : List.take (p + 1 + (p + 1)) (w ++ w) = w := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have eR : List.take (p + 1 + (p + 1)) (u ++ y ++ v) =
      u ++ List.take (p + 1 + (p + 1) - u.length) y := by
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
      List.take_append_of_le_length (by omega)]
  have hpre := eL.symm.trans ((congrArg _ hx).trans eR)
  have h1 := congrArg (List.count a) hpre
  have h2 := congrArg (List.count b) hpre
  have hbal := kstar_balancedPower_take hab hy (p + 1 + (p + 1) - u.length)
  rw [hu] at h1 h2
  simp only [hw, List.count_append, List.count_replicate, beq_iff_eq, hab, hab.symm, ite_true,
    ite_false, List.length_replicate] at h1 h2
  omega

/-- **Theorem 2.3, Figure 2** (substitution, `EC`, `ECC`) [EhrenfeuchtPaunRozenberg1997]: for
distinct letters `a, b, c`, substituting `b⁺` (an external contextual language without choice)
for `c` and `{a}` for `a` in the finite language `{aca}` gives `ab⁺a`, which is not an external
contextual language with any choice. -/
theorem not_isContextualLanguage_external_substImage [DecidableEq T] {a b c : T}
    (hab : a ≠ b) (hac : a ≠ c) :
    IsContextualLanguage .external (· = ⊤) ({[a, c, a]} : _root_.Language T) ∧
      IsContextualLanguage .external (· = ⊤) (positivePower b) ∧
      ∀ F : _root_.Language T → Prop, ¬ IsContextualLanguage .external F
        (_root_.Language.subst
          (fun t => if t = c then positivePower b else {[t]}) {[a, c, a]}) := by
  refine ⟨IsContextualLanguage.of_finite (Set.finite_singleton _),
    isContextualLanguage_withoutChoice_positivePower b .external, fun F hF => ?_⟩
  have : _root_.Language.subst (fun t => if t = c then positivePower b else {[t]}) {[a, c, a]} =
      abPlusA a b := by
    ext w
    simp only [_root_.Language.mem_subst, _root_.Language.mem_substWord_iff]
    constructor
    · rintro ⟨_, rfl, ws, hws, rfl⟩
      obtain ⟨u₁, ws₁, h₁, hws₁, rfl⟩ := List.forall₂_cons_left_iff.mp hws
      obtain ⟨u₂, ws₂, h₂, hws₂, rfl⟩ := List.forall₂_cons_left_iff.mp hws₁
      obtain ⟨u₃, ws₃, h₃, hws₃, rfl⟩ := List.forall₂_cons_left_iff.mp hws₂
      rw [List.forall₂_nil_left_iff.mp hws₃]
      simp only [hac, ite_false, ite_true] at h₁ h₂ h₃
      obtain ⟨n, rfl⟩ := h₂
      rw [show u₁ = [a] from h₁, show u₃ = [a] from h₃]
      exact ⟨n, by simp⟩
    · rintro ⟨n, rfl⟩
      refine ⟨[a, c, a], rfl, [[a], List.replicate (n + 1) b, [a]], ?_, by simp⟩
      simp only [List.forall₂_cons, hac, ite_false, ite_true, List.Forall₂.nil, and_true]
      exact ⟨rfl, ⟨n, rfl⟩, rfl⟩
  rw [this] at hF
  exact not_isContextualLanguage_external_abPlusA hab hF

/-- **Theorem 2.3, Figure 2** (substitution, `IC`) [EhrenfeuchtPaunRozenberg1997]: for
`a ≠ b`, substituting `a⁺` for `a` and `b⁺` for `b` (both internal contextual languages without
choice) in the finite language `{ab}` gives `a⁺b⁺`, which is not an internal contextual language
without choice. -/
theorem not_isContextualLanguage_internal_withoutChoice_substImage [DecidableEq T] {a b : T}
    (hab : a ≠ b) :
    IsContextualLanguage .internal (· = ⊤) ({[a, b]} : _root_.Language T) ∧
      ¬ IsContextualLanguage .internal (· = ⊤)
        (_root_.Language.subst
          (fun t => if t = a then positivePower a else positivePower b) {[a, b]}) := by
  refine ⟨IsContextualLanguage.of_finite (Set.finite_singleton _), ?_⟩
  have : _root_.Language.subst (fun t => if t = a then positivePower a else positivePower b)
      {[a, b]} = positivePower a * positivePower b := by
    ext w
    simp only [_root_.Language.mem_subst, _root_.Language.mem_substWord_iff]
    constructor
    · rintro ⟨_, rfl, ws, hws, rfl⟩
      obtain ⟨u₁, ws₁, h₁, hws₁, rfl⟩ := List.forall₂_cons_left_iff.mp hws
      obtain ⟨u₂, ws₂, h₂, hws₂, rfl⟩ := List.forall₂_cons_left_iff.mp hws₁
      rw [List.forall₂_nil_left_iff.mp hws₂]
      simp only [hab.symm, ite_false, ite_true] at h₁ h₂
      exact ⟨u₁, h₁, u₂, h₂, by simp⟩
    · rintro ⟨u₁, h₁, u₂, h₂, rfl⟩
      refine ⟨[a, b], rfl, [u₁, u₂], ?_, by simp⟩
      simp only [List.forall₂_cons, hab.symm, ite_false, ite_true, List.Forall₂.nil, and_true]
      exact ⟨h₁, h₂⟩
  rw [this]
  exact (not_isContextualLanguage_internal_withoutChoice_mul hab).2.2

private theorem kstar_pair_head {a b : T} {w : List T} (hw : w ∈ KStar.kstar ({[a, b]} :
    _root_.Language T)) (hne : w ≠ []) : ∃ w', w = a :: b :: w' := by
  obtain ⟨S, rfl, hS⟩ := _root_.Language.mem_kstar.mp hw
  rcases S with _ | ⟨y, S⟩
  · simp at hne
  · rw [show y = [a, b] from hS y List.mem_cons_self]
    exact ⟨S.flatten, by simp⟩

/-- **Theorem 2.3, Figure 2** (Kleene closure, `IC`) [EhrenfeuchtPaunRozenberg1997]: for
`a ≠ b`, the finite language `{ab}` is an internal contextual language without choice, but its
Kleene closure `(ab)*` is not: a nonempty context inserted both in front of `ab` and between `a`
and `b` would have to start with both `a` and `b`. -/
theorem not_isContextualLanguage_internal_withoutChoice_kstar {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .internal (· = ⊤) ({[a, b]} : _root_.Language T) ∧
      ¬ IsContextualLanguage .internal (· = ⊤) (KStar.kstar ({[a, b]} : _root_.Language T)) := by
  refine ⟨IsContextualLanguage.of_finite (Set.finite_singleton _), ?_⟩
  rintro ⟨G, hG, hL⟩
  set N := (G.axioms.map List.length).sum with hN
  have hmemS : ∀ n, (List.replicate n [a, b]).flatten ∈ G.language .internal := by
    intro n
    rw [hL]
    exact _root_.Language.mem_kstar.mpr ⟨_, rfl, fun y hy => List.eq_of_mem_replicate hy⟩
  rcases G.mem_axioms_or_exists_context (hmemS (N + 1)) with hax | ⟨r, hr, hne, -⟩
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hax)
    have hl : ((List.replicate (N + 1) [a, b]).flatten).length = 2 * (N + 1) := by
      induction N + 1 with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]; omega
    omega
  have hins : ∀ p s, p ++ s = [a, b] →
      p ++ (r.context.left ++ r.context.right) ++ s ∈
        KStar.kstar ({[a, b]} : _root_.Language T) := by
    intro p s hps
    rw [← hL]
    refine G.mem_language_of_step (by simpa using hmemS 1) ((G.internalStep_iff).mpr
      ⟨p, [], s, by simp [hps], r, hr, by rw [hG r hr]; trivial, ?_⟩)
    simp [WordContext.adjoin]
  obtain ⟨d, w, hdw⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨w₁, h₁⟩ := kstar_pair_head (hins [] [a, b] rfl) (by simp)
  obtain ⟨w₂, h₂⟩ := kstar_pair_head (hins [a] [b] rfl) (by simp)
  rw [hdw] at h₁ h₂
  simp only [List.nil_append, List.cons_append, List.cons.injEq] at h₁ h₂
  exact hab (h₁.1.symm.trans h₂.2.1)

end Cslib.Language
