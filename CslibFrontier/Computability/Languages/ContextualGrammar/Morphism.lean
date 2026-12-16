/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
public import CslibFrontier.Computability.Languages.ContextualGrammar.Hierarchy
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

import CslibFrontier.Foundations.Data.List.Counting

import Mathlib.Algebra.Order.BigOperators.Group.List

public import Cslib.Computability.Languages.LanguageHom

/-!
# Contextual languages under morphisms

The closure table of [Ehrenfeucht, Păun, and Rozenberg, Theorem 2.3, Figure 2]
[EhrenfeuchtPaunRozenberg1997] lists the families `IC`, `EC`, `ECC` (and `TC`) as closed under
λ-free morphisms.

## Main results

* `Cslib.HasExternalBoundedStep.flatMap`: the EBS property is preserved by morphisms on a finite
  alphabet.
* `Cslib.IsContextualLanguage.external_flatMap`: over finite alphabets, `ECC` is closed under
  arbitrary (even erasing) morphisms.
* `Cslib.IsContextualLanguage.external_withoutChoice_flatMap`: `EC` is closed under arbitrary
  morphisms (Lemma 2.13).
* `Cslib.Language.not_isContextualLanguage_external_preimage`: `EC` and `ECC` are not closed
  under inverse morphisms (the Handbook's witness `c{bc, ba}*`).
* `Cslib.Language.not_isContextualLanguage_internal_withoutChoice_flatMap`: in contrast with the
  table, `IC` is *not* closed under nonerasing morphisms: `a⁺ ∈ IC`, but its image `(bc)⁺` under
  `a ↦ bc` is not in `IC`, since inserting a nonempty context between `b` and `c` must keep the
  word in `(bc)⁺`. (The construction in the proof of Lemma 2.13 only works for external
  derivations, where contexts are always adjoined at letter boundaries of the image.)
-/

@[expose] public section

namespace Cslib

variable {T U : Type*}

/-- Morphisms (even erasing ones) on a finite alphabet preserve the external bounded step
property. If a reduction step of the EBS property only removes letters that the morphism erases,
the reduction is repeated on the shorter preimage. -/
theorem HasExternalBoundedStep.flatMap [Finite T] {L : _root_.Language T}
    (hL : HasExternalBoundedStep L) (h : T → List U) :
    HasExternalBoundedStep (L.image (List.flatMap h)) := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun a => (h a).length).bddAbove
  have hM' : ∀ a, (h a).length ≤ M := fun a => hM ⟨a, rfl⟩
  obtain ⟨p, hp⟩ := hL
  refine ⟨M * p, ?_⟩
  suffices key : ∀ n, ∀ x ∈ L, x.length = n → M * p < (x.flatMap h).length →
      ∃ y ∈ L.image (List.flatMap h), ∃ u v : List U, x.flatMap h = u ++ y ++ v ∧
        0 < (u ++ v).length ∧ (u ++ v).length ≤ M * p by
    rintro _ ⟨x, hx, rfl⟩ hlen
    exact key _ x hx rfl hlen
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn hlen
  have hxlen : p < x.length := by
    by_contra hcon
    have hlen := List.length_flatMap_le (l := x) (fun a _ => hM' a)
    rw [Nat.mul_comm] at hlen
    have := Nat.mul_le_mul_left M (Nat.le_of_not_lt hcon)
    omega
  obtain ⟨y, hy, u, v, rfl, hpos, hle⟩ := hp x hx hxlen
  by_cases hz : ((u ++ v).flatMap h).length = 0
  · rw [List.flatMap_append, List.length_append] at hz
    have hu : u.flatMap h = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv : v.flatMap h = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [List.flatMap_append, hu, hv, List.nil_append, List.append_nil] at hlen ⊢
    simp only [List.length_append] at hpos hn
    exact ih y.length (by omega) y hy rfl hlen
  · refine ⟨y.flatMap h, ⟨y, hy, rfl⟩, u.flatMap h, v.flatMap h, by simp, ?_, ?_⟩
    · rw [List.flatMap_append] at hz
      omega
    · have hlen := List.length_flatMap_le (l := u ++ v) (fun a _ => hM' a)
      rw [Nat.mul_comm] at hlen
      rw [List.flatMap_append] at hlen
      have := Nat.mul_le_mul_left M hle
      omega

/-- **Theorem 2.3, Figure 2** (morphisms, `ECC`) [EhrenfeuchtPaunRozenberg1997]: over finite
alphabets, external contextual languages with arbitrary choice are closed under arbitrary (even
erasing) morphisms. The proof goes through the EBS characterization (Lemma 2.1). -/
theorem IsContextualLanguage.external_flatMap [Finite T] [Finite U] {L : _root_.Language T}
    (hL : IsContextualLanguage .external (fun _ => True) L) (h : T → List U) :
    IsContextualLanguage .external (fun _ => True) (L.image (List.flatMap h)) :=
  isContextualLanguage_external_iff_hasExternalBoundedStep.mpr
    ((isContextualLanguage_external_iff_hasExternalBoundedStep.mp hL).flatMap h)

/-- The image of a contextual grammar without choice under the morphism extending
`h : T → List U`: map every axiom and both sides of every context. -/
def ContextualGrammar.flatMap (G : ContextualGrammar T) (h : T → List U) :
    ContextualGrammar U :=
  ⟨G.axioms.map (·.flatMap h),
    G.rules.map fun r => ⟨⊤, ⟨r.context.left.flatMap h, r.context.right.flatMap h⟩⟩⟩

theorem ContextualGrammar.hasSelectorFamily_flatMap (G : ContextualGrammar T) (h : T → List U) :
    (G.flatMap h).HasSelectorFamily (· = ⊤) := by
  intro r hr
  obtain ⟨r', -, rfl⟩ := List.mem_map.mp hr
  rfl

/-- For a grammar without choice, the external language of the image grammar is the image of
the external language. -/
theorem ContextualGrammar.language_external_flatMap {G : ContextualGrammar T}
    (hG : G.HasSelectorFamily (· = ⊤)) (h : T → List U) :
    (G.flatMap h).language .external = (G.language .external).image (List.flatMap h) := by
  ext w
  constructor
  · intro hw
    refine (G.flatMap h).language_ind
      (P := fun w => ∃ x ∈ G.language .external, x.flatMap h = w) ?_ ?_ hw
    · intro a' ha'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      exact ⟨a, G.mem_language_of_mem_axioms ha, rfl⟩
    · rintro u v - ⟨r', hr', -, rfl⟩ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      refine ⟨r.context.adjoin x, G.mem_language_of_step hx
        ⟨r, hr, by rw [hG r hr]; trivial, rfl⟩, ?_⟩
      simp [WordContext.adjoin, List.flatMap_append]
  · rintro ⟨x, hx, rfl⟩
    refine G.language_ind (P := fun x => x.flatMap h ∈ (G.flatMap h).language .external)
      (fun a ha => (G.flatMap h).mem_language_of_mem_axioms (List.mem_map_of_mem ha)) ?_ hx
    rintro u v - ⟨r, hr, -, rfl⟩ ih
    refine (G.flatMap h).mem_language_of_step ih ⟨_, List.mem_map_of_mem hr, trivial, ?_⟩
    simp [WordContext.adjoin, List.flatMap_append]

/-- **Theorem 2.3, Figure 2** (morphisms, `EC`) and **Lemma 2.13** (for morphisms)
[EhrenfeuchtPaunRozenberg1997]: external contextual languages without choice are closed under
arbitrary (even erasing) morphisms. -/
theorem IsContextualLanguage.external_withoutChoice_flatMap {L : _root_.Language T}
    (hL : IsContextualLanguage .external (· = ⊤) L) (h : T → List U) :
    IsContextualLanguage .external (· = ⊤) (L.image (List.flatMap h)) := by
  obtain ⟨G, hG, rfl⟩ := hL
  exact ⟨G.flatMap h, G.hasSelectorFamily_flatMap h, G.language_external_flatMap hG h⟩

namespace Language

/-- `(bc)⁺`. -/
def positivePowerPair (b c : T) : _root_.Language T :=
  {w | ∃ n, w = (List.replicate (n + 1) [b, c]).flatten}

theorem image_positivePower_pair (a b c : T) :
    (positivePower a).image (List.flatMap fun _ => [b, c]) = positivePowerPair b c := by
  ext w
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by simp [List.flatMap_replicate]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate (n + 1) a, ⟨n, rfl⟩, by simp [List.flatMap_replicate]⟩

private theorem mem_positivePowerPair {b c : T} {w : List T} (hw : w ∈ positivePowerPair b c) :
    ∃ w', w = b :: c :: w' := by
  obtain ⟨n, rfl⟩ := hw
  exact ⟨(List.replicate n [b, c]).flatten, by simp [List.replicate_succ]⟩

/-- For `b ≠ c`, the language `(bc)⁺` is not an internal contextual language without choice:
inserting a nonempty context `w` both in front of `bc` and between `b` and `c` must keep the word
in `(bc)⁺`, so `w` would start with both `b` and `c`. -/
theorem not_isContextualLanguage_internal_withoutChoice_positivePowerPair {b c : T}
    (hbc : b ≠ c) : ¬ IsContextualLanguage .internal (· = ⊤) (positivePowerPair b c) := by
  rintro ⟨G, hG, hL⟩
  set N := (G.axioms.map List.length).sum with hN
  have hlong : (List.replicate (N + 1) [b, c]).flatten ∈ G.language .internal := by
    rw [hL]
    exact ⟨N, rfl⟩
  rcases G.mem_axioms_or_exists_context hlong with hax | ⟨r, hr, hne, -⟩
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hax)
    have hl : ((List.replicate (N + 1) [b, c]).flatten).length = 2 * (N + 1) := by
      induction N + 1 with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]; omega
    omega
  have hbase : [b, c] ∈ G.language .internal := by
    rw [hL]
    exact ⟨0, by simp⟩
  -- Insert the context of `r` around the empty factor at position `i` of `bc`.
  have hins : ∀ p s, p ++ s = [b, c] →
      p ++ (r.context.left ++ r.context.right) ++ s ∈ positivePowerPair b c := by
    intro p s hps
    rw [← hL]
    refine G.mem_language_of_step hbase ((G.internalStep_iff).mpr
      ⟨p, [], s, by simp [hps], r, hr, by rw [hG r hr]; trivial, ?_⟩)
    simp [WordContext.adjoin]
  obtain ⟨d, w, hdw⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨w₁, h₁⟩ := mem_positivePowerPair (hins [] [b, c] rfl)
  obtain ⟨w₂, h₂⟩ := mem_positivePowerPair (hins [b] [c] rfl)
  rw [hdw] at h₁ h₂
  simp only [List.nil_append, List.cons_append, List.cons.injEq] at h₁ h₂
  exact hbc (h₁.1.symm.trans h₂.2.1)

/-- **Erratum to Theorem 2.3, Figure 2** [EhrenfeuchtPaunRozenberg1997]: the family `IC` of
internal contextual languages without choice is *not* closed under (λ-free) morphisms, although
the table lists it as closed: `a⁺ ∈ IC`, but its image under `a ↦ bc` (for `b ≠ c`) is not. -/
theorem not_isContextualLanguage_internal_withoutChoice_flatMap (a : T) {b c : T}
    (hbc : b ≠ c) :
    IsContextualLanguage .internal (· = ⊤) (positivePower a) ∧
      ¬ IsContextualLanguage .internal (· = ⊤)
        ((positivePower a).image (List.flatMap fun _ => [b, c])) := by
  refine ⟨isContextualLanguage_withoutChoice_positivePower a .internal, ?_⟩
  rw [image_positivePower_pair]
  exact not_isContextualLanguage_internal_withoutChoice_positivePowerPair hbc

end Language

end Cslib

namespace Cslib.Language

variable {T : Type*}

/-- The morphism `a ↦ abc`, `b ↦ ab`, `c ↦ cb` (other letters fixed). -/
def invHomWitness [DecidableEq T] (a b c : T) (x : T) : List T :=
  if x = a then [a, b, c] else if x = b then [a, b] else if x = c then [c, b] else [x]

/-- `c{bc, ba}*`, as the external language of the grammar with axiom `c` and contexts
`(λ, bc)`, `(λ, ba)` without choice. -/
def cBcBa (a b c : T) : _root_.Language T :=
  (ContextualGrammar.withoutChoice [[c]] [⟨[], [b, c]⟩, ⟨[], [b, a]⟩]).language .external

private theorem mem_cBcBa_shape {a b c : T} {w : List T} (hw : w ∈ cBcBa a b c) :
    w.head? = some c ∧ (w.getLast? = some c ∨ w.getLast? = some a) := by
  refine ContextualGrammar.language_ind _
    (P := fun w => w.head? = some c ∧ (w.getLast? = some c ∨ w.getLast? = some a)) ?_ ?_ hw
  · intro x hx
    simp only [ContextualGrammar.withoutChoice, List.mem_singleton] at hx
    subst hx
    simp
  · rintro u v - ⟨r, hr, -, rfl⟩ ⟨hh, -⟩
    have hu : u ≠ [] := by rintro rfl; simp at hh
    simp only [ContextualGrammar.withoutChoice, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp [ContextualRule.unrestricted, WordContext.adjoin, List.head?_append, hh,
        List.getLast?_append]

private theorem cBcBa_power (a b c : T) (n : ℕ) :
    c :: (List.replicate n [b, a]).flatten ∈ cBcBa a b c := by
  induction n with
  | zero =>
    exact ContextualGrammar.mem_language_of_mem_axioms _
      (by simp [ContextualGrammar.withoutChoice])
  | succ n ih =>
    refine ContextualGrammar.mem_language_of_step _ ih
      ⟨ContextualRule.unrestricted ⟨[], [b, a]⟩, by simp [ContextualGrammar.withoutChoice],
        trivial, ?_⟩
    simp [ContextualRule.unrestricted, WordContext.adjoin, List.replicate_succ']

private theorem shift_ab (a b : T) (n : ℕ) :
    b :: (List.replicate n [a, b]).flatten = (List.replicate n [b, a]).flatten ++ [b] := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

/-- The words `cbᴺa` belong to the inverse image of `c{bc, ba}*`. -/
private theorem mem_preimage_cBcBa [DecidableEq T] {a b c : T} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (N : ℕ) :
    (c :: List.replicate N b ++ [a]).flatMap (invHomWitness a b c) ∈ cBcBa a b c := by
  have hrep : (List.replicate N b).flatMap (invHomWitness a b c) =
      (List.replicate N [a, b]).flatten := by
    simp [List.flatMap_replicate, invHomWitness, hab.symm]
  have : (c :: List.replicate N b ++ [a]).flatMap (invHomWitness a b c) =
      [c] ++ ((List.replicate (N + 1) [b, a]).flatten ++ [b, c]) := by
    simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, hrep]
    simp only [invHomWitness, hac.symm, hbc.symm, ite_false, ite_true, List.flatMap_nil]
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    have key := congrArg (fun l => c :: (l ++ [a, b, c])) (shift_ab a b N)
    simpa using key
  rw [this]
  refine ContextualGrammar.mem_language_of_step _ (cBcBa_power a b c (N + 1))
    ⟨ContextualRule.unrestricted ⟨[], [b, c]⟩, by simp [ContextualGrammar.withoutChoice],
      trivial, ?_⟩
  simp [ContextualRule.unrestricted, WordContext.adjoin]

/-- **Theorem 2.3, Figure 2** (inverse morphisms, `EC`, `ECC`) [EhrenfeuchtPaunRozenberg1997]:
for distinct letters `a, b, c`, the language `c{bc, ba}*` is an external contextual language
without choice, but its inverse image under `a ↦ abc`, `b ↦ ab`, `c ↦ cb` (which is
`c{b, c}*a`) is not an external contextual language with any choice: the words `cbᴺa` cannot be
shortened by removing a bounded prefix and suffix. -/
theorem not_isContextualLanguage_external_preimage [DecidableEq T] {a b c : T} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    IsContextualLanguage .external (· = ⊤) (cBcBa a b c) ∧
      ∀ F : _root_.Language T → Prop, ¬ IsContextualLanguage .external F
        {w | w.flatMap (invHomWitness a b c) ∈ cBcBa a b c} := by
  refine ⟨⟨_, ContextualGrammar.hasSelectorFamily_withoutChoice _ _, rfl⟩, fun F hF => ?_⟩
  obtain ⟨p, hp⟩ := hF.hasExternalBoundedStep
  obtain ⟨y, hy, u, v, huv, hpos, -⟩ :=
    hp _ (mem_preimage_cBcBa hab hac hbc p) (by
      simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
      omega)
  obtain ⟨hhead, hlast⟩ := mem_cBcBa_shape hy
  -- Every letter of `cbᵖa` after the first is `a` or `b`.
  have hletters : ∀ d ∈ List.replicate p b ++ [a], d = a ∨ d = b := by
    intro d hd
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    rcases hd with ⟨-, rfl⟩ | rfl
    exacts [.inr rfl, .inl rfl]
  rcases y with _ | ⟨d, y⟩
  · simp at hhead
  rcases u with _ | ⟨e, u⟩
  · -- `u = []`: then `v ≠ []` and `y` is a prefix of `cbᵖ`, so `h(y)` ends with `b`.
    have hv : v ≠ [] := by rintro rfl; simp at hpos
    obtain ⟨v', f, hvf⟩ := (List.eq_nil_or_concat v).resolve_left hv
    rw [List.concat_eq_append] at hvf
    subst hvf
    obtain ⟨z, e, hze⟩ := (List.eq_nil_or_concat (d :: y)).resolve_left (List.cons_ne_nil _ _)
    rw [List.concat_eq_append] at hze
    rw [hze] at huv hlast
    have h1 : (c :: List.replicate p b) ++ [a] = (z ++ [e] ++ v') ++ [f] := by
      rw [huv]
      simp only [List.nil_append, List.append_assoc]
    have h2 := (List.append_inj' h1 rfl).1
    have he : e = c ∨ e = b := by
      have : e ∈ c :: List.replicate p b := by rw [h2]; simp
      simp only [List.mem_cons, List.mem_replicate] at this
      rcases this with rfl | ⟨-, rfl⟩
      exacts [.inl rfl, .inr rfl]
    rw [List.flatMap_append, List.getLast?_append] at hlast
    rcases he with rfl | rfl
    · exact hab.symm (by simpa [invHomWitness, hac.symm, hbc.symm, hbc] using hlast)
    · simp [invHomWitness, hab.symm, hbc] at hlast
  · -- `u ≠ []`: the first letter of `y` is `a` or `b`, so `h(y)` starts with `a`.
    simp only [List.cons_append, List.cons.injEq] at huv
    have hd : d ∈ List.replicate p b ++ [a] := by
      rw [huv.2]
      simp
    have : ((d :: y).flatMap (invHomWitness a b c)).head? = some a := by
      rcases hletters d hd with rfl | rfl
      · simp [invHomWitness]
      · simp [invHomWitness, hab.symm]
    rw [this, Option.some.injEq] at hhead
    exact hac hhead

end Cslib.Language
