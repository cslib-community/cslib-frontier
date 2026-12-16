/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar

/-!
# Decidability of membership for contextual grammars

Lemma 2.16 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997]: membership is
decidable for contextual grammars without choice and for contextual grammars whose choice is
computable, in both derivation modes. As in the Handbook, the words derivable in at most `i`
steps form finite, computable sets `Hᵢ(G)`, and `x ∈ L(G)` iff `x ∈ H_{|x|}(G)`: steps with the
empty context do not change the word, and all other steps make it longer.

## Main definitions

* `Cslib.ContextualGrammar.successors`: the words derivable from a word in one step.
* `Cslib.ContextualGrammar.reach`: the words derivable from the axioms in at most `i` steps.

## Main results

* `Cslib.ContextualGrammar.mem_language_iff_mem_reach`: `x ∈ L(G)` iff `x ∈ H_{|x|}(G)`.
* `Cslib.ContextualGrammar.memDecide_eq_true_iff`,
  `Cslib.ContextualGrammar.decidableMemLanguage`: membership is decidable when equality of
  letters is decidable and membership in the selectors is given by a Boolean function
  (Lemma 2.16).
-/

@[expose] public section

namespace Cslib

namespace ContextualGrammar

variable {T : Type*} (G : ContextualGrammar T) (sel : ContextualRule T → List T → Bool)
  (hsel : ∀ r ∈ G.rules, ∀ w, sel r w = true ↔ w ∈ r.selector)

/-- The words obtained from `w` by adjoining a context of an applicable rule around the whole
word. -/
def externalSuccessors (w : List T) : List (List T) :=
  G.rules.filterMap fun r => if sel r w then some (r.context.adjoin w) else none

/-- The words obtained from `w` by one internal derivation step. -/
def internalSuccessors (w : List T) : List (List T) :=
  (List.range (w.length + 1)).flatMap fun i =>
    (List.range (w.length - i + 1)).flatMap fun j =>
      (G.externalSuccessors sel ((w.drop i).take j)).map fun y =>
        w.take i ++ y ++ (w.drop i).drop j

/-- The words derivable from `w` in one step of mode `m`. -/
def successors : ContextualMode → List T → List (List T)
  | .external => G.externalSuccessors sel
  | .internal => G.internalSuccessors sel

/-- `Hᵢ(G)`: the words derivable from the axioms in at most `i` steps. -/
def reach (m : ContextualMode) : ℕ → List (List T)
  | 0 => G.axioms
  | i + 1 => reach m i ++ (reach m i).flatMap (G.successors sel m)

include hsel in
theorem mem_externalSuccessors {u v : List T} :
    v ∈ G.externalSuccessors sel u ↔ G.ExternalStep u v := by
  simp only [externalSuccessors, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    by_cases hu : sel r u = true
    · simp only [hu, ite_true, Option.some.injEq] at h
      exact ⟨r, hr, (hsel r hr u).mp hu, h.symm⟩
    · simp [hu] at h
  · rintro ⟨r, hr, hu, rfl⟩
    exact ⟨r, hr, by simp [(hsel r hr u).mpr hu]⟩

include hsel in
theorem mem_internalSuccessors {u v : List T} :
    v ∈ G.internalSuccessors sel u ↔ G.InternalStep u v := by
  rw [internalStep_iff]
  simp only [internalSuccessors, List.mem_flatMap, List.mem_range, List.mem_map,
    G.mem_externalSuccessors sel hsel]
  constructor
  · rintro ⟨i, hi, j, hj, y, ⟨r, hr, hx, rfl⟩, rfl⟩
    exact ⟨u.take i, (u.drop i).take j, (u.drop i).drop j,
      by rw [List.append_assoc, List.take_append_drop, List.take_append_drop], r, hr, hx, rfl⟩
  · rintro ⟨p, x, s, rfl, r, hr, hx, rfl⟩
    have h1 : (p ++ x ++ s).take p.length = p := by simp
    have h2 : ((p ++ x ++ s).drop p.length).take x.length = x := by simp
    have h3 : ((p ++ x ++ s).drop p.length).drop x.length = s := by simp
    refine ⟨p.length, by simp only [List.length_append]; omega, x.length,
      by simp only [List.length_append]; omega, r.context.adjoin x,
      ⟨r, hr, by rw [h2]; exact hx, by rw [h2]⟩, by rw [h1, h3]⟩

include hsel in
theorem mem_successors {m : ContextualMode} {u v : List T} :
    v ∈ G.successors sel m u ↔ G.Step m u v := by
  cases m
  exacts [G.mem_externalSuccessors sel hsel, G.mem_internalSuccessors sel hsel]

theorem reach_mono {m : ContextualMode} {i j : ℕ} (hij : i ≤ j) {w : List T}
    (hw : w ∈ G.reach sel m i) : w ∈ G.reach sel m j := by
  induction hij with
  | refl => exact hw
  | step _ ih => exact List.mem_append_left _ ih

include hsel in
theorem mem_language_of_mem_reach {m : ContextualMode} {i : ℕ} {w : List T}
    (hw : w ∈ G.reach sel m i) : w ∈ G.language m := by
  induction i generalizing w with
  | zero => exact G.mem_language_of_mem_axioms hw
  | succ i ih =>
    rcases List.mem_append.mp hw with hw | hw
    · exact ih hw
    · obtain ⟨u, hu, huw⟩ := List.mem_flatMap.mp hw
      exact G.mem_language_of_step (ih hu) ((G.mem_successors sel hsel).mp huw)

include hsel in
/-- **Lemma 2.16** [EhrenfeuchtPaunRozenberg1997]: a word `x` is generated iff it is derivable
in at most `|x|` steps. -/
theorem mem_language_iff_mem_reach {m : ContextualMode} {w : List T} :
    w ∈ G.language m ↔ w ∈ G.reach sel m w.length := by
  refine ⟨fun hw => ?_, G.mem_language_of_mem_reach sel hsel⟩
  refine G.language_ind (P := fun w => w ∈ G.reach sel m w.length)
    (fun a ha => G.reach_mono sel (Nat.zero_le _) ha) ?_ hw
  intro u v _ hstep ih
  have hlen := G.length_le_of_step hstep
  by_cases heq : v = u
  · rwa [heq]
  · have hlt : u.length < v.length := by
      refine lt_of_le_of_ne hlen fun h => heq ?_
      cases m with
      | external =>
        obtain ⟨r, -, -, rfl⟩ := hstep
        simp only [WordContext.adjoin, List.length_append] at h
        have hl : r.context.left = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hr : r.context.right = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [WordContext.adjoin, hl, hr]
      | internal =>
        obtain ⟨p, x, s, rfl, r, -, -, rfl⟩ := G.internalStep_iff.mp hstep
        simp only [WordContext.adjoin, List.length_append] at h
        have hl : r.context.left = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hr : r.context.right = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [WordContext.adjoin, hl, hr]
    refine G.reach_mono sel (i := u.length + 1) (by omega) ?_
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨u, ih, (G.mem_successors sel hsel).mpr hstep⟩)

/-- The decision procedure of Lemma 2.16: is `w` derivable in at most `|w|` steps? -/
def memDecide [DecidableEq T] (m : ContextualMode) (w : List T) : Bool :=
  decide (w ∈ G.reach sel m w.length)

include hsel in
/-- **Lemma 2.16** [EhrenfeuchtPaunRozenberg1997]: the decision procedure `memDecide` is correct:
membership is decidable for contextual grammars whose selectors are decided by `sel`. -/
theorem memDecide_eq_true_iff [DecidableEq T] {m : ContextualMode} {w : List T} :
    G.memDecide sel m w = true ↔ w ∈ G.language m := by
  rw [memDecide, decide_eq_true_iff, G.mem_language_iff_mem_reach sel hsel]

/-- **Lemma 2.16** [EhrenfeuchtPaunRozenberg1997]: membership in a contextual language is
decidable when equality of letters is decidable and membership in the selectors of the rules is
given by a Boolean function `sel`. This covers grammars without choice (`sel = fun _ _ => true`)
and grammars with computable choice, in both modes. -/
@[instance_reducible]
def decidableMemLanguage [DecidableEq T] (m : ContextualMode) :
    DecidablePred (· ∈ G.language m) :=
  fun _ => decidable_of_iff _ (G.mem_language_iff_mem_reach sel hsel).symm

/-- The grammar `({a, b}, {ab}, {a$b})` without choice generates `aabb` externally; checked by
the decision procedure. -/
example : [false, false, true, true] ∈
    (withoutChoice [[false, true]] [⟨[false], [true]⟩]).language .external :=
  @of_decide_eq_true _ ((withoutChoice [[false, true]] [⟨[false], [true]⟩]).decidableMemLanguage
    (fun _ _ => true) (fun r hr w => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
      simp only [ContextualRule.unrestricted, true_iff]
      trivial) .external _) (by decide)

end ContextualGrammar

end Cslib
