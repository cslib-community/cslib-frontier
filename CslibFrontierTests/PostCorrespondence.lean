/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PostCorrespondence.Undecidable

/-! # Post's correspondence problem: checked instances

Sipser's solvable example with an explicit match, an instance without a match for a length reason,
the counterexample to Sipser's MPCP-to-PCP construction without a start marker, reusable-start vs.
non-reusable-start MPCP separation witnesses, and the MPCP instances of a machine that halts at
once and of a machine that never halts. -/

@[expose] public section

namespace Cslib.Tests.PostCorrespondence

open Cslib.PostCorrespondence Cslib.PostCorrespondence.Marked Turing

/-! ### A solvable instance -/

/-- The letters `a`, `b`, `c`. -/
abbrev a : Fin 3 := 0
/-- The letter `b`. -/
abbrev b : Fin 3 := 1
/-- The letter `c`. -/
abbrev c : Fin 3 := 2

/-- Sipser's example [Sipser2013, §5.2]: `b / ca`, `a / ab`, `ca / a`, `abc / c`. -/
def sipser : List (Domino (Fin 3)) :=
  [⟨[b], [c, a]⟩, ⟨[a], [a, b]⟩, ⟨[c, a], [a]⟩, ⟨[a, b, c], [c]⟩]

/-- The match `a / ab`, `b / ca`, `ca / a`, `a / ab`, `abc / c`, reading `abcaaabc` on both
sides. -/
theorem solvable_sipser : Solvable sipser :=
  ⟨[⟨[a], [a, b]⟩, ⟨[b], [c, a]⟩, ⟨[c, a], [a]⟩, ⟨[a], [a, b]⟩, ⟨[a, b, c], [c]⟩],
    by decide, by decide, by decide⟩

/-- The same match in index form. -/
example : ∃ is : List (Fin sipser.length), is ≠ [] ∧
    tops (is.map sipser.get) = bottoms (is.map sipser.get) :=
  (solvable_iff_exists_indices sipser).mp solvable_sipser

/-! ### An instance without a match -/

/-- Every top is longer than its bottom: `aa / a`, `b / ε`. -/
def longTops : List (Domino (Fin 3)) := [⟨[a, a], [a]⟩, ⟨[b], []⟩]

theorem not_solvable_longTops : ¬Solvable longTops :=
  not_solvable_of_length_lt (by decide)

/-! ### Why the start marker is needed -/

/-- The MPCP instance with start domino `a / ba` and the single domino `b / ε`, over `Bool` with
`a = true` and `b = false`. -/
def badM : MInstance Bool := ⟨⟨[true], [false, true]⟩, [⟨[false], []⟩]⟩

/-- `badM` has no match: its top begins with `a` and its bottom with `b`. -/
theorem not_solvable_badM : ¬badM.Solvable := by
  rintro ⟨ds, -, h⟩
  exact absurd (List.cons.inj h).1 (by decide)

/-- Sipser's construction applied to `badM`, without the start marker: `⋆a / ⋆b⋆a⋆`, `⋆b / ε` and
the end domino `⋆◇ / ◇`. -/
def badPCP : List (Domino (Marked Bool)) :=
  [⟨[sep, letter true], [sep, letter false, sep, letter true, sep]⟩, ⟨[sep, letter false], []⟩,
    ⟨[sep, stop], [stop]⟩]

/-- `badPCP` is solvable, by `⋆b / ε`, `⋆a / ⋆b⋆a⋆`, `⋆◇ / ◇`, although `badM` is not. -/
theorem solvable_badPCP : Solvable badPCP :=
  ⟨[⟨[sep, letter false], []⟩, ⟨[sep, letter true], [sep, letter false, sep, letter true, sep]⟩,
    ⟨[sep, stop], [stop]⟩], by decide, by decide, by decide⟩

/-- With the start marker, the reduction is correct on `badM`. -/
theorem not_solvable_toPCP_badM : ¬Solvable (toPCP badM) :=
  fun h => not_solvable_badM ((solvable_toPCP_iff badM).mp h)

/-! ### Machines -/

/-- A machine that halts at once. -/
def haltM : TM0.Machine Bool Unit := fun _ _ => none

/-- A machine that rewrites the scanned symbol forever. -/
def loopM : TM0.Machine Bool Unit := fun _ x => some ((), .write x)

theorem solvable_mInstance_haltM (l : List Bool) : (OfTM0.mInstance haltM l).Solvable := by
  refine (OfTM0.eval_dom_iff_solvable haltM l).mp ((TM0.eval_dom_iff haltM l).mpr ?_)
  exact ⟨_, Relation.ReflTransGen.refl, rfl⟩

theorem not_solvable_mInstance_loopM (l : List Bool) : ¬(OfTM0.mInstance loopM l).Solvable := by
  intro h
  obtain ⟨cfg, -, hc⟩ :=
    (TM0.eval_dom_iff loopM l).mp ((OfTM0.eval_dom_iff_solvable loopM l).mpr h)
  obtain ⟨q, x, L, R, rfl⟩ := TM0.exists_cfgOf cfg
  rw [TM0.step_of_eq_write (q' := ()) (b := x) rfl L R] at hc
  cases hc

/-! ### Reusable vs. non-reusable start domino -/

/-- A reusable-start MPCP instance (`start ∈ dominoes`) whose only matches reuse `start` at least
once: `1 / 11` as start, with `{1 / 11, 11 / ε}` available to follow. -/
def reusableStartM : MInstance Bool :=
  ⟨⟨[true], [true, true]⟩, [⟨[true], [true, true]⟩, ⟨[true, true], []⟩]⟩

/-- The start domino of `reusableStartM` belongs to `dominoes` (Sipser's reusable-start MPCP). -/
theorem start_mem_reusableStartM : reusableStartM.start ∈ reusableStartM.dominoes := by decide

/-- `reusableStartM` is solvable by reusing `start` once and closing with `11 / ε`. -/
theorem solvable_reusableStartM : reusableStartM.Solvable :=
  ⟨[⟨[true], [true, true]⟩, ⟨[true, true], []⟩], by decide, by decide⟩

/-- Dropping `start` from `reusableStartM.dominoes` yields a non-reusable-start instance with
`start ∉ dominoes`. -/
def nonReusableStartM : MInstance Bool :=
  ⟨⟨[true], [true, true]⟩, [⟨[true, true], []⟩]⟩

/-- The start domino of `nonReusableStartM` does not belong to `dominoes`. -/
theorem start_notMem_nonReusableStartM : nonReusableStartM.start ∉ nonReusableStartM.dominoes := by
  decide

/-- `nonReusableStartM` is unsolvable: any `k` copies of `11 / ε` give top length `1 + 2 * k`
and bottom length `2`. -/
theorem not_solvable_nonReusableStartM : ¬nonReusableStartM.Solvable := by
  rintro ⟨ds, hds, heq⟩
  have hlen : ∀ l : List (Domino Bool), (∀ d ∈ l, d ∈ nonReusableStartM.dominoes) →
      (tops l).length = 2 * l.length ∧ (bottoms l).length = 0 := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons d l ih =>
      intro hl
      obtain ⟨hd, hrest⟩ := List.forall_mem_cons.mp hl
      have hd' : d = ⟨[true, true], []⟩ := List.mem_singleton.mp hd
      obtain ⟨ht, hb⟩ := ih hrest
      subst hd'
      rw [tops_cons, bottoms_cons]
      dsimp only
      simp only [List.length_append, List.length_cons, List.length_nil, ht, hb]
      exact ⟨by omega, trivial⟩
  obtain ⟨ht, hb⟩ := hlen ds hds
  have h := congrArg List.length heq
  dsimp only [nonReusableStartM] at h
  simp only [List.length_append, List.length_cons, List.length_nil, ht, hb] at h
  omega

end Cslib.Tests.PostCorrespondence
