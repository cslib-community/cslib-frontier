/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Automata.Tree.Basic

/-!
# Tests for Bottom-Up Finite Tree Automata and Regular Tree Languages

Concrete binary-tree witnesses exercising ranked alphabets, context substitution/iteration laws,
compositional DFTA evaluation, powerset determinization of an `NFTA`, Boolean closure of regular
tree languages, and non-regularity of perfect binary trees via the Myhill–Nerode theorem.
-/

open Cslib.Automata.Tree

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Automata.Tree.Basic

/-- Binary-and-leaf ranked alphabet with a nullary symbol `false` and a binary symbol `true`. -/
def binAlpha : RankedAlphabet.{0} where
  Symbol := Bool
  rank b := if b then 2 else 0

/-- Leaf node over `binAlpha`. -/
def leaf : RTree binAlpha := .node false Fin.elim0

/-- Binary internal node over `binAlpha`. -/
def branch (l r : RTree binAlpha) : RTree binAlpha :=
  .node true fun i => if i.val = 0 then l else r

/-- Complete binary tree of height `n`. -/
def perfect : ℕ → RTree binAlpha
  | 0 => leaf
  | n + 1 => branch (perfect n) (perfect n)

/-- Height of a binary tree over `binAlpha`. -/
def height : RTree binAlpha → ℕ
  | .node false _ => 0
  | .node true ch => 1 + max (height (ch ⟨0, by decide⟩)) (height (ch ⟨1, by decide⟩))

-- Ranked alphabet maximal rank and context size/count iteration witnesses.
example : binAlpha.rank true ≤ binAlpha.maxRank ∧ binAlpha.rank false ≤ binAlpha.maxRank :=
  ⟨binAlpha.rank_le_maxRank true, binAlpha.rank_le_maxRank false⟩

example (c : Context binAlpha) (n : ℕ) (t : RTree binAlpha) :
    (c.iter n t).size = n * c.size + t.size ∧
      (c.iter n t).countSym (fun b => b) = n * c.countSym (fun b => b) + t.countSym (fun b => b) :=
  ⟨c.size_iter n t, c.countSym_iter (fun b => b) n t⟩

example (M : TreeAutomaton binAlpha) (c₁ c₂ : Context binAlpha) (t : RTree binAlpha) :
    M.eval ((c₁.comp c₂).subst t) = M.evalCtx c₁ (M.evalCtx c₂ (M.eval t)) := by
  rw [M.eval_subst, M.evalCtx_comp]

/-- Nondeterministic bottom-up tree automaton accepting trees containing at least one internal
binary node: exercises `NFTA.language_toDFTA`, `isRegular_iff_exists_nfta`, and Boolean closure
(`IsRegular.empty`, `IsRegular.univ`, `IsRegular.compl`, `IsRegular.inter`, `IsRegular.union`,
`IsRegular.sdiff`). -/
example :
    let N : NFTA binAlpha :=
      { State := Bool
        delta := fun b qs =>
          match b with
          | true =>
            if qs ⟨0, by decide⟩ || qs ⟨1, by decide⟩ then {true} else {false, true}
          | false => {false}
        accept := {true} }
    leaf ∉ N.toDFTA.language ∧ branch leaf leaf ∈ N.toDFTA.language ∧
      IsRegular ((N.languageᶜ ∪ N.language) \ (∅ ∩ Set.univ)) := by
  intro N
  have hreg : IsRegular N.language := (isRegular_iff_exists_nfta N.language).mpr ⟨N, rfl⟩
  have hleaf : leaf ∉ N.toDFTA.language := by
    rw [NFTA.language_toDFTA, NFTA.mem_language_iff]
    rintro ⟨q, hq, hr⟩
    cases hr with
    | node _ _ _ _ _ hs =>
      simp only [N, Finset.mem_singleton] at hq hs
      exact Bool.false_ne_true (hs.symm.trans hq)
  have hbr : branch leaf leaf ∈ N.toDFTA.language := by
    rw [NFTA.language_toDFTA, NFTA.mem_language_iff]
    have hl : N.Reaches leaf false :=
      NFTA.Reaches.node (N := N) false _ Fin.elim0 false (fun i => Fin.elim0 i) (by decide)
    exact ⟨true, Finset.mem_singleton_self _,
      NFTA.Reaches.node (N := N) true _ (fun _ => false) true (fun _ => by split_ifs <;> exact hl)
        (by decide)⟩
  exact ⟨hleaf, hbr, (hreg.compl.union hreg).sdiff (IsRegular.empty.inter IsRegular.univ)⟩

/-- **Non-regularity of perfect binary trees** via the Myhill–Nerode theorem
`isRegular_iff_finite_nerodeQuotient`: the trees `perfect n` (`n : ℕ`) occupy pairwise distinct
syntactic equivalence classes because `branch □ (perfect n)` belongs to `L` iff the hole contains
`perfect n`. -/
example : ¬ IsRegular {t : RTree binAlpha | ∃ n, t = perfect n} := by
  set L : Set (RTree binAlpha) := {t | ∃ n, t = perfect n}
  have hheight (n : ℕ) : height (perfect n) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 1 + max (height (perfect n)) (height (perfect n)) = n + 1
      rw [ih, max_self, Nat.add_comm]
  have hperf_inj : Function.Injective perfect := fun m n h => by
    simpa only [hheight] using congrArg height h
  rw [isRegular_iff_finite_nerodeQuotient]
  intro hfin
  refine not_injective_infinite_finite (fun n : ℕ => Quotient.mk (nerodeSetoid L) (perfect n)) ?_
  intro m n hmn
  let z : Fin (binAlpha.rank true) := ⟨0, by decide⟩
  let o : Fin (binAlpha.rank true) := ⟨1, by decide⟩
  let c : Context binAlpha := Context.node (A := binAlpha) true z .hole fun _ _ => perfect n
  have hmem : c.subst (perfect n) ∈ L := ⟨n + 1, by
    refine congrArg (RTree.node (A := binAlpha) true) (funext fun i => ?_)
    change (if h : i = z then perfect n else perfect n) =
      if i.val = 0 then perfect n else perfect n
    split_ifs <;> rfl⟩
  obtain ⟨k, hk⟩ := (Quotient.exact hmn c).mpr hmem
  cases k with
  | zero => cases hk
  | succ k =>
    have hch : (fun i : Fin (binAlpha.rank true) => if h : i = z then perfect m else perfect n) =
        fun i => if i.val = 0 then perfect k else perfect k := by
      injection hk with _ h
    have h0 : perfect m = perfect k := congrFun hch z
    have h1 : perfect n = perfect k := congrFun hch o
    exact hperf_inj (h0.trans h1.symm)

end CslibFrontierTests.Computability.Automata.Tree.Basic
