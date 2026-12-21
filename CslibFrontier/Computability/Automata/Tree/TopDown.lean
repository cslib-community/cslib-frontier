/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
import Mathlib.Tactic.FinCases

/-!
# Top-Down Finite Tree Automata

This module formalizes nondeterministic and deterministic top-down finite tree automata over finite
ranked alphabets, matching the bottom-up ranked-tree framework of
`CslibFrontier.Computability.Automata.Tree.Basic` [ComonEtAl2008, GecsegSteinby1997]:

* **Nondeterministic top-down finite tree automata** (`TopDownNFTA`, `TopDownNFTA.AcceptsFrom`,
  `TopDownNFTA.language`): top-down runs assigning child-state tuples from a root state downward,
  together with direction-reversing translations `NFTA.toTopDown` and `TopDownNFTA.toNFTA` proving
  that nondeterministic top-down recognizability coincides with bottom-up regularity
  (`isRegular_iff_exists_topDownNFTA`) [ComonEtAl2008, Theorem 1.6.1; GecsegSteinby1997].
* **Deterministic top-down finite tree automata** (`TopDownDFTA`, `TopDownDFTA.AcceptsFrom`,
  `TopDownDFTA.language`): single-initial-state deterministic top-down automata with at most one
  child-state tuple per `(state, symbol)` pair, embedding into `TopDownNFTA`
  (`TopDownDFTA.isRegular`), satisfying root-child mixing (`TopDownDFTA.mem_language_mix`), and
  strictly weaker than nondeterministic/bottom-up tree automata via the classical witness
  `{f(a, b), f(b, a)}` (`exists_isRegular_not_topDownDFTA`) [ComonEtAl2008, Proposition 1.6.2;
  GecsegSteinby1997].

## Main definitions

* `Cslib.Automata.Tree.TopDownNFTA`, `Cslib.Automata.Tree.TopDownNFTA.AcceptsFrom`,
  `Cslib.Automata.Tree.TopDownNFTA.language`: nondeterministic top-down finite tree automata and
  their recognized languages.
* `Cslib.Automata.Tree.NFTA.toTopDown`, `Cslib.Automata.Tree.TopDownNFTA.toNFTA`:
  direction-reversing translations between bottom-up and top-down nondeterministic tree automata.
* `Cslib.Automata.Tree.TopDownDFTA`, `Cslib.Automata.Tree.TopDownDFTA.AcceptsFrom`,
  `Cslib.Automata.Tree.TopDownDFTA.language`: deterministic top-down finite tree automata and their
  recognized languages.

## Main results

* `Cslib.Automata.Tree.isRegular_iff_exists_topDownNFTA`: nondeterministic top-down tree automata
  recognize exactly the regular tree languages [ComonEtAl2008, Theorem 1.6.1].
* `Cslib.Automata.Tree.TopDownDFTA.isRegular`: every language recognized by a deterministic
  top-down tree automaton is regular.
* `Cslib.Automata.Tree.TopDownDFTA.mem_language_mix`: languages recognized by deterministic
  top-down tree automata are closed under mixing child subtrees of equal root symbol.
* `Cslib.Automata.Tree.exists_isRegular_not_topDownDFTA`: deterministic top-down tree automata are
  strictly weaker than bottom-up (and nondeterministic top-down) tree automata
  [ComonEtAl2008, Proposition 1.6.2; GecsegSteinby1997].

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [F. Gécseg, M. Steinby, *Tree Languages*, in *Handbook of Formal Languages, Volume 3: Beyond
  Words*][GecsegSteinby1997]
-/

public section

universe u

namespace Cslib.Automata.Tree

/-! ### Nondeterministic Top-Down Finite Tree Automata -/

/-- A nondeterministic top-down finite tree automaton over a finite ranked alphabet `A`
[ComonEtAl2008, GecsegSteinby1997]. -/
structure TopDownNFTA (A : RankedAlphabet.{u}) : Type (max u 1) where
  /-- The finite type of automaton states. -/
  State : Type
  [fintypeState : Fintype State]
  [decEqState : DecidableEq State]
  /-- The set of initial root states. -/
  init : Finset State
  /-- Nondeterministic top-down transition relation assigning to a state `q` and symbol `f` the
  finite set of admissible child-state tuples. For a nullary symbol (`A.rank f = 0`), a nonempty
  entry `{Fin.elim0}` accepts the leaf from state `q` and `∅` rejects it. -/
  delta : State → (f : A.Symbol) → Finset (Fin (A.rank f) → State)

attribute [instance] TopDownNFTA.fintypeState TopDownNFTA.decEqState

namespace TopDownNFTA

variable {A : RankedAlphabet.{u}}

/-- Inductive top-down acceptance relation: `M.AcceptsFrom q t` holds when `M` has a valid top-down
run on `t` starting from root state `q`. -/
inductive AcceptsFrom (M : TopDownNFTA A) : M.State → RTree A → Prop
  /-- If `qs ∈ M.delta q f` and each child `i` is accepted from `qs i`, then `.node f children` is
  accepted from `q`. -/
  | node (q : M.State) (f : A.Symbol) (children : Fin (A.rank f) → RTree A)
      (qs : Fin (A.rank f) → M.State) (hstep : qs ∈ M.delta q f)
      (hchildren : ∀ i, AcceptsFrom M (qs i) (children i)) :
      AcceptsFrom M q (.node f children)

/-- The tree language recognized by a nondeterministic top-down tree automaton `M`. -/
@[expose] def language (M : TopDownNFTA A) : Set (RTree A) :=
  {t | ∃ q ∈ M.init, M.AcceptsFrom q t}

/-- Membership in `M.language` unfolds to acceptance from some initial state. -/
@[simp] theorem mem_language_iff (M : TopDownNFTA A) (t : RTree A) :
    t ∈ M.language ↔ ∃ q ∈ M.init, M.AcceptsFrom q t := Iff.rfl

/-- Translate a nondeterministic top-down tree automaton to an equivalent bottom-up `NFTA` by
reversing the transition direction and taking initial states as accepting states
[ComonEtAl2008, Theorem 1.6.1]. -/
@[expose] def toNFTA (M : TopDownNFTA A) : NFTA A where
  State := M.State
  delta f qs := Finset.univ.filter fun q => qs ∈ M.delta q f
  accept := M.init

/-- Bottom-up reachability in `M.toNFTA` coincides with top-down acceptance in `M`. -/
@[simp] theorem reaches_toNFTA_iff (M : TopDownNFTA A) (t : RTree A) (q : M.State) :
    M.toNFTA.Reaches t q ↔ M.AcceptsFrom q t := by
  induction t generalizing q with
  | node f children ih =>
    constructor
    · rintro ⟨_, _, qs, _, hch, hstep⟩
      let qs' : Fin (A.rank f) → M.State := qs
      have hstep' : q ∈ Finset.univ.filter (fun q' : M.State => qs' ∈ M.delta q' f) := hstep
      rw [Finset.mem_filter] at hstep'
      exact .node q f children qs' hstep'.2 fun i => (ih i (qs' i)).mp (hch i)
    · rintro ⟨_, _, _, qs, hstep, hch⟩
      refine NFTA.Reaches.node (N := M.toNFTA) f children qs q
        (fun i => (ih i (qs i)).mpr (hch i)) ?_
      change q ∈ Finset.univ.filter (fun q' : M.State => qs ∈ M.delta q' f)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hstep⟩

/-- `M.toNFTA` recognizes the same tree language as `M`. -/
@[simp] theorem language_toNFTA (M : TopDownNFTA A) : M.toNFTA.language = M.language := by
  ext t
  exact ⟨fun ⟨q, hq, hr⟩ => ⟨q, hq, (M.reaches_toNFTA_iff t q).mp hr⟩,
    fun ⟨q, hq, hr⟩ => ⟨q, hq, (M.reaches_toNFTA_iff t q).mpr hr⟩⟩

end TopDownNFTA

/-- Translate a bottom-up `NFTA` to an equivalent nondeterministic top-down tree automaton by
reversing the transition direction and taking accepting states as initial states
[ComonEtAl2008, Theorem 1.6.1]. -/
@[expose] def NFTA.toTopDown {A : RankedAlphabet.{u}} (N : NFTA A) : TopDownNFTA A where
  State := N.State
  init := N.accept
  delta q f := Finset.univ.filter fun qs => q ∈ N.delta f qs

/-- Top-down acceptance in `N.toTopDown` coincides with bottom-up reachability in `N`. -/
@[simp] theorem NFTA.acceptsFrom_toTopDown_iff {A : RankedAlphabet.{u}} (N : NFTA A)
    (q : N.State) (t : RTree A) :
    N.toTopDown.AcceptsFrom q t ↔ N.Reaches t q := by
  induction t generalizing q with
  | node f children ih =>
    constructor
    · rintro ⟨_, _, _, qs, hstep, hch⟩
      let qs' : Fin (A.rank f) → N.State := qs
      have hstep' : qs' ∈ Finset.univ.filter
          (fun r : Fin (A.rank f) → N.State => q ∈ N.delta f r) := hstep
      rw [Finset.mem_filter] at hstep'
      exact .node f children qs' q (fun i => (ih i (qs' i)).mp (hch i)) hstep'.2
    · rintro ⟨_, _, qs, _, hch, hstep⟩
      refine TopDownNFTA.AcceptsFrom.node (M := N.toTopDown) q f children qs ?_
        fun i => (ih i (qs i)).mpr (hch i)
      change qs ∈ Finset.univ.filter (fun r : Fin (A.rank f) → N.State => q ∈ N.delta f r)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ qs, hstep⟩

/-- `N.toTopDown` recognizes the same tree language as `N`. -/
@[simp] theorem NFTA.language_toTopDown {A : RankedAlphabet.{u}} (N : NFTA A) :
    N.toTopDown.language = N.language := by
  ext t
  exact ⟨fun ⟨q, hq, hr⟩ => ⟨q, hq, (N.acceptsFrom_toTopDown_iff q t).mp hr⟩,
    fun ⟨q, hq, hr⟩ => ⟨q, hq, (N.acceptsFrom_toTopDown_iff q t).mpr hr⟩⟩

/-- **Equivalence of nondeterministic top-down and bottom-up finite tree automata**
[ComonEtAl2008, Theorem 1.6.1; GecsegSteinby1997]: a tree language over a finite ranked alphabet
is regular if and only if it is recognized by some nondeterministic top-down finite tree automaton.
-/
theorem isRegular_iff_exists_topDownNFTA {A : RankedAlphabet.{u}} (L : Set (RTree A)) :
    IsRegular L ↔ ∃ M : TopDownNFTA A, M.language = L := by
  rw [isRegular_iff_exists_nfta]
  exact ⟨fun ⟨N, hN⟩ => ⟨N.toTopDown, N.language_toTopDown.trans hN⟩,
    fun ⟨M, hM⟩ => ⟨M.toNFTA, M.language_toNFTA.trans hM⟩⟩

/-! ### Deterministic Top-Down Finite Tree Automata -/

/-- A deterministic top-down finite tree automaton over a finite ranked alphabet `A`
[ComonEtAl2008, §1.6; GecsegSteinby1997]: it has a single initial root state and at most one
child-state tuple for each `(state, symbol)` pair. -/
structure TopDownDFTA (A : RankedAlphabet.{u}) : Type (max u 1) where
  /-- The finite type of automaton states. -/
  State : Type
  [fintypeState : Fintype State]
  [decEqState : DecidableEq State]
  /-- The unique initial root state. -/
  init : State
  /-- Partial deterministic top-down transition function returning either `none` (reject) or the
  unique child-state tuple `some qs` for a state `q` and symbol `f`. -/
  delta : State → (f : A.Symbol) → Option (Fin (A.rank f) → State)

attribute [instance] TopDownDFTA.fintypeState TopDownDFTA.decEqState

namespace TopDownDFTA

variable {A : RankedAlphabet.{u}}

/-- Top-down acceptance relation of a deterministic top-down tree automaton `M` starting from state
`q`. -/
@[expose] def AcceptsFrom (M : TopDownDFTA A) : M.State → RTree A → Prop
  | q, .node f children => ∃ qs, M.delta q f = some qs ∧ ∀ i, M.AcceptsFrom (qs i) (children i)

/-- Unfolding lemma for `TopDownDFTA.AcceptsFrom` on a node. -/
@[simp] theorem acceptsFrom_node (M : TopDownDFTA A) (q : M.State) (f : A.Symbol)
    (children : Fin (A.rank f) → RTree A) :
    M.AcceptsFrom q (.node f children) ↔
      ∃ qs, M.delta q f = some qs ∧ ∀ i, M.AcceptsFrom (qs i) (children i) := Iff.rfl

/-- The tree language recognized by a deterministic top-down tree automaton `M`. -/
@[expose] def language (M : TopDownDFTA A) : Set (RTree A) :=
  {t | M.AcceptsFrom M.init t}

/-- Membership in `M.language` unfolds to acceptance from `M.init`. -/
@[simp] theorem mem_language_iff (M : TopDownDFTA A) (t : RTree A) :
    t ∈ M.language ↔ M.AcceptsFrom M.init t := Iff.rfl

/-- View a deterministic top-down tree automaton as a nondeterministic one with singleton initial
set and at-most-singleton transition sets. -/
@[expose] def toTopDownNFTA (M : TopDownDFTA A) : TopDownNFTA A where
  State := M.State
  init := {M.init}
  delta q f :=
    match M.delta q f with
    | none => ∅
    | some qs => {qs}

/-- Acceptance in `M.toTopDownNFTA` coincides with acceptance in `M`. -/
@[simp] theorem acceptsFrom_toTopDownNFTA_iff (M : TopDownDFTA A) (q : M.State) (t : RTree A) :
    M.toTopDownNFTA.AcceptsFrom q t ↔ M.AcceptsFrom q t := by
  induction t generalizing q with
  | node f children ih =>
    constructor
    · rintro ⟨_, _, _, qs, hstep, hch⟩
      let qs0 : Fin (A.rank f) → M.State := qs
      have hstep' : qs0 ∈
          (match M.delta q f with | none => (∅ : Finset _) | some qs' => {qs'}) := hstep
      cases hd : M.delta q f with
      | none =>
        rw [hd] at hstep'
        exact (Finset.notMem_empty qs0 hstep').elim
      | some qs' =>
        rw [hd] at hstep'
        have hqs : qs0 = qs' := Finset.mem_singleton.mp hstep'
        subst hqs
        exact ⟨qs0, hd, fun i => (ih i (qs0 i)).mp (hch i)⟩
    · rintro ⟨qs, hd, hch⟩
      refine TopDownNFTA.AcceptsFrom.node (M := M.toTopDownNFTA) q f children qs ?_
        fun i => (ih i (qs i)).mpr (hch i)
      change qs ∈ (match M.delta q f with | none => (∅ : Finset _) | some qs' => {qs'})
      rw [hd]
      exact Finset.mem_singleton_self qs

/-- `M.toTopDownNFTA` recognizes the same tree language as `M`. -/
@[simp] theorem language_toTopDownNFTA (M : TopDownDFTA A) :
    M.toTopDownNFTA.language = M.language := by
  ext t
  constructor
  · rintro ⟨q, hq, hr⟩
    have hq' : (q : M.State) = M.init := Finset.mem_singleton.mp hq
    rw [mem_language_iff, ← hq']
    exact (M.acceptsFrom_toTopDownNFTA_iff q t).mp hr
  · intro hr
    exact ⟨M.init, Finset.mem_singleton_self M.init, (M.acceptsFrom_toTopDownNFTA_iff _ t).mpr hr⟩

/-- Every language recognized by a deterministic top-down finite tree automaton is regular. -/
theorem isRegular (M : TopDownDFTA A) : IsRegular M.language :=
  (isRegular_iff_exists_topDownNFTA M.language).mpr ⟨M.toTopDownNFTA, M.language_toTopDownNFTA⟩

/-- **Root-child mixing (path-closure) for deterministic top-down tree automata**: if two trees
sharing a root symbol `f` are both accepted by a `TopDownDFTA`, then any tree with root `f` formed
by choosing each child independently from either tree is also accepted. -/
theorem mem_language_mix (M : TopDownDFTA A) {f : A.Symbol}
    {ch₁ ch₂ : Fin (A.rank f) → RTree A}
    (h₁ : .node f ch₁ ∈ M.language) (h₂ : .node f ch₂ ∈ M.language)
    (mask : Fin (A.rank f) → Bool) :
    .node f (fun i => if mask i then ch₁ i else ch₂ i) ∈ M.language := by
  rcases h₁ with ⟨qs₁, hd₁, hc₁⟩
  rcases h₂ with ⟨qs₂, hd₂, hc₂⟩
  have hqs : qs₁ = qs₂ := Option.some.inj (hd₁.symm.trans hd₂)
  subst hqs
  refine ⟨qs₁, hd₁, fun i => ?_⟩
  dsimp only
  cases mask i
  · exact hc₂ i
  · exact hc₁ i

end TopDownDFTA

/-! ### Strict Weakness of Deterministic Top-Down Tree Automata -/

section Separation

private inductive SepSym : Type
  | f | a | b
  deriving DecidableEq

private instance : Fintype SepSym where
  elems := {.f, .a, .b}
  complete x := by cases x <;> simp

private abbrev sepAlphabet : RankedAlphabet.{0} where
  Symbol := SepSym
  rank
    | .f => 2
    | .a => 0
    | .b => 0

private abbrev sepLeafA : RTree sepAlphabet := .node (A := sepAlphabet) SepSym.a Fin.elim0

private abbrev sepLeafB : RTree sepAlphabet := .node (A := sepAlphabet) SepSym.b Fin.elim0

private abbrev sepAppF (l r : RTree sepAlphabet) : RTree sepAlphabet :=
  .node (A := sepAlphabet) SepSym.f fun i => if i.val = 0 then l else r

/-- **Strict weakness of deterministic top-down tree automata** [ComonEtAl2008, Proposition 1.6.2;
GecsegSteinby1997]: there exists a finite regular tree language (explicitly `{f(a, b), f(b, a)}`)
not recognized by any deterministic top-down finite tree automaton. -/
theorem exists_isRegular_not_topDownDFTA :
    ∃ (A : RankedAlphabet.{0}) (L : Set (RTree A)),
      IsRegular L ∧ ∀ M : TopDownDFTA A, M.language ≠ L := by
  let D : TreeAutomaton sepAlphabet :=
    { State := Fin 4
      delta
        | .a, _ => 0
        | .b, _ => 1
        | .f, qs =>
            if (qs ⟨0, by decide⟩ = 0 ∧ qs ⟨1, by decide⟩ = 1) ∨
                (qs ⟨0, by decide⟩ = 1 ∧ qs ⟨1, by decide⟩ = 0) then 2 else 3
      accept := {2} }
  refine ⟨sepAlphabet, D.language, ⟨D, rfl⟩, fun M hM => ?_⟩
  have hab : sepAppF sepLeafA sepLeafB ∈ M.language :=
    hM.symm ▸ (by decide : D.eval (sepAppF sepLeafA sepLeafB) ∈ D.accept)
  have hba : sepAppF sepLeafB sepLeafA ∈ M.language :=
    hM.symm ▸ (by decide : D.eval (sepAppF sepLeafB sepLeafA) ∈ D.accept)
  have haa := M.mem_language_mix (f := SepSym.f) hab hba (fun i => decide (i.val = 0))
  have heq :
      RTree.node (A := sepAlphabet) SepSym.f (fun i : Fin (sepAlphabet.rank SepSym.f) =>
        if decide (i.val = 0) then (if i.val = 0 then sepLeafA else sepLeafB)
        else (if i.val = 0 then sepLeafB else sepLeafA)) = sepAppF sepLeafA sepLeafA :=
    congrArg (RTree.node (A := sepAlphabet) SepSym.f) (funext fun i => by fin_cases i <;> rfl)
  exact (by decide : D.eval (sepAppF sepLeafA sepLeafA) ∉ D.accept)
    (TreeAutomaton.mem_language_iff D _ |>.mp (hM ▸ heq ▸ haa))

/-- Non-vacuity witness for `TopDownDFTA`: `{f(a, b)}` is recognized by a 3-state `TopDownDFTA`,
accepting `f(a, b)` while rejecting `f(b, a)` and `a`. -/
private example :
    ∃ M : TopDownDFTA sepAlphabet,
      sepAppF sepLeafA sepLeafB ∈ M.language ∧
      sepAppF sepLeafB sepLeafA ∉ M.language ∧
      sepLeafA ∉ M.language := by
  let M : TopDownDFTA sepAlphabet :=
    { State := Fin 3
      init := 0
      delta := fun q s =>
        match s with
        | .f => if q = 0 then some fun i => if i.val = 0 then 1 else 2 else none
        | .a => if q = 1 then some Fin.elim0 else none
        | .b => if q = 2 then some Fin.elim0 else none }
  refine ⟨M, ?_, ?_, ?_⟩
  · refine ⟨fun i => if i.val = 0 then 1 else 2, rfl, fun i => ?_⟩
    fin_cases i
    · exact ⟨Fin.elim0, rfl, fun j => Fin.elim0 j⟩
    · exact ⟨Fin.elim0, rfl, fun j => Fin.elim0 j⟩
  · rintro ⟨qs, hd, hch⟩
    have hqs : qs = fun i => if i.val = 0 then 1 else 2 := Option.some.inj hd.symm
    subst hqs
    rcases hch ⟨0, by decide⟩ with ⟨_, h0, _⟩
    simp [M] at h0
  · rintro ⟨_, h0, _⟩
    simp [M] at h0

end Separation

end Cslib.Automata.Tree
