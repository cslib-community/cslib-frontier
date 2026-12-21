/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.NA.Basic

/-!
# Trimming nondeterministic automata

Given a nondeterministic finite-word acceptor `na : NA.FinAcc State Symbol`, a state is
**accessible** (`Accessible`) if it is reachable from some initial state, and **co-accessible**
(`Coaccessible`) if some accepting state is reachable from it. The automaton is **trim**
(`IsTrim`) when every state is both accessible and co-accessible.

Restricting `na` to its accessible and co-accessible states yields the trim subautomaton
`na.trim`, which preserves multistep transitions between retained states (`mTr_trim_iff`) and
recognizes the exact same language (`language_trim`). In a trim automaton, every finite path label
occurs as a contiguous factor (infix) of some accepted word (`IsTrim.exists_mem_language_of_mTr`).

## Main definitions

* `Cslib.Automata.NA.FinAcc.Accessible`: reachability from an initial state.
* `Cslib.Automata.NA.FinAcc.Coaccessible`: reachability to an accepting state.
* `Cslib.Automata.NA.FinAcc.IsTrim`: every state is both accessible and co-accessible.
* `Cslib.Automata.NA.FinAcc.trim`: restriction of `na` to its accessible and co-accessible states.

## Main results

* `Cslib.Automata.NA.FinAcc.mTr_trim_iff`: multistep transitions of `na.trim` coincide with those
  of `na` between retained states.
* `Cslib.Automata.NA.FinAcc.isTrim_trim`: `na.trim` is trim.
* `Cslib.Automata.NA.FinAcc.language_trim`: `na.trim` accepts the same language as `na`.
* `Cslib.Automata.NA.FinAcc.IsTrim.exists_mem_language_of_mTr`: in a trim automaton, every finite
  path label is an infix of some accepted word.
-/

public section

namespace Cslib.Automata.NA.FinAcc

open Acceptor

variable {State Symbol : Type*}

/-- A state `q` of `na` is **accessible** if some initial state can reach `q`. -/
@[expose] def Accessible (na : FinAcc State Symbol) (q : State) : Prop :=
  ∃ s ∈ na.start, na.CanReach s q

/-- A state `q` of `na` is **co-accessible** if `q` can reach some accepting state. -/
@[expose] def Coaccessible (na : FinAcc State Symbol) (q : State) : Prop :=
  ∃ t ∈ na.accept, na.CanReach q t

/-- An automaton is **trim** if every state is both accessible and co-accessible. -/
@[expose] def IsTrim (na : FinAcc State Symbol) : Prop :=
  ∀ q : State, na.Accessible q ∧ na.Coaccessible q

/-- The trim subautomaton of `na`, obtained by restricting to states that are both accessible and
co-accessible. -/
def trim (na : FinAcc State Symbol) :
    FinAcc {q : State // na.Accessible q ∧ na.Coaccessible q} Symbol where
  Tr p a q := na.Tr p.val a q.val
  start := {q | q.val ∈ na.start}
  accept := {q | q.val ∈ na.accept}

@[simp]
theorem trim_tr (na : FinAcc State Symbol)
    {p q : {q : State // na.Accessible q ∧ na.Coaccessible q}} {a : Symbol} :
    na.trim.Tr p a q ↔ na.Tr p.val a q.val :=
  Iff.rfl

@[simp]
theorem trim_start (na : FinAcc State Symbol)
    {q : {q : State // na.Accessible q ∧ na.Coaccessible q}} :
    q ∈ na.trim.start ↔ q.val ∈ na.start :=
  Iff.rfl

@[simp]
theorem trim_accept (na : FinAcc State Symbol)
    {q : {q : State // na.Accessible q ∧ na.Coaccessible q}} :
    q ∈ na.trim.accept ↔ q.val ∈ na.accept :=
  Iff.rfl

/-- Every intermediate state on a multistep transition between an accessible state and a
co-accessible state is itself accessible and co-accessible, so multistep transitions of `na.trim`
coincide with those of `na` between retained states. -/
theorem mTr_trim_iff (na : FinAcc State Symbol)
    {p q : {q : State // na.Accessible q ∧ na.Coaccessible q}} {w : List Symbol} :
    na.trim.MTr p w q ↔ na.MTr p.val w q.val := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | stepL htr _ ih => exact .stepL htr ih
  · intro h
    induction w generalizing p with
    | nil =>
      obtain rfl : p = q := Subtype.ext (LTS.MTr.nil_eq _ h)
      exact .refl
    | cons a w ih =>
      obtain ⟨r, htr, hrest⟩ := LTS.MTr.cons_iff.mp h
      have hr_acc : na.Accessible r := by
        obtain ⟨s, hs, u, hsu⟩ := p.property.1
        exact ⟨s, hs, u ++ [a], hsu.stepR _ htr⟩
      have hr_coacc : na.Coaccessible r := by
        obtain ⟨t, ht, v, hvt⟩ := q.property.2
        exact ⟨t, ht, w ++ v, hrest.comp _ hvt⟩
      let r' : {q : State // na.Accessible q ∧ na.Coaccessible q} := ⟨r, hr_acc, hr_coacc⟩
      exact .stepL ((trim_tr na (p := p) (q := r')).mpr htr) (ih (p := r') hrest)

/-- `na.trim` is trim. -/
theorem isTrim_trim (na : FinAcc State Symbol) : na.trim.IsTrim := by
  intro q
  constructor
  · obtain ⟨s, hs, u, hsu⟩ := q.property.1
    have hs_acc : na.Accessible s := ⟨s, hs, LTS.CanReach.refl _ s⟩
    have hs_coacc : na.Coaccessible s := by
      obtain ⟨t, ht, v, hvt⟩ := q.property.2
      exact ⟨t, ht, u ++ v, hsu.comp _ hvt⟩
    exact ⟨⟨s, hs_acc, hs_coacc⟩, hs, u, (mTr_trim_iff na).mpr hsu⟩
  · obtain ⟨t, ht, v, hvt⟩ := q.property.2
    have ht_acc : na.Accessible t := by
      obtain ⟨s, hs, u, hsu⟩ := q.property.1
      exact ⟨s, hs, u ++ v, hsu.comp _ hvt⟩
    have ht_coacc : na.Coaccessible t := ⟨t, ht, LTS.CanReach.refl _ t⟩
    exact ⟨⟨t, ht_acc, ht_coacc⟩, ht, v, (mTr_trim_iff na).mpr hvt⟩

/-- `na.trim` recognizes the same language as `na`. -/
@[simp]
theorem language_trim (na : FinAcc State Symbol) :
    language na.trim = language na := by
  ext w
  simp only [mem_language, Accepts]
  constructor
  · rintro ⟨s, hs, t, ht, hmtr⟩
    exact ⟨s.val, hs, t.val, ht, (mTr_trim_iff na).mp hmtr⟩
  · rintro ⟨s, hs, t, ht, hmtr⟩
    have hs_acc : na.Accessible s := ⟨s, hs, LTS.CanReach.refl _ s⟩
    have hs_coacc : na.Coaccessible s := ⟨t, ht, w, hmtr⟩
    have ht_acc : na.Accessible t := ⟨s, hs, w, hmtr⟩
    have ht_coacc : na.Coaccessible t := ⟨t, ht, LTS.CanReach.refl _ t⟩
    exact ⟨⟨s, hs_acc, hs_coacc⟩, hs, ⟨t, ht_acc, ht_coacc⟩, ht, (mTr_trim_iff na).mpr hmtr⟩

/-- In a trim automaton, the label of every finite path occurs as a contiguous factor (infix)
of some accepted word. -/
theorem IsTrim.exists_mem_language_of_mTr {na : FinAcc State Symbol} (htrim : na.IsTrim)
    {p q : State} {w : List Symbol} (hmtr : na.MTr p w q) :
    ∃ v ∈ language na, w <:+: v := by
  obtain ⟨s, hs, u, hsu⟩ := (htrim p).1
  obtain ⟨t, ht, v, hqt⟩ := (htrim q).2
  exact ⟨u ++ w ++ v, ⟨s, hs, t, ht, (hsu.comp _ hmtr).comp _ hqt⟩, ⟨u, v, rfl⟩⟩

/-! ### Boundary check -/

-- An unreachable self-loop state is removed by `trim` while preserving the accepted language.
private example :
    let na : FinAcc Bool Bool := {
      Tr := fun p a q => p = q ∧ a = p
      start := {false}
      accept := {false}
    }
    ¬ na.Accessible true ∧ na.Accessible false ∧ na.Coaccessible false := by
  intro na
  refine ⟨?_, ⟨false, rfl, [], .refl⟩, ⟨false, rfl, [], .refl⟩⟩
  rintro ⟨s, hs, w, hmtr⟩
  have hs' : s = false := hs
  subst hs'
  have hEq : ∀ {p q : Bool} {u : List Bool}, na.MTr p u q → p = q := by
    intro p q u h
    induction h with
    | refl => rfl
    | stepL htr _ ih => exact htr.1.trans ih
  exact Bool.false_ne_true (hEq hmtr)

end Cslib.Automata.NA.FinAcc
