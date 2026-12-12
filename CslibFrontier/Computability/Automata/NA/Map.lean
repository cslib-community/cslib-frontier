/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Computability.Language

/-!
# Relabelling and pulling back nondeterministic automata along a letter map

Given a letter map `f : Symbol → Symbol'` and a nondeterministic automaton `na` over `Symbol`,
`na.map f` is the automaton over `Symbol'` with the same states, start and accepting states, which
can step from `s` to `t` on `b` whenever `na` can step from `s` to `t` on some letter `a` with
`f a = b`. Both finite-word (`NA.FinAcc.map`) and ω-word (`NA.Buchi.map`) variants accept the
exact image under `f` of the automaton's language: this is the projection step of the translation
of monadic second-order logic into automata [Thomas, Section 3][Thomas1997] and letter-coding
closure of ω-regular languages [Staiger1997].

Dually, `NA.Buchi.preimage f` pulls a Büchi automaton back along a letter map `f : Symbol' → Symbol`
without changing its state space, accepting `(language na).preimage f`. Unlike `NA.FinAcc.preimage`
(which pulls back along a possibly erasing `Language.Hom`), letter-map pullback preserves
infinite-word length and requires no nonemptiness assumption on the alphabet.

## Main definitions

* `Cslib.Automata.NA.FinAcc.map`: relabel transitions of an NFA along a letter map.
* `Cslib.Automata.NA.Buchi.map`: relabel transitions of a nondeterministic Büchi automaton along a
  letter map.
* `Cslib.Automata.NA.Buchi.preimage`: pull back a nondeterministic Büchi automaton along a letter
  map.

## Main results

* `Cslib.Automata.NA.FinAcc.map_mTr`: the multistep transitions of `na.map f` are the images of
  those of `na`.
* `Cslib.Automata.NA.FinAcc.map_language_eq`: `na.map f` accepts `Language.map f (language na)`.
* `Cslib.Automata.NA.Buchi.map_language_eq`: `nba.map f` accepts `(language nba).map f`.
* `Cslib.Automata.NA.Buchi.preimage_language_eq`: `nba.preimage f` accepts
  `(language nba).preimage f`.

## References

* [L. Staiger, *ω-Languages*][Staiger1997]
* [W. Thomas, *Languages, automata, and logic*][Thomas1997]
-/

@[expose] public section

namespace Cslib.Automata.NA.FinAcc

open Acceptor

variable {State Symbol Symbol' : Type*}

/-- Relabel the transitions of an automaton along a letter map `f`: `na.map f` steps from `s` to
`t` on `b` when `na` steps from `s` to `t` on some letter `a` with `f a = b`. -/
def map (f : Symbol → Symbol') (na : FinAcc State Symbol) : FinAcc State Symbol' where
  Tr s b t := ∃ a, f a = b ∧ na.Tr s a t
  start := na.start
  accept := na.accept

@[simp]
theorem map_start (f : Symbol → Symbol') (na : FinAcc State Symbol) :
    (na.map f).start = na.start := rfl

@[simp]
theorem map_accept (f : Symbol → Symbol') (na : FinAcc State Symbol) :
    (na.map f).accept = na.accept := rfl

/-- `na.map f` has a run from `s` to `t` on `ys` iff `na` has one on some word that `f` maps
to `ys`. -/
theorem map_mTr (f : Symbol → Symbol') (na : FinAcc State Symbol) {s t : State}
    {ys : List Symbol'} :
    (na.map f).MTr s ys t ↔ ∃ xs, xs.map f = ys ∧ na.MTr s xs t := by
  induction ys generalizing s with
  | nil =>
    simp only [LTS.MTr.nil_iff, List.map_eq_nil_iff, exists_eq_left]
  | cons b ys ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨u, ⟨a, rfl, ha⟩, hu⟩
      obtain ⟨xs, rfl, hxs⟩ := ih.1 hu
      exact ⟨a :: xs, rfl, LTS.MTr.stepL ha hxs⟩
    · rintro ⟨_ | ⟨a, xs⟩, ⟨⟩, h⟩
      obtain ⟨u, hu, hrest⟩ := LTS.MTr.cons_iff.1 h
      exact ⟨u, ⟨a, rfl, hu⟩, ih.2 ⟨xs, rfl, hrest⟩⟩

/-- `na.map f` accepts the image under `f` of the language of `na`. -/
theorem map_language_eq (f : Symbol → Symbol') (na : FinAcc State Symbol) :
    language (na.map f) = Language.map f (language na) := by
  ext ys
  simp only [mem_language, Accepts, Language.map, map_mTr]
  constructor
  · rintro ⟨s, hs, t, ht, xs, rfl, hxs⟩
    exact ⟨xs, ⟨s, hs, t, ht, hxs⟩, rfl⟩
  · rintro ⟨xs, ⟨s, hs, t, ht, hxs⟩, rfl⟩
    exact ⟨s, hs, t, ht, xs, rfl, hxs⟩

end Cslib.Automata.NA.FinAcc

namespace Cslib.Automata.NA.Buchi

open ωAcceptor

variable {State Symbol Symbol' : Type*}

/-- Relabel transitions of a nondeterministic Büchi automaton along a letter map `f`: `nba.map f`
steps from `s` to `t` on `b` whenever `nba` steps from `s` to `t` on some `a` with `f a = b`. -/
def map (f : Symbol → Symbol') (nba : NA.Buchi State Symbol) : NA.Buchi State Symbol' where
  Tr s b t := ∃ a, f a = b ∧ nba.Tr s a t
  start := nba.start
  accept := nba.accept

@[simp]
theorem map_start (f : Symbol → Symbol') (nba : NA.Buchi State Symbol) :
    (nba.map f).start = nba.start := rfl

@[simp]
theorem map_accept (f : Symbol → Symbol') (nba : NA.Buchi State Symbol) :
    (nba.map f).accept = nba.accept := rfl

/-- `nba.map f` accepts the image under `f` of the ω-language accepted by `nba`. -/
theorem map_language_eq (f : Symbol → Symbol') (nba : NA.Buchi State Symbol) :
    language (nba.map f) = (language nba).map f := by
  apply ωLanguage.mem_ext
  intro ys
  simp only [ωLanguage.mem_def, ωLanguage.map_def, Set.mem_image]
  constructor
  · rintro ⟨ss, ⟨hinit, htrans⟩, hinf⟩
    have hstep : ∀ k : ℕ, ∃ a : Symbol, f a = ys k ∧ nba.Tr (ss k) a (ss (k + 1)) := htrans
    choose xs hfx htr using hstep
    refine ⟨⟨xs⟩, ⟨ss, ⟨hinit, htr⟩, hinf⟩, ?_⟩
    ext k
    exact hfx k
  · rintro ⟨xs, ⟨ss, ⟨hinit, htrans⟩, hinf⟩, rfl⟩
    exact ⟨ss, ⟨hinit, fun k => ⟨xs k, rfl, htrans k⟩⟩, hinf⟩

/-- Pull back a nondeterministic Büchi automaton along a letter map `f : Symbol' → Symbol`:
`nba.preimage f` steps on `a` whenever `nba` steps on `f a`. -/
def preimage (f : Symbol' → Symbol) (nba : NA.Buchi State Symbol) : NA.Buchi State Symbol' where
  Tr s a t := nba.Tr s (f a) t
  start := nba.start
  accept := nba.accept

@[simp]
theorem preimage_start (f : Symbol' → Symbol) (nba : NA.Buchi State Symbol) :
    (nba.preimage f).start = nba.start := rfl

@[simp]
theorem preimage_accept (f : Symbol' → Symbol) (nba : NA.Buchi State Symbol) :
    (nba.preimage f).accept = nba.accept := rfl

/-- `nba.preimage f` accepts the pullback under `f` of the ω-language accepted by `nba`. -/
theorem preimage_language_eq (f : Symbol' → Symbol) (nba : NA.Buchi State Symbol) :
    language (nba.preimage f) = (language nba).preimage f := by
  apply ωLanguage.mem_ext
  intro xs
  exact ⟨fun ⟨ss, ⟨h0, hs⟩, hi⟩ => ⟨ss, ⟨h0, hs⟩, hi⟩,
    fun ⟨ss, ⟨h0, hs⟩, hi⟩ => ⟨ss, ⟨h0, hs⟩, hi⟩⟩

end Cslib.Automata.NA.Buchi
