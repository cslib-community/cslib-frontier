/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Transducers.Rational
import Mathlib.Data.Fintype.Option

/-!
# Finite transducers with word labels and their standard form

Yu's finite transducer `T = (Q, Σ, Δ, σ, s, F)` [Yu1997, §2.4, p. 66] has finitely many moves
`(p, u, v, q)`, each reading an input word `u ∈ Σ*` and writing an output word `v ∈ Δ*`. It is in
standard form when every move reads at most one letter and writes at most one letter
[Yu1997, §2.4, p. 69]; `Cslib.Automata.RationalTransducer` is a finite transducer in standard form.

Every finite transducer is equivalent to one in standard form [Yu1997, §2.4, Theorem 2.17]. Yu
splits each move into a chain of single-letter moves through new states. Here the equivalence
follows from Nivat's characterization of rational relations
(`RationalTransducer.exists_translates_iff_iff`): a word over the alphabet of moves of `T`
describes a run when consecutive moves fit together, these words form a regular language, and the
input and output words of a run are their images under the morphisms reading off the input and
output labels.

## Main definitions

* `Cslib.Automata.WordTransducer`: a finite transducer whose moves carry input and output words.
* `Cslib.Automata.WordTransducer.Run`, `Translates`: its runs and the relation it defines.

## Main results

* `Cslib.Automata.WordTransducer.exists_rationalTransducer`: every finite transducer over finite
  alphabets is equivalent to a rational transducer, that is, to a finite transducer in standard
  form.

## Implementation notes

The equivalence is stated for alphabets in `Type`, since the alphabet of moves of `T` is used as
the intermediate alphabet of Nivat's characterization, which lives in `Type`.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Chapter 2,
  pp. 41–110][Yu1997]
-/

public section

namespace Cslib.Automata

/-- A move `(p, u, v, q)` of a finite transducer from state `p` to state `q` reading the input
word `u` and writing the output word `v`. -/
structure WordTransducer.Move (State α β : Type*) where
  /-- The source state. -/
  src : State
  /-- The input word read. -/
  input : List α
  /-- The output word written. -/
  output : List β
  /-- The target state. -/
  dst : State

/-- A finite transducer `(Q, Σ, Δ, σ, s, F)` [Yu1997, §2.4, p. 66]: finitely many moves
`(p, u, v, q)` from state `p` to state `q` reading the input word `u` and writing the output
word `v`. -/
structure WordTransducer (α β : Type*) where
  /-- The states. -/
  State : Type
  /-- The set of states is finite. -/
  finiteState : Finite State
  /-- The moves `(p, u, v, q)`. -/
  moves : Set (WordTransducer.Move State α β)
  /-- There are finitely many moves. -/
  moves_finite : moves.Finite
  /-- The starting state. -/
  start : State
  /-- The final states. -/
  accept : Set State

namespace WordTransducer

variable {α β : Type} (T : WordTransducer α β)

attribute [instance] finiteState

/-- `T.Run p u v q`: a sequence of moves leads from `p` to `q` reading `u` and writing `v`. -/
inductive Run : T.State → List α → List β → T.State → Prop
  | refl (q : T.State) : Run q [] [] q
  | cons {p q r : T.State} {u u' : List α} {v v' : List β} :
      ⟨p, u, v, q⟩ ∈ T.moves → Run q u' v' r → Run p (u ++ u') (v ++ v') r

/-- `T.Translates u v`: `v` is an output of `T` for the input `u` [Yu1997, §2.4, p. 67]. -/
def Translates (u : List α) (v : List β) : Prop :=
  ∃ f ∈ T.accept, T.Run T.start u v f

open Classical in
/-- The DFA over the moves of `T` accepting the sequences of moves that form a run from the
starting state to a final state; the state `none` is a dead state. -/
private noncomputable def runDFA : DFA T.moves (Option T.State) where
  step
    | some p, e => if e.val.src = p then some e.val.dst else none
    | none, _ => none
  start := some T.start
  accept := some '' T.accept

/-- The input word of a sequence of moves. -/
private def inputHom : Language.Hom T.moves α := Language.Hom.lift fun e => e.val.input

/-- The output word of a sequence of moves. -/
private def outputHom : Language.Hom T.moves β := Language.Hom.lift fun e => e.val.output

private theorem inputHom_cons (e : T.moves) (w : List T.moves) :
    T.inputHom (e :: w) = e.val.input ++ T.inputHom w := by
  simp [inputHom, Language.Hom.lift_eq_flatMap]

private theorem outputHom_cons (e : T.moves) (w : List T.moves) :
    T.outputHom (e :: w) = e.val.output ++ T.outputHom w := by
  simp [outputHom, Language.Hom.lift_eq_flatMap]

private theorem evalFrom_none (w : List T.moves) : T.runDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons e w ih => exact ih

private theorem run_of_evalFrom {w : List T.moves} {p q : T.State}
    (h : T.runDFA.evalFrom (some p) w = some q) : T.Run p (T.inputHom w) (T.outputHom w) q := by
  induction w generalizing p with
  | nil =>
    cases h
    exact .refl _
  | cons e w ih =>
    rw [T.inputHom_cons, T.outputHom_cons]
    change T.runDFA.evalFrom (T.runDFA.step (some p) e) w = some q at h
    by_cases he : e.val.src = p
    · rw [show T.runDFA.step (some p) e = some e.val.dst by simp [runDFA, he]] at h
      obtain ⟨⟨p', u, v, q'⟩, hmem⟩ := e
      dsimp only at he h ⊢
      subst he
      exact .cons hmem (ih h)
    · rw [show T.runDFA.step (some p) e = none by simp [runDFA, he], T.evalFrom_none] at h
      cases h

private theorem exists_evalFrom_of_run {p q : T.State} {u : List α} {v : List β}
    (h : T.Run p u v q) :
    ∃ w, T.runDFA.evalFrom (some p) w = some q ∧ T.inputHom w = u ∧ T.outputHom w = v := by
  induction h with
  | refl q => exact ⟨[], rfl, rfl, rfl⟩
  | @cons p q r u u' v v' hmem _ ih =>
    obtain ⟨w, hw, hu, hv⟩ := ih
    refine ⟨⟨⟨p, u, v, q⟩, hmem⟩ :: w, ?_, by rw [T.inputHom_cons, hu],
      by rw [T.outputHom_cons, hv]⟩
    change T.runDFA.evalFrom (T.runDFA.step (some p) _) w = some r
    simpa [runDFA] using hw

/-- **Standard form for finite transducers** [Yu1997, §2.4, Theorem 2.17]: every finite
transducer over finite alphabets is equivalent to a rational transducer, whose moves read at most
one letter and write at most one letter. -/
theorem exists_rationalTransducer [Finite α] [Finite β] :
    ∃ T' : RationalTransducer α β, ∀ u v, Transducer.Translates T' u v ↔ T.Translates u v := by
  refine (RationalTransducer.exists_translates_iff_iff T.Translates).mpr
    ⟨T.moves, T.moves_finite.to_subtype, T.inputHom, T.outputHom, T.runDFA.accepts,
      ⟨_, Fintype.ofFinite _, _, rfl⟩, fun u v => ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf, hrun⟩
    obtain ⟨w, hw, hu, hv⟩ := T.exists_evalFrom_of_run hrun
    exact ⟨w, (DFA.mem_accepts _).mpr (by rw [DFA.eval]; exact hw ▸ ⟨f, hf, rfl⟩), hu, hv⟩
  · rintro ⟨w, hw, rfl, rfl⟩
    rw [DFA.mem_accepts] at hw
    obtain ⟨f, hf, hfw⟩ := hw
    exact ⟨f, hf, T.run_of_evalFrom hfw.symm⟩

end WordTransducer

end Cslib.Automata
