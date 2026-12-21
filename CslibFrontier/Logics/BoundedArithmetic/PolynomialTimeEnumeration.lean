/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

/-!
# Polynomial-time reindexing of sequences of binary words

Following [Sazonov, §2.2][Sazonov1980], both the position in a sequence and its
translation to another sequence are given in unary. The position codes a machine, a unary input
and a time allowance. Pairing is polynomial on unary inputs, and every fixed machine description
costs a constant. Repetitions are allowed throughout. We use only the unary reindexing
property (2.2.2) on p. 566. Sazonov also considers families with a separate word parameter.

## Main definitions

* `IsUnaryOptimalSequence` requires a polynomial-time sequence and polynomial-time reindexing
  of every polynomial-time sequence, with the index itself output in unary.
* `enumeration` uses the clocked multi-tape universal evaluator.

## Main results

* `isUnaryOptimalSequence_enumeration` proves optimality with no machine or clock hypothesis.

## References

* [V. Yu. Sazonov, *A logical approach to the problem “P = NP?”*][Sazonov1980]
-/

public section

namespace Cslib.Logic.BoundedArithmetic

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open Cslib.Encoding (delimit undelimit undelimit_delimit_append)
open Cslib.Kolmogorov.DescriptionMethod

/-- A polynomial-time sequence through which every polynomial-time sequence factors via a
polynomial-time map of unary indices, as in (2.2.2) of [Sazonov1980, p. 566]. -/
structure IsUnaryOptimalSequence (ξ : ℕ → List Bool) : Prop where
  /-- The word at a given unary position can be computed in polynomial time. -/
  computable : ComputableInPolyTime ξ encUnary encBits
  /-- Every polynomial-time sequence admits a polynomial-time choice of positions. -/
  reindex : ∀ {g : ℕ → List Bool}, ComputableInPolyTime g encUnary encBits →
    ∃ q, ComputableInPolyTime q encUnary encUnary ∧ ∀ n, ξ (q n) = g n

/-- Decode a triple of program, unary input and step limit. An extra outer frame protects
trailing zeros in the machine header when it is stored as the bits of a natural number. -/
def enumeration (i : ℕ) : List Bool :=
  let p := i.unpair
  let nt := p.2.unpair
  (universalTMRunFor (undelimit p.1.bits ++ encUnary nt.1) nt.2).getD []

private theorem enumeration_polyTime : ComputableInPolyTime enumeration encUnary encBits := by
  open ComputableInPolyTime in
    have ha := (fst encUnary encUnary).comp unary_unpair
    have hnt := unary_unpair.comp ((snd encUnary encUnary).comp unary_unpair)
    have hh := ComputableInPolyTime.undelimit.comp (natBits.comp (unary_to_binary.comp ha))
    have hn := (fst encUnary encUnary).comp hnt
    have hw : ComputableInPolyTime (fun i : ℕ => encUnary i.unpair.2.unpair.1)
        encUnary encBits := (of_eq (f := ⇑encUnary) fun _ => rfl).comp hn
    exact (computableInPolyTime_universalTMRunFor.comp
      ((hh.bitsAppend hw).prod ((snd encUnary encUnary).comp hnt))).optionGetDWithInput (const [])

/-- The clocked universal evaluator enumerates all polynomial-time unary computations with
polynomial-time reindexing. The clock in the index bounds steps of the described machine. -/
theorem isUnaryOptimalSequence_enumeration : IsUnaryOptimalSequence enumeration := by
  refine ⟨enumeration_polyTime, ?_⟩
  intro g hg
  obtain ⟨t, s, ht, _, k, State, hfin, tm, htm⟩ := hg
  obtain ⟨p, hp⟩ := ht.exists_polynomial_le
  let := Fintype.ofFinite State
  let eS := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let header := delimit (eDesc (desc eS eBit tm))
  let code := ofBits (delimit header ++ [true])
  refine ⟨fun n => Nat.pair code (Nat.pair n (p.eval n)), ?_, fun n => ?_⟩
  · open ComputableInPolyTime in
      exact unary_pair.comp ((const code).prod (unary_pair.comp (id'.prod (unary_eval p))))
  · have htime : t (encUnary n).length ≤ p.eval n := by simpa using (hp n).2
    have hrun : tm.runFor (encUnary n) (p.eval n) = some (g n) :=
      mem_ofMultiTapeTM_runFor_iff.mpr ⟨(htm n).2.1.mono htime, (htm n).1⟩
    simp only [enumeration, code, Nat.unpair_pair, bits_ofBits_append_true,
      undelimit_delimit_append, header, universalTMRunFor_delimit_eDesc_append, hrun,
      Option.getD_some]

end Cslib.Logic.BoundedArithmetic
