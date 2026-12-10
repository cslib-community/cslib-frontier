/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle

/-!
# Partial oracles

Oracle constructions by stages (Baker, Gill and Solovay [BakerGillSolovay1975]; Egidy, Glaßer and
Pleyer [EgidyGlasserPleyer2026]) fix the oracle on more and more words. At each stage the
oracle is *partial*: a function `List Bool → Option Bool`, defined on some words and undefined on
the others. A machine run against a partial oracle receives the answer *no* for an undefined word,
as a machine run against the language of the words answered *yes*
(`Cslib.Complexity.PartialOracle.toSet`). That answer may change when the oracle is extended, so a
run is *definite* (`Cslib.Complexity.PartialOracle.IsDefinite`) when every word it requests is in
the domain [EgidyGlasserPleyer2026, Definition 2 and the paragraph after it].

Two partial oracles *agree on a set* `S` when `Set.EqOn w w' S`; they agree on their common domain
when `Set.EqOn w w' (w.dom ∩ w'.dom)`. No separate notion is introduced for either.

## Main definitions

* `Cslib.Complexity.PartialOracle`: partial oracles `List Bool → Option Bool`.
* `Cslib.Complexity.PartialOracle.dom`, `Cslib.Complexity.PartialOracle.toSet`: the words on which
  a partial oracle is defined, and the words it answers *yes*.
* `Cslib.Complexity.PartialOracle.ofSet`: the total partial oracle of a language.
* `Cslib.Complexity.PartialOracle.Extends`: `w ⊑ w'`, extension of partial oracles.
* `Cslib.Complexity.PartialOracle.IsDefinite`: a run that requests only words in the domain.

## Main results

* `Cslib.Complexity.PartialOracle.interpret_congr_of_eqOn`: runs against two partial oracles that
  agree on the words requested against one of them have the same result and the same requests
  [EgidyGlasserPleyer2026, Observations 4 and 5].
* `Cslib.Complexity.PartialOracle.Extends.eq_of_dom_subset`: an extension with no larger domain is
  the oracle itself; so extension is antisymmetric (`Extends.antisymm`).
* `Cslib.Complexity.PartialOracle.IsDefinite.interpret_eq_of_extends`,
  `Cslib.Complexity.PartialOracle.IsDefinite.of_extends`: a definite run is unchanged under every
  extension of the oracle, and stays definite.

## References

* [T. Baker, J. Gill, R. Solovay, *Relativizations of the P =? NP Question*][BakerGillSolovay1975]
* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity

/-- A partial oracle: an oracle defined on some words (`some b`) and undefined on the others
(`none`). -/
abbrev PartialOracle : Type := List Bool → Option Bool

namespace PartialOracle

variable {Operation α : Type} {w w' w'' : PartialOracle}

/-- The words on which a partial oracle is defined. -/
@[expose] def dom (w : PartialOracle) : Set (List Bool) := {u | (w u).isSome}

/-- The words a partial oracle answers *yes*. A run against `w` is a run against this language, so
an undefined word is answered *no* [EgidyGlasserPleyer2026, the paragraph after Definition 2]. -/
@[expose] def toSet (w : PartialOracle) : Set (List Bool) := {u | w u = some true}

open Classical in
/-- The total partial oracle of a language. -/
@[expose] noncomputable def ofSet (A : Set (List Bool)) : PartialOracle :=
  fun u => some (decide (u ∈ A))

/-- `w'` extends `w` (`w ⊑ w'`): it is defined, with the same value, wherever `w` is. -/
@[expose] def Extends (w w' : PartialOracle) : Prop :=
  ∀ ⦃u b⦄, w u = some b → w' u = some b

@[simp] theorem mem_dom {u : List Bool} : u ∈ w.dom ↔ (w u).isSome := Iff.rfl

@[simp] theorem mem_toSet {u : List Bool} : u ∈ w.toSet ↔ w u = some true := Iff.rfl

@[simp] theorem toSet_ofSet (A : Set (List Bool)) : (ofSet A).toSet = A := by
  ext u
  simp [ofSet]

@[simp] theorem dom_ofSet (A : Set (List Bool)) : (ofSet A).dom = Set.univ := by
  ext u
  simp [ofSet]

theorem Extends.refl (w : PartialOracle) : Extends w w := fun _ _ h => h

theorem Extends.trans (h : Extends w w') (h' : Extends w' w'') : Extends w w'' :=
  fun _ _ hu => h' (h hu)

/-- An extension agrees with the oracle it extends on that oracle's domain. -/
theorem extends_iff_eqOn : Extends w w' ↔ Set.EqOn w' w w.dom := by
  constructor
  · intro h u hu
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hu
    rw [hb, h hb]
  · intro h u b hu
    rw [h (show (w u).isSome by simp [hu]), hu]

/-- An extension is defined wherever the oracle it extends is. -/
theorem Extends.dom_subset (h : Extends w w') : w.dom ⊆ w'.dom := fun u hu => by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hu
  simp [h hb]

/-- An extension defined only where the oracle it extends is defined is that oracle. -/
theorem Extends.eq_of_dom_subset (h : Extends w w') (hdom : w'.dom ⊆ w.dom) : w = w' := by
  funext u
  rcases hu : w u with _ | b
  · rcases hu' : w' u with _ | b
    · rfl
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hdom (by simp [hu'] : u ∈ w'.dom))
      simp [hc] at hu
  · exact (h hu).symm

theorem Extends.antisymm (h : Extends w w') (h' : Extends w' w) : w = w' :=
  h.eq_of_dom_subset h'.dom_subset

/-- A program is *definite* against a partial oracle when every word it requests against that
oracle is in the domain [EgidyGlasserPleyer2026, Definition 2 and the paragraph after it]. -/
@[expose] def IsDefinite (w : PartialOracle) (program : WordQueryComp Operation α) : Prop :=
  ∀ q ∈ OracleComp.queriesWith (languageOracle w.toSet) program, q.2 ∈ w.dom

/-- **Observations 4 and 5** [EgidyGlasserPleyer2026]: runs against two partial oracles that agree
on the words requested against one of them have the same result and the same requests. -/
theorem interpret_congr_of_eqOn (program : WordQueryComp Operation α)
    (h : ∀ q ∈ OracleComp.queriesWith (languageOracle w.toSet) program, w' q.2 = w q.2) :
    OracleComp.interpret (m := Id) (languageOracle w'.toSet) program =
        OracleComp.interpret (m := Id) (languageOracle w.toSet) program ∧
      OracleComp.queriesWith (languageOracle w'.toSet) program =
        OracleComp.queriesWith (languageOracle w.toSet) program :=
  interpret_languageOracle_congr program fun q hq => by rw [mem_toSet, mem_toSet, h q hq]

/-- **A definite run is unchanged under every extension** of the oracle: the result and the
requests are the same [EgidyGlasserPleyer2026, the paragraph after Definition 2]. -/
theorem IsDefinite.interpret_eq_of_extends {program : WordQueryComp Operation α}
    (hdef : w.IsDefinite program) (hext : Extends w w') :
    OracleComp.interpret (m := Id) (languageOracle w'.toSet) program =
        OracleComp.interpret (m := Id) (languageOracle w.toSet) program ∧
      OracleComp.queriesWith (languageOracle w'.toSet) program =
        OracleComp.queriesWith (languageOracle w.toSet) program :=
  interpret_congr_of_eqOn program fun q hq => extends_iff_eqOn.mp hext (hdef q hq)

/-- A definite run stays definite under every extension of the oracle. -/
theorem IsDefinite.of_extends {program : WordQueryComp Operation α}
    (hdef : w.IsDefinite program) (hext : Extends w w') : w'.IsDefinite program := by
  intro q hq
  rw [(hdef.interpret_eq_of_extends hext).2] at hq
  exact Option.isSome_iff_exists.mpr ⟨_, hext (Option.get_mem (hdef q hq))⟩

end PartialOracle

end Cslib.Complexity
