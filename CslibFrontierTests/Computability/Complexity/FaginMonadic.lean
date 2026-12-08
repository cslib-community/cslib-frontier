/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FaginMonadic
import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.CycleSwap

/-!
# Tests for Fagin (1975) Monadic `NP` separations

Concrete graph polarity witnesses, colored cycle-swap Hanf equivalence check on `C_8 → C_4 ⊕g C_4`,
and client instantiations for `CslibFrontier.Logics.SecondOrder.Monadic`,
`CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.CycleSwap`, and
`CslibFrontier.Computability.Complexity.FaginMonadic`.
-/

namespace CslibFrontierTests.FaginMonadic

open FirstOrder Language CategoryTheory SimpleGraph
open Cslib.Logic Cslib.Logic.ESO Cslib.Logic.FO.Locality Cslib.Logic.FO.Ordered Cslib.Complexity
open scoped Fin.IntCast

/-! ### Part 1: Concrete polarity witnesses for `Sentence.disconnected` and `Sentence.connected` -/

/-- `cycleGraph 4` is connected: `Sentence.connected` holds and `Sentence.disconnected` fails. -/
example :
    (letI := (cycleGraph 4).structure; Sentence.connected.Realize (Fin 4)) ∧
    ¬ (letI := (cycleGraph 4).structure; Sentence.disconnected.Realize (Fin 4)) := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  exact ⟨(Sentence.realize_connected_structure_iff _).2 hconn,
    fun h => (Sentence.realize_disconnected_structure_iff _).1 h hconn⟩

/-- On the 1-vertex graph `K₁` (`Fin 1`), `Sentence.connected` holds and
`Sentence.disconnected` fails. -/
example :
    (letI := (⊥ : SimpleGraph (Fin 1)).structure; Sentence.connected.Realize (Fin 1)) ∧
    ¬ (letI := (⊥ : SimpleGraph (Fin 1)).structure; Sentence.disconnected.Realize (Fin 1)) := by
  have hconn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  exact ⟨(Sentence.realize_connected_structure_iff _).2 hconn,
    fun h => (Sentence.realize_disconnected_structure_iff _).1 h hconn⟩

/-- `cycleGraph 3 ⊕g cycleGraph 3` is disconnected: `Sentence.disconnected` holds and
`Sentence.connected` fails. -/
example :
    (letI := (cycleGraph 3 ⊕g cycleGraph 3).structure;
      Sentence.disconnected.Realize (Fin 3 ⊕ Fin 3)) ∧
    ¬ (letI := (cycleGraph 3 ⊕g cycleGraph 3).structure;
      Sentence.connected.Realize (Fin 3 ⊕ Fin 3)) := by
  have hdisc : ¬ (cycleGraph 3 ⊕g cycleGraph 3).Connected := not_connected_sum
  exact ⟨(Sentence.realize_disconnected_structure_iff _).2 hdisc,
    fun h => hdisc ((Sentence.realize_connected_structure_iff _).1 h)⟩

/-- On the empty graph (`Fin 0`), `Sentence.disconnected` holds and `Sentence.connected` fails. -/
example :
    (letI := (⊥ : SimpleGraph (Fin 0)).structure; Sentence.disconnected.Realize (Fin 0)) ∧
    ¬ (letI := (⊥ : SimpleGraph (Fin 0)).structure; Sentence.connected.Realize (Fin 0)) := by
  have hdisc : ¬ (⊥ : SimpleGraph (Fin 0)).Connected := fun h => h.nonempty.elim Fin.elim0
  exact ⟨(Sentence.realize_disconnected_structure_iff _).2 hdisc,
    fun h => hdisc ((Sentence.realize_connected_structure_iff _).1 h)⟩

/-! ### Part 2: Concrete colored cycle-swap witness on `C_8 → C_4 ⊕g C_4` (`r = 1`) -/

/-- Alternating parity coloring on `C_8` (`c ↦ c % 2 = 0`) has identical radius-`1` windows at
`0` and `4`, yielding a concrete radius-`1` Hanf equivalence `(C_8, R) ⇆_1 (C_4 ⊕g C_4, R')`. -/
example :
    let R : Unit → Set (Fin 1 → Fin 8) := fun _ => {t | (t 0).val % 2 = 0}
    let R' : Unit → Set (Fin 1 → Fin 4 ⊕ Fin 4) :=
      fun i => {t | (fun j => finSumFinEquiv (t j)) ∈ R i}
    @HanfEquiv (Language.graph.sum (varLanguage fun _ : Unit => 1)) (Fin 8) (Fin 4 ⊕ Fin 4)
      (@sumStructure _ _ _ (cycleGraph 8).structure (varLanguage.structure R))
      (@sumStructure _ _ _ (cycleGraph 4 ⊕g cycleGraph 4).structure (varLanguage.structure R'))
      0 1 Fin.elim0 Fin.elim0 := by
  refine hanfEquiv_colored_cycleGraph (a := 4) (b := 4) (r := 1) (by decide) (by decide)
    (fun _ => rfl) (fun _ => {t | (t 0).val % 2 = 0}) ?_
  intro s hs1 hs2 _
  have hcases : s = -1 ∨ s = 0 ∨ s = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-! ### Part 3: Client instantiation of all four Fagin (1975) separations -/

example :
    ¬ MonadicGraphDefinable (fun _ G => G.Connected) ∧
    (∃ K : Set (Bundled.{0} Language.graph.Structure),
      MonadicDefinable K ∧ ¬ MonadicCoDefinable K) ∧
    (∃ K : Set (Bundled.{0} Language.graph.Structure), Definable K ∧ ¬ MonadicDefinable K) ∧
    (∃ K : Set (Bundled.{0} Language.graph.Structure),
      IsoClosed K ∧ graphVocabulary.queryLanguage K ∈ L encStructure ∧ ¬ MonadicDefinable K) :=
  ⟨not_monadicGraphDefinable_connected,
   exists_monadicDefinable_not_monadicCoDefinable_graph,
   exists_definable_not_monadicDefinable_graph,
   exists_queryLanguage_mem_L_not_monadicDefinable_graph⟩

end CslibFrontierTests.FaginMonadic
