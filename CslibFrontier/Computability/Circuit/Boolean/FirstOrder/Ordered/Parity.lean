/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Ordered.Query
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Ordered
import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Parity
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Languages.Slice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Parity is not definable in the canonical ordered vocabulary

No sentence with the canonical numeric constants `0`, `1`, and `max`, weak order, and `BIT`
defines even cardinality of a unary input relation on all ordered structures of size at least
two. This states the parity separation directly in `FO.Ordered.Definable`.

The proof compiles a hypothetical defining sentence with `ModelChecking.Ordered.toUnbounded`,
fixes the other input relations, and obtains polynomial-size constant-depth formulas for parity.
Their circuits contradict the existing `parity_notMem_AC0` theorem. The two input lengths excluded
by the ordered-structure convention are supplied by a constant circuit and an input wire.
Numeric constants are genuine function symbols with interpretations determined by the universe
size; only original relation tables supply input bits. No uniformity theorem is used.

## Main results

* `Cslib.Circuits.Boolean.ModelChecking.Ordered.not_definable_even_card`: even cardinality of a
  unary input relation is not definable by a canonical ordered first-order sentence.

## References

* [M. Furst, J. B. Saxe, M. Sipser, *Parity, circuits, and the polynomial-time
  hierarchy*][FurstSaxeSipser1984]
* [M. Ajtai, *Σ¹₁-formulae on finite structures*][Ajtai1983]
* [N. Immerman, *Descriptive Complexity*][Immerman1999]

The result here is the canonical-structure corollary of the library's parity circuit lower bound;
it includes the genuine numeric constants excluded by the relational-only separation.
-/

public section

namespace Cslib.Circuits.Boolean.ModelChecking.Ordered

open FirstOrder FirstOrder.Language Finset
open Cslib.Logic.FO (Atom atomsOf)
open Cslib.Logic.FO.Ordered (language)

variable {L : Language} [L.IsRelational] [Finite (Σ l, L.Relations l)] {n : ℕ}

/-- **Parity is not definable in canonical ordered first-order logic.** In any finite relational
input vocabulary with a unary relation `P`, no sentence using canonical `≤`, `BIT`, `0`, `1`, and
`max` defines even cardinality of `P` on all ordered structures of size at least two. -/
theorem not_definable_even_card (P : L.Relations 1) :
    ¬ Cslib.Logic.FO.Ordered.Definable {M : Cslib.Logic.FO.Ordered.Structure L |
      Even (Nat.card {x : M // Structure.RelMap P ![x]})} := by
  classical
  rintro ⟨φ, hφ⟩
  apply parity_notMem_AC0
  refine ConstDepth.mem_iff.2
    ⟨foDepth φ + 2, fun n => (foSize φ + 2) * (n + 2) ^ foSize φ, by fun_prop, fun n => ?_⟩
  rw [_root_.Language.slice_ofSlices]
  suffices ∃ F : Circuits.Formula Unbounded.signature n,
      F.Computes Unbounded.interpretation (parity n) ∧ F.depth ≤ foDepth φ + 2 ∧
        F.size ≤ (foSize φ + 2) * (n + 2) ^ foSize φ by
    obtain ⟨F, hF, hd, hs⟩ := this
    exact ⟨F.toCircuit, hF.toCircuit, F.depth_toCircuit_le.trans hd, by simpa using hs⟩
  by_cases hn : 2 ≤ n
  · let : Fact (2 ≤ n) := ⟨hn⟩
    let N : L.Structure (Fin n) := ⟨fun f => isEmptyElim f, fun _ _ => False⟩
    have := Fintype.ofFinite (Σ l, L.Relations l)
    let e : Atom L n ≃ Fin (Fintype.card (Atom L n)) := Fintype.equivFin _
    exact exists_formula_computes_parity_of_atoms e P N (toUnbounded e φ Fin.elim0)
      (depth_toUnbounded_le e φ Fin.elim0) (size_toUnbounded_le e φ Fin.elim0)
      (leafSize_toUnbounded_le e φ Fin.elim0) fun S => by
        let : L.Structure (Fin n) := inferInstanceAs (L.Structure (Expansion P N S))
        let M : Cslib.Logic.FO.Ordered.Structure L := ⟨n, hn, ‹_›⟩
        have hcard : Nat.card {x : M // Structure.RelMap P ![x]} = #S :=
          (Nat.card_congr (Equiv.subtypeEquivRight fun x =>
            Expansion.relMap_self (P := P) (N := N) (S := S) ![x])).trans (Nat.card_eq_finsetCard S)
        refine (eval_toUnbounded_atomsOf e φ Fin.elim0).trans ?_
        rw [Subsingleton.elim (Empty.elim : Empty → Fin n) default,
          Subsingleton.elim (Fin.elim0 : Fin 0 → Fin n) default]
        exact hcard ▸ (hφ M).symm
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · refine ⟨constUnbounded false, fun _ => by simp [parity], by simp [constUnbounded], ?_⟩
      simpa [constUnbounded] using Nat.one_le_iff_ne_zero.mpr (by positivity)
    · exact ⟨.input 0, fun _ => by simp [parity, Finset.univ_unique, Fin.default_eq_zero],
        by simp, by simp⟩

end Cslib.Circuits.Boolean.ModelChecking.Ordered
