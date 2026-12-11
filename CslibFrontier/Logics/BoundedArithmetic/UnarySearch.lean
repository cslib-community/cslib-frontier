/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic search through a polynomial-time sequence

For a polynomial-time binary word relation `W` and a polynomial-time sequence `ξ`, a single
machine on `x` tests `ξ 0`, `ξ 1`, … until it finds a witness. The bound depends on the position
of any witness. The position is used only in the analysis, never supplied to the machine.

## Main results

* `exists_unary_search_program` gives a code for this multi-tape machine with an explicit
  polynomial bound on its time in the input length and the unary index of any witness.
-/

public section

namespace Cslib.Logic.BoundedArithmetic

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open Cslib.Encoding (delimit)
open Cslib.Kolmogorov.DescriptionMethod Cslib.Complexity

/-- One deterministic machine, with input `x` alone, returns a valid witness within the
stated number of machine steps whenever `ξ i` is a witness. No behavior is required on
instances without witnesses. -/
theorem exists_unary_search_program {ξ : ℕ → List Bool}
    (hξ : ComputableInPolyTime ξ encUnary encBits) {W : Set (List Bool × List Bool)}
    (hW : W ∈ P (encProd encBits encBits)) :
    ∃ (e : List Bool) (c d : ℕ), ∀ x i, (x, ξ i) ∈ W →
      ∃ w, universalTMRunFor (delimit e ++ x)
        (c * (i + x.length + 1) ^ d) = some w ∧ (x, w) ∈ W := by
  obtain ⟨V, hV, hmem⟩ := hW
  let stage (x : List Bool) (i : ℕ) := if V (x, ξ i) then some (ξ i) else none
  have hstage : ComputableInPolyTime (fun p : List Bool × ℕ => stage p.1 p.2)
      (encProd encBits encUnary) (encSilentOption encBits) := by polytime [stage]
  obtain ⟨k, S, hfin, tm, c, d, hfirst, _⟩ := exists_unboundedSearch (f := stage) hstage
  let := Fintype.ofFinite S
  let eS := (Fintype.equivFin S).toEmbedding.trans Fin.valEmbedding
  refine ⟨eDesc (desc eS eBit tm), c, d, fun x i hi => ?_⟩
  have hex : ∃ j, V (x, ξ j) = true := ⟨i, (hmem _).mp hi⟩
  let j := Nat.find hex
  have hj : V (x, ξ j) = true := Nat.find_spec hex
  have hji : j ≤ i := Nat.find_min' hex ((hmem _).mp hi)
  have hr := hfirst x j (ξ j) (fun m hm => by simp [stage, Nat.find_min hex hm])
    (by simp [stage, hj])
  have hle : c * (j + x.length + 1) ^ d ≤ c * (i + x.length + 1) ^ d := by gcongr
  refine ⟨ξ j, ?_, (hmem _).mpr hj⟩
  rw [universalTMRunFor_delimit_eDesc_append]
  exact mem_ofMultiTapeTM_runFor_iff.mpr ⟨hr.2.1.mono hle, hr.1⟩

end Cslib.Logic.BoundedArithmetic
