/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Bipartization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.UnaryHeader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Preparing the input for Odd Cycle Transversal and Edge Bipartization

The two deletion problems share a graph and a natural budget. To feed the graph to a
solver that reads the order separately, delimit the unary order inside the graph word.
Keep the row-major matrix and prefix the binary budget with a zero sign bit.

## Main results

* `Cslib.Complexity.BipartizationInstance.solverInput_logSpace` computes the solver word
  in logarithmic work space on typed inputs.
* `Cslib.Complexity.BipartizationInstance.length_solverInput` gives the exact increase in
  length, twice the number of vertices plus one bit.
-/

public section

namespace Cslib.Complexity.BipartizationInstance

open Cslib.Encoding _root_.Turing.MultiTapeTM

/-- Pair the unary order with the row-major adjacency matrix. Pair the resulting graph word
with the budget in binary sign-magnitude form, least significant magnitude bit first. -/
@[expose]
def solverInput (z : BipartizationInstance) : List Bool :=
  encProd (encProd encUnary encBits) encIntBin ((z.G.n, adjacencyMatrix z.G.adj), z.k)

-- Even at budget zero the sign bit is present.
private example (G : UGraphInstance) :
    solverInput ⟨G, 0⟩ =
      delimit (delimit (List.replicate G.n true) ++ adjacencyMatrix G.adj) ++ [false] := by
  simp only [solverInput, Cslib.Encoding.encProd_apply, encUnary_apply,
    _root_.Turing.MultiTapeTM.encBits_apply, Nat.cast_zero, encIntBin_zero]

/-- Split the unary header from the matrix and prepend the sign bit to the budget.
The work space is logarithmic in the original encoded length. -/
theorem solverInput_logSpace :
    ComputableInLogSpace solverInput encBipartizationInstance encBits := by
  have h : ComputableInLogSpace (fun z => (z.G, z.k)) encBipartizationInstance
      (encProd encUGraph encNat) := .of_eq fun _ => rfl
  have graph : ComputableInLogSpace (fun z => encUGraph z.G) encBipartizationInstance encBits :=
    h.fst'.congr fun _ => rfl
  obtain ⟨order, matrix⟩ := computableInLogSpace_splitUnary graph fun _ => rfl
  have budget : ComputableInLogSpace (fun z => (z.k : ℤ)) encBipartizationInstance encIntBin :=
    ComputableInLogSpace.append (enc₁ := encBits) (.const [false]) h.snd'
      fun z => encIntBin_natCast z.k
  exact ((order.pair matrix).pair budget).congr fun _ => rfl

/-- Delimiting the unary order adds one bit per vertex inside the graph word.
The outer delimiter doubles that cost, and the sign adds one more bit. -/
theorem length_solverInput (z : BipartizationInstance) :
    z.solverInput.length = (encBipartizationInstance z).length + 2 * z.G.n + 1 := by
  rw [encBipartizationInstance_apply, encBipartizationInstanceFields]
  simp only [solverInput, length_encProd, encUnary_apply, List.length_replicate,
    _root_.Turing.MultiTapeTM.encBits_apply, length_adjacencyMatrix, encIntBin_natCast,
    List.length_cons, Cslib.Encoding.encNat_apply, encUGraph_apply, UGraphInstance.length_encode]
  omega

end Cslib.Complexity.BipartizationInstance
