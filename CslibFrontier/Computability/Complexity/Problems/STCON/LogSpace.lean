/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.STCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.UnaryHeader

/-!
# Extracting `STCONInstance` fields in logarithmic space

Peeling the three `1^m 0` unary headers of `Cslib.Complexity.encSTCON` via
`Turing.MultiTapeTM.computableInLogSpace_splitUnary` extracts the vertex count `n`, source `s.val`,
target `t.val` (all in unary), and row-major adjacency matrix `matrix` (as a raw bit word) of any
logspace-computed `STCONInstance`. All four projections are registered with `fun_prop` in
composition form so `fun_prop` and `logspace` discharge field access without counter-program
machinery.

## Main results

* `Cslib.Complexity.STCONInstance.computableInLogSpace_n_unary`: extracting `n` in unary.
* `Cslib.Complexity.STCONInstance.computableInLogSpace_s_val_unary`: extracting `s.val` in unary.
* `Cslib.Complexity.STCONInstance.computableInLogSpace_t_val_unary`: extracting `t.val` in unary.
* `Cslib.Complexity.STCONInstance.computableInLogSpace_matrix`: extracting `matrix` as raw bits.
-/

public section

namespace Cslib.Complexity.STCONInstance

open _root_.Turing.MultiTapeTM

private theorem fields_logSpace :
    ComputableInLogSpace STCONInstance.n encSTCON encUnary ∧
    ComputableInLogSpace (fun I : STCONInstance => I.s.val) encSTCON encUnary ∧
    ComputableInLogSpace (fun I : STCONInstance => I.t.val) encSTCON encUnary ∧
    ComputableInLogSpace STCONInstance.matrix encSTCON encBits := by
  have hraw : ComputableInLogSpace STCONInstance.encode encSTCON encBits := .of_eq fun _ => rfl
  obtain ⟨hn, hrem₁⟩ := computableInLogSpace_splitUnary hraw fun _ => rfl
  obtain ⟨hs, hrem₂⟩ := computableInLogSpace_splitUnary hrem₁ fun _ => rfl
  obtain ⟨ht, hmat⟩ := computableInLogSpace_splitUnary hrem₂ fun _ => rfl
  exact ⟨hn, hs, ht, hmat⟩

/-- **Extracting the vertex count of a computed `STCON` instance in unary**, in logarithmic
space. -/
@[fun_prop]
theorem computableInLogSpace_n_unary {α : Type} {encIn : α ↪ List Bool}
    {f : α → STCONInstance} (hf : ComputableInLogSpace f encIn encSTCON) :
    ComputableInLogSpace (fun a => (f a).n) encIn encUnary :=
  fields_logSpace.1.comp' hf

/-- **Extracting the source vertex of a computed `STCON` instance in unary**, in logarithmic
space. -/
@[fun_prop]
theorem computableInLogSpace_s_val_unary {α : Type} {encIn : α ↪ List Bool}
    {f : α → STCONInstance} (hf : ComputableInLogSpace f encIn encSTCON) :
    ComputableInLogSpace (fun a => (f a).s.val) encIn encUnary :=
  fields_logSpace.2.1.comp' hf

/-- **Extracting the target vertex of a computed `STCON` instance in unary**, in logarithmic
space. -/
@[fun_prop]
theorem computableInLogSpace_t_val_unary {α : Type} {encIn : α ↪ List Bool}
    {f : α → STCONInstance} (hf : ComputableInLogSpace f encIn encSTCON) :
    ComputableInLogSpace (fun a => (f a).t.val) encIn encUnary :=
  fields_logSpace.2.2.1.comp' hf

/-- **Extracting the row-major adjacency matrix of a computed `STCON` instance**, in logarithmic
space. -/
@[fun_prop]
theorem computableInLogSpace_matrix {α : Type} {encIn : α ↪ List Bool}
    {f : α → STCONInstance} (hf : ComputableInLogSpace f encIn encSTCON) :
    ComputableInLogSpace (fun a => (f a).matrix) encIn encBits :=
  fields_logSpace.2.2.2.comp' hf

end Cslib.Complexity.STCONInstance
