/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Basic
public import CslibFrontier.Computability.Reduction.Computable
public import CslibFrontier.Foundations.Computability.KleenePostJump
public import Mathlib.Computability.RE
import CslibFrontier.Computability.SetCircuit.Hardness.OfWitness
import CslibFrontier.Computability.SetCircuit.Hardness.Witness

/-!
# Membership with two complex multiplications and one complex addition is hard for `TT(K)`

The membership problem for circuits over sets of natural numbers with at most two complex
multiplications and one complex addition, `MC_{2,1}`, is hard for the class of sets
truth-table reducible to the halting problem, under computable many-one reductions, even when
the queried number is `0`. This is the lower bound of Theorem 3.1 of
[Anonymous][Anonymous2026SetCircuits]. As a consequence, the unrestricted membership problem
`MC(∪, ∩, ‾, +, ×)` of [McKenzie and Wagner][McKenzieWagner2007] is hard for the same class.
The halting problem and its complement both reduce to it, so it is neither computably
enumerable nor co-computably enumerable. The same holds for `MC_{2,1}`.

These are hardness results only. The matching upper bound, that `MC` itself is truth-table
reducible to the halting problem (Barth et al., MFCS 2017, Corollary 16(3)), which makes
`MC_{2,1}` and `MC` complete for `TT(K)`, is not formalized here.

The proof plugs the witness circuit of Lemma 3.5 (`Cslib.SetCircuit.Hardness.exists_witness`)
into the reduction of `Cslib.SetCircuit.exists_reduction_of_witness`.

## Main results

* `Cslib.SetCircuit.exists_reduction_MCRestricted`: every set truth-table reducible to the
  halting problem many-one reduces to `MC_{2,1}` with query `0`.
* `Cslib.SetCircuit.exists_reduction_exists_circuit`: the same for the circuits of the circuit
  framework over `sig`, through their codes.
* `Cslib.SetCircuit.manyOneReducible_halting_MC`,
  `Cslib.SetCircuit.manyOneReducible_not_halting_MC`: the halting problem and its complement
  reduce to `MC`.
* `Cslib.SetCircuit.not_rePred_MC`, `Cslib.SetCircuit.not_rePred_not_MC`: `MC` is neither
  computably enumerable nor co-computably enumerable; likewise
  `Cslib.SetCircuit.not_rePred_MCRestricted`, `Cslib.SetCircuit.not_rePred_not_MCRestricted`.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
* [P. McKenzie and K. W. Wagner, *The complexity of membership problems for circuits over sets of
  natural numbers*][McKenzieWagner2007]
-/

public section

namespace Cslib.SetCircuit

open Nat.RecursiveIn.KleenePost (halting)

/-- **Theorem 3.1** (lower bound). Every set truth-table reducible to the halting problem many-one
reduces to membership for circuits with at most two complex multiplications and one complex
addition, with the queried number always `0`. -/
theorem exists_reduction_MCRestricted {α : Type*} [Primcodable α] {A : Set α}
    (hA : Complexity.TTReducible A halting) :
    ∃ f : α → Circuit, Computable f ∧ ∀ a, a ∈ A ↔ (⟨f a, 0⟩ : Instance) ∈ MCRestricted 2 1 :=
  let ⟨B, hB, hk, hl, h, hh, hred⟩ := Hardness.exists_witness
  exists_reduction_of_witness B hB hk hl h hh hred hA

/-- **Theorem 3.1** (lower bound) for the circuits `Cslib.Circuits.Circuit sig 0 1` of the
circuit framework: every set truth-table reducible to the halting problem is the set of `a` whose
computably constructed gate list `f a` is the code of a circuit whose output contains `0` and which
has at most two complex multiplications and one complex addition. -/
theorem exists_reduction_exists_circuit {α : Type*} [Primcodable α] {A : Set α}
    (hA : Complexity.TTReducible A halting) :
    ∃ f : α → Circuit, Computable f ∧ ∀ a, a ∈ A ↔
      ∃ c : Circuits.Circuit sig 0 1, c.code = (f a).code ∧ 0 ∈ c.eval interp Fin.elim0 0 ∧
        complexCount .mul c.program ≤ 2 ∧ complexCount .add c.program ≤ 1 :=
  let ⟨f, hf, hred⟩ := exists_reduction_MCRestricted hA
  ⟨f, hf, fun a => (hred a).trans mem_MCRestricted_iff_exists_circuit⟩

/-- The halting problem many-one reduces to `MC_{2,1}`. -/
theorem manyOneReducible_halting_MCRestricted :
    ManyOneReducible (· ∈ halting) (· ∈ MCRestricted 2 1) :=
  let ⟨B, hB, hk, hl, h, hh, hred⟩ := Hardness.exists_witness
  manyOneReducible_halting_MCRestricted_of_witness B hB hk hl h hh hred

/-- The complement of the halting problem many-one reduces to `MC_{2,1}`. -/
theorem manyOneReducible_not_halting_MCRestricted :
    ManyOneReducible (· ∉ halting) (· ∈ MCRestricted 2 1) :=
  let ⟨B, hB, hk, hl, h, hh, hred⟩ := Hardness.exists_witness
  manyOneReducible_not_halting_MCRestricted_of_witness B hB hk hl h hh hred

/-- `MC_{2,1}` is not computably enumerable. -/
theorem not_rePred_MCRestricted : ¬REPred (· ∈ MCRestricted 2 1) :=
  let ⟨B, hB, hk, hl, h, hh, hred⟩ := Hardness.exists_witness
  not_rePred_MCRestricted_of_witness B hB hk hl h hh hred

/-- The complement of `MC_{2,1}` is not computably enumerable. -/
theorem not_rePred_not_MCRestricted : ¬REPred (· ∉ MCRestricted 2 1) :=
  let ⟨B, hB, hk, hl, h, hh, hred⟩ := Hardness.exists_witness
  not_rePred_not_MCRestricted_of_witness B hB hk hl h hh hred

/-- The halting problem many-one reduces to the membership problem `MC(∪, ∩, ‾, +, ×)`. -/
theorem manyOneReducible_halting_MC : ManyOneReducible (· ∈ halting) (· ∈ MC) :=
  let ⟨B, hB, _, _, h, hh, hred⟩ := Hardness.exists_witness
  manyOneReducible_halting_MC_of_witness B hB h hh hred

/-- The complement of the halting problem many-one reduces to `MC(∪, ∩, ‾, +, ×)`. -/
theorem manyOneReducible_not_halting_MC : ManyOneReducible (· ∉ halting) (· ∈ MC) :=
  let ⟨B, hB, _, _, h, hh, hred⟩ := Hardness.exists_witness
  manyOneReducible_not_halting_MC_of_witness B hB h hh hred

/-- The membership problem `MC(∪, ∩, ‾, +, ×)` is not computably enumerable. -/
theorem not_rePred_MC : ¬REPred (· ∈ MC) :=
  let ⟨B, hB, _, _, h, hh, hred⟩ := Hardness.exists_witness
  not_rePred_MC_of_witness B hB h hh hred

/-- The complement of the membership problem `MC(∪, ∩, ‾, +, ×)` is not computably enumerable. -/
theorem not_rePred_not_MC : ¬REPred (· ∉ MC) :=
  let ⟨B, hB, _, _, h, hh, hred⟩ := Hardness.exists_witness
  not_rePred_not_MC_of_witness B hB h hh hred

end Cslib.SetCircuit
