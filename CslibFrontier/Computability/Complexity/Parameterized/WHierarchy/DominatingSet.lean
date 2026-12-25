/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.DominatingSet.Graph
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.DominatingSet.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# `DominatingSet` is `W[2]`-complete

The graph construction of `Cslib.Complexity.WCS.toDominatingSet` is polynomial-time for every fixed
depth `d` (`WCS.computableInPolyTime_toDominatingSet`), and the number of vertices to choose is at
most `(k + 1) ^ 2 ^ (d + 1) + 1` (`WCS.ToClique.size_le`). With its correctness
(`WCS.toDominatingSet_mem_iff`) it is an fpt-reduction from `WCS 2 d` to `DominatingSet`
(`WCS.fptReducible_DominatingSet`), so `DominatingSet`, parameterized by the number of vertices to
choose, is `W[2]`-hard (`DominatingSet_wHard`). With its membership in `W[2]`
(`DominatingSet_mem_W`) it is `W[2]`-complete, and `W[2]` collapses to `FPT` exactly when
`DominatingSet` is in `FPT` (`W_two_eq_FPT_iff`) [Cygan et al., Chapter 13][CyganEtAl2015]
[DowneyFellows1999]. The locators have not been checked against the books.

As for `Clique`, the reduction is polynomial-time for each fixed `d`, not uniformly in `d`.

## Main results

* `Cslib.Complexity.WCS.computableInPolyTime_toDominatingSet`: the construction is polynomial-time.
* `Cslib.Complexity.WCS.fptReducible_DominatingSet`: `WCS 2 d` fpt-reduces to `DominatingSet`.
* `Cslib.Complexity.DominatingSet_wHard`: `DominatingSet` is `W[2]`-hard.
* `Cslib.Complexity.W_two_eq_FPT_iff`: `W[2] = FPT` exactly when `DominatingSet` is in `FPT`.

## References

* [M. Cygan et al., *Parameterized Algorithms*, Chapter 13][CyganEtAl2015]
* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Circuits.Boolean.Unbounded Turing.MultiTapeTM WCS.ToClique
  WCS.ToDominatingSet
open WeftOne (encClaimList)

namespace WCS.ToDominatingSet

/-- The encoding of constraints. -/
private abbrev encConstraint : Constraint ↪ List Bool :=
  encSum (encSilentOption (encList encUnary))
    (encSum (encProd encClaimList encClaimList) (encProd encBracket (encList encUnary)))

variable {γ : Type} {encIn : γ ↪ List Bool} {nf kf : γ → ℕ}
  {gf : γ → List (Unbounded.Op × List ℕ)}

attribute [local fun_prop] computableInPolyTime_consistent computableInPolyTime_refutes

/-- Whether a candidate meets a constraint is decided in polynomial time. -/
private theorem computableInPolyTime_meets (hn : ComputableInPolyTime nf encIn encUnary)
    (hk : ComputableInPolyTime kf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp))) :
    ComputableInPolyTime (fun p : γ × (Constraint × Vertex) =>
      meets (nf p.1) (kf p.1) (gf p.1) p.2.1 p.2.2)
      (encProd encIn (encProd encConstraint encVertex)) encBool := by
  open scoped Vertex in
  unfold meets
  refine .sumElimWithInput (by fun_prop) ?_ (.sumElimWithInput (by fun_prop) ?_ ?_) <;>
    simp only [label, bne, Bool.beq_eq_decide_eq] <;> polytime

/-- The lists of brackets and of indices are polynomial-time, for a fixed depth. -/
private theorem computableInPolyTime_brackets (d : ℕ)
    (hn : ComputableInPolyTime nf encIn encUnary) (hk : ComputableInPolyTime kf encIn encUnary) :
    ComputableInPolyTime (fun a => brackets d (nf a) (kf a)) encIn (encList encBracket) ∧
      ComputableInPolyTime (fun a => indexLists d (kf a)) encIn (encList (encList encUnary)) :=
  ⟨.listsUpTo (encA := encProd encUnary encUnary) (by fun_prop [pairs]) _,
    .listsUpTo (encA := encUnary) (by fun_prop) _⟩

/-- **Building the graph is polynomial-time**, for a fixed depth. -/
private theorem computableInPolyTime_graph (d : ℕ) {of : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary) (hk : ComputableInPolyTime kf encIn encNat)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate encOp)))
    (ho : ComputableInPolyTime of encIn encNat) :
    ComputableInPolyTime (fun a => graph d (nf a) (gf a) (of a) (kf a)) encIn encGraph := by
  open scoped Vertex in
  have hkk : ComputableInPolyTime (fun a => min (nf a + 1) (kf a)) encIn encUnary := by fun_prop
  obtain ⟨hB, hI⟩ := computableInPolyTime_brackets d hn hkk
  have hC := computableInPolyTime_outerCerts d hn hg ho
  have hR := computableInPolyTime_refuters d (cf := fun p : γ × List (ℕ × Bool) => p.2)
    (encIn := encProd encIn encClaimList) (hn.comp (.fst _ _)) (hg.comp (.fst _ _)) (.snd _ _)
  have hcand : ComputableInPolyTime (fun a => candidates d (nf a) (min (nf a + 1) (kf a)) (gf a)
      (of a)) encIn (encList encVertex) := by
    polytime [candidates]
  have hcons : ComputableInPolyTime (fun a => constraints d (nf a) (min (nf a + 1) (kf a)) (gf a)
      (of a)) encIn (encList encConstraint) := by
    polytime [constraints, labels]
  exact DominatingSet.computableInPolyTime_selectionGraph
    (meets := fun a => meets (nf a) (min (nf a + 1) (kf a)) (gf a)) hcand hcons
    (computableInPolyTime_meets (kf := fun a => min (nf a + 1) (kf a)) hn hkk hg)

end WCS.ToDominatingSet

attribute [local fun_prop] WeftCircuit.computableInPolyTime_numInputs
  WeftCircuit.computableInPolyTime_gates WeftCircuit.computableInPolyTime_output

/-- **The graph construction is polynomial-time** for every fixed depth `d`. -/
theorem WCS.computableInPolyTime_toDominatingSet (d : ℕ) :
    ComputableInPolyTime (toDominatingSet (d := d)) (encWCS 2 d) encDominatingSet := by
  have _ := ComputableInPolyTime.listsUpTo (encA := encUnary)
    (l := fun x : WCSInstance 2 d => List.range (min (x.circuit.toCircuit.1 + 1) x.weight))
    (by fun_prop) (2 ^ (d + 1))
  exact encDominatingSet_mk_polyTime
    (computableInPolyTime_graph d (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (by fun_prop [size, indexLists])

/-- **Weighted satisfiability of circuits of weft at most `2` and depth at most `d` fpt-reduces to
`DominatingSet`**, by a polynomial-time reduction that bounds the number of vertices to choose by
`(k + 1) ^ 2 ^ (d + 1) + 1`. -/
theorem WCS.fptReducible_DominatingSet (d : ℕ) :
    FPTReducible (encWCS 2 d) encDominatingSet WCSInstance.weight (·.bound)
      (WCS 2 d) DominatingSet :=
  FPTReducible.of_computableInPolyTime (computableInPolyTime_toDominatingSet d)
    (h := fun k => (k + 1) ^ 2 ^ (d + 1) + 1) (fun _ => size_le d _ _)
    fun x => (toDominatingSet_mem_iff x).symm

/-- **`DominatingSet` is `W[2]`-hard** [Cygan et al., Chapter 13][CyganEtAl2015]
[DowneyFellows1999]. -/
theorem DominatingSet_wHard : WHard 2 encDominatingSet (·.bound) DominatingSet :=
  wHard_iff.2 WCS.fptReducible_DominatingSet

/-- **`W[2] = FPT` exactly when `DominatingSet` is in `FPT`**, for every problem type, encoding and
parameter. -/
theorem W_two_eq_FPT_iff :
    (∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (κ : α → ℕ), W 2 enc κ = FPT enc κ) ↔
      DominatingSet ∈ FPT encDominatingSet (·.bound) :=
  ⟨fun h => h _ _ ▸ DominatingSet_mem_W,
    fun h _ _ _ => Set.Subset.antisymm (DominatingSet_wHard.subset_FPT h) (FPT_subset_W 2)⟩

end Cslib.Complexity
