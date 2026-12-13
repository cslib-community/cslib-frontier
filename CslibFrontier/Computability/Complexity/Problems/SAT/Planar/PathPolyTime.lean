/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PathData
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Geometry.Orthogonal.Subdivision
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime


/-!
# Native computation of canonical path data

Input natural labels and coordinates use binary encodings; syntactic positions and the
subdivision budget use unary counters. These certificates compute only the shared paths,
crossing cells, and occurrence lookup, with no geometric validity assumption.

## Main results

* `Cslib.Complexity.SAT.PlanarCompile.computableInPolyTime_budget`.
* `Cslib.Complexity.SAT.PlanarCompile.computableInPolyTime_paths`.
* `Cslib.Complexity.SAT.PlanarCompile.computableInPolyTime_crossingSites`.
* `Cslib.Complexity.SAT.PlanarCompile.computableInPolyTime_occurrencePath`.

## References

These are the shared canonical incidence-path constructions and certificates.
-/

public section

namespace Cslib.Complexity.SAT.PlanarCompile

open Cslib.Logic.PL Cslib.Logic.PL.CNF Orthogonal
open Turing.MultiTapeTM

private theorem computable_finVal :
    ComputableInPolyTime (fun s : Fin 3 => s.val) (encFinEnum (Fin 3)) encUnary :=
  ComputableInPolyTime.of_finite _

attribute [local fun_prop] computable_finVal

private theorem computable_incidencePort :
    ComputableInPolyTime (fun p : Graph × ℕ => p.1.incidencePort p.2)
      (encProd encGraph encUnary) (encFinEnum (Fin 3)) := by
  let unary3 : Fin 3 ↪ List Bool :=
    ⟨fun index => encUnary index.val, fun _ _ h => Fin.val_injective (encUnary.injective h)⟩
  have hmod : ComputableInPolyTime (fun index : ℕ =>
      (⟨index % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) encUnary (encFinEnum (Fin 3)) :=
    (ComputableInPolyTime.of_finite (encIn := unary3) (encOut := encFinEnum (Fin 3)) id).comp
      ((show ComputableInPolyTime (fun n => n % 3) encUnary encUnary by polytime).of_enc_eq
        fun _ => rfl)
  exact hmod.comp (by polytime [Graph.incidenceVertices])

attribute [local fun_prop] computable_incidencePort

private theorem computable_canonicalPorts :
    ComputableInPolyTime Graph.canonicalPorts encGraph
      (encList (encProd (encFinEnum (Fin 3)) (encFinEnum (Fin 3)))) := by
  polytime [Graph.canonicalPorts]

attribute [local fun_prop] computable_canonicalPorts

/-- `Layout.center` is computable in polynomial time from a unary index. -/
theorem computable_layoutCenter :
    ComputableInPolyTime Layout.center encUnary encPoint := by
  unfold Layout.center encPoint
  fun_prop

private theorem computable_layoutColumn :
    ComputableInPolyTime (fun p : ℕ × Fin 3 => Layout.column p.1 p.2)
      (encProd encUnary (encFinEnum (Fin 3))) encIntBin := by
  unfold Layout.column
  fun_prop

private theorem computable_layoutTrack :
    ComputableInPolyTime (fun p : ℕ × ℕ => Layout.track p.1 p.2)
      (encProd encUnary encUnary) encIntBin := by
  unfold Layout.track
  fun_prop

attribute [local fun_prop] computable_layoutCenter computable_layoutColumn computable_layoutTrack

private theorem computable_layoutElbow :
    ComputableInPolyTime (fun p : ℕ × Fin 3 => Layout.elbow p.1 p.2)
      (encProd encUnary (encFinEnum (Fin 3))) encPoint := by
  unfold Layout.elbow encPoint
  fun_prop

attribute [local fun_prop] computable_layoutElbow

private theorem computable_layoutRoute :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × Fin 3 × Fin 3 =>
      Layout.route p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encUnary (encProd (encFinEnum (Fin 3)) (encFinEnum (Fin 3))))))) encRoute := by
  unfold Layout.route encRoute
  fun_prop

attribute [local fun_prop] computable_layoutRoute

private theorem computable_orthogonalRoutes :
    ComputableInPolyTime (fun G : Graph => G.orthogonalRoutes G.canonicalPorts)
      encGraph (encList encRoute) := by
  fun_prop [Graph.orthogonalRoutes]

attribute [local fun_prop] computable_orthogonalRoutes

/-- The budget is a linear expression in syntactic list lengths, computed as a unary counter. -/
@[fun_prop]
theorem computableInPolyTime_budget : ComputableInPolyTime budget encCNF encUnary := by
  fun_prop [budget]

/-- Canonical incidence routes have a native polynomial-time bounded unit expansion.
The input labels and output coordinates are binary; only the step budget is unary. -/
@[fun_prop]
theorem computableInPolyTime_paths :
    ComputableInPolyTime paths encCNF (encList encRoute) := by
  unfold paths
  dsimp only
  exact ComputableInPolyTime.mapWithInput (encA := encRoute)
    (computable_orthogonalRoutes.comp (SAT.computableInPolyTime_incidenceGraph encNat))
    (by polytime)

private theorem computable_crossingCandidates :
    ComputableInPolyTime (fun G : Graph => G.crossingCandidates G.canonicalPorts)
      encGraph (encList encPoint) := by
  unfold Graph.crossingCandidates Graph.edgeEndpoint Graph.portAt
  exact ComputableInPolyTime.flatMapWithInput (by polytime)
    (ComputableInPolyTime.flatMapWithInput (by polytime) (by fun_prop))

attribute [local fun_prop] computable_crossingCandidates

private theorem computable_orthogonalPositions :
    ComputableInPolyTime Graph.orthogonalPositions encGraph encRoute := by
  polytime [Graph.orthogonalPositions, encRoute]

attribute [local fun_prop] computable_orthogonalPositions

/-- Deduplicating a route via `selectDistinct` with an all-`true` mask is polynomial-time
computable. -/
theorem computable_distinctPoints :
    ComputableInPolyTime (fun l : Route => selectDistinct l (List.replicate l.length true))
      encRoute encRoute := by
  polytime [encRoute]

/-- Occupied nonvertex crossing sites can be selected in native polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_crossingSites :
    ComputableInPolyTime crossingSites encCNF encRoute := by
  unfold crossingSites
  exact computable_distinctPoints.comp
    (ComputableInPolyTime.filterWithInput
      (computable_crossingCandidates.comp (SAT.computableInPolyTime_incidenceGraph encNat))
      (by fun_prop))

/-- Looking up the path for a syntactic literal occurrence is native polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_occurrencePath :
    ComputableInPolyTime (fun p : CNF ℕ × Occurrence ℕ => occurrencePath p.1 p.2)
      (encProd encCNF (Cslib.Logic.PL.encOccurrence encNat)) encRoute := by
  unfold occurrencePath
  exact ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) []

end Cslib.Complexity.SAT.PlanarCompile
