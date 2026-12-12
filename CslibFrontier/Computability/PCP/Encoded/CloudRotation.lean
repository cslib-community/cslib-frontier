/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Encoded.Cloud
import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable rotation within a vertex cloud

Cloud rotation enumerates the incident half-edges, finds the current one, calls a uniformly
certified numerical rotation algorithm, and reads the resulting half-edge. It retains the
return edge label. The correctness theorem identifies it with the existing mathematical
cloud graph whenever the supplied rotation algorithm realizes its family on `Fin n`.

## Main definitions

* `Cslib.PCP.Encoded.Graph.cloudRotation`: the executable cloud rotation.
* `Cslib.PCP.Encoded.Graph.cloudFamily`: the mathematical family transported to the clouds.

## Main results

* `Cslib.PCP.Encoded.Graph.isPolyTime_cloudRotation`: a uniform certificate charging the full
  graph, enumeration, search, rotation, and result lookup.
* `Cslib.PCP.Encoded.Graph.cloudRotation_eq`: exact agreement with the transported rotation,
  including its return label.

## References

* [I. Dinur, *The PCP theorem by gap amplification*][Dinur2007]
* [I. Dinur, *The PCP theorem by gap amplification*, ECCC TR05-046, revision 1][Dinur2005]
-/

public section

namespace Cslib.PCP.Encoded.Graph

open Turing.MultiTapeTM

variable {C α D Input : Type} {input : Input ↪ List Bool}
  {enc : C ↪ List Bool} {labelEncoding : D ↪ List Bool}

/-- Rotate within the current endpoint's cloud using its ordered half-edge enumeration.
An out-of-range answer retains the input half-edge. -/
@[expose] def cloudRotation (fallback : C) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (g : Graph C) (p : (ℕ × Bool) × D) : (ℕ × Bool) × D :=
  let members := g.cloud fallback (g.endpoint fallback p.1)
  let next := rotate (members.length, members.idxOf p.1, p.2)
  (members[next.1]?.getD p.1, next.2)

/-- The polynomial-time hypothesis on the numerical rotation is joint in the cloud size,
vertex and label. A separate machine for each size is insufficient. -/
@[fun_prop]
theorem isPolyTime_cloudRotation {graph : Input → Graph C}
    {halfEdge : Input → (ℕ × Bool) × D} {rotate : ℕ × (ℕ × D) → ℕ × D}
    (hgraph : ComputableInPolyTime graph input (encoding enc))
    (hhalfEdge : ComputableInPolyTime halfEdge input
      (encProd (encProd encUnary encBool) labelEncoding))
    (hrotate : ComputableInPolyTime rotate
      (encProd encUnary (encProd encUnary labelEncoding)) (encProd encUnary labelEncoding))
    (fallback : C) :
    ComputableInPolyTime
      (fun x => (graph x).cloudRotation fallback rotate (halfEdge x))
      input (encProd (encProd encUnary encBool) labelEncoding) := by
  polytime [cloudRotation]

/-- Transport a numbered graph family to the explicitly enumerated mathematical clouds. -/
@[expose] def cloudFamily (g : Graph C) (eval : C → α → α → Bool) (fallback : C)
    (family : (n : ℕ) → RotationMap (Fin n) D) (vertex : ℕ) :
    RotationMap ((g.toGraph eval).Cloud vertex) D where
  rot p :=
    let e := g.cloudEquiv eval fallback vertex
    let next := (family (g.cloud fallback vertex).length).rot (e.symm p.1, p.2)
    (e next.1, next.2)
  rot_involutive p := by
    dsimp only
    rw [Equiv.symm_apply_apply, Prod.mk.eta, RotationMap.rot_rot]
    exact Prod.ext (Equiv.apply_symm_apply _ _) rfl

/-- The transported cloud expander preserves the spectral expansion of the family member on the
corresponding cloud size. -/
theorem spectralExpansion_cloudFamily [Fintype D] (g : Graph C) (eval : C → α → α → Bool)
    (fallback : C) (family : (n : ℕ) → RotationMap (Fin n) D) (vertex : ℕ)
    [Fintype ((g.toGraph eval).Cloud vertex)] :
    (g.cloudFamily eval fallback family vertex).spectralExpansion =
      (family (g.cloud fallback vertex).length).spectralExpansion :=
  (family (g.cloud fallback vertex).length).spectralExpansion_reindex _

/-- Exact agreement of the numerical program with the transported rotation on a cloud.
The equality includes the return edge label, not only the neighboring half-edge. -/
theorem cloudRotation_eq (g : Graph C) (eval : C → α → α → Bool) (fallback : C)
    (family : (n : ℕ) → RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (vertex : ℕ) (p : (g.toGraph eval).Cloud vertex) (d : D) :
    g.cloudRotation fallback rotate ((p.val.1.val, p.val.2), d) =
      let next := (g.cloudFamily eval fallback family vertex).rot (p, d)
      ((next.1.val.1.val, next.1.val.2), next.2) := by
  unfold cloudRotation
  rw [g.endpoint_eq eval fallback, p.property]
  dsimp only
  rw [← g.cloudEquiv_symm_apply eval fallback vertex p, hrotate]
  simp only [cloudFamily]
  rw [← List.getD_eq_getElem?_getD, List.getD_eq_get, ← g.cloudEquiv_apply eval fallback vertex]

end Cslib.PCP.Encoded.Graph
