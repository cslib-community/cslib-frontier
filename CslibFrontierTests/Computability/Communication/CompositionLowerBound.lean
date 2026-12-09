/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.CompositionLowerBound
import Mathlib.Data.Fin.VecNotation

/-!
# Tests: Search-Relation Rectangle Tiling, Khrapchenko Bounds, and Sequential Composition

Concrete non-vacuous witnesses for
`CslibFrontier.Computability.Communication.CompositionLowerBound`:

- `relCompose`, `Protocol.relCompose`, and `ecomplexity_relCompose_le` on concrete search relations.
- `RectanglePartition.Solves`, `relTilingNumber`, and `clog_le_ecomplexity_of_relTilingNumber`.
- `khrapchenko_le_size_of_solves_differsAt` and `khrapchenko_mul_le_size_of_solves_differsAt`
  on the 2-bit parity partition (`U` odd weight, `V` even weight), plus an explicit size-4 solving
  rectangle partition (via `Protocol.toRectanglePartition`) showing non-vacuity and tightness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.CompositionLowerBound

open Cslib Cslib.Communication Finset

/-! ### Sequential protocol composition (`relCompose`) -/

example :
    let R : Bool → Bool → Fin 1 → Prop := fun x y _ => x = y
    let S : Bool → Bool → Fin 1 → Prop := fun x y _ => x ≠ y
    relCompose R S (true, fun _ => true) (true, fun _ => false) (0, 0) ∧
      ¬ relCompose R S (true, fun _ => true) (false, fun _ => false) (0, 0) := by
  intro R S
  refine ⟨relCompose_iff.mpr ⟨rfl, by decide⟩, fun h => ?_⟩
  exact absurd (relCompose_iff.mp h).1 (by decide)

example :
    let p : Protocol Bool Bool Unit := Protocol.output ()
    let q : Protocol Bool Bool Unit := Protocol.alice id (Protocol.output ()) (Protocol.output ())
    (p.relCompose q).run (true, fun _ => false) (true, fun _ => false) = ((), ()) ∧
      (p.relCompose q).depth ≤ p.depth + q.depth ∧
      (p.relCompose q).leafCount ≤ p.leafCount * q.leafCount := by
  intro p q
  refine ⟨by simp [p, q], p.depth_relCompose_le q, p.leafCount_relCompose_le q⟩

example :
    let R : Bool → Bool → Unit → Prop := fun x y _ => x = y
    let S : Bool → Bool → Unit → Prop := fun x y _ => x = y
    let p : Protocol Bool Bool Unit := Protocol.output ()
    (p.relCompose p).Solves (relCompose R S)
      ({true} ×ˢ Set.univ) ({true} ×ˢ Set.univ) →
      Protocol.ecomplexity (relCompose R S)
        ({true} ×ˢ {x : Unit → Bool | ∀ i, x i ∈ ({false} : Set Bool)})
        ({true} ×ˢ {y : Unit → Bool | ∀ i, y i ∈ ({false} : Set Bool)}) ≤
        Protocol.ecomplexity R {true} {true} + Protocol.ecomplexity S {false} {false} := by
  intro R S p _
  exact ecomplexity_relCompose_le R S {true} {true} {false} {false}

/-! ### Rectangle tiling for search relations (`RectanglePartition.Solves`, `relTilingNumber`) -/

example :
    let p : Protocol Bool Bool Unit := Protocol.output ()
    let R : Bool → Bool → Unit → Prop := fun x y _ => x = y
    p.toRectanglePartition.Solves R {true} {true} ∧
      relTilingNumber R {true} {true} ≤ p.leafCount ∧
      (Nat.clog 2 1 : ℕ∞) ≤ Protocol.ecomplexity R {true} {true} := by
  intro p R
  have hp : p.Solves R {true} {true} := fun _ hx _ hy => by
    simp only [Set.mem_singleton_iff] at hx hy
    rw [hx, hy, Protocol.run_output]
  have hpart : p.toRectanglePartition.Solves R {true} {true} := hp.toRectanglePartition
  have htiling : relTilingNumber R {true} {true} ≤ p.leafCount := relTilingNumber_le_leafCount hp
  have hclog : ((Nat.clog 2 1 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity R {true} {true} :=
    clog_le_ecomplexity_of_relTilingNumber (k := 1) (le_relTilingNumber_iff.mpr fun P _ => by
      rcases P.partition true true with ⟨i, _, _⟩
      exact Nat.cast_le.mpr (Fin.pos i))
  exact ⟨hpart, htiling, hclog⟩

/-! ### Khrapchenko rectangle-tiling lower bound on `BitString 2` parity -/

example :
    let parityU : Finset (BitString 2) := {![true, false], ![false, true]}
    let parityV : Finset (BitString 2) := {![false, false], ![true, true]}
    let parityProto : Protocol (BitString 2) (BitString 2) (Fin 2) :=
      Protocol.alice (fun x => x 0)
        (Protocol.bob (fun y => y 0) (Protocol.output 1) (Protocol.output 0))
        (Protocol.bob (fun y => y 0) (Protocol.output 0) (Protocol.output 1))
    #(hammingEdges parityU parityV) ^ 2 ≤
      parityU.card * parityV.card * parityProto.toRectanglePartition.size ∧
      4 ≤ parityProto.toRectanglePartition.size ∧
      parityProto.toRectanglePartition.size = 4 ∧
      relTilingNumber DiffersAt
        (parityU : Set (BitString 2)) (parityV : Set (BitString 2)) = 4 := by
  intro parityU parityV parityProto
  have hproto :
      parityProto.Solves DiffersAt (parityU : Set (BitString 2)) (parityV : Set (BitString 2)) := by
    intro x hx y hy
    simp only [Finset.mem_coe, parityU, parityV, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [differsAt_iff]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [parityProto, Protocol.run]
  have hU : ∀ u ∈ parityU, 2 ≤ #{v ∈ parityV | hammingDist u v = 1} := by
    intro u hu
    simp only [parityU, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> decide
  have hV : ∀ v ∈ parityV, 2 ≤ #{u ∈ parityU | hammingDist v u = 1} := by
    intro v hv
    simp only [parityV, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  have hsol : parityProto.toRectanglePartition.Solves DiffersAt
      (parityU : Set (BitString 2)) (parityV : Set (BitString 2)) :=
    hproto.toRectanglePartition
  have hkhr : #(hammingEdges parityU parityV) ^ 2 ≤
      parityU.card * parityV.card * parityProto.toRectanglePartition.size :=
    khrapchenko_le_size_of_solves_differsAt Finset.Subset.rfl Finset.Subset.rfl _ hsol
  have hmul : 2 * 2 ≤ parityProto.toRectanglePartition.size :=
    khrapchenko_mul_le_size_of_solves_differsAt Finset.Subset.rfl Finset.Subset.rfl
      (by simp [parityU]) (by simp [parityV]) hU hV _ hsol
  have hsize : parityProto.toRectanglePartition.size = 4 := by
    simp [Protocol.toRectanglePartition, parityProto]
  have htiling_le :
      relTilingNumber DiffersAt (parityU : Set (BitString 2)) (parityV : Set (BitString 2)) ≤ 4 :=
    (RectanglePartition.relTilingNumber_le hsol).trans_eq (by rw [hsize]; rfl)
  have htiling_ge :
      4 ≤ relTilingNumber DiffersAt (parityU : Set (BitString 2)) (parityV : Set (BitString 2)) :=
    le_relTilingNumber_iff.mpr fun P hP => Nat.cast_le.mpr <|
      khrapchenko_mul_le_size_of_solves_differsAt Finset.Subset.rfl Finset.Subset.rfl
        (by simp [parityU]) (by simp [parityV]) hU hV P hP
  exact ⟨hkhr, hmul, hsize, le_antisymm htiling_le htiling_ge⟩

end CslibFrontierTests.Computability.Communication.CompositionLowerBound
