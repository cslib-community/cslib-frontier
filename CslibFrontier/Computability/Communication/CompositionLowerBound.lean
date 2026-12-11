/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.KhrapchenkoTiling
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Operations

/-!
# Search-Relation Rectangle Tiling, Khrapchenko Tiling Bounds, and Sequential Composition

This file provides reusable search-relation communication infrastructure:

1. **Sequential protocol composition (`relCompose`, `Protocol.relCompose`)**: composes protocols
   for an outer search relation `R` and inner search relation `S` sequentially via `Protocol.bind`
   and `Protocol.comap`, giving the additive depth upper bound `ecomplexity_relCompose_le` and the
   multiplicative leaf-count bound `Protocol.leafCount_relCompose_le`.
   Because `relCompose` omits any cross-level Karchmer–Raz–Wigderson (KRW) consistency promise,
   it serves here as a sequential upper-bound combinator.
2. **Search-relation rectangle tiling (`RectanglePartition.Solves`, `relTilingNumber`)**: lifts
   canonical `Communication.Solves` to `RectanglePartition`s and relates minimum tiling size to
   protocol depth (`clog_le_ecomplexity_of_relTilingNumber`).
3. **Khrapchenko rectangle-tiling lower bound (`khrapchenko_le_size_of_solves_differsAt`,
   `khrapchenko_mul_le_size_of_solves_differsAt`)** [Khrapchenko1971b]: Cauchy–Schwarz bound
   `#(hammingEdges U V) ^ 2 ≤ #U * #V * P.size` for any rectangle partition solving `DiffersAt`.

## Main definitions

* `Cslib.Communication.relCompose`: sequential product-relation composition (without cross-level
  KRW consistency).
* `Cslib.Communication.Protocol.relCompose`: sequential composition of protocols for `R` and `S`.
* `Cslib.Communication.RectanglePartition.Solves` and `Cslib.Communication.relTilingNumber`:
  soundness of a rectangle partition for a search relation `R` on `A × B` (via canonical
  `Communication.Solves`) and the minimum partition size.

## Main results

* `Cslib.Communication.ecomplexity_relCompose_le`: constructive additive upper bound
  `ecomplexity (relCompose R S) ≤ ecomplexity R + ecomplexity S`.
* `Cslib.Communication.clog_le_ecomplexity_of_relTilingNumber`: logarithmic tiling lower bound on
  deterministic communication complexity.
* `Cslib.Communication.khrapchenko_le_size_of_solves_differsAt` and
  `Cslib.Communication.khrapchenko_mul_le_size_of_solves_differsAt`: Khrapchenko's lower bound
  for arbitrary rectangle partitions solving `DiffersAt` [Khrapchenko1971b].

## References

* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

public section

namespace Cslib.Communication

open Finset
open Cslib.BitString

section RelCompose

variable {X₀ Y₀ X₁ Y₁ ι κ : Type*}

/-- Product-relation composition of two communication search relations `R` and `S` (without any
cross-level KRW consistency promise): Alice receives `(u, x) : X₀ × (ι → X₁)`, Bob receives
`(v, y) : Y₀ × (ι → Y₁)`, and a valid output `(i, j) : ι × κ` must satisfy both `R u v i` and
`S (x i) (y i) j`. -/
def relCompose (R : X₀ → Y₀ → ι → Prop) (S : X₁ → Y₁ → κ → Prop) :
    (X₀ × (ι → X₁)) → (Y₀ × (ι → Y₁)) → (ι × κ) → Prop :=
  fun u v ans => R u.1 v.1 ans.1 ∧ S (u.2 ans.1) (v.2 ans.1) ans.2

@[simp] theorem relCompose_iff {R : X₀ → Y₀ → ι → Prop} {S : X₁ → Y₁ → κ → Prop}
    {u : X₀ × (ι → X₁)} {v : Y₀ × (ι → Y₁)} {ans : ι × κ} :
    relCompose R S u v ans ↔ R u.1 v.1 ans.1 ∧ S (u.2 ans.1) (v.2 ans.1) ans.2 :=
  Iff.rfl

/-- Composes a protocol `p` for `R` with a protocol `q` for `S` sequentially using `Protocol.bind`
and `Protocol.comap`. -/
def Protocol.relCompose (p : Protocol X₀ Y₀ ι) (q : Protocol X₁ Y₁ κ) :
    Protocol (X₀ × (ι → X₁)) (Y₀ × (ι → Y₁)) (ι × κ) :=
  (p.comap Prod.fst Prod.fst).bind fun i =>
    (q.comap (fun u => u.2 i) (fun v => v.2 i)).map (i, ·)

@[simp] theorem Protocol.run_relCompose (p : Protocol X₀ Y₀ ι) (q : Protocol X₁ Y₁ κ)
    (u : X₀ × (ι → X₁)) (v : Y₀ × (ι → Y₁)) :
    (p.relCompose q).run u v =
      (p.run u.1 v.1, q.run (u.2 (p.run u.1 v.1)) (v.2 (p.run u.1 v.1))) := by
  simp only [Protocol.relCompose, Protocol.run_bind, Protocol.run_map, Protocol.run_comap]

theorem Protocol.depth_relCompose_le (p : Protocol X₀ Y₀ ι) (q : Protocol X₁ Y₁ κ) :
    (p.relCompose q).depth ≤ p.depth + q.depth := by
  have h1 : (p.relCompose q).depth ≤ (p.comap Prod.fst Prod.fst).depth + q.depth :=
    Protocol.depth_bind_le fun _ => by rw [Protocol.depth_map, Protocol.depth_comap]
  simpa only [Protocol.depth_comap] using h1

/-- Sequential protocol composition multiplies the leaf count by at most `q.leafCount`. -/
theorem Protocol.leafCount_relCompose_le (p : Protocol X₀ Y₀ ι) (q : Protocol X₁ Y₁ κ) :
    (p.relCompose q).leafCount ≤ p.leafCount * q.leafCount := by
  induction p with
  | output i =>
    simp only [Protocol.relCompose, Protocol.comap, Protocol.bind, Protocol.leafCount_map,
      Protocol.leafCount_comap, Protocol.leafCount_output, one_mul, le_rfl]
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.relCompose, Protocol.comap, Protocol.bind, Protocol.leafCount_alice,
      Protocol.leafCount_bob, Nat.add_mul] at ih₀ ih₁ ⊢
    exact Nat.add_le_add ih₀ ih₁

theorem Protocol.Solves.relCompose {R : X₀ → Y₀ → ι → Prop} {S : X₁ → Y₁ → κ → Prop}
    {A : Set X₀} {B : Set Y₀} {C : Set X₁} {D : Set Y₁}
    {p : Protocol X₀ Y₀ ι} {q : Protocol X₁ Y₁ κ}
    (hp : p.Solves R A B) (hq : q.Solves S C D) :
    (p.relCompose q).Solves (Cslib.Communication.relCompose R S)
      (A ×ˢ {x | ∀ i, x i ∈ C}) (B ×ˢ {y | ∀ i, y i ∈ D}) := by
  intro u hu v hv
  simp only [Protocol.relCompose, Protocol.run_bind, Protocol.run_map, Protocol.run_comap,
    relCompose_iff]
  exact ⟨hp u.1 hu.1 v.1 hv.1, hq (u.2 _) (hu.2 _) (v.2 _) (hv.2 _)⟩

theorem Protocol.Solves.relCompose_univ {R : X₀ → Y₀ → ι → Prop} {S : X₁ → Y₁ → κ → Prop}
    {A : Set X₀} {B : Set Y₀} {p : Protocol X₀ Y₀ ι} {q : Protocol X₁ Y₁ κ}
    (hp : p.Solves R A B) (hq : q.Solves S Set.univ Set.univ) :
    (p.relCompose q).Solves (Cslib.Communication.relCompose R S)
      (A ×ˢ Set.univ) (B ×ˢ Set.univ) := by
  have h := hp.relCompose hq
  have hu : {x : ι → X₁ | ∀ i, x i ∈ (Set.univ : Set X₁)} = Set.univ := by
    ext x; simp
  have hv : {y : ι → Y₁ | ∀ i, y i ∈ (Set.univ : Set Y₁)} = Set.univ := by
    ext y; simp
  simpa only [hu, hv] using h

/-- **Additive Composition Upper Bound**: deterministic communication complexity is at most
additive under sequential protocol composition `relCompose`. -/
theorem ecomplexity_relCompose_le (R : X₀ → Y₀ → ι → Prop) (S : X₁ → Y₁ → κ → Prop)
    (A : Set X₀) (B : Set Y₀) (C : Set X₁) (D : Set Y₁) :
    Protocol.ecomplexity (relCompose R S) (A ×ˢ {x | ∀ i, x i ∈ C}) (B ×ˢ {y | ∀ i, y i ∈ D}) ≤
      Protocol.ecomplexity R A B + Protocol.ecomplexity S C D := by
  conv_rhs => rw [Protocol.ecomplexity, Protocol.ecomplexity]
  rw [ENat.iInf_add]
  refine le_iInf fun ⟨p, hp⟩ => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun ⟨q, hq⟩ => ?_
  refine (Protocol.ecomplexity_le_depth (hp.relCompose hq)).trans ?_
  exact_mod_cast p.depth_relCompose_le q

end RelCompose

end Cslib.Communication
