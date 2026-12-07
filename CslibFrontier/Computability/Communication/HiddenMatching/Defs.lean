/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Partial matchings for Hidden Matching and Boolean Hidden Matching

This module defines ordered `m`-edge partial matchings on `2 * n` vertices (`PartialMatching`)
together with their edge-vertex sets (`PartialMatching.edgeVertices`) and `𝔽₂` parity-vector maps
(`PartialMatching.parityVec`), consumed by
`CslibFrontier.Computability.Communication.HiddenMatching.MatchingFourier` to establish the
matching-inclusion Fourier identities and `L₁` bias bounds underlying the classical one-way
communication lower bounds for Hidden Matching [BarYossefJayramKerenidis2004] and Boolean Hidden
Matching [GavinskyKempeKerenidisRazDeWolf2007].

## Main definitions

* `Cslib.Communication.PartialMatching`: ordered `m`-edge partial matchings on `2 * n` vertices,
  with `PartialMatching.left`, `PartialMatching.right`, `PartialMatching.parityVec`, and
  `PartialMatching.edgeVertices`.

## Main results

* `Cslib.Communication.PartialMatching.mem_edgeVertices_iff`: membership characterization of
  `M.edgeVertices T`.
* `Cslib.Communication.PartialMatching.card_edgeVertices`: every `k`-edge subset covers `2 * k`
  distinct vertices.

## References

* [Z. Bar-Yossef, T. S. Jayram, I. Kerenidis, *Exponential Separation of Quantum and Classical
  One-Way Communication Complexity*][BarYossefJayramKerenidis2004]
* [D. Gavinsky, J. Kempe, I. Kerenidis, R. Raz, R. de Wolf, *Exponential Separations for One-Way
  Quantum Communication Complexity, with Applications to Cryptography*]
  [GavinskyKempeKerenidisRazDeWolf2007]
-/

public section

namespace Cslib.Communication

open Finset

/-- An ordered **`m`-edge partial matching** on `2 * n` vertices: `m` vertex-disjoint unordered
edges `{left r, right r}` stored in canonical orientation `left r < right r`. Equivalently, an
`m × 2n` Boolean matrix whose rows each have Hamming weight `2` and pairwise disjoint supports
[GavinskyKempeKerenidisRazDeWolf2007]. -/
@[ext]
structure PartialMatching (n m : ℕ) where
  /-- Injection assigning to each edge `r` its two distinct endpoints `(r, false)` and `(r, true)`.
  -/
  embed : Fin m × Bool ↪ Fin (2 * n)
  /-- Canonical orientation of each edge: the `false` endpoint is strictly smaller than the `true`
  endpoint. -/
  ordered : ∀ r : Fin m, embed (r, false) < embed (r, true)

namespace PartialMatching

variable {n m : ℕ}

instance : DecidableEq (PartialMatching n m) := fun M₁ M₂ =>
  decidable_of_iff (M₁.embed = M₂.embed)
    ⟨fun h => PartialMatching.ext h, fun h => congrArg PartialMatching.embed h⟩

noncomputable instance : Fintype (PartialMatching n m) :=
  Fintype.ofEquiv
    {e : Fin m × Bool ↪ Fin (2 * n) // ∀ r : Fin m, e (r, false) < e (r, true)}
    { toFun := fun ⟨e, h⟩ => ⟨e, h⟩
      invFun := fun M => ⟨M.embed, M.ordered⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

/-- The smaller endpoint of the `r`-th edge of `M`. -/
@[expose] def left (M : PartialMatching n m) (r : Fin m) : Fin (2 * n) :=
  M.embed (r, false)

/-- The larger endpoint of the `r`-th edge of `M`. -/
@[expose] def right (M : PartialMatching n m) (r : Fin m) : Fin (2 * n) :=
  M.embed (r, true)

theorem left_lt_right (M : PartialMatching n m) (r : Fin m) : M.left r < M.right r :=
  M.ordered r

theorem left_ne_right (M : PartialMatching n m) (r : Fin m) : M.left r ≠ M.right r :=
  (M.left_lt_right r).ne

/-- Matrix-vector product `M x` over `𝔽₂`: the `r`-th bit is the XOR of `x` on the `r`-th edge. -/
@[expose] def parityVec (M : PartialMatching n m) (x : BitString (2 * n)) : BitString m :=
  fun r => x (M.left r) ^^ x (M.right r)

/-- The vertex set covered by the subset `T` of edges of `M`. -/
@[expose] def edgeVertices (M : PartialMatching n m) (T : Finset (Fin m)) : Finset (Fin (2 * n)) :=
  (T ×ˢ (Finset.univ : Finset Bool)).image M.embed

theorem mem_edgeVertices_iff (M : PartialMatching n m) (T : Finset (Fin m)) (v : Fin (2 * n)) :
    v ∈ M.edgeVertices T ↔ ∃ r ∈ T, v = M.left r ∨ v = M.right r := by
  simp only [edgeVertices, mem_image, mem_product, mem_univ, and_true, Prod.exists,
    Bool.exists_bool, left, right]
  constructor
  · rintro ⟨r, ⟨hr, rfl⟩ | ⟨hr, rfl⟩⟩
    · exact ⟨r, hr, Or.inl rfl⟩
    · exact ⟨r, hr, Or.inr rfl⟩
  · rintro ⟨r, hr, rfl | rfl⟩
    · exact ⟨r, Or.inl ⟨hr, rfl⟩⟩
    · exact ⟨r, Or.inr ⟨hr, rfl⟩⟩

theorem card_edgeVertices (M : PartialMatching n m) (T : Finset (Fin m)) :
    #(M.edgeVertices T) = 2 * #T := by
  rw [edgeVertices, card_image_of_injective _ M.embed.injective, card_product, card_univ,
    Fintype.card_bool, mul_comm]

end PartialMatching

end Cslib.Communication
