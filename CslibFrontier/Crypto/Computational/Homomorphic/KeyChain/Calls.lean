/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List

/-!
# Primitive encryption calls of a key-link chain

The resource and sampling proofs use the same ordered plaintext bits and seed slices.
In a splice the supplied challenge occupies one position without executing an encryption.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

/-- Primitive encryption arguments for one plaintext row, in traversal order. -/
@[expose] def bitEncryptionCalls (n width : ℕ) (pk bits tape : List Bool) :
    List ((ℕ × List Bool × Bool) × List Bool) :=
  (bits.zip (BitString.listRows bits.length width tape)).map fun (b, seed) => ((n, pk, b), seed)

private theorem bitEncryptionCalls_input {n width : ℕ} {pk bits tape : List Bool} {arg}
    (h : arg ∈ bitEncryptionCalls n width pk bits tape) :
    ∃ b ∈ bits, ∃ seed : List Bool, seed.length = width ∧ arg = ((n, pk, b), seed) := by
  obtain ⟨⟨b, seed⟩, hr, rfl⟩ := List.mem_map.mp h
  obtain ⟨hb, hs⟩ := List.of_mem_zip hr
  exact ⟨b, hb, seed, BitString.length_of_mem_listRows hs, rfl⟩

/-- Primitive encryption arguments on the adjacent key links, with their allocated seed slices. -/
@[expose] def keyLinkEncryptionCalls (n width capacity : ℕ) (zero : Bool)
    (keys : List (List Bool × List Bool)) (tape : List Bool) :
    List ((ℕ × List Bool × Bool) × List Bool) :=
  let edges := keys.zip keys.tail
  (edges.zip (BitString.listRows edges.length (capacity * width) tape)).flatMap
    fun ((source, target), edgeSeed) =>
      let bits := if zero then List.replicate source.2.length false else source.2
      bitEncryptionCalls n width target.1 bits (edgeSeed.take (bits.length * width))

/-- Every actual call is addressed to the next key, with a bit from the corresponding
plaintext row and a seed of the prescribed width. -/
theorem keyLinkEncryptionCalls_input {n width capacity : ℕ} {zero : Bool}
    {keys : List (List Bool × List Bool)} {tape : List Bool} {arg}
    (h : arg ∈ keyLinkEncryptionCalls n width capacity zero keys tape) :
    ∃ edge ∈ keys.zip keys.tail,
      let ((_, secret), pk, _) := edge
      ∃ b ∈ (if zero then List.replicate secret.length false else secret),
        ∃ seed : List Bool, seed.length = width ∧ arg = ((n, pk, b), seed) := by
  obtain ⟨⟨edge, chunk⟩, hedge, hc⟩ := List.mem_flatMap.mp h
  exact ⟨edge, (List.of_mem_zip hedge).1, bitEncryptionCalls_input hc⟩

/-- Primitive calls surrounding the already supplied challenge at one splice. -/
@[expose] def spliceBitEncryptionCalls (n width : ℕ) (pk : List Bool) (cut : ℕ)
    (suffix tape : List Bool) : List ((ℕ × List Bool × Bool) × List Bool) :=
  bitEncryptionCalls n width pk (List.replicate cut false) (tape.take (cut * width)) ++
    bitEncryptionCalls n width pk suffix (tape.drop (cut * width))

/-- Encryption arguments on the prefix, middle and suffix of the active splice, in call order. -/
@[expose] def spliceEncryptionCalls (n width capacity : ℕ)
    (before : List (List Bool × List Bool)) (predecessor next : List Bool × List Bool)
    (after : List (List Bool × List Bool)) (cut : ℕ) (tape : List Bool) :
    List ((ℕ × List Bool × Bool) × List Bool) :=
  let frontSize := before.length * (capacity * width)
  let rest := tape.drop frontSize
  let suffix := predecessor.2.drop (cut + 1)
  let midSize := (capacity - 1) * width
  keyLinkEncryptionCalls n width capacity false (before ++ [predecessor]) (tape.take frontSize) ++
    (spliceBitEncryptionCalls n width next.1 cut suffix
      ((rest.take midSize).take ((cut + suffix.length) * width)) ++
    keyLinkEncryptionCalls n width capacity true (next :: after) (rest.drop midSize))

/-- The active splice uses only the participating keys and correctly sized primitive seeds.
A challenge ciphertext inserted at the cut generates no primitive encryption call. -/
theorem spliceEncryptionCalls_input {n width capacity cut : ℕ}
    {before after : List (List Bool × List Bool)} {predecessor next : List Bool × List Bool}
    {tape : List Bool} {arg}
    (h : arg ∈ spliceEncryptionCalls n width capacity before predecessor next after cut tape) :
    ∃ key ∈ before ++ predecessor :: next :: after,
      ∃ b, ∃ seed : List Bool, seed.length = width ∧ arg = ((n, key.1, b), seed) := by
  let all := before ++ predecessor :: next :: after
  have linked {keys : List (List Bool × List Bool)} {zero : Bool} {word : List Bool}
      (hc : arg ∈ keyLinkEncryptionCalls n width capacity zero keys word)
      (hk : ∀ k ∈ keys, k ∈ all) :
      ∃ key ∈ all, ∃ b, ∃ seed : List Bool, seed.length = width ∧ arg = ((n, key.1, b), seed) := by
    obtain ⟨edge, he, b, _, seed, hs, ha⟩ := keyLinkEncryptionCalls_input hc
    exact ⟨edge.2, hk _ (List.mem_of_mem_tail (List.of_mem_zip he).2), b, seed, hs, ha⟩
  rcases List.mem_append.mp h with hf | hrest
  · apply linked hf
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact List.mem_append_left _ hk
    · rw [List.mem_singleton.mp hk]
      simp [all]
  rcases List.mem_append.mp hrest with hm | hb
  · have middle {bits word : List Bool} (hc : arg ∈ bitEncryptionCalls n width next.1 bits word) :
        ∃ key ∈ all, ∃ b, ∃ seed : List Bool,
          seed.length = width ∧ arg = ((n, key.1, b), seed) := by
      obtain ⟨b, _, seed, hs, ha⟩ := bitEncryptionCalls_input hc
      exact ⟨next, by simp [all], b, seed, hs, ha⟩
    exact (List.mem_append.mp hm).elim middle middle
  · exact linked hb fun k hk => List.mem_append_right _ (List.mem_cons_of_mem _ hk)

end Cslib.Crypto.Homomorphic.Leveled
