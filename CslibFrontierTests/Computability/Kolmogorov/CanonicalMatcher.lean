/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.CanonicalMatcher

/-! # Tests for `CslibFrontier.Computability.Kolmogorov.CanonicalMatcher` -/

public section

namespace CslibFrontierTests.Computability.Kolmogorov.CanonicalMatcher

open Cslib.Kolmogorov

/-- Concrete shape, entry bound, and layer-lookup agreement of `canonicalLayerTable` and
`canonicalLayeredMatcher` at `n = 2, k = 2` (degree `7`, table length `28`, layer-`1` entries
`< 16`). -/
example :
    (canonicalLayerTable 2 1).length = 28 ∧
      (∀ i < 28, (canonicalLayerTable 2 1).getD i 0 < 16) ∧
      ∀ (s : Fin 7) (x : Fin 4),
        ((canonicalLayeredMatcher 2 2).layer 1 s x).val =
          (canonicalLayerTable 2 1).getD (x.val * 7 + s.val) 0 :=
  ⟨by simp,
   fun _ hi => canonicalLayerTable_getD_lt (n := 2) (j := 1) hi,
   fun s x => canonicalLayeredMatcher_layer_val 2 2 1 s x⟩

/-- End-to-end specification of the computable `List ℕ` matcher `onlineLayeredMatchCanonical 3 2`:
prefix consistency from `[1, 5]` to `[1, 5, 3, 7]`, full coverage, duplicate-free labels,
`5`-bit label range `< 32`, and total computability as a function of `xs : List ℕ`. -/
example :
    let out1 := onlineLayeredMatchCanonical 3 2 [1, 5]
    let out2 := onlineLayeredMatchCanonical 3 2 [1, 5, 3, 7]
    (∀ p ∈ out1, p ∈ out2) ∧
      (∀ x ∈ ([1, 5, 3, 7] : List ℕ), ∃ code, (x, code) ∈ out2) ∧
      (out2.map Prod.snd).Nodup ∧
      (∀ p ∈ out2, p.1 ∈ ([1, 5, 3, 7] : List ℕ) ∧ p.2 < 32) ∧
      Computable (onlineLayeredMatchCanonical 3 2) := by
  let xs1 : List (Fin (2 ^ 3)) := [1, 5]
  let xs2 : List (Fin (2 ^ 3)) := [1, 5, 3, 7]
  have heq1 := onlineLayeredMatchCanonical_eq 3 2 xs1
  have heq2 := onlineLayeredMatchCanonical_eq 3 2 xs2
  have h1 : xs1.map Fin.val = [1, 5] := rfl
  have h2 : xs2.map Fin.val = [1, 5, 3, 7] := rfl
  rw [h1] at heq1; rw [h2] at heq2
  have hnd : xs2.Nodup := by decide
  have hlen : xs2.length ≤ 2 ^ 2 := by decide
  have hpre : xs1 <+: xs2 := ⟨[3, 7], rfl⟩
  let G := canonicalLayeredMatcher 3 2
  obtain ⟨hcov, hsound, hnodup⟩ := onlineLayeredMatch_spec G hnd hlen
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [heq1] at hp; rw [heq2]
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map_of_mem (onlineLayeredMatch_mem_of_prefix G hpre e he)
  · intro x hx
    rw [← h2] at hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hint, lbl, hmem⟩ := hcov u hu
    exact ⟨encodeMatchedLabel lbl, heq2 ▸ List.mem_map.mpr ⟨(u, hint, lbl), hmem, rfl⟩⟩
  · show ((onlineLayeredMatchCanonical 3 2 [1, 5, 3, 7]).map Prod.snd).Nodup
    rw [heq2, List.map_map]
    simpa only [List.map_map, Function.comp_def] using hnodup.map encodeMatchedLabel_injective
  · intro p hp
    rw [heq2] at hp
    obtain ⟨⟨u, hint, lbl⟩, hmem, rfl⟩ := List.mem_map.mp hp
    exact ⟨h2 ▸ List.mem_map_of_mem (hsound u hint lbl hmem).1, encodeMatchedLabel_lt lbl⟩
  · exact computable_onlineLayeredMatchCanonical.comp
      (Computable.pair (Computable.const (3, 2)) Computable.id)

end CslibFrontierTests.Computability.Kolmogorov.CanonicalMatcher
