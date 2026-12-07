/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

/-!
# Tests for `InfinitelyOften`, `InfinitelyOftenPromise`, `SUBEXP`, and `NSUBEXP`

Exercises the slice-inhabitation boundary on `encBool`, concrete infinitely-often agreement and
promise separation on `encBits`, monotonicity, and `SUBEXP`/`NSUBEXP` membership.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.InfinitelyOften

open Cslib.Complexity Filter Turing.MultiTapeTM

/-- Bitstrings of even length. -/
@[expose] def evenLen : Set (List Bool) := {x | x.length % 2 = 0}

/-- Because `encBool` encodes every Boolean to a length-1 word, no class is inhabited at lengths
`n ≥ 2`, so `InfinitelyOften encBool C` is empty rather than collapsing to `Set.univ`. -/
theorem encBool_not_mem_InfinitelyOften (C : Set (Set Bool)) (A : Set Bool) :
    A ∉ InfinitelyOften encBool C := by
  rintro ⟨B, -, hio⟩
  obtain ⟨n, hn, ⟨b, hb⟩, -⟩ := (frequently_atTop.mp hio) 2
  have hlen : (encBool b).length = 1 := rfl
  omega

/-- On `encBits`, the parity language `evenLen` agrees with `Set.univ` on all even lengths. -/
theorem evenLen_mem_InfinitelyOften : evenLen ∈ InfinitelyOften encBits {Set.univ} := by
  refine ⟨Set.univ, rfl, frequently_atTop.mpr fun N => ?_⟩
  refine ⟨2 * N, by omega, ⟨List.replicate (2 * N) false, ?_⟩, fun x hx => ?_⟩
  · simp [encBits]
  · simp only [encBits, Function.Embedding.refl_apply] at hx
    simp [evenLen, hx]

/-- `ofSet_mem_InfinitelyOftenPromise` and `InfinitelyOften_mono` on `evenLen`. -/
theorem evenLen_mem_InfinitelyOftenPromise :
    PromiseProblem.ofSet evenLen ∈ InfinitelyOftenPromise encBits {Set.univ, ∅} := by
  rw [ofSet_mem_InfinitelyOftenPromise]
  exact InfinitelyOften_mono (C₁ := {Set.univ})
    (Set.singleton_subset_iff.mpr (Or.inl rfl)) evenLen_mem_InfinitelyOften

/-- `Set.univ` is not in `InfinitelyOften encBits {∅}` because every length slice is inhabited. -/
theorem univ_not_mem_InfinitelyOften_empty :
    (Set.univ : Set (List Bool)) ∉ InfinitelyOften encBits {∅} := by
  rintro ⟨B, hB, hio⟩
  subst hB
  obtain ⟨n, -, -, hagree⟩ := (frequently_atTop.mp hio) 0
  exact (hagree (List.replicate n false) (by simp [encBits])).mp (Set.mem_univ _)

/-- The empty language belongs to both `SUBEXP encBits` and `NSUBEXP encBits`. -/
theorem empty_mem_SUBEXP_and_NSUBEXP :
    (∅ : Set (List Bool)) ∈ SUBEXP encBits ∧ (∅ : Set (List Bool)) ∈ NSUBEXP encBits := by
  have hsub : (∅ : Set (List Bool)) ∈ SUBEXP encBits := by
    rw [mem_SUBEXP_iff]
    intro ε _
    obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_const (encIn := encBits) (encOut := encBool) false
    refine ⟨0, c, fun _ => 0, decidableInTimeAndSpace_iff.mpr
      ⟨Function.const (List Bool) false, ?_, fun _ => by simp⟩⟩
    simpa only [Nat.zero_mul, Nat.zero_add] using hc
  refine ⟨hsub, mem_NSUBEXP_iff.mpr fun ε hε => DTIME_subset_NTIME ?_⟩
  exact (mem_SUBEXP_iff.mp hsub) ε hε

end CslibFrontierTests.Computability.Complexity.Classes.InfinitelyOften
