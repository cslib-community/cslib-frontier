/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.KRWUniversal

/-!
# Tests: Consistency-Promised KRW Universal-Relation and Direct Sum Universal Relation

Concrete non-vacuous witnesses for `DirectSumUniversalRel`, `KRWUniversalCompose`,
`KWUniversalCompose`, and the constant-block slice boundary witness in
`CslibFrontier.Computability.Communication.KRWUniversal`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.KRWUniversal

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Communication

/-- Concrete non-vacuous lower and upper bounds on `DirectSumUniversalRel [2, 2]`:
`2 ≤ CC(U₂ × U₂) ≤ 4`. -/
example :
    (2 : ℕ∞) ≤ Protocol.ecomplexity (DirectSumUniversalRel [2, 2]) Set.univ Set.univ ∧
    Protocol.ecomplexity (DirectSumUniversalRel [2, 2]) Set.univ Set.univ ≤ 4 := by
  have hpos : ∀ m ∈ [2, 2], 1 ≤ m := by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  exact ⟨by simpa using sum_sub_length_le_ecomplexity_directSumUniversalRel hpos,
    (ecomplexity_directSumUniversalRel_le hpos).trans (by decide)⟩

/-- Concrete upper bound `≤ 4` on `KRWUniversalCompose 2 2` together with the constant-block
slice boundary witness showing complexity `0` when all inner blocks are fixed to a common string. -/
example :
    Protocol.ecomplexity (KRWUniversalCompose 2 2) Set.univ Set.univ ≤ 4 ∧
    Protocol.ecomplexity (KRWUniversalCompose 2 2)
      {a | a.2 = fun _ _ => false} {b | b.2 = fun _ _ => false} = 0 :=
  ⟨(ecomplexity_krwUniversalCompose_le (by decide) (by decide)).trans (by decide),
   ecomplexity_krwUniversalCompose_constBlock_eq_zero (by decide) (by decide) (fun _ => false)⟩

/-- Concrete outer/inner lower bounds and `blockCompose` reduction on `KWUniversalCompose` for
`parity 2` and `n = 2`. -/
example :
    (formulaDepth (parity 2) : ℕ∞) ≤
      Protocol.ecomplexity (KWUniversalCompose (parity 2) 2) Set.univ Set.univ ∧
    (2 : ℕ∞) ≤
      Protocol.ecomplexity (KWUniversalCompose (parity 2) 2) Set.univ Set.univ ∧
    (formulaDepth (BooleanFunction.blockCompose (parity 2) (parity 2)) : ℕ∞) ≤
      Protocol.ecomplexity (KWUniversalCompose (parity 2) 2) Set.univ Set.univ := by
  have hsurj : Function.Surjective (parity 2) := by
    intro b
    cases b
    · exact ⟨fun _ => false, by decide⟩
    · exact ⟨fun i => decide (i = 0), by decide⟩
  exact ⟨formulaDepth_le_ecomplexity_kwUniversalCompose (by decide) (parity 2),
    le_ecomplexity_kwUniversalCompose_of_surjective hsurj (by decide),
    formulaDepth_blockCompose_le_ecomplexity_kwUniversalCompose (parity 2) (parity 2)⟩

end CslibFrontierTests.Computability.Communication.KRWUniversal
