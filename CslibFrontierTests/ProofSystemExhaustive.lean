/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.ProofSystem.Exhaustive
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

/-! Exhaustive proof systems: an unconditional one for `UNSAT`, and a small one for the pairs of
Booleans whose first component is `true`, where a padded framed member proves itself and a framed
non-member proves the default member. -/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofSystemExhaustive

open Cslib.Complexity Turing.MultiTapeTM

/-- `UNSAT` has a proof system, without any assumption on `NP` and `coNP`. -/
example : Nonempty (ProofSystem encCNF UNSAT) :=
  ProofSystem.nonempty_of_mem_coNP cnfDecoder UNSAT_mem_coNP ⟨[[]], fun ⟨_, h⟩ => by simp at h⟩

/-- The pairs of Booleans whose first component is `true`. -/
abbrev FirstTrue : Set (Bool × Bool) := {q | q.1 = true}

/-- The witness set of the complement of `FirstTrue`: the pairs whose first component is `false`,
with the empty witness. -/
abbrev firstFalseWitnesses : Set ((Bool × Bool) × List Bool) := {x | x.1.1 = false ∧ x.2 = []}

theorem firstFalseWitnesses_mem_P :
    firstFalseWitnesses ∈ P (encProd (encProd encBool encBool) encBits) :=
  ⟨fun x => !x.1.1 && x.2.isEmpty, by fun_prop, fun x => by simp⟩

theorem length_eq_of_mem_firstFalseWitnesses : ∀ x ∈ firstFalseWitnesses,
    x.2.length = (0 : Polynomial ℕ).eval ((encProd encBool encBool) x.1).length :=
  fun _ hx => by simp [hx.2]

theorem image_fst_firstFalseWitnesses : Prod.fst '' firstFalseWitnesses = FirstTrueᶜ :=
  Set.ext fun q => ⟨by rintro ⟨_, ⟨h, -⟩, rfl⟩; simp [h], fun h => ⟨(q, []), by simpa using h, rfl⟩⟩

/-- The exhaustive proof system of `FirstTrue`, with default member `(true, true)`. -/
noncomputable abbrev firstTrueSystem : ProofSystem (encProd encBool encBool) FirstTrue :=
  ProofSystem.exhaustive (.pair .bool .bool) firstFalseWitnesses_mem_P
    length_eq_of_mem_firstFalseWitnesses image_fst_firstFalseWitnesses (a₀ := (true, true)) rfl

/-- Acceptance: the framed member `(true, false)` with `2 ^ 0` padding bits proves itself. -/
example : firstTrueSystem (delimit (encProd encBool encBool (true, false)) ++ [false]) =
    (true, false) := by
  simpa using ProofSystem.exhaustive_delimit_append_replicate (.pair .bool .bool)
    firstFalseWitnesses_mem_P length_eq_of_mem_firstFalseWitnesses image_fst_firstFalseWitnesses
    (a₀ := (true, true)) rfl (a := (true, false)) rfl

/-- Fallback: the framed non-member `(false, false)` proves the default member `(true, true)`. -/
example : firstTrueSystem (delimit (encProd encBool encBool (false, false)) ++ [false]) =
    (true, true) :=
  ProofSystem.exhaustive_eq_of_notMem _ _ _ _ _ (by
    rw [ProofSystem.verifierInstance, undelimit_delimit_append, Decoder.decode_enc]
    decide)

end CslibFrontierTests.ProofSystemExhaustive
