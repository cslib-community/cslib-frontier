/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomnessBinary
import Mathlib.Data.ZMod.Basic

/-!
# Nonvacuity and boundary sources for imperfect-randomness sharing

The four-element Galois field gives an actual two-bit-message instance. The empty and full
source choices attain the two cardinality endpoints.
-/

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness
open scoped Cslib.Probability.PMF

namespace CslibFrontierTests.ImperfectRandomness

public abbrev V4 := GaloisField 2 2
noncomputable local instance : Fintype V4 := Fintype.ofFinite _
noncomputable local instance : DecidableEq V4 := Classical.decEq _

private theorem card_v4 : Fintype.card V4 = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  norm_num

example : (keys (∅ : Finset V4)).card = 8 := by
  classical
  rw [card_keys, Finset.card_empty, card_v4]

example : (keys (Finset.univ : Finset V4)).card = 4 := by
  classical
  rw [card_keys, Finset.card_univ, card_v4]

example : Fintype.card (PaddedKey V4) = 16 ∧ Fintype.card (Share V4) = 8 := by
  exact alphabet_cardinalities (b := 2) card_v4

/-- No restriction is placed on the candidate extractor, even in the smallest instance. -/
example (ext : PaddedKey V4 → Bool) : ∃ T : Finset V4,
    (1 : ℝ) / 6 ≤ dist ((paddedSource T).map ext) (PMF.uniformOfFintype Bool) := by
  classical
  exact padded_no_bit_extractor ext

/-- The two-element field cannot supply the required third slope. -/
example : ¬∃ α : ZMod 2, α ≠ 0 ∧ α ≠ 1 := by decide

/-- One two-bit scheme works for all sixteen dealer inputs, hides every message,
and defeats every three-bit extractor on one of its flat high-entropy sources. -/
example : ∃ (sources : Finset V4 → PMF (Fin 4 → Bool))
    (scheme : AccessScheme (Fin 2 → Bool) (Fin 4 → Bool) Bool (fun _ => Fin 3 → Bool)),
    scheme.access = AccessStructure.all Bool ∧ scheme.sources = Set.range sources ∧
    (∀ T, (2 : ℝ) ≤ PMF.minEntropy (sources T)) ∧
    (∀ ext : (Fin 4 → Bool) → (Fin 3 → Bool), ∃ T,
      (1 : ℝ) / 6 ≤ dist ((sources T).map ext) (PMF.uniformOfFintype (Fin 3 → Bool))) := by
  obtain ⟨sources, scheme, ha, hs, _, he, hx⟩ :=
    binary_string_separation 2 (by decide)
  exact ⟨sources, scheme, ha, hs, he, hx 3 (by decide)⟩

end CslibFrontierTests.ImperfectRandomness
