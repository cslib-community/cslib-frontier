/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.Protocol.Balancing

/-!
# Tests for Protocol Tree Balancing and Depth-vs-Leaf-Count Equivalence

Concrete checks exercising `Protocol.exists_balanced` and
`Protocol.ecomplexity_toNat_le_two_add_six_mul_log_minLeafCount`.
-/

namespace CslibFrontierTests.Computability.Communication.Protocol.Balancing

open Cslib Cslib.Communication

example :
    let sampleProtocol : Protocol Bool Bool (Fin 3) :=
      .alice id (.output 0) (.bob id (.output 1) (.output 2))
    sampleProtocol.leafCount = 3 ∧ sampleProtocol.depth = 2 :=
  ⟨rfl, rfl⟩

example :
    let sampleProtocol : Protocol Bool Bool (Fin 3) :=
      .alice id (.output 0) (.bob id (.output 1) (.output 2))
    ∃ p' : Protocol Bool Bool (Fin 3),
      (∀ x y, p'.run x y = sampleProtocol.run x y) ∧
      (p'.leafCount : ℝ) ≤ (sampleProtocol.leafCount : ℝ) ^ (1 + (1 : ℝ)) ∧
      (p'.depth : ℝ) ≤ 2 + 3 * 2 * Real.log (sampleProtocol.leafCount : ℝ) :=
  (Protocol.alice id (.output 0) (.bob id (.output 1) (.output 2))).exists_balanced
    le_rfl (by norm_num)

/-- Concrete instantiation of `Protocol.ecomplexity_toNat_le_two_add_six_mul_log_minLeafCount` on
the equality relation of a 3-leaf protocol. -/
example :
    let sampleProtocol : Protocol Bool Bool (Fin 3) :=
      .alice id (.output 0) (.bob id (.output 1) (.output 2))
    let R : Bool → Bool → Fin 3 → Prop := fun x y z => sampleProtocol.run x y = z
    (Protocol.ecomplexity R Set.univ Set.univ).toNat ≤
      2 + 6 * Real.log ((Protocol.minLeafCount R Set.univ Set.univ).toNat : ℝ) := by
  intro sampleProtocol R
  have hle : Protocol.minLeafCount R Set.univ Set.univ ≤ (sampleProtocol.leafCount : ℕ∞) :=
    Protocol.minLeafCount_le_leafCount (fun _ _ _ _ => rfl)
  have hfin : Protocol.minLeafCount R Set.univ Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  exact Protocol.ecomplexity_toNat_le_two_add_six_mul_log_minLeafCount hfin

end CslibFrontierTests.Computability.Communication.Protocol.Balancing
