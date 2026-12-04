/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: local-only (checked client for CslibFrontier.Computability.MCSP.SuperTwoN)

import CslibFrontier.Computability.MCSP.SuperTwoN
import CslibFrontier.Computability.MCSP.AdaptiveWitnesses

set_option linter.privateModule false

namespace Cslib.MCSP.Tests.SuperTwoN

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.SuperTwoN

example (m : ℕ) (hm : 13 ≤ m) (a : BitString m) (b0 : Bool) (c d : BitString m) :
    mcspSquare m (MCSP.truthTable m (rankOneQuad a b0 c d)) = true :=
  mcspSquare_accepts_rankOneQuad m hm a b0 c d

example (m : ℕ) (hm : 13 ≤ m) :
    210 * (2 * 2 ^ m) + 2 * 2 ^ m ≤
      210 * (complexity interpretation (single (mcspSquare m)) +
        2 * descriptionBitBound m + 1) + 17 * descriptionBitBound m :=
  mcspSquare_quad_super_twoN_ports m hm

example : 8630785718 ≤ complexity interpretation (single (mcspSquare 32)) :=
  mcspSquare_32_super_twoN

example (a b : Bool) : ∃ T : BitString (2 ^ 32),
    mcspSquare 32 T = true ∧ (∀ k : Fin (2 ^ 32), k.val < 159 → T k = false) ∧
      T 159 = a ∧ T 160 = b := by
  let embed : Fin 159 ↪ Fin (2 ^ 32) :=
    ⟨fun k => ⟨k.val, k.isLt.trans (by decide)⟩,
      fun _ _ h => Fin.ext (congrArg (fun k : Fin (2 ^ 32) => k.val) h)⟩
  let pins := Finset.univ.map embed
  have hc : pins.card ≤ 159 := by simp [pins]
  have hfree (k : Fin (2 ^ 32)) (hk : 159 ≤ k.val) : k ∉ pins := by
    intro hm
    obtain ⟨j, _, he⟩ := Finset.mem_map.mp hm
    rw [← he] at hk
    exact (Nat.not_lt_of_ge hk) j.isLt
  obtain ⟨T, hYes, hpin, h₀, h₁⟩ := AdaptiveWitnesses.exists_yes_agree_on_pins_and_pair_32
    pins (fun _ => false) hc 159 160 (hfree 159 (by decide)) (hfree 160 (by decide))
    (by decide) a b
  refine ⟨T, hYes, ?_, h₀, h₁⟩
  intro k hk
  exact hpin k (Finset.mem_map.mpr ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)

end Cslib.MCSP.Tests.SuperTwoN
