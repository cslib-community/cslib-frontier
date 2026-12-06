/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Complexity.Classes.PP.Vinodchandran
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Tests: Vinodchandran's Theorem (`PP ⊄ SIZE(n^k)`)

Concrete `module` client exercising `MA_subset_PP`, `mem_PP_image` (including valid and malformed
`encNat` words), `PWithOracle_subset_PPolyOn_of_mem_PPolyOn`,
`SharpSATExact_mem_MA_of_PP_subset_PPolyOn`, `PH_subset_MA_of_PP_subset_PPolyOn`,
`PH_subset_PP_of_PP_subset_PPolyOn`, and `exists_mem_PP_notMem_SIZE`.
-/

set_option linter.privateModule false

open Cslib Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.PP.Vinodchandran

/-- `MA ⊆ PP` places `SAT` (in `NP ⊆ MA`) into `PP`. -/
example : SAT ∈ PP encCNF :=
  MA_subset_PP (NP_subset_MA SAT.mem_NP)

/-- `mem_PP_image` lifts odd binary naturals to `PP encBits`, accepting `encNat 3` while rejecting
both even `encNat 4` and the malformed word `[false]` (not in the image of `encNat`). -/
example :
    let oddNats : Set ℕ := {n | n.testBit 0 = true}
    encNat '' oddNats ∈ PP encBits ∧
      encNat 3 ∈ encNat '' oddNats ∧
      encNat 4 ∉ encNat '' oddNats ∧
      [false] ∉ encNat '' oddNats := by
  intro oddNats
  have hoddP : oddNats ∈ P encNat :=
    ⟨fun n => n.testBit 0,
      ComputableInPolyTime.binary_testBit ComputableInPolyTime.id' (.const 0),
      fun _ => Iff.rfl⟩
  refine ⟨mem_PP_image Decoder.nat (BPP_subset_PP (P_subset_BPP hoddP)),
    ⟨3, by decide, rfl⟩, ?_, ?_⟩
  · rintro ⟨n, hn, h4⟩
    have := encNat.injective h4
    subst this
    exact absurd hn (by decide)
  · rintro ⟨n, -, hfalse⟩
    have hn0 : n = 0 := by
      have := congrArg Decoder.nat.decode hfalse
      rw [Decoder.nat.decode_enc] at this
      exact this.trans (by decide)
    subst hn0
    exact absurd hfalse (by decide)

/-- Oracle closure of `P/poly` on a concrete language in `P/poly`. -/
example : PWithOracle (0 : Language Bool) encNat ⊆ PPolyOn encNat :=
  PWithOracle_subset_PPolyOn_of_mem_PPolyOn
    (mem_PPolyOn_encBits_iff.2 PPoly.zero_mem) encNat

/-- Under `PP ⊆ P/poly`, `SharpSATExact ∈ MA`, `SAT ∈ MA`, and Kannan's `Σ₃` language lies in `PP`.
-/
example (hPP : PP encBits ⊆ PPolyOn encBits) :
    SharpSATExact ∈ MA encSharpSATTarget ∧
      SAT ∈ MA encCNF ∧
      (Kannan.language 2 : Set (List Bool)) ∈ PP encBits :=
  ⟨SharpSATExact_mem_MA_of_PP_subset_PPolyOn hPP,
    PH_subset_MA_of_PP_subset_PPolyOn hPP (SigmaP_subset_PH 1 (SigmaP_one ▸ SAT.mem_NP)),
    PH_subset_PP_of_PP_subset_PPolyOn hPP
      (SigmaP_subset_PH 3 (Kannan.language_mem_SigmaP_three 2))⟩

/-- Vinodchandran's theorem instantiated at fixed exponents `k = 0`, `k = 1`, and `k = 2`. -/
example :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧
      ∀ c, L ∉ SIZE fun n => c * (n + 1) ^ 0) ∧
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧
      ∀ c, L ∉ SIZE fun n => c * (n + 1) ^ 1) ∧
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧
      L ∉ SIZE fun n => 10 * (n + 1) ^ 2) := by
  refine ⟨exists_mem_PP_notMem_SIZE 0, exists_mem_PP_notMem_SIZE 1, ?_⟩
  obtain ⟨L, hLPP, hLnot⟩ := exists_mem_PP_notMem_SIZE 2
  exact ⟨L, hLPP, hLnot 10⟩

end CslibFrontierTests.Computability.Complexity.Classes.PP.Vinodchandran
