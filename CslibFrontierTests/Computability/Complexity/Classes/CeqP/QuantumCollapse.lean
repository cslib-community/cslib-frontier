/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.CeqP.QuantumCollapse
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Complexity.Classes.PP.Vinodchandran
import CslibFrontier.Computability.Complexity.Classes.S2P
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Tests for `CeqP.QuantumCollapse`

Concrete strict-`module` client exercising `mem_CeqP_image` (on valid and malformed `encNat`
words), the 5-way `P/poly` equivalences, the `MA` collapses under `PP ⊆ P/poly`, the
`SharpSATExact` and `ZPP^A ⊆ BPP^A` oracle inclusions, and the Köbler–Watanabe collapse
`NP ⊆ P/poly ⇒ PH = ZPP^NP`.
-/

open Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- `mem_CeqP_image` lifts a concrete `P ⊆ C=P` set over `encNat` to `C=P` on bitstrings while
rejecting both valid non-members (`encNat 4`) and malformed words (`[false]`). -/
example :
    let oddNats : Set ℕ := {n | n.testBit 0 = true}
    encNat '' oddNats ∈ CeqP encBits ∧
      encNat 3 ∈ encNat '' oddNats ∧
      encNat 4 ∉ encNat '' oddNats ∧
      [false] ∉ encNat '' oddNats := by
  intro oddNats
  have hodd : oddNats ∈ P encNat :=
    ⟨fun n => n.testBit 0,
      ComputableInPolyTime.binary_testBit ComputableInPolyTime.id' (.const 0),
      fun _ => Iff.rfl⟩
  refine ⟨mem_CeqP_image Decoder.nat (coNP_subset_CeqP (P_subset_coNP hodd)),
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

/-- Chaining the counting non-uniform collapse equivalences from `C=P ⊆ P/poly`. -/
public theorem ceqP_collapse_chain (hCeq : CeqP encBits ⊆ PPolyOn encBits) :
    coCeqP encBits ⊆ PPolyOn encBits ∧
      NQP encBits ⊆ PPolyOn encBits ∧
      PWithPPOracle encBits ⊆ PPolyOn encBits ∧
      SharpSATExact ∈ PPolyOn encSharpSATTarget := by
  have hPP := CeqP_subset_PPolyOn_iff_PP_subset_PPolyOn.mp hCeq
  exact ⟨coCeqP_subset_PPolyOn_iff_PP_subset_PPolyOn.mpr hPP,
    NQP_subset_PPolyOn_iff_PP_subset_PPolyOn.mpr hPP,
    PWithPPOracle_subset_PPolyOn_iff_PP_subset_PPolyOn.mpr hPP,
    SharpSATExact_mem_PPolyOn_iff_PP_subset_PPolyOn.mpr hPP⟩

/-- Under `PP ⊆ P/poly`, `PP`, `PH`, `P^PP`, and `QMA` all collapse to `MA`. -/
example (hPP : PP encBits ⊆ PPolyOn encBits) :
    PP encCNF = MA encCNF ∧
      PH encCNF = MA encCNF ∧
      PWithPPOracle encCNF = MA encCNF ∧
      QMA encCNF = MA encCNF :=
  ⟨PP_eq_MA_of_PP_subset_PPolyOn hPP,
    PH_eq_MA_of_PP_subset_PPolyOn hPP,
    PWithPPOracle_eq_MA_of_PP_subset_PPolyOn hPP,
    QMA_eq_MA_of_PP_subset_PPolyOn hPP⟩

/-- Concrete counting-oracle and probabilistic-oracle inclusions on `SAT`. -/
example :
    SAT ∈ NPWithOracle (encSharpSATTarget '' SharpSATExact) encCNF ∧
      encCNF '' SAT ∈ PWithOracle (encSharpSATTarget '' SharpSATExact) encBits ∧
      SAT ∈ BPPWithOracle (encSharpSATTarget '' SharpSATExact) encCNF :=
  ⟨PP_subset_NPWithOracle_image_SharpSATExact encCNF
      (MA_subset_PP (NP_subset_MA SAT.mem_NP)),
    image_SAT_mem_PWithOracle_image_SharpSATExact,
    ZPPWithOracle_subset_BPPWithOracle _ encCNF
      (S2P_subset_ZPPWithOracle_image_SharpSATExact encCNF
        (MA_subset_S2P (NP_subset_MA SAT.mem_NP)))⟩

/-- Köbler–Watanabe / Cai collapse instantiated on `encBits` and `encCNF`. -/
example (hNP : NP encBits ⊆ PPolyOn encBits) :
    PH encBits = ZPPNP encBits ∧
      PH encCNF = ZPPWithOracle (encCNF '' SAT) encCNF :=
  ⟨PH_eq_ZPPNP_of_NP_subset_PPoly hNP,
    (PH_eq_ZPPNP_of_NP_subset_PPoly (enc := encCNF) hNP).trans
      (ZPPNP_eq_ZPPWithOracle_image_SAT encCNF)⟩
