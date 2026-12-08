/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Complexity.Classes.NP.Image

/-!
# Tests for `S2P.ZPPNP`

Concrete non-vacuity and public-API client checks for `ZPPNP`, Cai's theorem (`S₂P ⊆ ZPP^NP` and
its relativized verifier form), `MA ⊆ ZPP^NP`, `BPP ⊆ ZPP^NP`, and the unconditional
fixed-polynomial circuit lower bounds in `ZPP^NP`.
-/

namespace CslibFrontierTests.S2PZPPNP

open Cslib Cslib.Complexity Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- Concrete membership, complement closure, `SAT`-oracle collapse, and `Σ₂ ∩ Π₂` placement on the
empty bit-string language. -/
public theorem empty_mem_ZPPNP_chain :
    (∅ : Set (List Bool)) ∈ ZPPNP encBits ∧
    (∅ : Set (List Bool))ᶜ ∈ ZPPNP encBits ∧
    (∅ : Set (List Bool)) ∈ ZPPWithOracle (encCNF '' SAT) encBits ∧
    (∅ : Set (List Bool)) ∈ SigmaP 2 encBits ∩ PiP 2 encBits := by
  have hP : (∅ : Set (List Bool)) ∈ P encBits :=
    ⟨fun _ => false, by fun_prop, fun _ => ⟨False.elim, Bool.noConfusion⟩⟩
  have hZPPNP : (∅ : Set (List Bool)) ∈ ZPPNP encBits := P_subset_ZPPNP encBits hP
  refine ⟨hZPPNP, compl_mem_ZPPNP_iff.2 hZPPNP,
    (ZPPNP_eq_ZPPWithOracle_image_SAT encBits).subset hZPPNP,
    ZPPNP_subset_SigmaP_two_inter_PiP_two encBits hZPPNP⟩

/-- Concrete witness for Cai's theorem (`S2P_subset_ZPPNP` and the relativized verifier form
`exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier`) and inclusion chain
`BPP ⊆ MA ⊆ S₂P ⊆ ZPP^NP`. -/
example :
    (encCNF '' SAT : Set (List Bool)) ∈ ZPPNP encBits ∧
    (∃ O' ∈ NPWithOracle (∅ : Set (List Bool)) encBits,
      (∅ : Set (List Bool)) ∈ ZPPWithOracle O' encBits) ∧
    BPP encBits ⊆ ZPPNP encBits ∧
    MA encBits ⊆ ZPPNP encBits := by
  have hS : IsS2PVerifier encBits 0 0 (fun _ : List Bool × List Bool => false) ∅ := by
    intro w
    refine ⟨fun hw => hw.elim, fun _ => ⟨[], by simp, fun _ _ => rfl⟩⟩
  have hV : ComputableInPolyTimeWithOracle (∅ : Set (List Bool))
      (fun _ : List Bool × List Bool => false) (encProd encBits encBits) encBool :=
    (ComputableInPolyTime.const false).computableInPolyTimeWithOracle ∅
  exact ⟨S2P_subset_ZPPNP encBits (NP_subset_S2P image_SAT_mem_NP),
    exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier hV hS,
    BPP_subset_ZPPNP encBits, MA_subset_ZPPNP encBits⟩

/-- Non-vacuity of the unconditional fixed-polynomial circuit lower bounds in `ZPP^NP`: the empty
language lies in `ZPP^NP` with 1-gate circuits, yet `ZPP^NP` escapes `SIZE(c * (n + 1) ^ 2)` for
every `c`. -/
example (c : ℕ) :
    ((0 : Language Bool) : Set (List Bool)) ∈ ZPPNP encBits ∧
    (0 : Language Bool) ∈ SIZE (fun n => 1 * (n + 1) ^ 2) ∧
    (¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ ZPPNP encBits →
      L ∈ SIZE fun n => c * (n + 1) ^ 2) := by
  refine ⟨?_, ?_,
    fun h => let ⟨L, hL, hS⟩ := exists_mem_ZPPNP_notMem_SIZE 2; hS c (h L hL)⟩
  · exact P_subset_ZPPNP encBits
      ⟨fun _ => false, by fun_prop, fun _ => ⟨False.elim, Bool.noConfusion⟩⟩
  · intro n
    have hslice : (0 : Language Bool).slice n = fun _ => false := by
      funext x
      simp [Language.slice]
    rw [hslice, complexity_const]
    exact Nat.one_le_iff_ne_zero.2 (by positivity)

end CslibFrontierTests.S2PZPPNP
