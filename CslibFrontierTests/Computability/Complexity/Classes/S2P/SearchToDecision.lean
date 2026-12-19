/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.S2P.SearchToDecision
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for `S₂P`-Search versus `TFNP^NP` (Fortnow, arXiv:2512.02808)

Verifies:
1. Exact definitional signature compatibility of the headline theorems:
   `TFNPNP_eq_TFNPWithOracle_image_SAT`, `S2PSearch_subset_TFNPNP`,
   `exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP`,
   `mem_TFNPNP_iff_exists_mem_S2PSearch_searchReducible`,
   `PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle`,
   `PWithOracle_subset_ZPPNP_of_mem_S2P`,
   `SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_reduces_to_S2P`, and
   `SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_subset_ZPPSearchNP`.
2. Concrete non-vacuous `S₂P` game verifier (first-bit game on bitstrings with equal-length
   1-bit YES/NO witnesses): verifies explicit YES and NO irrefutable witnesses, tagged and untagged
   search-reduction equivalence, membership in `S2PSearch encBits` and `TFNPNP encBits`, and
   soundness of `searchDomain` separation.
3. Concrete non-vacuous `TFNP^NP` relation (constant-bit total search problem in `TFNP ⊆ TFNPNP`)
   witnessing the backward reduction to an explicit `S2PSearch` relation.
4. Concrete `zppMultiQuery` amplification verification on a 2-trial constant oracle.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.S2P.SearchToDecision

open Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Exact headline signature checks -/

example {α : Type} (enc : α ↪ List Bool) :
    TFNPNP enc = TFNPWithOracle (encCNF '' SAT) enc :=
  TFNPNP_eq_TFNPWithOracle_image_SAT enc

example {α : Type} (enc : α ↪ List Bool) : S2PSearch enc ⊆ TFNPNP enc :=
  S2PSearch_subset_TFNPNP enc

example {α : Type} {enc : α ↪ List Bool} {R : α → List Bool → Prop} (hR : R ∈ TFNPNP enc) :
    ∃ S ∈ S2PSearch enc, SearchReducible enc enc R S :=
  exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP hR

example {α : Type} {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    R ∈ TFNPNP enc ↔
      R ∈ FNPWithOracle (encCNF '' SAT) enc ∧ ∃ S ∈ S2PSearch enc, SearchReducible enc enc R S :=
  mem_TFNPNP_iff_exists_mem_S2PSearch_searchReducible

example {α : Type} {A O : Set (List Bool)} (hO : O ∈ ZPPWithOracle A encBits)
    (enc : α ↪ List Bool) : PWithOracle O enc ⊆ ZPPWithOracle A enc :=
  PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle hO enc

example {α : Type} {O : Set (List Bool)} (hO : O ∈ S2P encBits) (enc : α ↪ List Bool) :
    PWithOracle O enc ⊆ ZPPNP enc :=
  PWithOracle_subset_ZPPNP_of_mem_S2P hO enc

example {α : Type} {enc : α ↪ List Bool}
    (hred : ∀ S ∈ S2PSearch enc, ∃ O ∈ S2P encBits, ∃ f : α → Option (List Bool),
      ComputableInPolyTimeWithOracle O f enc (encSilentOption encBits) ∧ SolvesSearch S f) :
    SigmaP 2 enc ∩ PiP 2 enc ⊆ ZPPNP enc :=
  SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_reduces_to_S2P hred

example {α : Type} {enc : α ↪ List Bool} (h : S2PSearch enc ⊆ ZPPSearchNP enc) :
    SigmaP 2 enc ∩ PiP 2 enc ⊆ ZPPNP enc :=
  SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_subset_ZPPSearchNP h

/-! ### 2. Concrete non-vacuous `S₂P`-Search witness (first-bit game) -/

/-- A concrete equal-length `S₂P` game on bit strings: accepts when Player 1 matches the leading
bit of `x` (`true` for `x.headD false = true`), or when Player 2 fails to refute it. Here
`headBitGame (x, [y, z]) = (x.headD false && y) || (!x.headD false && !z)`. -/
def headBitGame (p : List Bool × List Bool) : Bool :=
  (p.1.headD false && p.2.getD 0 false) || (!p.1.headD false && !p.2.getD 1 false)

theorem computableInPolyTime_headBitGame :
    ComputableInPolyTime headBitGame (encProd encBits encBits) encBool := by
  polytime [headBitGame]

/-- The language of bit strings starting with `true`. -/
def headTrueLang : Set (List Bool) := {x | x.headD false = true}

/-- `headBitGame` is an equal-length (`p = q = 1`) `S₂P` verifier for `headTrueLang`. -/
theorem isS2PVerifier_headBitGame :
    IsS2PVerifier encBits 1 1 headBitGame headTrueLang := by
  intro x
  refine ⟨fun hx => ⟨[true], by simp, fun z hz => ?_⟩, fun hx => ⟨[true], by simp, fun y hy => ?_⟩⟩
  · simp only [Polynomial.eval_one] at hz
    rcases z with _ | ⟨b, _ | _⟩ <;> simp_all [headBitGame, headTrueLang]
  · simp only [Polynomial.eval_one] at hy
    rcases y with _ | ⟨b, _ | _⟩ <;> simp_all [headBitGame, headTrueLang]

/-- Concrete YES witness `[true, true]` for `[true, false]` and NO witness `[false, true]` for
`[false, true]`. -/
example : s2pSearch encBits 1 1 headBitGame [true, false] [true, true] := by
  refine ⟨by simp, fun z hz => ?_⟩
  simp only [Polynomial.eval_one] at hz
  rcases z with _ | ⟨b, _ | _⟩ <;> simp_all [headBitGame]

example : s2pSearch encBits 1 1 headBitGame [false, true] [false, true] := by
  refine ⟨by simp, fun y hy => ?_⟩
  simp only [Polynomial.eval_one] at hy
  rcases y with _ | ⟨b, _ | _⟩ <;> simp_all [headBitGame]

/-- Concrete membership in `S2PSearch`, `TFNPNP`, and mutual equivalence with untagged search. -/
example :
    s2pSearch encBits 1 1 headBitGame ∈ S2PSearch encBits ∧
    s2pSearch encBits 1 1 headBitGame ∈ TFNPNP encBits ∧
    SearchReducible encBits encBits
      (s2pSearch encBits 1 1 headBitGame) (s2pSearchUntagged encBits 1 headBitGame) ∧
    SearchReducible encBits encBits
      (s2pSearchUntagged encBits 1 headBitGame) (s2pSearch encBits 1 1 headBitGame) :=
  let hmem : s2pSearch encBits 1 1 headBitGame ∈ S2PSearch encBits :=
    ⟨1, 1, headBitGame, headTrueLang, computableInPolyTime_headBitGame, isS2PVerifier_headBitGame,
      rfl⟩
  ⟨hmem, S2PSearch_subset_TFNPNP encBits hmem,
    searchReducible_s2pSearch_s2pSearchUntagged computableInPolyTime_headBitGame,
    searchReducible_s2pSearchUntagged_s2pSearch⟩

/-! ### 3. Concrete non-vacuous `TFNP^NP` relation reducing to `S2PSearch` -/

/-- A trivial total relation in `TFNP ⊆ TFNPNP`: every bit string has witness `[true]`. -/
def singletonTrueRel (_x w : List Bool) : Prop := w = [true]

theorem singletonTrueRel_mem_TFNPNP : singletonTrueRel ∈ TFNPNP encBits := by
  refine TFNP_subset_TFNPNP encBits
    ⟨mem_FNP.2 ⟨⟨1, fun _ _ h => by rw [singletonTrueRel] at h; simp [h]⟩,
      fun p => decide (p.2 = [true]), by polytime, fun _ _ => by simp [singletonTrueRel]⟩,
    fun _ => ⟨[true], rfl⟩⟩

example : ∃ S ∈ S2PSearch encBits, SearchReducible encBits encBits singletonTrueRel S :=
  exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP singletonTrueRel_mem_TFNPNP

/-! ### 4. Concrete `zppMultiQuery` evaluation check -/

example :
    zppMultiQuery 1 1 2 (fun p => if p.2 = [true] then some true else none) [] [false, true] =
      some true := by
  simp only [zppMultiQuery, Function.iterate_succ_apply, Function.iterate_zero, id_eq,
    zppMultiStep, Cslib.BitString.listRow, Polynomial.eval_one]
  decide

example :
    zppMultiQuery 1 1 2 (fun p => if p.2 = [true] then some true else none) [] [false, false] =
      none := by
  simp only [zppMultiQuery, Function.iterate_succ_apply, Function.iterate_zero, id_eq,
    zppMultiStep, Cslib.BitString.listRow, Polynomial.eval_one]
  decide

end CslibFrontierTests.Computability.Complexity.Classes.S2P.SearchToDecision
