/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Generic
public import CslibFrontier.Crypto.Protocols.SecretSharing.Replicated
public import CslibFrontier.Crypto.Protocols.SecretSharing.Replicated.PRSS
public import Mathlib.Data.ZMod.Basic

/-!
# Concrete Witnesses for Replicated / CNF Secret Sharing, Local Multiplication, and PRSS/PRZS

Non-vacuity witnesses exercising:

* `(n = 3, t = 1)` threshold replicated secret sharing over `ZMod 7`: share counts (`C(3, 1) = 3`,
  `C(2, 1) = 2`, alphabet size `49`), exact authorized reconstruction, unqualified perfect privacy,
  zero-communication local multiplication `5 * 4 = 6 (mod 7)`, and exact uniformity on
  `zeroSumSubgroup {0} (ZMod 7)`.
* A genuinely non-threshold 4-party monotone access structure `{{0, 1}, {0, 2}, {1, 2, 3}}` over
  `ZMod 7`: maximal unqualified sets `{{0, 3}, {1, 2}, {1, 3}, {2, 3}}`, heterogeneous per-party
  share counts `(3, 2, 2, 1)`, exact reconstruction, and exact privacy.
* Word-level PRSS and PRZS over `(3, 1)` threshold sharing with a concrete family: exact
  `przsThresholdBoolWeights` values on `T = {0}` and the malformed-query guards of
  `prssWordSecret`, `przsWordShare`, and `przsThresholdIdealOracle`.
-/

public section

namespace CslibFrontierTests.Crypto.ReplicatedSecretSharing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF

/-- The `(3, 1)` threshold access structure (any 2 of 3 parties reconstruct, any 1 learns
nothing). -/
abbrev witness31Access : AccessStructure (Fin 3) := AccessStructure.threshold (Fin 3) 2

/-- Non-vacuity witness for `(n = 3, t = 1)` over `ZMod 7`: verifies `C(3, 1) = 3` total shares,
`C(2, 1) = 2` shares per party (`|Share| = 49`), authorized reconstruction on `{0, 1}`,
unauthorized privacy on `{0}`, exact zero-communication local multiplication `5 * 4 = 6 (mod 7)`
with `2 * 1 < 3`, and single-hop hidden-set count `1`. -/
theorem witness_threshold_3_1_zmod7 :
    let S := replicatedUniformAccessScheme witness31Access (ZMod 7) (by decide)
    (maxUnqual witness31Access).card = 3 ∧
      (∀ i : Fin 3, ((maxUnqual witness31Access).filter (i ∉ ·)).card = 2) ∧
      (∀ i : Fin 3, Fintype.card (ReplicatedShare witness31Access (ZMod 7) i) = 49) ∧
      (hiddenShares witness31Access ({0} : Finset (Fin 3))).card = 1 ∧
      (∃ (x y : maxUnqual witness31Access → ZMod 7),
        (∑ T : maxUnqual witness31Access, x T) = 5 ∧
        (∑ T : maxUnqual witness31Access, y T) = 4 ∧
        replicatedReconstruct witness31Access ({0, 1} : Finset (Fin 3))
          (fun i => replicatedShareOfAdditive witness31Access x i.val) = 5 ∧
        (∑ i : Fin 3, rssLocalMulShare (n := 3) (t := 1) (by decide) i
          (replicatedShareOfAdditive witness31Access x i)
          (replicatedShareOfAdditive witness31Access y i)) = (6 : ZMod 7)) ∧
      (∀ s₀ s₁ : ZMod 7,
        S.viewDist (uniformOfFintype _) {0} s₀ = S.viewDist (uniformOfFintype _) {0} s₁) := by
  intro S
  have hcard : (maxUnqual witness31Access).card = 3 := by
    simpa [witness31Access] using maxUnqual_threshold_card (n := 3) (t := 1) (by decide)
  have hparty : ∀ i : Fin 3, ((maxUnqual witness31Access).filter (i ∉ ·)).card = 2 := fun i => by
    simpa [witness31Access] using replicated_threshold_partyShare_card (n := 3) (t := 1) i
  have halph : ∀ i : Fin 3, Fintype.card (ReplicatedShare witness31Access (ZMod 7) i) = 49 :=
    fun i => by
      rw [replicated_shareAlphabet_card, hparty i, ZMod.card]
      rfl
  have hhid : (hiddenShares witness31Access ({0} : Finset (Fin 3))).card = 1 := by
    simpa [witness31Access] using
      hiddenShares_threshold_card_eq_one (n := 3) (t := 1) (B := {0}) (by decide)
  let x : maxUnqual witness31Access → ZMod 7 := fun T =>
    if T.val = {0} then 1 else if T.val = {1} then 2 else 2
  let y : maxUnqual witness31Access → ZMod 7 := fun T =>
    if T.val = {0} then 3 else if T.val = {1} then 1 else 0
  have hmu : maxUnqual witness31Access = {{0}, {1}, {2}} := by decide
  have hsumx : ∑ T : maxUnqual witness31Access, x T = 5 := by
    rw [Finset.sum_coe_sort _
      (fun T => if T = {0} then (1 : ZMod 7) else if T = {1} then 2 else 2), hmu]
    decide
  have hsumy : ∑ T : maxUnqual witness31Access, y T = 4 := by
    rw [Finset.sum_coe_sort _
      (fun T => if T = {0} then (3 : ZMod 7) else if T = {1} then 1 else 0), hmu]
    decide
  refine ⟨hcard, hparty, halph, hhid, ⟨x, y, hsumx, hsumy, ?_, ?_⟩, fun s₀ s₁ => ?_⟩
  · rw [replicatedReconstruct_ofAdditive witness31Access x (by decide), hsumx]
  · rw [rss_local_mul_of_two_mul_lt (n := 3) (t := 1) (by decide) x y, hsumx, hsumy]
    decide
  · exact S.viewDist_eq_of_not_authorized (Set.mem_singleton _)
      (show ¬ witness31Access.authorized {0} by decide) s₀ s₁

/-- Non-vacuity witness for ideal PRZS uniformity over `ZMod 7` with `(n = 3, t = 1)` and `B = {0}`:
verifies `Fintype.card (zeroSumSubgroup {0} (ZMod 7)) = 7`, concrete zero-sum membership
`![0, 3, 4] ∈ zeroSumSubgroup {0} (ZMod 7)` vs non-membership
`![1, 3, 3] ∉ zeroSumSubgroup {0} (ZMod 7)`, and exact uniformity on
`zeroSumSubgroup {0} (ZMod 7)`. -/
theorem witness_przsThreshold_ideal_3_1_zmod7 :
    let B : Finset (Fin 3) := {0}
    let T : maxUnqual (AccessStructure.threshold (Fin 3) 2) :=
      ⟨B, mem_maxUnqual_threshold (n := 3) (t := 1) (by decide)⟩
    Fintype.card (zeroSumSubgroup B (ZMod 7)) = 7 ∧
      (![0, 3, 4] : Fin 3 → ZMod 7) ∈ zeroSumSubgroup B (ZMod 7) ∧
      (![1, 3, 3] : Fin 3 → ZMod 7) ∉ zeroSumSubgroup B (ZMod 7) ∧
      (uniformOfFintype (ZMod 7)).map (fun r =>
          (⟨fun i => przsThresholdWeights T i • r,
            ⟨fun i hi => by
                dsimp only
                rw [przsThresholdWeights_eq_zero_of_mem T hi, zero_smul],
              by rw [← Finset.sum_smul, przsThresholdWeights_sum_eq_zero T,
                zero_smul]⟩⟩ : zeroSumSubgroup B (ZMod 7))) =
        uniformOfFintype (zeroSumSubgroup B (ZMod 7)) := by
  intro B _
  refine ⟨?_, ?_, ?_,
    przsThreshold_ideal_eq_uniformZeroSum (t := 1) (G := ZMod 7) (B := B) (by decide)⟩
  · decide
  · decide
  · decide

/-- Minimal authorized generating sets `{{0, 1}, {0, 2}, {1, 2, 3}}` for a 4-party non-threshold
monotone access structure (`P₀` with either `P₁` or `P₂`, or `{P₁, P₂, P₃}` together). -/
@[expose] def witnessNonThreshGenerators : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 2, 3}}

/-- Non-threshold 4-party monotone access structure generated by `{{0, 1}, {0, 2}, {1, 2, 3}}`. -/
abbrev witnessNonThreshAccess : AccessStructure (Fin 4) :=
  AccessStructure.ofSets (witnessNonThreshGenerators : Set (Finset (Fin 4)))

/-- `witnessNonThreshAccess` is genuinely non-threshold: `{0, 1}` of size `2` is authorized while
`{0, 3}` of size `2` is not. -/
theorem witnessNonThreshAccess_ne_threshold (k : ℕ) :
    witnessNonThreshAccess ≠ AccessStructure.threshold (Fin 4) k := by
  intro h
  have h01 : witnessNonThreshAccess.authorized ({0, 1} : Finset (Fin 4)) := by decide
  have h03 : ¬ witnessNonThreshAccess.authorized ({0, 3} : Finset (Fin 4)) := by decide
  rw [h, AccessStructure.threshold_authorized_iff] at h01 h03
  have hc1 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc3 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
  omega

/-- Non-vacuity witness for the non-threshold 4-party monotone access structure over `ZMod 7`:
verifies exact maximal unqualified sets `{{0, 3}, {1, 2}, {1, 3}, {2, 3}}` (`4` total shares),
heterogeneous per-party share counts `(3, 2, 2, 1)`, authorized reconstruction on `{0, 1}` and
`{1, 2, 3}`, and exact perfect privacy on unauthorized coalitions `{0, 3}` and `{1, 2}`. -/
theorem witness_nonThreshold_4party_zmod7 :
    let S := replicatedUniformAccessScheme witnessNonThreshAccess (ZMod 7) (by decide)
    (∀ k : ℕ, witnessNonThreshAccess ≠ AccessStructure.threshold (Fin 4) k) ∧
      maxUnqual witnessNonThreshAccess = {{0, 3}, {1, 2}, {1, 3}, {2, 3}} ∧
      (maxUnqual witnessNonThreshAccess).card = 4 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((0 : Fin 4) ∉ ·)).card = 3 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((1 : Fin 4) ∉ ·)).card = 2 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((2 : Fin 4) ∉ ·)).card = 2 ∧
      ((maxUnqual witnessNonThreshAccess).filter ((3 : Fin 4) ∉ ·)).card = 1 ∧
      (∀ (r : ReplicatedKey witnessNonThreshAccess (ZMod 7)) (s : ZMod 7),
        S.reconstruct {0, 1} (S.view {0, 1} r s) = s ∧
        S.reconstruct {1, 2, 3} (S.view {1, 2, 3} r s) = s) ∧
      (∀ s₀ s₁ : ZMod 7,
        S.viewDist (uniformOfFintype _) {0, 3} s₀ = S.viewDist (uniformOfFintype _) {0, 3} s₁ ∧
        S.viewDist (uniformOfFintype _) {1, 2} s₀ = S.viewDist (uniformOfFintype _) {1, 2} s₁) := by
  intro S
  refine ⟨witnessNonThreshAccess_ne_threshold, by decide, by decide, by decide, by decide,
    by decide, by decide, fun r s => ?_, fun s₀ s₁ => ?_⟩
  · exact ⟨S.reconstruct_view_eq_secret r s
        (show witnessNonThreshAccess.authorized {0, 1} by decide),
      S.reconstruct_view_eq_secret r s
        (show witnessNonThreshAccess.authorized {1, 2, 3} by decide)⟩
  · exact ⟨S.viewDist_eq_of_not_authorized (Set.mem_singleton _)
        (show ¬ witnessNonThreshAccess.authorized {0, 3} by decide) s₀ s₁,
      S.viewDist_eq_of_not_authorized (Set.mem_singleton _)
        (show ¬ witnessNonThreshAccess.authorized {1, 2} by decide) s₀ s₁⟩

/-- Concrete boundary witness for word-level PRSS/PRZS on `(n = 3, t = 1)` threshold sharing with
the concrete family `fun key _ => key`: the threshold PRZS Boolean weights on `T = {0}` are exactly
`(false, true, true)` for parties `(0, 1, 2)`, and the malformed-query guard returns `[]` for a
length-`1` query at security parameter `2` in `prssWordSecret`, `przsWordShare`, and
`przsThresholdIdealOracle`. -/
theorem witness_word_prss_przs_boundary_3_1
    (keys : maxUnqual witness31Access → BitString 2) (keysVis : List Bool)
    (table : BitString 2 → zeroSumSubgroup ({0} : Finset (Fin 3)) (BitString 2)) (i : Fin 3) :
    let T : maxUnqual (AccessStructure.threshold (Fin 3) 2) :=
      ⟨{0}, mem_maxUnqual_threshold (n := 3) (t := 1) (by decide)⟩
    (przsThresholdBoolWeights T 0, przsThresholdBoolWeights T 1, przsThresholdBoolWeights T 2) =
        (false, true, true) ∧
      prssWordSecret (fun key _ => key) witness31Access 2 keys [true] = [] ∧
      przsWordShare (fun key _ => key) witness31Access (przsThresholdBoolWeights (t := 1)) 2 keys
        i [true] = [] ∧
      przsThresholdIdealOracle (fun key _ => key) ({0} : Finset (Fin 3)) 2 keysVis table i
        [true] = [] := by
  intro T
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [prssWordSecret, przsWordShare, przsThresholdIdealOracle]

end CslibFrontierTests.Crypto.ReplicatedSecretSharing
