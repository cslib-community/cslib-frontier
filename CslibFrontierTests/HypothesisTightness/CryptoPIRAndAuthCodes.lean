/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.AuthCodes.EntropyBounds
public import CslibFrontier.Crypto.Primitives.BlockCipher.LengthPrependedCBCMAC
public import CslibFrontier.Crypto.Primitives.BlockCipher.Modes
public import CslibFrontier.Crypto.Protocols.PIR.GeneralCover
import CslibFrontier.Crypto.Protocols.PIR.SingleServer
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hypothesis-Tightness Counterexamples: PIR, Authentication Codes, and Block-Cipher Modes

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of the
headline cryptography theorems in `PIR/GeneralCover.lean`, `AuthCodes/EntropyBounds.lean`,
`BlockCipher/Modes.lean`, and `BlockCipher/LengthPrependedCBCMAC.lean` (while keeping all remaining
hypotheses intact) falsifies the conclusion.

## Necessity Counterexample Matrix

* `Cslib.Crypto.Protocols.PIR` (`GeneralCover.lean`):
  * `ExactRadiusOneCover.indexedCommunication_indexedScheme_eq` drop `hD : 0 < Fintype.card D`:
    `pir_exactRadiusOneCover_comm_eq_drop_card_pos` (`D = Empty, S = Unit, ι = Fin 2`).
  * `ExactRadiusOneCover.ofHammingDist` drop `hinj : Function.Injective c`:
    `pir_exactRadiusOneCover_drop_injective` (`S = Fin 2, D = Fin 1`).
  * `hasIndexedScheme_of_hammingDist` drop `hc : ∀ w, ∃ s, hammingDist (c s) w ≤ 1`:
    `pir_hasIndexedScheme_drop_cover` (`S = Unit, D = Fin 2, ℓ = 10, n = 100`).
  * `hasIndexedScheme_of_hammingDist` drop `h : n ≤ ℓ ^ Fintype.card D`:
    `pir_hasIndexedScheme_drop_n_le_pow` (`S = Unit, D = Fin 1, ℓ = 1, n = 4`).
* `Cslib.Crypto.Primitives.AuthCodes` (`EntropyBounds.lean`):
  * `impersonationProb_ge_card_div` drop `encode_injective`:
    `authCode_impersonation_card_div_drop_injective` (`S = M = K = Fin 2`).
  * `impersonationProb_ge_rpow_neg_mutualInfo` drop valid-support joint law:
    `authCode_impersonation_mutualInfo_drop_valid_support` (`S = Unit, M = K = Fin 2`).
  * `substitutionProb_ge_rpow_neg_conditionalEntropy` drop `[Nontrivial S]`:
    `authCode_substitution_drop_nontrivial_source` (`S = Unit, M = Fin 2, K = Unit`).
  * `substitutionProb_ge_rpow_neg_conditionalEntropy` drop `encode_injective`:
    `authCode_substitution_drop_injective` (`S = Bool, M = Fin 2, K = Unit`).
  * `impersonationProb_of_isPairwiseIndependentHash` drop `IsPairwiseIndependentHash c.tag`:
    `authCode_pairwiseIndep_impersonation_drop_hash` (`S = T = Bool, K = Bool × Bool`).
  * `max_deceptionProb_of_isPairwiseIndependentHash` drop `|K| = |T| ^ 2`:
    `authCode_maxDeception_drop_key_card` (`S = T = Bool, K = (Bool × Bool) × Bool`).
* `Cslib.Crypto` (`Modes.lean` & `LengthPrependedCBCMAC.lean`):
  * `advantage_cbcPredictableIVGame_eq_one` drop `Function.Injective f`:
    `cbcPredictableIV_drop_injective` (`n = 1`, constant `f`).
  * `advantage_cbcPredictableIVGame_eq_one` drop `m₀ ≠ m₁`:
    `cbcPredictableIV_drop_ne` (`n = 1, f = id, m₀ = m₁ = 0`).
  * `advantage_xorEvalPoints_eq_zero` drop `Function.Injective pts`:
    `xorEvalPoints_drop_injective` (`n = 1, ι = Fin 2`, repeated evaluation point).
  * `not_isPrefix_prependLength` drop `Function.Injective encodeLength`:
    `prependLength_not_isPrefix_drop_injective` (`n = 1, L = 1`, constant length block).
  * `not_isPrefix_prependLength` drop `x ≠ y`:
    `prependLength_not_isPrefix_drop_ne` (`n = 1, L = 0, x = y`).
  * `abs_lengthPrependedUniformFunctionSuccess_sub_lengthPrependedIdealSuccess_le` drop
    `Function.Injective encodeLength`:
    `lengthPrependedCbcMac_security_drop_injective` (`n = 4, q = 2, L = 1`).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

/-! ### 1. Private Information Retrieval (`PIR/GeneralCover.lean`) -/

section PIRGeneralCover

open Cslib.Crypto.Protocols.PIR

/-- Necessity of `hD : 0 < Fintype.card D` in
`ExactRadiusOneCover.indexedCommunication_indexedScheme_eq`: on `D = Empty`, `S = Unit`, and
`ι = Fin 2`, the raw communication is `1` bit whereas the `d ≥ 1` formula evaluates to
`1 + (1 + 0 * 1) * 2 = 3`. -/
theorem pir_exactRadiusOneCover_comm_eq_drop_card_pos :
    ¬ (0 < Fintype.card Empty) ∧
    ∃ K : ExactRadiusOneCover Unit Empty,
      indexedCommunication Unit (fun _ => Empty → Fin 2 → Bool)
        (fun s => Bool × (K.AssignedNeighbour s → Fin 2 → Bool)) ≠
      Fintype.card Unit +
        (2 ^ Fintype.card Empty + (Fintype.card Empty - 1) * Fintype.card Unit) *
          Fintype.card (Fin 2) := by
  let K : ExactRadiusOneCover Unit Empty :=
    { code := fun _ => Empty.elim
      assign := fun _ => ()
      assign_code := fun _ => rfl
      hammingDist_assign_le_one := fun w => by
        have hw : w = Empty.elim := funext fun x => x.elim
        rw [hw, hammingDist_self]
        exact Nat.zero_le 1 }
  refine ⟨by decide, K, ?_⟩
  rw [K.indexedCommunication_indexedScheme (Fin 2)]
  simp

/-- Necessity of `hinj : Function.Injective c` for building an `ExactRadiusOneCover`: the
constant code `c : Fin 2 → Fin 1 → Bool` covers `{0, 1}^1` within radius `1`, yet no
`ExactRadiusOneCover` has `code = c`. -/
theorem pir_exactRadiusOneCover_drop_injective :
    ∃ c : Fin 2 → Fin 1 → Bool,
      0 < Fintype.card (Fin 1) ∧
      (∀ w, ∃ s, hammingDist (c s) w ≤ 1) ∧
      ¬ Function.Injective c ∧
      ¬ ∃ K : ExactRadiusOneCover (Fin 2) (Fin 1), K.code = c := by
  let c : Fin 2 → Fin 1 → Bool := fun _ _ => false
  refine ⟨c, by decide, fun w => ⟨0, by
      change (Finset.univ.filter fun l : Fin 1 => false ≠ w l).card ≤ 1
      exact (Finset.card_filter_le _ _).trans_eq (by decide)⟩,
    fun hinj => absurd (hinj (a₁ := 0) (a₂ := 1) rfl) (by decide), ?_⟩
  rintro ⟨K, hK⟩
  have hinj := K.code_injective
  rw [hK] at hinj
  exact absurd (hinj (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Necessity of `hc : ∀ w, ∃ s, hammingDist (c s) w ≤ 1` in `hasIndexedScheme_of_hammingDist`:
with `S = Unit`, `D = Fin 2`, `c () = fun _ => false`, `ℓ = 10`, and `n = 100 ≤ 10 ^ 2`, all
other hypotheses hold yet the budget `1 + (4 + 1) * 10 = 51 < 100` violates the single-server
lower bound `hasIndexedScheme_one_iff`. -/
theorem pir_hasIndexedScheme_drop_cover :
    ∃ c : Unit → Fin 2 → Bool,
      0 < Fintype.card (Fin 2) ∧ Function.Injective c ∧ 100 ≤ 10 ^ Fintype.card (Fin 2) ∧
      ¬ (∀ w, ∃ s, hammingDist (c s) w ≤ 1) ∧
      ¬ HasIndexedScheme (Fin 100) (Fintype.card Unit)
          (Fintype.card Unit +
            (2 ^ Fintype.card (Fin 2) + (Fintype.card (Fin 2) - 1) * Fintype.card Unit) * 10) := by
  refine ⟨fun _ _ => false, by decide, fun _ _ _ => rfl, by decide, ?_, ?_⟩
  · intro hc
    obtain ⟨⟨⟩, h⟩ := hc (fun _ => true)
    exact absurd h (by decide)
  · simp only [Fintype.card_unit, Fintype.card_fin]
    rw [hasIndexedScheme_one_iff, Fintype.card_fin]
    omega

/-- Necessity of `h : n ≤ ℓ ^ Fintype.card D` in `hasIndexedScheme_of_hammingDist`: with
`S = Unit`, `D = Fin 1`, `c () = fun _ => false` (an injective radius-`1` cover), `ℓ = 1`, and
`n = 4 > 1 ^ 1`, the budget `1 + (2 + 0) * 1 = 3 < 4` violates `hasIndexedScheme_one_iff`. -/
theorem pir_hasIndexedScheme_drop_n_le_pow :
    ∃ c : Unit → Fin 1 → Bool,
      0 < Fintype.card (Fin 1) ∧ Function.Injective c ∧
      (∀ w, ∃ s, hammingDist (c s) w ≤ 1) ∧ ¬ (4 ≤ 1 ^ Fintype.card (Fin 1)) ∧
      ¬ HasIndexedScheme (Fin 4) (Fintype.card Unit)
          (Fintype.card Unit +
            (2 ^ Fintype.card (Fin 1) + (Fintype.card (Fin 1) - 1) * Fintype.card Unit) * 1) := by
  refine ⟨fun _ _ => false, by decide, fun _ _ _ => rfl, fun w => ⟨(), by
      change (Finset.univ.filter fun l : Fin 1 => false ≠ w l).card ≤ 1
      exact (Finset.card_filter_le _ _).trans_eq (by decide)⟩,
    by decide, ?_⟩
  simp only [Fintype.card_unit, Fintype.card_fin]
  rw [hasIndexedScheme_one_iff, Fintype.card_fin]
  omega

end PIRGeneralCover

/-! ### 2. Unconditional Authentication Codes (`AuthCodes/EntropyBounds.lean`) -/

section AuthCodesEntropyBounds

open Cslib.Crypto.Primitives.AuthCodes Cslib.Probability
open scoped ENNReal

/-- Necessity of `encode_injective` in `impersonationProb_ge_card_div`: on `S = M = K = Fin 2`
with constant-in-source `encode k _ = k` under uniform keys, every message is valid under
exactly one key so `P_I = 1 / 2 < 1 = |S| / |M|`. -/
theorem authCode_impersonation_card_div_drop_injective :
    ∃ (encode : Fin 2 → Fin 2 → Fin 2) (pK : PMF (Fin 2)),
      ¬ (∀ k, Function.Injective (encode k)) ∧
      ¬ ((Fintype.card (Fin 2) : ℝ) / (Fintype.card (Fin 2) : ℝ) ≤
          Finset.univ.sup' Finset.univ_nonempty fun m : Fin 2 =>
            (pK.toOuterMeasure {k | ∃ s, encode k s = m}).toReal) := by
  let encode : Fin 2 → Fin 2 → Fin 2 := fun k _ => k
  let pK : PMF (Fin 2) := PMF.uniformOfFintype (Fin 2)
  refine ⟨encode, pK,
    fun h => absurd (h 0 (a₁ := 0) (a₂ := 1) rfl) (by decide), ?_⟩
  have hterm : ∀ m : Fin 2,
      (pK.toOuterMeasure {k | ∃ s : Fin 2, encode k s = m}).toReal = 1 / 2 := fun m => by
    have hset : {k : Fin 2 | ∃ s : Fin 2, encode k s = m} = {m} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, encode]
      exact ⟨fun ⟨_, hk⟩ => hk, fun hk => ⟨0, hk⟩⟩
    rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin]
    ennreal_to_real
    norm_num
  have hpi : (Finset.univ.sup' Finset.univ_nonempty fun m : Fin 2 =>
      (pK.toOuterMeasure {k | ∃ s, encode k s = m}).toReal) = 1 / 2 := by
    simp_rw [hterm]
    exact Finset.sup'_const _ _
  rw [hpi, Fintype.card_fin]
  norm_num

/-- Necessity of validity on support in `impersonationProb_ge_rpow_neg_mutualInfo`: for the valid
code `c : AuthCode Unit (Fin 2) (Fin 2)` with `c.encode k () = k` under uniform keys,
`impersonationProb c pK = 1 / 2`, whereas an independent joint law `ρ` with the same key marginal
`pK` has `I(M; K) = 0` and `2 ^ (-0) = 1 > 1 / 2`. -/
theorem authCode_impersonation_mutualInfo_drop_valid_support :
    ∃ (c : AuthCode Unit (Fin 2) (Fin 2)) (pK : PMF (Fin 2)) (ρ : PMF (Fin 2 × Fin 2)),
      ρ.map Prod.snd = pK ∧
      (∃ z ∈ ρ.support, ¬ c.valid z.2 z.1) ∧
      ¬ ((2 : ℝ) ^ (-PMF.mutualInfo ρ) ≤ impersonationProb c pK) := by
  let c : AuthCode Unit (Fin 2) (Fin 2) := ⟨fun k _ => k, fun _ _ _ _ => rfl⟩
  let pK : PMF (Fin 2) := PMF.uniformOfFintype (Fin 2)
  let ρ : PMF (Fin 2 × Fin 2) := (PMF.pure (0 : Fin 2)).bind fun m => pK.map (m, ·)
  have hsnd : ρ.map Prod.snd = pK := by
    simp only [ρ, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
    exact PMF.map_id pK
  have hfst : ρ.map Prod.fst = PMF.pure (0 : Fin 2) := by
    simp only [ρ, PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp_rw [show ∀ a : Fin 2, PMF.map (fun _ => a) pK = PMF.pure a from
      fun a => PMF.map_const pK a]
    exact PMF.bind_pure _
  have hmi : PMF.mutualInfo ρ = 0 :=
    (PMF.mutualInfo_eq_zero_iff ρ).mpr (by rw [hfst, hsnd])
  have hinv : ∃ z ∈ ρ.support, ¬ c.valid z.2 z.1 := by
    refine ⟨(0, 1), ?_, fun ⟨_, h⟩ => by dsimp only [c] at h; exact absurd h (by decide)⟩
    rw [PMF.mem_support_iff,
      show ρ (0, 1) = (PMF.pure (0 : Fin 2)) 0 * pK 1 from
        PMF.bind_map_prodMk_apply (PMF.pure (0 : Fin 2)) (fun _ => pK) (0, 1)]
    simp only [PMF.pure_apply_self, one_mul, pK, PMF.uniformOfFintype_apply, Fintype.card_fin,
      ne_eq, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true]
  have hpi : impersonationProb c pK = 1 / 2 := by
    have hterm : ∀ m : Fin 2, (pK.toOuterMeasure {k | c.valid k m}).toReal = 1 / 2 := fun m => by
      have hset : {k : Fin 2 | c.valid k m} = {m} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, AuthCode.valid, c]
        exact ⟨fun ⟨_, hk⟩ => hk, fun hk => ⟨(), hk⟩⟩
      rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin]
      ennreal_to_real
      norm_num
    unfold impersonationProb
    simp_rw [hterm]
    exact Finset.sup'_const _ _
  refine ⟨c, pK, ρ, hsnd, hinv, ?_⟩
  rw [hmi, neg_zero, Real.rpow_zero, hpi]
  norm_num

/-- Necessity of `[Nontrivial S]` in `substitutionProb_ge_rpow_neg_conditionalEntropy`: on
`S = Unit`, `M = Fin 2`, `K = Unit` with `c.encode () () = 0`, no distinct message `m' ≠ 0` is
valid so `P_S = 0`, whereas `H(K | M) = 0` gives `2 ^ (-0) = 1 > 0`. -/
theorem authCode_substitution_drop_nontrivial_source :
    ¬ Nontrivial Unit ∧
    ∃ (c : AuthCode Unit (Fin 2) Unit) (pS : PMF Unit) (pK : PMF Unit)
      (hne : ∀ m : Fin 2, (Finset.univ.erase m).Nonempty),
      ¬ ((2 : ℝ) ^ (-PMF.conditionalEntropy (authMsgKeyPMF c pS pK)) ≤
          ∑ m : Fin 2, (Finset.univ.erase m).sup' (hne m) fun m' =>
            ((authMsgKeyPMF c pS pK).toOuterMeasure
              {pair | pair.1 = m ∧ c.valid pair.2 m'}).toReal) := by
  let c : AuthCode Unit (Fin 2) Unit := ⟨fun _ _ => 0, fun _ _ _ _ => rfl⟩
  let hne : ∀ m : Fin 2, (Finset.univ.erase m).Nonempty := fun m => by
    fin_cases m
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  refine ⟨not_nontrivial Unit, c, PMF.pure (), PMF.pure (), hne, ?_⟩
  have hρ : authMsgKeyPMF c (PMF.pure ()) (PMF.pure ()) = PMF.pure ((0 : Fin 2), ()) := by
    simp only [authMsgKeyPMF, PMF.pure_bind, PMF.map, Function.comp_def, c]
  have hsub : (∑ m : Fin 2, (Finset.univ.erase m).sup' (hne m) fun m' =>
      ((authMsgKeyPMF c (PMF.pure ()) (PMF.pure ())).toOuterMeasure
        {pair | pair.1 = m ∧ c.valid pair.2 m'}).toReal) = 0 := by
    rw [hρ, Fin.sum_univ_two]
    have h0 : (Finset.univ.erase (0 : Fin 2)).sup' (hne 0)
        (fun m' => ((PMF.pure ((0 : Fin 2), ())).toOuterMeasure
          {pair | pair.1 = 0 ∧ c.valid pair.2 m'}).toReal) = 0 := by
      have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [Finset.sup'_congr (hne 0) he fun _ _ => rfl, Finset.sup'_singleton]
      have hempty : {pair : Fin 2 × Unit | pair.1 = 0 ∧ c.valid pair.2 1} = ∅ := by
        ext ⟨_, _⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, AuthCode.valid,
          not_exists, c]
        intro _ _; decide
      rw [hempty]
      simp
    have h1 : (Finset.univ.erase (1 : Fin 2)).sup' (hne 1)
        (fun m' => ((PMF.pure ((0 : Fin 2), ())).toOuterMeasure
          {pair | pair.1 = 1 ∧ c.valid pair.2 m'}).toReal) = 0 := by
      have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [Finset.sup'_congr (hne 1) he fun _ _ => rfl, Finset.sup'_singleton]
      have hnm : ((0 : Fin 2), ()) ∉
          {pair : Fin 2 × Unit | pair.1 = 1 ∧ c.valid pair.2 0} := by
        simp only [Set.mem_ofPred_eq, not_and]
        intro h; exact absurd h (by decide)
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnm, ENNReal.toReal_zero]
    rw [h0, h1, add_zero]
  have hcond : PMF.conditionalEntropy (authMsgKeyPMF c (PMF.pure ()) (PMF.pure ())) = 0 := by
    rw [hρ, PMF.conditionalEntropy, show (PMF.pure ((0 : Fin 2), ())).map Prod.fst = PMF.pure 0 by
      simp only [PMF.map, PMF.pure_bind, Function.comp_def], PMF.entropy_pure, PMF.entropy_pure,
      sub_self]
  rw [hcond, hsub, neg_zero, Real.rpow_zero]
  norm_num

/-- Necessity of `encode_injective` in `substitutionProb_ge_rpow_neg_conditionalEntropy`: keeping
`[Nontrivial Bool]` on `S = Bool`, `M = Fin 2`, `K = Unit` with constant `encode () _ = 0`, no
distinct message `m' ≠ 0` is valid so `P_S = 0 < 1 = 2 ^ (-H(K | M))`. -/
theorem authCode_substitution_drop_injective :
    Nontrivial Bool ∧
    ∃ (encode : Unit → Bool → Fin 2) (pS : PMF Bool) (pK : PMF Unit)
      (hne : ∀ m : Fin 2, (Finset.univ.erase m).Nonempty),
      ¬ (∀ k, Function.Injective (encode k)) ∧
      ¬ ((2 : ℝ) ^ (-PMF.conditionalEntropy (pS.bind fun s => pK.map fun k => (encode k s, k))) ≤
          ∑ m : Fin 2, (Finset.univ.erase m).sup' (hne m) fun m' =>
            ((pS.bind fun s => pK.map fun k => (encode k s, k)).toOuterMeasure
              {pair | pair.1 = m ∧ ∃ s, encode pair.2 s = m'}).toReal) := by
  let encode : Unit → Bool → Fin 2 := fun _ _ => 0
  let hne : ∀ m : Fin 2, (Finset.univ.erase m).Nonempty := fun m => by
    fin_cases m
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  refine ⟨inferInstance, encode, PMF.pure false, PMF.pure (), hne,
    fun h => absurd (h () (a₁ := false) (a₂ := true) rfl) (by decide), ?_⟩
  have hρ : ((PMF.pure false).bind fun s => (PMF.pure ()).map fun k => (encode k s, k)) =
      PMF.pure ((0 : Fin 2), ()) := by
    simp only [PMF.pure_bind, PMF.map, Function.comp_def, encode]
  have hsub : (∑ m : Fin 2, (Finset.univ.erase m).sup' (hne m) fun m' =>
      (((PMF.pure false).bind fun s => (PMF.pure ()).map fun k => (encode k s, k)).toOuterMeasure
        {pair | pair.1 = m ∧ ∃ s, encode pair.2 s = m'}).toReal) = 0 := by
    rw [hρ, Fin.sum_univ_two]
    have h0 : (Finset.univ.erase (0 : Fin 2)).sup' (hne 0)
        (fun m' => ((PMF.pure ((0 : Fin 2), ())).toOuterMeasure
          {pair | pair.1 = 0 ∧ ∃ s : Bool, encode pair.2 s = m'}).toReal) = 0 := by
      have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [Finset.sup'_congr (hne 0) he fun _ _ => rfl, Finset.sup'_singleton]
      have hempty : {pair : Fin 2 × Unit | pair.1 = 0 ∧ ∃ s : Bool, encode pair.2 s = 1} = ∅ := by
        ext ⟨_, _⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists,
          encode]
        intro _ _; decide
      rw [hempty]
      simp
    have h1 : (Finset.univ.erase (1 : Fin 2)).sup' (hne 1)
        (fun m' => ((PMF.pure ((0 : Fin 2), ())).toOuterMeasure
          {pair | pair.1 = 1 ∧ ∃ s : Bool, encode pair.2 s = m'}).toReal) = 0 := by
      have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [Finset.sup'_congr (hne 1) he fun _ _ => rfl, Finset.sup'_singleton]
      have hnm : ((0 : Fin 2), ()) ∉
          {pair : Fin 2 × Unit | pair.1 = 1 ∧ ∃ s : Bool, encode pair.2 s = 0} := by
        simp only [Set.mem_ofPred_eq, not_and]
        intro h; exact absurd h (by decide)
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnm, ENNReal.toReal_zero]
    rw [h0, h1, add_zero]
  have hcond : PMF.conditionalEntropy
      ((PMF.pure false).bind fun s => (PMF.pure ()).map fun k => (encode k s, k)) = 0 := by
    rw [hρ, PMF.conditionalEntropy, show (PMF.pure ((0 : Fin 2), ())).map Prod.fst = PMF.pure 0 by
      simp only [PMF.map, PMF.pure_bind, Function.comp_def], PMF.entropy_pure, PMF.entropy_pure,
      sub_self]
  rw [hcond, hsub, neg_zero, Real.rpow_zero]
  norm_num

/-- Necessity of `hh : IsPairwiseIndependentHash c.tag` in
`impersonationProb_of_isPairwiseIndependentHash`: a constant-tag Cartesian code on
`S = T = Bool`, `K = Bool × Bool` (`|K| = |T| ^ 2`) has `impersonationProb = 1 ≠ 1 / 2`. -/
theorem authCode_pairwiseIndep_impersonation_drop_hash :
    ∃ c : CartesianAuthCode Bool Bool (Bool × Bool),
      Fintype.card (Bool × Bool) = Fintype.card Bool ^ 2 ∧
      ¬ IsPairwiseIndependentHash c.tag ∧
      impersonationProb c.toAuthCode (PMF.uniformOfFintype (Bool × Bool)) ≠
        (Fintype.card Bool : ℝ)⁻¹ := by
  let c : CartesianAuthCode Bool Bool (Bool × Bool) := ⟨fun _ _ => false⟩
  refine ⟨c, by decide, fun hh => ?_, ?_⟩
  · have h := hh.dens_filter_apply_eq false true
    have hempty : ({i : Bool × Bool | c.tag i false = true} : Finset (Bool × Bool)) = ∅ := by
      decide
    rw [hempty, Finset.dens_empty, Fintype.card_bool] at h
    norm_num at h
  · have hge : (1 : ℝ) ≤ impersonationProb c.toAuthCode (PMF.uniformOfFintype (Bool × Bool)) := by
      have hvalid : {k : Bool × Bool | c.toAuthCode.valid k (false, false)} = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, CartesianAuthCode.valid_iff, c]
      have h1 : ((PMF.uniformOfFintype (Bool × Bool)).toOuterMeasure
          {k | c.toAuthCode.valid k (false, false)}).toReal = 1 := by
        rw [hvalid, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
      exact h1 ▸ Finset.le_sup'
        (f := fun m : Bool × Bool =>
          ((PMF.uniformOfFintype (Bool × Bool)).toOuterMeasure
            {k | c.toAuthCode.valid k m}).toReal)
        (Finset.mem_univ (false, false))
    rw [Fintype.card_bool]
    intro heq
    rw [heq] at hge
    norm_num at hge

/-- Necessity of `hcard : Fintype.card K = Fintype.card T ^ 2` in
`max_deceptionProb_of_isPairwiseIndependentHash`: duplicating the affine `GF(2)` key space on `Bool`
by an unused bit preserves pairwise independence (`|K| = 8 ≠ 4`) while keeping
`max P_I P_S = 1 / 2 ≠ (√8)⁻¹`. -/
theorem authCode_maxDeception_drop_key_card :
    ∃ (c : CartesianAuthCode Bool Bool ((Bool × Bool) × Bool)) (pS : PMF Bool),
      IsPairwiseIndependentHash c.tag ∧
      Fintype.card ((Bool × Bool) × Bool) ≠ Fintype.card Bool ^ 2 ∧
      max (impersonationProb c.toAuthCode (PMF.uniformOfFintype ((Bool × Bool) × Bool)))
          (substitutionProb c.toAuthCode pS (PMF.uniformOfFintype ((Bool × Bool) × Bool))) ≠
        (Real.sqrt (Fintype.card ((Bool × Bool) × Bool) : ℝ))⁻¹ := by
  let c : CartesianAuthCode Bool Bool ((Bool × Bool) × Bool) :=
    ⟨fun ⟨⟨a, b⟩, _⟩ s => xor (a && s) b⟩
  have hcardT : Fintype.card Bool = 2 := Fintype.card_bool
  have hcardK : Fintype.card ((Bool × Bool) × Bool) = 8 := by decide
  have hh : IsPairwiseIndependentHash c.tag :=
    ⟨fun x y => by
       have hc : ({k : (Bool × Bool) × Bool | c.tag k x = y} : Finset _).card = 4 := by
         cases x <;> cases y <;> decide
       rw [Finset.dens, hc, hcardK, hcardT]
       norm_num,
     fun {x₁ x₂} hx y₁ y₂ => by
       have hc : ({k : (Bool × Bool) × Bool |
           c.tag k x₁ = y₁ ∧ c.tag k x₂ = y₂} : Finset _).card = 2 := by
         cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> first | exact absurd rfl hx | decide
       rw [Finset.dens, hc, hcardK, hcardT]
       norm_num⟩
  refine ⟨c, PMF.pure false, hh, by rw [hcardK, hcardT]; norm_num, ?_⟩
  rw [impersonationProb_of_isPairwiseIndependentHash c hh,
    substitutionProb_of_isPairwiseIndependentHash c hh (PMF.pure false), max_self, hcardK, hcardT]
  intro h
  have hsq : ((2 : ℝ)⁻¹) ^ 2 = ((Real.sqrt 8)⁻¹) ^ 2 := congrArg (· ^ 2) h
  rw [inv_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at hsq
  norm_num at hsq

end AuthCodesEntropyBounds

/-! ### 3. Block-Cipher Modes and Length-Prepended CBC-MAC -/

section BlockCipherModesAndCBCMAC

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal

/-- Necessity of `hf : Function.Injective f` in `advantage_cbcPredictableIVGame_eq_one`: with a
constant block function `f _ = 0` on `BitString 1` and distinct messages `m₀ ≠ m₁`, both games
output `true` deterministically, giving advantage `0 ≠ 1`. -/
theorem cbcPredictableIV_drop_injective :
    ∃ (f : BitString 1 → BitString 1) (iv₁ iv₂ m₀ m₁ : BitString 1),
      m₀ ≠ m₁ ∧ ¬ Function.Injective f ∧
      Game.advantage (cbcPredictableIVGame f iv₁ iv₂ m₀ m₁ false)
        (cbcPredictableIVGame f iv₁ iv₂ m₀ m₁ true) ≠ 1 := by
  let f : BitString 1 → BitString 1 := fun _ => 0
  let m₁ : BitString 1 := fun _ => true
  have hne : (0 : BitString 1) ≠ m₁ := fun h => by
    have h0 := congrFun h 0
    exact Bool.false_ne_true h0
  refine ⟨f, 0, 0, 0, m₁, hne,
    fun hinj => hne (hinj (show f 0 = f m₁ from rfl)), ?_⟩
  have hgame : cbcPredictableIVGame f 0 0 0 m₁ false = cbcPredictableIVGame f 0 0 0 m₁ true := by
    simp only [cbcPredictableIVGame, cbcEncryptBlocks, f]
  rw [hgame, Game.advantage_self]
  exact zero_ne_one

/-- Necessity of `hne : m₀ ≠ m₁` in `advantage_cbcPredictableIVGame_eq_one`: with injective
`f = id` and equal challenge messages `m₀ = m₁ = 0`, both games coincide so advantage is `0 ≠ 1`. -/
theorem cbcPredictableIV_drop_ne :
    ∃ (f : BitString 1 → BitString 1) (iv₁ iv₂ m₀ m₁ : BitString 1),
      Function.Injective f ∧ ¬ (m₀ ≠ m₁) ∧
      Game.advantage (cbcPredictableIVGame f iv₁ iv₂ m₀ m₁ false)
        (cbcPredictableIVGame f iv₁ iv₂ m₀ m₁ true) ≠ 1 := by
  refine ⟨id, 0, 0, 0, 0, Function.injective_id, not_not.mpr rfl, ?_⟩
  have hgame : cbcPredictableIVGame (n := 1) id 0 0 0 0 false =
      cbcPredictableIVGame (n := 1) id 0 0 0 0 true := by
    simp only [cbcPredictableIVGame, ite_self]
  rw [hgame, Game.advantage_self]
  exact zero_ne_one

/-- Necessity of `hpts : Function.Injective pts` in `advantage_xorEvalPoints_eq_zero`: repeating
the same evaluation point `0` on `ι = Fin 2` allows a distinguisher testing `c 0 = c 1` to achieve
advantage `1 ≠ 0` between `![0, 0]` and `![0, 1]`. -/
theorem xorEvalPoints_drop_injective :
    ∃ (pts : Fin 2 → BitString 1) (m₀ m₁ : Fin 2 → BitString 1)
      (D : (Fin 2 → BitString 1) → Game),
      ¬ Function.Injective pts ∧
      Game.advantage
        (((PMF.uniformOfFintype (BitString 1 → BitString 1)).map
          (fun g i => g (pts i) + m₀ i)).bind D)
        (((PMF.uniformOfFintype (BitString 1 → BitString 1)).map
          (fun g i => g (pts i) + m₁ i)).bind D) ≠ 0 := by
  let pts : Fin 2 → BitString 1 := fun _ => 0
  let one1 : BitString 1 := fun _ => true
  let m₀ : Fin 2 → BitString 1 := fun _ => 0
  let m₁ : Fin 2 → BitString 1 := ![0, one1]
  let D : (Fin 2 → BitString 1) → Game := fun c => PMF.pure (decide (c 0 = c 1))
  refine ⟨pts, m₀, m₁, D,
    fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide), ?_⟩
  have h0 : ((PMF.uniformOfFintype (BitString 1 → BitString 1)).map
      (fun g i => g (pts i) + m₀ i)).bind D = PMF.pure true := by
    rw [PMF.bind_map]
    simp only [Function.comp_def, D, pts, m₀, add_zero, decide_true, PMF.bind_const]
  have h1 : ((PMF.uniformOfFintype (BitString 1 → BitString 1)).map
      (fun g i => g (pts i) + m₁ i)).bind D = PMF.pure false := by
    rw [PMF.bind_map]
    have hne : ∀ g : BitString 1 → BitString 1, g 0 + m₁ 0 ≠ g 0 + m₁ 1 := fun g heq => by
      have h0' := congrFun heq 0
      simp only [m₁, Matrix.cons_val_zero, Matrix.cons_val_one, one1, Pi.add_apply, Pi.zero_apply,
        add_zero] at h0'
      cases hg : g 0 0 <;> simp [hg] at h0'
    have hconst : (D ∘ fun g : BitString 1 → BitString 1 => fun i => g (pts i) + m₁ i) =
        fun _ => PMF.pure false := funext fun g => by
      simp only [Function.comp_def, D, pts, decide_eq_false (hne g)]
    rw [hconst, PMF.bind_const]
  rw [h0, h1]
  intro h
  have hcoe := congrArg (fun x : NNReal => (x : ℝ)) h
  rw [Game.coe_advantage_pure_true_left, PMF.pure_apply_of_ne false true (by decide)] at hcoe
  simp at hcoe

/-- Necessity of `he : Function.Injective encodeLength` in `not_isPrefix_prependLength`: with
constant length block `encodeLength _ = 0` on `n = 1, L = 1`, the empty message `⟨0, Fin.elim0⟩`
becomes a prefix of the 1-block message `⟨1, fun _ => 0⟩`. -/
theorem prependLength_not_isPrefix_drop_injective :
    ∃ (encodeLength : Fin 2 → BitString 1) (x y : LengthPrependedInput 1 1),
      ¬ Function.Injective encodeLength ∧ x ≠ y ∧
      (cbcInputBlocks (prependLength encodeLength x)).IsPrefix
        (cbcInputBlocks (prependLength encodeLength y)) := by
  let encodeLength : Fin 2 → BitString 1 := fun _ => 0
  let x : LengthPrependedInput 1 1 := ⟨0, Fin.elim0⟩
  let y : LengthPrependedInput 1 1 := ⟨1, fun _ => 0⟩
  refine ⟨encodeLength, x, y,
    fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide),
    fun h => absurd (congrArg Sigma.fst h) (by decide), ?_⟩
  rw [cbcInputBlocks_prependLength, cbcInputBlocks_prependLength]
  exact ⟨[0], rfl⟩

/-- Necessity of `hxy : x ≠ y` in `not_isPrefix_prependLength`: on `n = 1, L = 0`, the unique
length encoding is injective, yet `x = y` trivially produces a self-prefix. -/
theorem prependLength_not_isPrefix_drop_ne :
    ∃ (encodeLength : Fin 1 → BitString 1) (x y : LengthPrependedInput 1 0),
      Function.Injective encodeLength ∧ ¬ (x ≠ y) ∧
      (cbcInputBlocks (prependLength encodeLength x)).IsPrefix
        (cbcInputBlocks (prependLength encodeLength y)) := by
  let encodeLength : Fin 1 → BitString 1 := fun _ => 0
  let x : LengthPrependedInput 1 0 := ⟨0, Fin.elim0⟩
  exact ⟨encodeLength, x, x, fun a b _ => Subsingleton.elim a b, not_not.mpr rfl,
    List.prefix_refl _⟩

private lemma cbcMac_card_filter_diff_zero :
    let x₀ : LengthPrependedInput 4 1 := ⟨0, Fin.elim0⟩
    let x₁ : BitString 4 → LengthPrependedInput 4 1 := fun t => ⟨1, fun _ => t⟩
    let F := LengthPrependedInput 4 1 → BitString 4
    16 * (Finset.univ.filter fun f : F => f (x₁ (f x₀)) + f x₀ = 0).card = Fintype.card F := by
  intro x₀ x₁ F
  let diff : F → BitString 4 := fun f => f (x₁ (f x₀)) + f x₀
  let shift (δ : BitString 4) (f : F) : F :=
    Function.update f (x₁ (f x₀)) (f (x₁ (f x₀)) + δ)
  have hxne : ∀ t : BitString 4, x₁ t ≠ x₀ := fun t h => by
    have h1 := congrArg Sigma.fst h
    dsimp only [x₁, x₀] at h1
    exact absurd h1 (by decide)
  have hshift_x0 : ∀ δ f, shift δ f x₀ = f x₀ := fun δ f =>
    Function.update_of_ne (hxne (f x₀)).symm _ _
  have hshift_diff : ∀ δ f, diff (shift δ f) = diff f + δ := fun δ f => by
    dsimp only [diff]
    rw [hshift_x0, show shift δ f (x₁ (f x₀)) = f (x₁ (f x₀)) + δ from
      Function.update_self _ _ _, add_right_comm]
  have hshift_inv : ∀ δ f, shift δ (shift δ f) = f := fun δ f => by
    funext z
    change Function.update (shift δ f) (x₁ (shift δ f x₀))
      (shift δ f (x₁ (shift δ f x₀)) + δ) z = f z
    rw [hshift_x0]
    by_cases hz : z = x₁ (f x₀)
    · subst hz
      rw [Function.update_self, show shift δ f (x₁ (f x₀)) = f (x₁ (f x₀)) + δ from
        Function.update_self _ _ _, add_assoc, BitString.add_self, add_zero]
    · rw [Function.update_of_ne hz]
      exact Function.update_of_ne hz _ _
  have hcard_eq : ∀ δ : BitString 4,
      (Finset.univ.filter fun f : F => diff f = δ).card =
        (Finset.univ.filter fun f : F => diff f = 0).card := fun δ => by
    refine Finset.card_bij (fun f _ => shift δ f) (fun f hf => ?_) (fun f₁ _ f₂ _ h => ?_)
      (fun g hg => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rw [hshift_diff, hf, BitString.add_self]
    · simpa only [hshift_inv] using congrArg (shift δ) h
    · refine ⟨shift δ g, ?_, hshift_inv δ g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hshift_diff, hg, zero_add]
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset F))
    (t := (Finset.univ : Finset (BitString 4))) (f := diff) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at hpart
  rw [hpart]
  trans ∑ _δ : BitString 4, (Finset.univ.filter fun f : F => diff f = 0).card
  · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h16 : Fintype.card (BitString 4) = 16 := by decide
    rw [h16]
  · exact Finset.sum_congr rfl fun δ _ => (hcard_eq δ).symm

private lemma cbcMac_ideal_success_eq :
    let x₀ : LengthPrependedInput 4 1 := ⟨0, Fin.elim0⟩
    let x₁ : BitString 4 → LengthPrependedInput 4 1 := fun t => ⟨1, fun _ => t⟩
    let tree : OracleComp (LengthPrependedSpec 4 1) Bool :=
      OracleComp.query x₀ >>= fun t =>
        OracleComp.query (x₁ t) >>= fun u => pure (decide (u = t))
    lengthPrependedIdealSuccess 4 1 (PMF.pure tree) = 1 / 16 := by
  intro x₀ x₁ tree
  unfold lengthPrependedIdealSuccess
  let F := LengthPrependedInput 4 1 → BitString 4
  let diff : F → BitString 4 := fun f => f (x₁ (f x₀)) + f x₀
  have hstep : ∀ f : F,
      OracleComp.interpret (m := Id) f tree = decide (diff f = 0) := fun f => by
    simp only [tree, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure]
    change decide (f (x₁ (f x₀)) = f x₀) = decide (diff f = 0)
    congr 1
    exact propext ⟨fun h => by dsimp only [diff]; rw [h, BitString.add_self],
      fun h => by
        dsimp only [diff] at h
        have := congrArg (· + f x₀) h
        simpa only [add_assoc, BitString.add_self, add_zero, zero_add] using this⟩
  have hpmf : (do
      let f ← PMF.uniformOfFintype F
      let t ← PMF.pure tree
      return OracleComp.interpret (m := Id) f t : PMF Bool) true =
      ((Finset.univ.filter fun f : F => diff f = 0).card : ℝ≥0∞) *
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
    simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      PMF.pure_bind, hstep]
    rw [PMF.bind_apply, tsum_fintype]
    trans ∑ f : F, if diff f = 0 then (Fintype.card F : ℝ≥0∞)⁻¹ else 0
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [PMF.uniformOfFintype_apply, PMF.pure_apply]
      by_cases hd : diff f = 0
      · simp only [hd, decide_true, ↓reduceIte, mul_one]
      · rw [decide_eq_false hd, ite_eq_right hd]
        simp
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hpmf, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hreal_eq : (16 : ℝ) * ((Finset.univ.filter fun f : F => diff f = 0).card : ℝ) =
      (Fintype.card F : ℝ) := by exact_mod_cast cbcMac_card_filter_diff_zero
  field_simp [hFpos.ne']
  linarith

/-- Necessity of `he : Function.Injective encodeLength` in
`abs_lengthPrependedUniformFunctionSuccess_sub_lengthPrependedIdealSuccess_le`: on `n = 4, q = 2,
L = 1` with constant `encodeLength _ = 0`, a 2-query adaptive length-extension distinguisher
queries `⟨0, []⟩` for `t = g 0` and then `⟨1, [t]⟩` for `g (g 0 + t) = g 0 = t`, winning with
probability `1` in the real world versus `1 / 16` in the ideal world (`15 / 16 > 1 / 2`). -/
theorem lengthPrependedCbcMac_security_drop_injective :
    ∃ (encodeLength : Fin 2 → BitString 4)
      (D : PMF (OracleComp (LengthPrependedSpec 4 1) Bool)),
      ¬ Function.Injective encodeLength ∧
      (∀ tree, D tree ≠ 0 → OracleComp.IsQueryBounded tree 2) ∧
      ¬ (|lengthPrependedUniformFunctionSuccess encodeLength D -
            lengthPrependedIdealSuccess 4 1 D| ≤
          (2 : ℝ) ^ 2 * ((1 : ℝ) + 1) ^ 2 / (2 * (2 : ℝ) ^ 4)) := by
  let encodeLength : Fin 2 → BitString 4 := fun _ => 0
  let x₀ : LengthPrependedInput 4 1 := ⟨0, Fin.elim0⟩
  let x₁ : BitString 4 → LengthPrependedInput 4 1 := fun t => ⟨1, fun _ => t⟩
  let tree : OracleComp (LengthPrependedSpec 4 1) Bool :=
    OracleComp.query x₀ >>= fun t =>
      OracleComp.query (x₁ t) >>= fun u => pure (decide (u = t))
  have hq : OracleComp.IsQueryBounded tree 2 :=
    OracleComp.IsCostBounded.bind (n := 1) (m := 1) (.query _) fun _ =>
      OracleComp.IsCostBounded.bind (n := 1) (m := 0) (.query _) fun _ => .pure _ _
  have hreal : lengthPrependedUniformFunctionSuccess encodeLength (PMF.pure tree) = 1 := by
    unfold lengthPrependedUniformFunctionSuccess
    have hstep : ∀ g : BitString 4 → BitString 4,
        OracleComp.interpret (m := Id) (lengthPrependedCbcMac g encodeLength) tree = true := by
      intro g
      have h0 : lengthPrependedCbcMac g encodeLength x₀ = g 0 := by
        rw [lengthPrependedCbcMac_eq]; rfl
      have h1 : ∀ t, lengthPrependedCbcMac g encodeLength (x₁ t) = g (g 0 + t) := fun t => by
        rw [lengthPrependedCbcMac_eq]
        simp only [x₁, lengthPrependedBlocks, List.ofFn_succ, List.ofFn_zero, encodeLength,
          cbcMacBlocks_cons, cbcMacBlocks_nil]
      simp only [tree, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_pure]
      change decide (lengthPrependedCbcMac g encodeLength
        (x₁ (lengthPrependedCbcMac g encodeLength x₀)) =
          lengthPrependedCbcMac g encodeLength x₀) = true
      rw [h0, h1, BitString.add_self]
      exact decide_eq_true rfl
    simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      PMF.pure_bind, hstep, PMF.bind_const, PMF.pure_apply_self, ENNReal.toReal_one]
  refine ⟨encodeLength, PMF.pure tree,
    fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide),
    fun t ht => by
      have hteq : t = tree := by
        by_contra hne
        exact ht (PMF.pure_apply_of_ne tree t hne)
      exact hteq ▸ hq, ?_⟩
  rw [hreal, cbcMac_ideal_success_eq]
  norm_num

end BlockCipherModesAndCBCMAC

end CslibFrontierTests.HypothesisTightness
