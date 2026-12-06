/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.SchnorrGuessing
import CslibFrontier.Crypto.Computational.SchnorrLeakedNonce
import CslibFrontier.Crypto.Computational.SchnorrRelatedNonce
import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete tests for Schnorr native-key guessing and word-level related-nonce attacks

Exercises `CslibFrontier.Crypto.Computational.SchnorrGuessing`,
`CslibFrontier.Crypto.Computational.SchnorrLeakedNonce`, and
`CslibFrontier.Crypto.Computational.SchnorrRelatedNonce` on the concrete prime-order Schnorr group
`d23` (`p = 23`, `q = 11`, generator `g = 2` in `(ZMod 23)ˣ`):

* **Native-key guessing lower bounds (`SchnorrGuessing`):** `1 / 8` lower bounds (`> 1 / 16`)
  for `schnorrDirectProbGame` and `schnorrEavesdropProbGame` on `3`-bit challenges (`m = 2`,
  `m = 0` boundary, and `m = 3`), plus `IsPPT` certification of `schnorrGuessingEavesdropper` at
  `m n = 2 * n`.
* **Leaked-nonce (`1` query) and affine related-nonce (`2` queries) attacks:** `7 / 8`
  recovery bounds on `d23` with `3`-bit challenges (`2 ^ 3 ≤ 11`) for `(a = 2, b = 5)` and
  `(a = 1, b = 0)` (`msg₀ ≠ msg₁`), valid query-only `Game.SuccWithin` impossibility refutations
  below `7 / 8`, `encSchnorrRelatedNonceInput` injectivity, external `module` unfolding of
  `schnorrRelatedNonceWordGame`, `schnorrRelatedNonceWordAdversary`, and
  `schnorrRelatedNonceExtractWord`, and a real equal-message nonce-reuse (`msg₀ = msg₁`, `a = 1`,
  `b = 0`) failure probe showing `succProbability < 7 / 8`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSchnorrRelatedNonce

open Cslib Cslib.Crypto Cslib.Crypto.Protocols SigmaProtocol ROMSignature
  PrimeOrderGroupFamily Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Concrete Schnorr group parameters `p = 23`, `q = 11`, `g = 2` for tests. -/
private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Constant group-parameter setup outputting `d23` for tests. -/
private noncomputable def setup23 : ℕ → PMF schnorrGroups.Desc :=
  fun _ => PMF.pure d23

private lemma three_pow_le_d23 : 2 ^ 3 ≤ schnorrGroups.order d23 := by decide

/-- Native-key direct (`schnorrDirectProbGame`) and eavesdropping (`schnorrEavesdropProbGame`)
guessing bounds on `d23` (`3`-bit challenges: `m = 2`, `m = 0` boundary, `m = 3`), together
with strict-PPT certification of `schnorrGuessingEavesdropper (fun n => 2 * n)`. -/
private theorem schnorr_d23_native_guessing_bounds :
    (1 / 16 : ℝ≥0) <
        Game.succProbability (schnorrGroups.schnorrDirectProbGame setup23 (fun _ => 3)
          (schnorrGroups.schnorrGuessingImpersonator fun _ => 2) 0) ∧
      (1 / 8 : ℝ≥0) ≤
        Game.succProbability (schnorrGroups.schnorrDirectProbGame setup23 (fun _ => 3)
          (schnorrGroups.schnorrGuessingImpersonator fun _ => 0) 0) ∧
      (1 / 8 : ℝ≥0) ≤
        Game.succProbability (schnorrGroups.schnorrEavesdropProbGame setup23 (fun _ => 3)
          (fun _ => 4) (schnorrGroups.schnorrGuessingEavesdropper fun _ => 3) 0) ∧
      (schnorrGroups.schnorrGuessingEavesdropper (fun n => 2 * n)).IsPPT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (by norm_num : (1 / 16 : ℝ≥0) < (1 / 2 : ℝ≥0) ^ 3).trans_le
      (schnorrGroups.inv_two_pow_le_succProbability_schnorrDirectProbGame
        setup23 (fun _ => 3) (fun _ => 2) 0 (by decide))
  · exact (by norm_num : (1 / 8 : ℝ≥0) ≤ (1 / 2 : ℝ≥0) ^ 3).trans
      (schnorrGroups.inv_two_pow_le_succProbability_schnorrDirectProbGame
        setup23 (fun _ => 3) (fun _ => 0) 0 (by decide))
  · exact (by norm_num : (1 / 8 : ℝ≥0) ≤ (1 / 2 : ℝ≥0) ^ 3).trans
      (schnorrGroups.inv_two_pow_le_succProbability_schnorrEavesdropProbGame
        setup23 (fun _ => 3) (fun _ => 4) (fun _ => 3) 0 (by decide))
  · exact schnorrGroups.isPPT_schnorrGuessingEavesdropper (by fun_prop)

/-- Leaked-nonce (`1` query) and affine related-nonce (`2` queries) recovery on `d23`: `7 / 8`
lower bounds for `(a = 2, b = 5)` and `(a = 1, b = 0)` with distinct messages `[false] ≠ [true]`,
valid query-only `Game.SuccWithin` refutations (`(3 / 4 : ℝ≥0)`), and `encSchnorrRelatedNonceInput`
injectivity (external `module` unfolding and the `msg₀ = msg₁` failure contrast are checked in
`schnorrRelatedNonceWordGame_same_message_lt`). -/
private theorem schnorr_d23_related_nonce_bounds (n : ℕ) :
    (7 / 8 : ℝ≥0) ≤
        Game.succProbability (schnorrGroups.schnorrRelatedNonceWordGame n d23 3 2 5
          [false] [true] schnorrGroups.schnorrRelatedNonceWordAdversary) ∧
      (7 / 8 : ℝ≥0) ≤
        Game.succProbability (schnorrGroups.schnorrRelatedNonceWordGame n d23 3 1 0
          [false] [true] schnorrGroups.schnorrRelatedNonceWordAdversary) ∧
      ¬ Game.SuccWithin
          (fun A n => schnorrGroups.schnorrLeakedNonceWordGame n d23 3 [false] A)
          (fun _ q A => ∀ x, (A x).IsQueryBounded q) (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
          (fun A n => schnorrGroups.schnorrRelatedNonceWordGame n d23 3 2 5 [false] [true] A)
          (fun _ q A => ∀ x, (A x).IsQueryBounded q) (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      (schnorrGroups.encSchnorrRelatedNonceInput ⟨d23, 3, [], [], [false], [], [true], []⟩ ≠
          schnorrGroups.encSchnorrRelatedNonceInput ⟨d23, 3, [], [], [true], [], [true], []⟩) := by
  have hsub : (7 / 8 : ℝ≥0) + (2 ^ 3 : ℝ≥0)⁻¹ ≤ 1 := by norm_num
  have hrel25 := schnorrGroups.one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame
    n d23 three_pow_le_d23 2 5 (msg₀ := [false]) (msg₁ := [true]) (by decide)
  have hrel10 := schnorrGroups.one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame
    n d23 three_pow_le_d23 1 0 (msg₀ := [false]) (msg₁ := [true]) (by decide)
  refine ⟨le_of_add_le_add_right (hsub.trans (tsub_le_iff_right.mp hrel25)),
    le_of_add_le_add_right (hsub.trans (tsub_le_iff_right.mp hrel10)), ?_, ?_, ?_⟩
  · intro hs
    have hl := schnorrGroups.one_sub_inv_two_pow_le_succProbability_schnorrLeakedNonceWordGame
      0 d23 three_pow_le_d23 [false]
    have hlt : (3 / 4 : ℝ≥0) < 1 - (2 ^ 3 : ℝ≥0)⁻¹ := lt_tsub_iff_right.mpr (by norm_num)
    exact hlt.not_ge
      (hl.trans (hs 0 1 _ schnorrGroups.isQueryBounded_schnorrLeakedNonceWordAdversary))
  · intro hs
    have hl := schnorrGroups.one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame
      0 d23 three_pow_le_d23 2 5 (msg₀ := [false]) (msg₁ := [true]) (by decide)
    have hlt : (3 / 4 : ℝ≥0) < 1 - (2 ^ 3 : ℝ≥0)⁻¹ := lt_tsub_iff_right.mpr (by norm_num)
    exact hlt.not_ge
      (hl.trans (hs 0 2 _ schnorrGroups.isQueryBounded_schnorrRelatedNonceWordAdversary))
  · intro heq
    have hinj := schnorrGroups.encSchnorrRelatedNonceInput.injective heq
    simp at hinj

/-- Equal-message nonce-reuse failure probe on `schnorrRelatedNonceWordGame`: when `msg₀ = msg₁`
with `a = 1`, `b = 0` on `d23` (`order = 11`), both signing queries share the same oracle key and
receive equal challenges `c₀ = c₁`, so extraction degenerates to `0` (`sk' = []`) and succeeds only
when `α = 0`; at `n = 4` this bounds success probability below `7 / 8`. -/
private theorem schnorrRelatedNonceWordGame_same_message_lt :
    Game.succProbability (schnorrGroups.schnorrRelatedNonceWordGame 4 d23 3 1 0
      [false] [false] schnorrGroups.schnorrRelatedNonceWordAdversary) < (7 / 8 : ℝ≥0) := by
  let msg : List Bool := [false]
  have hzero : schnorrGroups.encScalar d23 0 = [] := by
    simp [PrimeOrderGroupFamily.encScalar, encNat_apply]
  have hone : schnorrGroups.encScalar d23 1 = [true] := by
    have : Fact (1 < schnorrGroups.order d23) := ⟨by decide⟩
    simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ZMod.val_one]
    decide
  have hex (c z : List Bool) : schnorrGroups.schnorrRelatedNonceExtractWord
      (d23, schnorrGroups.encScalar d23 1, schnorrGroups.encScalar d23 0, c, z, c, z) = [] := by
    rw [hone, hzero]
    simp only [schnorrRelatedNonceExtractWord, extractNat,
      show schnorrGroups.order d23 = 11 from rfl]
    rw [show ofBits [true] = 1 from by decide, show ofBits [] = 0 from rfl,
      show 1 * ofBits c % 11 + 11 - ofBits c % 11 = 11 by omega]
    simp
  have heq :
      schnorrGroups.schnorrRelatedNonceWordGame 4 d23 3 1 0 msg msg
          schnorrGroups.schnorrRelatedNonceWordAdversary =
        ((ProbComp.eval (schnorrGroups.sampleExp 4 d23)).map
            (Nat.cast : ℕ → ZMod (schnorrGroups.order d23))).bind fun α =>
          PMF.pure (decide (α = 0)) := by
    unfold schnorrRelatedNonceWordGame
    rw [schnorrGroups.eval_schnorrSigKeyGen, PMF.map_comp, PMF.bind_map]
    simp only [schnorrRelatedNonceWordAdversary, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      schnorrGroups.schnorrCommitBits_encScalar]
    dsimp only [Bind.bind, Pure.pure, Function.comp_def]
    rw [PMF.bind_map]
    simp only [one_mul, add_zero]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    refine (congrArg (PMF.bind _) (funext fun r₀ => ?_)).trans (PMF.bind_const _ _)
    set q := encProd encBits encBits
      (msg, schnorrGroups.encode d23
        ((r₀ : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23))
    have hq : encProd encBits encBits (msg, schnorrGroups.encode d23
        ((r₀ : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)) = q := rfl
    have hor0 : ROMSignature.oracle (BitString 3) q [] =
        (PMF.uniformOfFintype (BitString 3)).bind fun c => PMF.pure (c, [(q, c)]) :=
      ROMSignature.run_oracle_of_lookup_eq_none rfl
    have horHit (c : BitString 3) : ROMSignature.oracle (BitString 3) q [(q, c)] =
        PMF.pure (c, [(q, c)]) :=
      ROMSignature.run_oracle_of_lookup_eq_some (by simp [List.lookup])
    have htake (c : BitString 3) : List.take 3 (List.ofFn c) = List.ofFn c :=
      List.take_of_length_le (List.length_ofFn (f := c)).le
    rw [hor0]
    simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Prod.map, id_eq,
      hq, horHit, Decoder.decode_enc, schnorrGroups.schnorrSignCoins_encScalar, htake]
    simp_rw [hex, ← hzero]
    simp only [PMF.bind_const, show ∀ x : ZMod (schnorrGroups.order d23),
      (schnorrGroups.encScalar d23 0 = schnorrGroups.encScalar d23 x) ↔ x = 0 from
        fun x => ⟨fun h => ((schnorrGroups.encScalar d23).injective h).symm, fun h => by rw [h]⟩]
  rw [heq]
  have hid : Game.succProbability ((PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))).bind
      fun α => PMF.pure (decide (α = 0))) = 1 / 11 := by
    rw [Game.succProbability, Cslib.Probability.PMF.bind_pure_decide_eq_apply_true' _ 0,
      PMF.uniformOfFintype_apply, ZMod.card, show schnorrGroups.order d23 = 11 from rfl,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
    norm_num
  have hadv := schnorrGroups.advantage_bind_sampleExp_le 4 d23
    (fun α => PMF.pure (decide (α = 0)))
  rw [Game.advantage, NNReal.nndist_eq] at hadv
  have hle := (le_max_left _ _).trans hadv
  rw [hid] at hle
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind] at hle ⊢
  exact lt_of_le_of_lt (tsub_le_iff_left.mp hle) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteSchnorrRelatedNonce
