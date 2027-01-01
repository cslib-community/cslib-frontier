/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOT.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedOT.SenderSecurity
public import CslibFrontier.Crypto.Models.AIROM.SaltedOT.Multi
import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle 1-out-of-2 Oblivious Transfer in BF-ROM and AI-ROM

This umbrella module re-exports the Bellare-Micali / Chou-Orlandi-style salted random-oracle
1-out-of-2 oblivious transfer scheme, its exact correctness and information-theoretic receiver
privacy, and its concrete BF-ROM, AI-ROM, balanced square-root, multi-instance hybrid, and
asymptotic Negligible sender-hiding bounds from
CslibFrontier.Crypto.Models.AIROM.SaltedOT.{Defs,SenderSecurity,Multi}.

It also proves that salting is necessary against preprocessing advice: with Salt = Unit,
K = Fin 3, and even a single bit of advice (S >= 1), the zero-RO-query majority-bit adversary
unsaltedOTMajAdversary breaks sender hiding with exact advantage 1 / 2 for every positive
message length mLen + 1, whereas with Salt = BitString 10, every (1, 0)-AI-ROM adversary
has advantage strictly below 1 / 4.

## Main definitions

* Cslib.Crypto.AIROM.unsaltedOTMajAdversary: zero-RO-query, 1-bit majority preprocessing
  adversary against the unsalted (Salt = Unit, K = Fin 3) OT scheme.

## Main results

* Cslib.Crypto.AIROM.isQueryBounded_unsaltedOTMajAdversary: makes zero online oracle queries.
* Cslib.Crypto.AIROM.advantage_unsaltedOTMajAdversary_eq: exact sender-hiding advantage 1 / 2.
* Cslib.Crypto.AIROM.salted_vs_unsalted_ot_separation: concrete separation witness on
  K = Fin 3, mLen = 1, S = 1, T = 0 (1 / 2 unsalted vs < 1 / 4 with Salt = BitString 10).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Fixed-Advice Separation Witness -/

private theorem otMajBit_agree_avg (b0 : Bool) :
    (∑ b : Fin 3 → Bool, ∑ s : Fin 3,
      if (xor b0 (b s) == Cslib.majority 3 b) then (1 : ℕ) else 0) = if b0 then 6 else 18 := by
  cases b0 <;> decide

private noncomputable def otMajAdvice {mLen S : ℕ}
    (H : SaltedOTDomain Unit (Fin 3) → BitString (mLen + 1)) : BitString S :=
  fun i => if i.val = 0 then Cslib.majority 3 fun s : Fin 3 => H ((), s, true) 0 else false

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`, `K = Fin 3`) 1-out-of-2
OT storing the majority first bit of `H ((), s, true)` in a single bit of advice (`S >= 1`). -/
public noncomputable def unsaltedOTMajAdversary {mLen S : ℕ} (hS : 1 ≤ S) :
    SaltedOTAdversary Unit (Fin 3) Unit (mLen + 1) S where
  preprocess H := otMajAdvice H
  online σ c := match c with
    | .inl _ => pure (.inl ⟨false, 0, fun _ => false, fun _ => false, fun _ => true, ()⟩)
    | .inr (_, _, ct) => pure (.inr (ct.2 0 == σ ⟨0, hS⟩))

/-- `unsaltedOTMajAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedOTMajAdversary {mLen S : ℕ} (hS : 1 ≤ S) :
    (unsaltedOTMajAdversary (mLen := mLen) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedOTMajAdversary]
    cases c <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem prob_otMajBit_agree {mLen : ℕ} (b0 : Bool) :
    ∑ H : SaltedOTDomain Unit (Fin 3) → BitString (mLen + 1),
      (uniformOracle (SaltedOTDomain Unit (Fin 3)) (BitString (mLen + 1)) H).toReal *
        ((3 : ℝ)⁻¹ * ∑ s : Fin 3,
          if (xor b0 (H ((), s, true) 0) == Cslib.majority 3 fun s' => H ((), s', true) 0)
          then (1 : ℝ) else 0) =
      if b0 then 1 / 4 else 3 / 4 := by
  let e : Fin 3 ↪ SaltedOTDomain Unit (Fin 3) :=
    ⟨fun s => ((), s, true), fun _ _ h => by simpa using h⟩
  let splitBit : (Fin 3 → BitString (mLen + 1)) ≃ (Fin 3 → Bool) × (Fin 3 → BitString mLen) :=
    (Equiv.arrowCongr (Equiv.refl (Fin 3))
      (Fin.consEquiv fun _ : Fin (mLen + 1) => Bool).symm).trans (Equiv.arrowProdEquivProdArrow ..)
  have hproj : (uniformOracle (SaltedOTDomain Unit (Fin 3)) (BitString (mLen + 1))).map
      (fun H s => H (e s) 0) = PMF.uniformOfFintype (Fin 3 → Bool) := by
    rw [uniformOracle,
      show (fun (H : SaltedOTDomain Unit (Fin 3) → BitString (mLen + 1)) s => H (e s) 0) =
        (Prod.fst ∘ splitBit) ∘ (fun H s => H (e s)) from rfl, ← PMF.map_comp,
      Probability.PMF.uniformOfFintype_pi_map_comp_embedding e, ← PMF.map_comp,
      Probability.PMF.uniformOfFintype_map_equiv splitBit,
      Probability.PMF.uniformOfFintype_prod_map_fst]
  have hsum := Probability.PMF.sum_map_mul
    (uniformOracle (SaltedOTDomain Unit (Fin 3)) (BitString (mLen + 1)))
    (fun H s => H (e s) 0)
    (fun b => (3 : ℝ)⁻¹ * ∑ s : Fin 3, if (xor b0 (b s) == Cslib.majority 3 b) then (1 : ℝ) else 0)
  rw [hproj] at hsum
  refine hsum.symm.trans ?_
  simp only [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← Finset.mul_sum]
  have hm : (∑ b : Fin 3 → Bool, ∑ s : Fin 3,
      if (xor b0 (b s) == Cslib.majority 3 b) then (1 : ℝ) else 0) = if b0 then 6 else 18 := by
    cases b0 <;> exact_mod_cast otMajBit_agree_avg _
  rw [hm]
  cases b0 <;> norm_num

private theorem otMaj_run_eq {mLen S : ℕ} (side : Bool) (hS : 1 ≤ S)
    (H : SaltedOTDomain Unit (Fin 3) → BitString (mLen + 1)) :
    Pr[(saltedOTSenderExp side ((unsaltedOTMajAdversary (mLen := mLen) hS).online
      ((unsaltedOTMajAdversary (mLen := mLen) hS).preprocess H))).run fun x => pure (H x)] =
      (3 : ℝ)⁻¹ * ∑ s : Fin 3,
        if (xor side (H ((), s, true) 0) == Cslib.majority 3 fun s' => H ((), s', true) 0)
        then (1 : ℝ) else 0 := by
  simp only [saltedOTSenderExp, unsaltedOTMajAdversary, saltedOTEncryptPair, otMajAdvice,
    run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
    Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rw [← Finset.mul_sum]
  refine congrArg ((3 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun s _ => ?_)
  have hbit : ((if side then (fun _ : Fin (mLen + 1) => true) else fun _ => false) +
      H ((), s, true)) 0 = xor side (H ((), s, true) 0) := by
    cases side <;> rfl
  rw [hbit]
  cases (xor side (H ((), s, true) 0) == Cslib.majority 3 fun s' => H ((), s', true) 0) <;>
    simp [ProbComp.eval_pure]

/-- **Unsalted OT Sender-Hiding Break.** With `Salt = Unit`, `K = Fin 3`, and `S >= 1` bit of
advice, `unsaltedOTMajAdversary` breaks sender hiding with exact advantage `1 / 2` for every
message length `mLen + 1`. -/
public theorem advantage_unsaltedOTMajAdversary_eq {mLen S : ℕ} (hS : 1 ≤ S) :
    (Game.advantage
      (saltedOTSenderGame false (unsaltedOTMajAdversary (mLen := mLen) hS))
      (saltedOTSenderGame true (unsaltedOTMajAdversary (mLen := mLen) hS)) : ℝ) = 1 / 2 := by
  have hside (side : Bool) :
      (Game.succProbability
        (saltedOTSenderGame side (unsaltedOTMajAdversary (mLen := mLen) hS)) : ℝ) =
      if side then 1 / 4 else 3 / 4 := by
    rw [Game.coe_succProbability, saltedOTSenderGame, airomGame, Probability.PMF.bind_apply_toReal]
    simp_rw [otMaj_run_eq side hS]
    exact prob_otMajBit_agree side
  rw [Game.coe_advantage, hside false, hside true]
  norm_num

/-- **Salted vs. Unsalted OT Separation Witness.** On `K = Fin 3`, `mLen = 1`, `S = 1`, and
`T = 0`: unsalted (`Salt = Unit`) OT is broken with exact sender-hiding advantage `1 / 2`, whereas
every `(1, 0)`-AI-ROM adversary against `Salt = BitString 10` achieves advantage strictly below
`1 / 4`. -/
public theorem salted_vs_unsalted_ot_separation :
    (∃ (hS : 1 ≤ 1),
      (unsaltedOTMajAdversary (mLen := 0) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedOTSenderGame false (unsaltedOTMajAdversary (mLen := 0) hS))
        (saltedOTSenderGame true (unsaltedOTMajAdversary (mLen := 0) hS)) : ℝ) = 1 / 2) ∧
    (∀ {State : Type}
      (A : SaltedOTAdversary (BitString 10) (Fin 3) State 1 1),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedOTSenderGame false A) (saltedOTSenderGame true A) : ℝ) < 1 / 4) := by
  refine ⟨⟨le_rfl, isQueryBounded_unsaltedOTMajAdversary le_rfl,
    advantage_unsaltedOTMajAdversary_eq le_rfl⟩, ?_⟩
  intro State A hA
  have h := airom_saltedOTSender_le_linear (P := 160) A hA (by norm_num) (slack := 4) (by norm_num)
  have hSalt : Fintype.card (BitString 10) = 1024 := by
    rw [BitString.card]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, Fintype.card_fin, h2pow] at h
  have hlin : 2 * Real.log 2 * ((1 : ℝ) + 4) * ((2 * 0 + 2 : ℕ) : ℝ) / (160 : ℝ) ≤ 1 / 8 := by
    have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * 5 * 2 / 160)
    push_cast
    linarith
  linarith

/-! ### Non-Vacuity Witnesses -/

private example :
    let a : BitString 4 := fun _ => false
    let u : BitString 4 := fun _ => true
    let r : BitString 4 := fun _ => false
    let H : SaltedOTDomain (BitString 4) (BitString 4) → BitString 2 := fun _ _ => false
    let m₀ : BitString 2 := fun _ => false
    let m₁ : BitString 2 := fun _ => true
    ∃ ct : BitString 2 × BitString 2,
      saltedOTSenderRespond a (Equiv.refl (BitString 4)) u H m₀ m₁
        (saltedOTReceiverMsg (Equiv.refl (BitString 4)) u true r) = some ct ∧
      saltedOTDecrypt a true r H ct = m₁ :=
  saltedOT_correct _ (Equiv.refl (BitString 4)) _ _ _ _ true _

private example :
    (PMF.uniformOfFintype (BitString 4)).map
        (saltedOTReceiverMsg (Equiv.refl (BitString 4)) (fun _ => true) false) =
      (PMF.uniformOfFintype (BitString 4)).map
        (saltedOTReceiverMsg (Equiv.refl (BitString 4)) (fun _ => true) true) :=
  saltedOT_receiver_privacy (Equiv.refl (BitString 4)) (fun _ => true)

private example :
    let O : BitFixingOracle (SaltedOTDomain (BitString 8) (BitString 8)) (BitString 4) 4 :=
      { fixed := {(fun _ => false, fun _ => false, false)}
        card_le := by simp
        vals := fun _ _ => false }
    let B : SaltedOTOnline (BitString 8) (BitString 8) Unit 4 := fun
      | .inl a => ProbOracleComp.query (a, fun _ => false, false) >>= fun _ =>
          pure (.inl ⟨false, fun _ => false, fun _ => false, fun _ => false, fun _ => true, ()⟩)
      | .inr _ => pure (.inr false)
    (Game.advantage (bfromGame O (saltedOTSenderExp false) B)
      (bfromGame O (saltedOTSenderExp true) B) : ℝ) ≤ 4 / 65536 + 6 / 256 := by
  intro O B
  refine (bfrom_saltedOTSender_le (T := 1) O B fun c => ?_).trans_eq ?_
  · dsimp only [B]
    cases c
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  · simp [BitString]
    norm_num

private example :
    let O : BitFixingOracle (SaltedOTDomain Unit (BitString 4)) (BitString 0) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => Fin.elim0 }
    let B : SaltedOTOnline Unit (BitString 4) Unit 0 := fun
      | .inl _ => pure (.inl ⟨false, fun _ => false, Fin.elim0, Fin.elim0, Fin.elim0, ()⟩)
      | .inr _ => pure (.inr false)
    (Game.advantage (bfromGame O (saltedOTSenderExp false) B)
      (bfromGame O (saltedOTSenderExp true) B) : ℝ) ≤ 0 := by
  intro O B
  refine (bfrom_saltedOTSender_le (T := 0) O B fun c => ?_).trans_eq ?_
  · dsimp only [B]
    cases c <;> exact .pure _ 0
  · simp

private example :
    let A : ∀ n, SaltedOTAdversary (BitString n) (BitString n) Unit 1 0 := fun _ =>
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => match c with
          | .inl _ => pure (.inl ⟨false, fun _ => false, fun _ => false,
              fun _ => false, fun _ => true, ()⟩)
          | .inr _ => pure (.inr false) }
    Negligible (fun n => Game.advantage (saltedOTSenderGame false (A n))
      (saltedOTSenderGame true (A n))) :=
  negligible_airom_saltedOTSender (T := fun _ => 0) (by fun_prop) (by simp)
    (.of_forall fun n => by simp [BitString]) _
    fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ c => by cases c <;> exact .pure _ 0

end Cslib.Crypto.AIROM
