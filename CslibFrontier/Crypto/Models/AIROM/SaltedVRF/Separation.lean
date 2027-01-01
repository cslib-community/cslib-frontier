/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Lookup-Table Attack and Concrete Separation for Salted Random-Oracle VRFs

This module proves that salting is necessary against large preprocessing advice for the
random-oracle VRF: when `Salt = Unit` and `|Out -> Out| <= 2 ^ S`, a zero-RO-query,
one-evaluation-query preprocessing adversary (`unsaltedVrfTableAdversary`) breaks adaptive
pseudorandomness with advantage at least
`(|Out| / |K|) * (1 - (1 - 1 / |Out|) ^ |K|) - 1 / |Out|`. Instantiating at
`K = Out = BitString 3`, `X = Bool`, `S = 24`, `q = 1`, `T = 0` separates unsalted (`>= 1/2`) from
salted (`Salt = BitString 30`, `< 1/4`).

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedVrfTableAdversary`: zero-RO-query, one-evaluation-query preprocessing
  adversary storing a lookup table from `H((), k, (x0, prove k x0))` to
  `H((), k, (x1, prove k x1))`.

## Main results

* `Cslib.Crypto.AIROM.unsaltedVrfTableAdversary_isQueryBounded`: the adversary makes zero online
  random-oracle queries.
* `Cslib.Crypto.AIROM.advantage_unsaltedVrfTableAdversary_ge`: concrete lower bound on the unsalted
  distinguishing advantage.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_vrf_separation`: concrete salted-vs-unsalted separation
  witness (`>= 1/2` vs `< 1/4`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Unsalted Zero-RO-Query Preprocessing Lookup-Table Attack -/

private noncomputable def unsaltedVrfEmb {Out : Type} [Fintype Out] [DecidableEq Out]
    {S : ℕ} (hS : Fintype.card (Out → Out) ≤ 2 ^ S) : (Out → Out) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))

private noncomputable def unsaltedVrfTable {PK K X Out Proof : Type} [Nonempty Out]
    (spec : SaltedVRFSpec PK K X Proof) (x0 x1 : X)
    (H : SaltedVRFDomain Unit K X Proof → Out) : Out → Out :=
  open scoped Classical in
  Function.extend (fun k : K => H ((), k, (x0, spec.prove k x0)))
    (fun k : K => H ((), k, (x1, spec.prove k x1)))
    fun _ => Classical.choice ‹Nonempty Out›

/-- Zero-RO-query, one-evaluation-query preprocessing adversary against the unsalted (`Salt = Unit`)
VRF: offline it stores a lookup table mapping `H((), k, (x0, prove k x0))` to
`H((), k, (x1, prove k x1))`; online it queries `eval x0`, challenges on `x1`, and checks whether
the challenge output matches the table entry. -/
public noncomputable def unsaltedVrfTableAdversary {PK K X Out Proof : Type}
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (spec : SaltedVRFSpec PK K X Proof) (x0 x1 : X) {S : ℕ}
    (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    SaltedVRFAdversary Unit K X Out Proof Out S where
  preprocess H := unsaltedVrfEmb hS (unsaltedVrfTable spec x0 x1 H)
  online σ inp :=
    match inp.2 with
    | .inl none => pure (.eval x0 (Classical.choice ‹Nonempty Out›))
    | .inl (some (_, (y0, _))) => pure (.challenge x1 y0)
    | .inr (y0, yStar) =>
      pure (.guess (decide (yStar = Function.invFun (unsaltedVrfEmb hS) σ y0)))

/-- `unsaltedVrfTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedVrfTableAdversary_isQueryBounded {PK K X Out Proof : Type}
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (spec : SaltedVRFSpec PK K X Proof) (x0 x1 : X) {S : ℕ}
    (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    (unsaltedVrfTableAdversary spec x0 x1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    dsimp only [unsaltedVrfTableAdversary]
    cases inp.2 with
    | inl opt =>
      cases opt with
      | none => exact OracleComp.IsCostBounded.pure _ 0
      | some p => exact OracleComp.IsCostBounded.pure _ 0
    | inr p => exact OracleComp.IsCostBounded.pure _ 0

private theorem unsaltedVrf_real_win {PK K X Out Proof : Type}
    [Fintype K] [Nonempty K] [DecidableEq X] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (spec : SaltedVRFSpec PK K X Proof) {x0 x1 : X} (hne : x0 ≠ x1) {S : ℕ}
    (hS : Fintype.card (Out → Out) ≤ 2 ^ S) (H : SaltedVRFDomain Unit K X Proof → Out) :
    Pr[(saltedVrfRealExp spec 1 ((unsaltedVrfTableAdversary spec x0 x1 hS).online
      ((unsaltedVrfTableAdversary spec x0 x1 hS).preprocess H))).run fun d => pure (H d)] =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        if H ((), k, (x1, spec.prove k x1)) =
            unsaltedVrfTable spec x0 x1 H (H ((), k, (x0, spec.prove k x0))) then (1 : ℝ)
        else 0 := by
  have hrun (k : K) :
      Pr[(saltedVrfLoop spec true () k ((unsaltedVrfTableAdversary spec x0 x1 hS).online
        ((unsaltedVrfTableAdversary spec x0 x1 hS).preprocess H)) 1 [] none).run
        fun d => pure (H d)] =
        if H ((), k, (x1, spec.prove k x1)) =
            unsaltedVrfTable spec x0 x1 H (H ((), k, (x0, spec.prove k x0)))
        then (1 : ℝ) else 0 := by
    rw [saltedVrfLoop]
    dsimp only [unsaltedVrfTableAdversary]
    simp only [run_bind, pure_bind, run_query]
    rw [saltedVrfLoop]
    simp only [saltedVrfChallenge, run_bind, pure_bind, List.mem_singleton, hne.symm, ↓reduceIte,
      run_query, saltedVrfDistinguish]
    rw [Function.leftInverse_invFun (unsaltedVrfEmb hS).injective (unsaltedVrfTable spec x0 x1 H)]
    by_cases h : H ((), k, (x1, spec.prove k x1)) =
        unsaltedVrfTable spec x0 x1 H (H ((), k, (x0, spec.prove k x0))) <;> simp [h]
  rw [run_saltedVrfRealExp]
  simp only [Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, hrun]

private theorem unsaltedVrf_ideal_win {PK K X Out Proof : Type}
    [Fintype K] [Nonempty K] [DecidableEq X] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (spec : SaltedVRFSpec PK K X Proof) {x0 x1 : X} (hne : x0 ≠ x1) {S : ℕ}
    (hS : Fintype.card (Out → Out) ≤ 2 ^ S) (H : SaltedVRFDomain Unit K X Proof → Out) :
    Pr[(saltedVrfIdealExp spec 1 ((unsaltedVrfTableAdversary spec x0 x1 hS).online
      ((unsaltedVrfTableAdversary spec x0 x1 hS).preprocess H))).run fun d => pure (H d)] =
      1 / (Fintype.card Out : ℝ) := by
  have hK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  have hrun (k : K) :
      Pr[(saltedVrfLoop spec false () k ((unsaltedVrfTableAdversary spec x0 x1 hS).online
        ((unsaltedVrfTableAdversary spec x0 x1 hS).preprocess H)) 1 [] none).run
        fun d => pure (H d)] = 1 / (Fintype.card Out : ℝ) := by
    rw [saltedVrfLoop]
    dsimp only [unsaltedVrfTableAdversary]
    simp only [run_bind, pure_bind, run_query]
    rw [saltedVrfLoop]
    simp only [saltedVrfChallenge, run_bind, pure_bind, List.mem_singleton, hne.symm, ↓reduceIte,
      Bool.false_eq_true, run_sample, saltedVrfDistinguish, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div]
    set target : Out := Function.invFun (unsaltedVrfEmb hS)
      (unsaltedVrfEmb hS (unsaltedVrfTable spec x0 x1 H)) (H ((), k, (x0, spec.prove k x0)))
    have hsum : ∑ y : Out, Pr[(pure (decide (y = target)) : ProbComp Bool)] = 1 := by
      rw [Finset.sum_eq_single target]
      · simp
      · intro y _ hy
        simp [hy]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simpa [run_pure] using congrArg (· / (Fintype.card Out : ℝ)) hsum
  rw [run_saltedVrfIdealExp, Finset.univ_unique, Finset.sum_singleton]
  simp only [Fintype.card_unique, Nat.cast_one, inv_one, one_mul, PUnit.default_eq_unit, hrun,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK]

/-- **Unsalted VRF Fixed-Advice Break.** Whenever `x0 != x1` and `|Out -> Out| <= 2 ^ S`, the
zero-RO-query, one-evaluation-query `unsaltedVrfTableAdversary` distinguishes the unsalted
(`Salt = Unit`) VRF from random with advantage at least
`(|Out| / |K|) * (1 - (1 - 1 / |Out|) ^ |K|) - 1 / |Out|`. -/
public theorem advantage_unsaltedVrfTableAdversary_ge {PK K X Out Proof : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    [Fintype Proof] [DecidableEq Proof]
    (spec : SaltedVRFSpec PK K X Proof) {x0 x1 : X} (hne : x0 ≠ x1) {S : ℕ}
    (hS : Fintype.card (Out → Out) ≤ 2 ^ S) :
    ((Fintype.card Out : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K) -
        1 / (Fintype.card Out : ℝ) ≤
      (Game.advantage
        (saltedVrfRealGame (Salt := Unit) spec 1 (unsaltedVrfTableAdversary spec x0 x1 hS))
        (saltedVrfIdealGame (Salt := Unit) spec 1
          (unsaltedVrfTableAdversary spec x0 x1 hS)) : ℝ) := by
  classical
  have hreal_ge : ((Fintype.card Out : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K) ≤
      Pr[saltedVrfRealGame (Salt := Unit) spec 1 (unsaltedVrfTableAdversary spec x0 x1 hS)] := by
    let e : K ↪ SaltedVRFDomain Unit K X Proof :=
      ⟨fun k => ((), k, (x0, spec.prove k x0)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1⟩
    have hexp : ∑ H : SaltedVRFDomain Unit K X Proof → Out,
        (uniformOracle (SaltedVRFDomain Unit K X Proof) Out H).toReal *
          ((Finset.univ.image fun k : K => H ((), k, (x0, spec.prove k x0))).card : ℝ) =
        (Fintype.card Out : ℝ) * (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K) := by
      convert expected_image_card_uniformOracle e
    have hlhs : ((Fintype.card Out : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Out : ℝ)) ^ Fintype.card K) =
        (Fintype.card K : ℝ)⁻¹ * ∑ H : SaltedVRFDomain Unit K X Proof → Out,
          (uniformOracle (SaltedVRFDomain Unit K X Proof) Out H).toReal *
            ((Finset.univ.image fun k : K => H ((), k, (x0, spec.prove k x0))).card : ℝ) := by
      rw [hexp]
      ring
    rw [saltedVrfRealGame, airomGame, Probability.PMF.bind_apply_toReal]
    simp_rw [unsaltedVrf_real_win spec hne hS]
    rw [hlhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun H _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (image_card_le_sum_extend (fun k : K => H ((), k, (x0, spec.prove k x0)))
        (fun k _ => H ((), k, (x1, spec.prove k x1)))
        (fun _ => Classical.choice ‹Nonempty Out›)) (by positivity)) ENNReal.toReal_nonneg
  have hideal_eq : Pr[saltedVrfIdealGame (Salt := Unit) spec 1
      (unsaltedVrfTableAdversary spec x0 x1 hS)] = 1 / (Fintype.card Out : ℝ) := by
    rw [saltedVrfIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
    simp_rw [unsaltedVrf_ideal_win spec hne hS, ← Finset.sum_mul,
      Probability.PMF.sum_toReal (uniformOracle (SaltedVRFDomain Unit K X Proof) Out), one_mul]
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  exact (show _ ≤ Pr[saltedVrfRealGame (Salt := Unit) spec 1
      (unsaltedVrfTableAdversary spec x0 x1 hS)] -
      Pr[saltedVrfIdealGame (Salt := Unit) spec 1 (unsaltedVrfTableAdversary spec x0 x1 hS)] by
    linarith [hreal_ge, hideal_eq]).trans (le_abs_self _)

/-- **Salted vs. Unsalted VRF Separation Witness.** On `K = Out = BitString 3`, `X = Bool`,
`PK = Proof = Unit`, `S = 24`, `q = 1`, and `T = 0` online random-oracle queries: the unsalted
(`Salt = Unit`) VRF is distinguished with advantage at least `1 / 2` by `unsaltedVrfTableAdversary`,
whereas every `(24, 0)`-`AI-ROM` adversary against the salted VRF with `Salt = BitString 30` has
advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_vrf_separation :
    let spec := SaltedVRFSpec.trivial (BitString 3) Bool
    (∃ (hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24),
      (unsaltedVrfTableAdversary spec false true hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedVrfRealGame (Salt := Unit) spec 1 (unsaltedVrfTableAdversary spec false true hS))
        (saltedVrfIdealGame (Salt := Unit) spec 1
          (unsaltedVrfTableAdversary spec false true hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : SaltedVRFAdversary (BitString 30) (BitString 3) Bool (BitString 3) Unit State 24),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedVrfRealGame spec 1 A) (saltedVrfIdealGame spec 1 A) : ℝ) < 1 / 4) := by
  intro spec
  have hK : Fintype.card (BitString 3) = 8 := by simp [BitString]
  have hSalt : Fintype.card (BitString 30) = 2 ^ 30 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
  have h2_30 : (2 : ℝ) ^ 30 = 1024 ^ 3 := by
    rw [show (30 : ℕ) = 10 * 3 by norm_num, pow_mul, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  constructor
  · have hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24 := by simp [BitString]
    refine ⟨hS, unsaltedVrfTableAdversary_isQueryBounded spec false true hS, ?_⟩
    have h := advantage_unsaltedVrfTableAdversary_ge spec (x0 := false) (x1 := true)
      Bool.false_ne_true hS
    rw [hK] at h
    exact le_trans (by norm_num) h
  · intro State A hA
    have hb := airom_saltedVrf_le (q := 1) (T := 0) (P := 65536) (slack := 4)
      spec A hA (by norm_num) (by norm_num)
    rw [hSalt, hK, h2pow] at hb
    have hterm : 2 * Real.log 2 * ((24 : ℝ) + 4) * (((1 + 2) * 0 + (1 + 1) : ℕ) : ℝ) /
        ((65536 : ℕ) : ℝ) ≤ 2 * 1 * (24 + 4) * 2 / 65536 := by
      have hmul := mul_le_mul_of_nonneg_left hlog2
        (by positivity : (0 : ℝ) ≤ 2 * (24 + 4) * 2 / 65536)
      push_cast at *
      linarith
    have hnum : 2 * ((65536 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) +
        2 * (((1 + 2) * 0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) +
        2 * 1 * (24 + 4) * 2 / 65536 + 1 / 16 < 1 / 4 := by
      norm_num [Nat.cast_pow, h2_30]
    linarith

/-! ### Non-Vacuity Witnesses -/

private example :
    let spec := SaltedVRFSpec.trivial (BitString 4) Bool
    let O : BitFixingOracle (SaltedVRFDomain (BitString 10) (BitString 4) Bool Unit)
        (BitString 4) 0 :=
      { fixed := ∅, card_le := Nat.zero_le 0,
        vals := fun _ => (fun _ : Fin 4 => false : BitString 4) }
    let B : SaltedVRFOnline (BitString 10) (BitString 4) Bool (BitString 4) Unit Unit :=
      fun _ => pure (.guess false)
    (Game.advantage (bfromGame O (saltedVrfRealExp spec 0) B)
      (bfromGame O (saltedVrfIdealExp spec 0) B) : ℝ) ≤ 0 := by
  let spec := SaltedVRFSpec.trivial (BitString 4) Bool
  let O : BitFixingOracle (SaltedVRFDomain (BitString 10) (BitString 4) Bool Unit)
      (BitString 4) 0 :=
    { fixed := ∅, card_le := Nat.zero_le 0,
      vals := fun _ => (fun _ : Fin 4 => false : BitString 4) }
  let B : SaltedVRFOnline (BitString 10) (BitString 4) Bool (BitString 4) Unit Unit :=
    fun _ => pure (.guess false)
  have hb := bfrom_saltedVrf_le (P := 0) (q := 0) (T := 0) spec O B (fun _ => .pure _ 0)
  simpa using hb

private example {State : ℕ → Type}
    (A : ∀ n, SaltedVRFAdversary Unit (BitString n) Bool (BitString n) Unit (State n) 0)
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible (fun n =>
      Game.advantage
        (saltedVrfRealGame (SaltedVRFSpec.trivial (BitString n) Bool) 1 (A n))
        (saltedVrfIdealGame (SaltedVRFSpec.trivial (BitString n) Bool) 1 (A n))) :=
  negligible_airom_saltedVrf (fun n => SaltedVRFSpec.trivial (BitString n) Bool)
    (by fun_prop) (by fun_prop) (by simp)
    (.of_forall fun n => by simp [BitString]) A (.of_forall hA)

private example {State : ℕ → Type}
    (A : ∀ n, SaltedVRFAdversary (BitString n) (BitString n) Bool (BitString n) Unit (State n) 0)
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n =>
      Game.advantage
        (saltedVrfRealGame (SaltedVRFSpec.trivial (BitString n) Bool) n (A n))
        (saltedVrfIdealGame (SaltedVRFSpec.trivial (BitString n) Bool) n (A n))) :=
  negligible_airom_saltedVrf (fun n => SaltedVRFSpec.trivial (BitString n) Bool)
    (by fun_prop) (by fun_prop) (by simp)
    (.of_forall fun n => by simp [BitString]) A (.of_forall hA)

end Cslib.Crypto.AIROM
