/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp

/-!
# Negative Witnesses, Unsalted Preprocessing Attack, and Salted Separation for DKG

Provides checked negative witnesses for all four `AI-ROM` games defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Defs` (`saltedDKGRealGame`, `saltedDKGIdealGame`,
`saltedDKGHitGame`, `saltedDKGDLogGame`), together with a zero-RO-query preprocessing distinguisher
breaking unsalted (`Salt = Unit`) derived-key secrecy with exact advantage `1 - 1 / |Out|` whenever
`|F -> Out| <= 2 ^ S`, and a concrete 2-out-of-3 `ZMod 5` separation witness against salted
Pedersen-Feldman DKG with `Salt = BitString 16`, `Out = BitString 2`, `S = 10`, and `T = 0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDKG.unsaltedDKGTableAdversary`: zero-RO-query preprocessing
  distinguisher storing the lookup table `fun x : F => H ((), x, info0)` in `S` advice bits.

## Main results

* `Cslib.Crypto.AIROM.SaltedDKG.succProbability_saltedDKGRealGame_const_true`,
  `Cslib.Crypto.AIROM.SaltedDKG.succProbability_saltedDKGIdealGame_const_true`,
  `Cslib.Crypto.AIROM.SaltedDKG.succProbability_saltedDKGHitGame_const_guess`,
  `Cslib.Crypto.AIROM.SaltedDKG.succProbability_saltedDKGDLogGame_const_guess`: negative witnesses
  for all four public `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedDKG.isQueryBounded_unsaltedDKGTableAdversary`,
  `Cslib.Crypto.AIROM.SaltedDKG.advantage_unsaltedDKGTableAdversary_eq`: zero-query exact
  advantage `1 - 1 / |Out|` against unsalted (`Salt = Unit`) DKG whenever `|F -> Out| <= 2 ^ S`.
* `Cslib.Crypto.AIROM.SaltedDKG.salted_vs_unsalted_dkg_separation`: concrete 2-out-of-3 `ZMod 5`
  separation witness (`3 / 4` unsalted vs `< 1 / 4` salted at `S = 10, T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedDKG

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.DKG (DealerCoins)

/-! ### Checked Negative Witnesses for All Public `AI-ROM` Games -/

section GameWitnesses

variable {F Party G Salt Info Out State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Info] [DecidableEq Info]
  [Fintype Out] [Nonempty Out]

/-- Constant-`true` adversary wins `saltedDKGRealGame` with exact probability `1`. -/
public theorem succProbability_saltedDKGRealGame_const_true {S : ℕ}
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params) :
    Game.succProbability (saltedDKGRealGame (Salt := Salt) (Info := Info) (Out := Out)
      (State := State) (S := S) params I Q hStar g h corrupt extra
      { preprocess := fun _ _ => false, online := fun _ _ => pure (.guess true) }) = 1 := by
  have hg : saltedDKGRealGame (Salt := Salt) (Info := Info) (Out := Out) (State := State) (S := S)
      params I Q hStar g h corrupt extra
      { preprocess := fun _ _ => false, online := fun _ _ => pure (.guess true) } =
      PMF.pure true := by
    simp [saltedDKGRealGame, airomGame, saltedDKGRealExp, saltedDKGRealBody,
      run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_const, PMF.map, Function.comp_def]
  rw [hg]
  simp [Game.succProbability]

/-- Constant-`true` adversary wins `saltedDKGIdealGame` with exact probability `1`. -/
public theorem succProbability_saltedDKGIdealGame_const_true {S : ℕ}
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params) :
    Game.succProbability (saltedDKGIdealGame (Salt := Salt) (Info := Info) (Out := Out)
      (State := State) (S := S) params I Q hStar g h corrupt extra
      { preprocess := fun _ _ => false, online := fun _ _ => pure (.guess true) }) = 1 := by
  have hg : saltedDKGIdealGame (Salt := Salt) (Info := Info) (Out := Out) (State := State) (S := S)
      params I Q hStar g h corrupt extra
      { preprocess := fun _ _ => false, online := fun _ _ => pure (.guess true) } =
      PMF.pure true := by
    simp [saltedDKGIdealGame, airomGame, saltedDKGIdealExp, saltedDKGIdealBody,
      run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_const, PMF.map, Function.comp_def]
  rw [hg]
  simp [Game.succProbability]

/-- Fixed-scalar 1-query adversary wins `saltedDKGHitGame` with exact probability `1 / |F|` when
honest dealer `hStar in Q`. -/
public theorem succProbability_saltedDKGHitGame_const_guess {S : ℕ}
    (params : Shamir.Params F Party) (I Q : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q)
    (g h : G) (corrupt extra : Party → DealerCoins params) (info0 : Info) (x0 : F) :
    (Game.succProbability (saltedDKGHitGame (Salt := Salt) (Info := Info) (Out := Out)
      (State := State) (S := S) params I Q hStar g h corrupt extra
      { preprocess := fun _ _ => false
        online := fun _ c =>
          ProbOracleComp.query (c.view.salt, x0, info0) >>= fun _ => pure (.guess false) }) : ℝ) =
      1 / (Fintype.card F : ℝ) := by
  rw [Game.coe_succProbability, saltedDKGHitGame, airomGame, Probability.PMF.bind_apply_toReal]
  have hinner (H : SaltedDKGDomain Salt F Info → Out) :
      Pr[(saltedDKGHitExp (Info := Info) (Out := Out) (State := State) params I Q hStar g h
          corrupt extra fun c => ProbOracleComp.query (c.view.salt, x0, info0) >>= fun _ =>
            pure (.guess false)).run fun x => pure (H x)] =
        1 / (Fintype.card F : ℝ) := by
    unfold saltedDKGHitExp
    have hstep (a : Salt) : ((logHandler (a, x0, info0)).run []).run (fun x => pure (H x)) =
        pure (H (a, x0, info0), [((a, x0, info0), H (a, x0, info0))]) := by
      simp [logHandler, StateT.run, run_query]
    have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
    have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
    have hsum : ∑ a₀ : F,
        (if x0 = a₀ + dkgRestSecret params I Q hStar corrupt extra then (1 : ℝ) else 0) = 1 := by
      have heq (a₀ : F) : (x0 = a₀ + dkgRestSecret params I Q hStar corrupt extra) ↔
          a₀ = x0 - dkgRestSecret params I Q hStar corrupt extra :=
        ⟨fun hx => eq_sub_of_add_eq hx.symm, fun hx => by rw [hx, sub_add_cancel]⟩
      simp_rw [heq]
      simp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, saltedDKGLogBody, simulateState_bind,
      simulateState_query, simulateState_pure, StateT.run_bind, StateT.run_pure,
      bind_assoc, pure_bind, run_pure, dkgViewOf, dkgJointSecret_allCoins params I Q hhStarQ,
      hstep, List.any_cons, List.any_nil, Bool.or_false, ProbComp.eval_pure, true_and,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hite (a₀ : F) :
        (PMF.pure (decide (x0 = a₀ + dkgRestSecret params I Q hStar corrupt extra)) true).toReal =
          if x0 = a₀ + dkgRestSecret params I Q hStar corrupt extra then 1 else 0 := by
      by_cases hx : x0 = a₀ + dkgRestSecret params I Q hStar corrupt extra <;>
        simp [hx, PMF.pure_apply]
    simp_rw [hite, ← Finset.mul_sum, hsum]
    simp [hFne, hSne]
  simp_rw [hinner, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- Fixed-scalar 1-query adversary wins `saltedDKGDLogGame` with exact probability `1 / |F|`
whenever `g != 0`. -/
public theorem succProbability_saltedDKGDLogGame_const_guess [DecidableEq G] {S : ℕ}
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J) (hStar : Party)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (info0 : Info) (x0 : F) :
    (Game.succProbability (saltedDKGDLogGame (Salt := Salt) (Info := Info) (Out := Out)
      (State := State) (S := S) params I J Q hIJ hStar g h corrupt extra
      { preprocess := fun _ _ => false
        online := fun _ c =>
          ProbOracleComp.query (c.view.salt, x0, info0) >>= fun _ => pure (.guess false) }) : ℝ) =
      1 / (Fintype.card F : ℝ) := by
  rw [Game.coe_succProbability, saltedDKGDLogGame, airomGame, Probability.PMF.bind_apply_toReal]
  have hinner (H : SaltedDKGDomain Salt F Info → Out) :
      Pr[(saltedDKGDLogExp (Info := Info) (Out := Out) (State := State) params I J Q hIJ hStar g h
          corrupt extra fun c => ProbOracleComp.query (c.view.salt, x0, info0) >>= fun _ =>
            pure (.guess false)).run fun x => pure (H x)] =
        1 / (Fintype.card F : ℝ) := by
    unfold saltedDKGDLogExp
    have hstep (a : Salt) : ((logHandler (a, x0, info0)).run []).run (fun x => pure (H x)) =
        pure (H (a, x0, info0), [((a, x0, info0), H (a, x0, info0))]) := by
      simp [logHandler, StateT.run, run_query]
    have hRne : (Fintype.card (Shamir.Randomness params) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := Shamir.Randomness params)
    have hJne : (Fintype.card (J → F) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := J → F)
    have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
    have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
    have hite (sk : F) : (PMF.pure (decide (x0 = sk)) true).toReal = if x0 = sk then 1 else 0 := by
      by_cases hx : x0 = sk <;> simp [hx, PMF.pure_apply]
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, saltedDKGLogBody, simulateState_bind,
      simulateState_query, simulateState_pure, StateT.run_bind, StateT.run_pure,
      bind_assoc, pure_bind, run_pure, dkgViewSim, hstep, List.any_cons, List.any_nil,
      Bool.or_false, ProbComp.eval_pure, true_and, smul_left_inj hg, hite,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hSne, hFne, hJne, hRne]
    simp [← Finset.sum_div, hFne]
  simp_rw [hinner, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

end GameWitnesses

/-! ### Unsalted (`Salt = Unit`) Preprocessing Attack and Salted Separation -/

private noncomputable def recoverDlog (F : Type) {G : Type} [Zero F] [SMul F G] (g pk : G) : F :=
  @Function.invFun F G ⟨0⟩ (fun k : F => k • g) pk

private theorem recoverDlog_smul {F G : Type} [Zero F] [SMul F G] {g : G}
    (hg : Function.Injective fun k : F => k • g) (sk : F) :
    recoverDlog F g (sk • g) = sk :=
  @Function.leftInverse_invFun F G ⟨0⟩ (fun k : F => k • g) hg sk

/-- Zero-RO-query preprocessing distinguisher against unsalted (`Salt = Unit`) salted DKG
derived-session-key secrecy: whenever `|F -> Out| <= 2 ^ S`, `preprocess H` encodes the lookup table
`fun x : F => H ((), x, info0)` into `S` advice bits; online, it requests session context `info0`,
recovers `sk` from `view.publicKey = sk * g`, and accepts iff the returned key matches the table. -/
public noncomputable def unsaltedDKGTableAdversary {F Party G Info Out : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [AddCommGroup G] [Module F G]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (info0 : Info) {S : ℕ}
    (hS : Fintype.card (F → Out) ≤ 2 ^ S) :
    SaltedDKGAdversary F Party G Unit Info Out Unit params I S where
  preprocess H := BitString.fintypeEncodingOfCardLe (F → Out) hS fun x => H ((), x, info0)
  online σ c :=
    match c.reply with
    | none => pure (.derive info0 ())
    | some ((), key) =>
      open scoped Classical in
      let tbl : F → Out := Function.invFun (BitString.fintypeEncodingOfCardLe (F → Out) hS) σ
      pure (.guess (decide (key = tbl (recoverDlog F g c.view.publicKey))))

/-- `unsaltedDKGTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedDKGTableAdversary {F Party G Info Out : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [AddCommGroup G] [Module F G]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (info0 : Info) {S : ℕ}
    (hS : Fintype.card (F → Out) ≤ 2 ^ S) :
    (unsaltedDKGTableAdversary params I g info0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedDKGTableAdversary]
    cases c.reply with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      rcases p with ⟨⟨⟩, _⟩
      exact OracleComp.IsCostBounded.pure _ 0

private theorem dkgViewOf_publicKey_allCoins {F Party G Salt : Type}
    [Field F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G) (a : Salt)
    (corrupt extra : Party → DealerCoins params) (honest : DealerCoins params) :
    (dkgViewOf params I Q g h a (dkgAllCoins params I hStar corrupt extra honest)).publicKey =
      (∑ j ∈ Q, (dkgAllCoins params I hStar corrupt extra honest j).secret) • g := by
  calc _ = ∑ j ∈ Q, (dkgAllCoins params I hStar corrupt extra honest j).secret • g :=
        Finset.sum_congr rfl fun j hj => by simp [hj]
    _ = (∑ j ∈ Q, (dkgAllCoins params I hStar corrupt extra honest j).secret) • g := by
        rw [Finset.sum_smul]

private theorem tableAdversary_inv {F G Info Out : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    [Fintype Out] [Nonempty Out]
    {g : G} (hg : g ≠ 0) (info0 : Info) {S : ℕ} (hS : Fintype.card (F → Out) ≤ 2 ^ S)
    (H : SaltedDKGDomain Unit F Info → Out) (sk : F) :
    Function.invFun (BitString.fintypeEncodingOfCardLe (F → Out) hS)
      (BitString.fintypeEncodingOfCardLe (F → Out) hS fun x => H ((), x, info0))
      (recoverDlog F g (sk • g)) = H ((), sk, info0) := by
  have h1 := Function.leftInverse_invFun
    (BitString.fintypeEncodingOfCardLe (F → Out) hS).injective (fun x : F => H ((), x, info0))
  have h2 := recoverDlog_smul (smul_left_injective F hg) sk
  rw [h1, h2]

private theorem succProbability_saltedDKGRealGame_unsaltedDKGTableAdversary
    {F Party G Info Out : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [Fintype Info] [DecidableEq Info]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (info0 : Info) {S : ℕ} (hS : Fintype.card (F → Out) ≤ 2 ^ S) :
    (Game.succProbability (saltedDKGRealGame (Salt := Unit) params I Q hStar g h corrupt extra
      (unsaltedDKGTableAdversary params I g info0 hS)) : ℝ) = 1 := by
  have hg1 : saltedDKGRealGame (Salt := Unit) params I Q hStar g h corrupt extra
      (unsaltedDKGTableAdversary params I g info0 hS) = PMF.pure true := by
    unfold saltedDKGRealGame airomGame saltedDKGRealExp saltedDKGRealBody
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun H _ => ?_).trans (PMF.bind_const _ _)
    have hunit : ∀ a : Unit, a = () := fun _ => rfl
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, unsaltedDKGTableAdversary,
      dkgViewOf_publicKey_allCoins, tableAdversary_inv hg info0 hS,
      hunit, decide_true, PMF.bind_const]
  rw [Game.coe_succProbability, hg1]
  simp

private theorem succProbability_saltedDKGIdealGame_unsaltedDKGTableAdversary
    {F Party G Info Out : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [Fintype Info] [DecidableEq Info]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (info0 : Info) {S : ℕ} (hS : Fintype.card (F → Out) ≤ 2 ^ S) :
    (Game.succProbability (saltedDKGIdealGame (Salt := Unit) params I Q hStar g h corrupt extra
      (unsaltedDKGTableAdversary params I g info0 hS)) : ℝ) =
      1 / (Fintype.card Out : ℝ) := by
  let A := unsaltedDKGTableAdversary params I g info0 hS
  rw [Game.coe_succProbability, saltedDKGIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
  have hinner (H : SaltedDKGDomain Unit F Info → Out) :
      Pr[(saltedDKGIdealExp params I Q hStar g h corrupt extra (A.online (A.preprocess H))).run
          fun x => pure (H x)] = 1 / (Fintype.card Out : ℝ) := by
    unfold saltedDKGIdealExp saltedDKGIdealBody
    have hunit : ∀ a : Unit, a = () := fun _ => rfl
    have hRne : (Fintype.card (Shamir.Randomness params) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero (α := Shamir.Randomness params)
    have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
    have hOne : (Fintype.card Out : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Out)
    have hite (sk : F) (u : Out) :
        (PMF.pure (decide (u = H ((), sk, info0))) true).toReal =
          if u = H ((), sk, info0) then 1 else 0 := by
      by_cases hu : u = H ((), sk, info0) <;> simp [hu, PMF.pure_apply]
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, A, unsaltedDKGTableAdversary, pure_bind,
      run_pure, dkgViewOf_publicKey_allCoins, tableAdversary_inv hg info0 hS, hunit,
      ProbComp.eval_pure, hite, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_unit, Nat.cast_one, inv_one, one_mul, one_div]
    field_simp [hRne, hFne]
    simp only [← Finset.sum_div, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [hFne, hOne]
  refine (Finset.sum_congr rfl fun H _ => congrArg (_ * ·) (hinner H)).trans ?_
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Exact Unsalted Derived-Key Break.** Without salt (`Salt = Unit`), whenever `g != 0` and
`|F -> Out| <= 2 ^ S`, `unsaltedDKGTableAdversary` distinguishes real from ideal derived session
keys with exact advantage `1 - 1 / |Out|` using zero online random-oracle queries. -/
public theorem advantage_unsaltedDKGTableAdversary_eq {F Party G Info Out : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G]
    [Fintype Info] [DecidableEq Info]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (info0 : Info) {S : ℕ} (hS : Fintype.card (F → Out) ≤ 2 ^ S) :
    (Game.advantage
      (saltedDKGRealGame (Salt := Unit) params I Q hStar g h corrupt extra
        (unsaltedDKGTableAdversary params I g info0 hS))
      (saltedDKGIdealGame (Salt := Unit) params I Q hStar g h corrupt extra
        (unsaltedDKGTableAdversary params I g info0 hS)) : ℝ) =
      1 - 1 / (Fintype.card Out : ℝ) := by
  rw [Game.coe_advantage,
    succProbability_saltedDKGRealGame_unsaltedDKGTableAdversary params I Q hStar hg h corrupt extra
      info0 hS,
    succProbability_saltedDKGIdealGame_unsaltedDKGTableAdversary params I Q hStar hg h corrupt extra
      info0 hS,
    abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀
      (by exact_mod_cast Fintype.card_pos (α := Out)) (by positivity)))]

/-- **Concrete Salted vs. Unsalted DKG Derived-Key Separation Witness.** For 2-out-of-3
(degree `t = 1`, threshold `2`, `k = 3`, `I = {0}`, `Q = {0, 1}`, `hStar = 1`) Pedersen-Feldman
DKG over `ZMod 5` (`g = 1, h = 2`) with `Out = BitString 2`, `Info = Unit`, `S = 10`, and `T = 0`:
* Unsalted (`Salt = Unit`) derived-key secrecy is broken with exact advantage `3 / 4` by
  `unsaltedDKGTableAdversary`.
* Every `(10, 0)`-`AI-ROM` adversary against salted DKG with `Salt = BitString 16` has advantage
  strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_dkg_separation :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 5) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let Q : Finset (Fin 3) := {0, 1}
    let zeroC : Fin 3 → DealerCoins params := fun _ => ⟨0, 0, 0, 0⟩
    (∃ (hS : Fintype.card (ZMod 5 → BitString 2) ≤ 2 ^ 10),
      (unsaltedDKGTableAdversary params I (1 : ZMod 5) () hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedDKGRealGame (Salt := Unit) params I Q 1 (1 : ZMod 5) (2 : ZMod 5) zeroC zeroC
          (unsaltedDKGTableAdversary params I (1 : ZMod 5) () hS))
        (saltedDKGIdealGame (Salt := Unit) params I Q 1 (1 : ZMod 5) (2 : ZMod 5) zeroC zeroC
          (unsaltedDKGTableAdversary params I (1 : ZMod 5) () hS)) : ℝ) = 3 / 4) ∧
    (∀ {State : Type}
      (A : SaltedDKGAdversary (ZMod 5) (Fin 3) (ZMod 5) (BitString 16) Unit (BitString 2) State
        params I 10),
      A.IsQueryBounded 0 →
      (Game.advantage
        (saltedDKGRealGame params I Q 1 (1 : ZMod 5) (2 : ZMod 5) zeroC zeroC A)
        (saltedDKGIdealGame params I Q 1 (1 : ZMod 5) (2 : ZMod 5) zeroC zeroC A) : ℝ) <
        1 / 4) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro params I Q zeroC
  constructor
  · have hS : Fintype.card (ZMod 5 → BitString 2) ≤ 2 ^ 10 := by
      simp [BitString, ZMod.card]
    refine ⟨hS, isQueryBounded_unsaltedDKGTableAdversary params I (1 : ZMod 5) () hS, ?_⟩
    rw [advantage_unsaltedDKGTableAdversary_eq params I Q 1
      (one_ne_zero : (1 : ZMod 5) ≠ 0) (2 : ZMod 5) zeroC zeroC () hS]
    simp [BitString]
    norm_num
  · intro State A hA
    have h := airom_saltedDKG_zero_le_salt (S := 10) (P := 512) (slack := 4)
      params I Q (by decide : (1 : Fin 3) ∈ Q) (1 : ZMod 5) (2 : ZMod 5) zeroC zeroC A hA
      (by norm_num) (by norm_num)
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    rw [hSalt, h2pow] at h
    linarith

end Cslib.Crypto.AIROM.SaltedDKG
