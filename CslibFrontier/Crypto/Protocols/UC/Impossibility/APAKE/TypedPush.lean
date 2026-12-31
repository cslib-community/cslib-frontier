/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Order

/-!
# Embedded Typed-Push (`UC.TypedPush`) Impossibility for Plain-Model aPAKE (`fapake`)

Lifts the plain-model UC impossibility and quantitative trade-off for `fapake`
(`CslibFrontier/Crypto/Protocols/UC/Impossibility/APAKE.lean`) into `cslib-frontier`'s statically
typed, fuel-bounded, single-token pull-to-push embedding `ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean` and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`), together with exact zero-timeout
fuel thresholds and fuel-timeout sharpness on the closed witness `cleartextAPAKE`.

All definitions and theorems are original library results (no external theorem is claimed;
Canetti2020 and CanettiFischlin2001 are cited as background context only).

## Scope and model boundary

* **Embedded pull-bridge wrappers only:** quantifies strictly over `ucTypedPushSystem`
  (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`/`EnvComponent`
  participants; statistical, unbounded-local-computation, fixed two-party, static-corruption model.
  No equivalence to Canetti's ITM UC model ([Canetti2020]) is claimed.
* **Arbitrary ideal fuels vs. zero-timeout persistence:** because `TypedPush.exec` maps `none`
  (timeout) to `false` and `eval_run_ucTypedPushSystem_some_le` bounds every `TypedPush.run`
  acceptance probability by pull `UC.exec` at every fuel, the concrete typed-push trade-off
  (`avgServerAcceptProb_le_two_div_add_typedPush_advantage`) holds for **all** ideal fuels
  `fuel1Ideal, fuel2Ideal : Nat` with no lower bound on ideal fuels and no query bound on `S0`,
  once the real-side dummy fuels meet `4 * b0 + 7 <= fuel1Real` and `4 * b1 + 3 <= fuel2Real`.
  Companion zero-timeout persistence theorems certify `(run ...).eval none = 0` on the ideal side
  once `2 * b0 * (tS1 + 1) + 7 <= fuel1Ideal` and `2 * b1 * (tS0 + 1) + 3 <= fuel2Ideal`.
* **Exact fuel sharpness on `cleartextAPAKE`:** on `cleartextAPAKE` (`b0 = 1, b1 = 1`),
  `corruptClientEnv` completes with probability `1` (`PMF.pure (some true)`) for every
  `11 <= fuel` and times out with probability `1` (`PMF.pure none`) for every `fuel <= 10`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_corruptClientEnv_typedPush_real`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_corruptServerEnv_typedPush_real`: exact real-world
  `TypedPush.run` equivalence and zero-timeout completion at `4 * b0 + 7 <= fuel` and
  `4 * b1 + 3 <= fuel`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_corruptClientEnv_typedPush_ideal_none_eq_zero`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_corruptServerEnv_typedPush_ideal_none_eq_zero`:
  ideal-world zero-timeout persistence at `2 * b0 * (tS1 + 1) + 7 <= fuel` and
  `2 * b1 * (tS0 + 1) + 3 <= fuel`.
* `Cslib.Crypto.Protocols.UC.TypedPush.avgServerAcceptProb_le_two_div_add_typedPush_advantage`:
  concrete `ucTypedPushSystem` quantitative trade-off for every ideal fuel pair.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_indistinguishableWithin_fapake_typedPush`: concrete
  `ucTypedPushGame` `Game.IndistinguishableWithin` refutation.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_negligible_fapake_typedPush`: asymptotic refutation in
  `ucTypedPushSystem` against every `Adversary.PolyBounded` simulator.
* `Cslib.Crypto.Protocols.UC.TypedPush.cleartextAPAKE_corruptClient_typedPush_fuel_sharpness`:
  exact `10` vs. `11` scheduler-fuel sharpness on `cleartextAPAKE`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: Section 3.1.2 (single-token
  activation) and Section 4 (UC execution context only).
* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]:
  plain-model UC impossibility background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Polynomial
open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open scoped NNReal

private theorem dummyAdversary_isExtQueryBounded_one {n : ℕ} {NetQ NetR : Type}
    (κ : ℕ) (C : Finset (Fin n)) (q : NetQ) (s : (dummyAdversary n NetQ NetR κ C).State) :
    ProbOracleComp.IsQueryBounded (((dummyAdversary n NetQ NetR κ C).handle q).run s) 1 := by
  have h := (Machine.isBounded_id (netSpec NetQ NetR)).2 q s
  exact h.of_le fun u => by rcases u with _ | _ <;> [exact Nat.zero_le 1; exact le_rfl]

private theorem isExtQueryBounded_of_isBounded {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR} {κ tA : ℕ} {C : Finset (Fin n)}
    (hA : (A κ C).IsBounded tA) (q : AdvQ) (s : (A κ C).State) :
    ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA :=
  (hA.2 q s).of_le fun u => by rcases u with _ | _ <;> [exact Nat.zero_le 1; exact le_rfl]

private theorem succProbability_typedPush_le_pull {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    Game.succProbability (typedPushGame (ucTypedPushSystem π A C Z κ) z fuel) ≤
      Game.succProbability (UC.exec π A C Z κ z).eval := by
  refine Game.succProbability_mono ?_
  rw [eval_typedPushGame_true]
  exact eval_run_ucTypedPushSystem_some_le π A C Z κ z fuel true

/-! ### Exact real-world completion and ideal zero-timeout persistence -/

/-- Exact real-world `TypedPush.run` equivalence for `corruptClientEnv` under `dummyAdversary`
once `4 * b0 + 7 <= fuel` (charging `0` per private sample, `2` per party query, and `4` per
server network query). -/
theorem eval_run_corruptClientEnv_typedPush_real {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    {κ b0 fuel : ℕ} (h0 : OracleComp.IsCostBounded (schedServerCost NetQ0 NetQ1) (sched κ) b0)
    (hfuel : 4 * b0 + 7 ≤ fuel) (z : List Bool) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptClientEnv P sched uid sid pwd) κ) z fuel).eval =
    (UC.exec P.toProtocol (dummyAdversary 2 _ _) ∅
      (honestServerDictEnv sched uid sid pwd) κ []).eval.map some := by
  have hcost := (isCostBounded_corruptClientEnv_steps P uid sid pwd h0 2 4 z).mono
    (show 3 * 2 + b0 * 4 ≤ 4 * b0 + 6 by omega)
  rw [eval_run_ucTypedPushSystem_of_cost P.toProtocol (dummyAdversary 2 _ _) {1}
    (corruptClientEnv P sched uid sid pwd) κ z hcost
    (dummyAdversary_isExtQueryBounded_one κ {1}) (by omega)]
  rw [eval_exec_real_corruptClientEnv P sched uid sid pwd κ z []]

/-- Exact real-world `TypedPush.run` equivalence for `corruptServerEnv` under `dummyAdversary`
once `4 * b1 + 3 <= fuel` (charging `0` per private sample, `2` for `clientSession`, and `4` per
client network query). -/
theorem eval_run_corruptServerEnv_typedPush_real {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    (C₀ : Finset (Fin 2)) {κ b1 fuel : ℕ}
    (h1 : OracleComp.IsCostBounded (schedClientCost NetQ0 NetQ1) (sched κ) b1)
    (hfuel : 4 * b1 + 3 ≤ fuel) (z : List Bool) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) C₀
      (corruptServerEnv S₁ sched uid sid pwd) κ) z fuel).eval =
    (UC.exec P.toProtocol (dummyAdversary 2 _ _) C₀
      (corruptServerEnv S₁ sched uid sid pwd) κ z).eval.map some := by
  have hcost := (isCostBounded_corruptServerEnv_steps S₁ uid sid pwd h1 2 4 z).mono
    (show 2 + b1 * 4 ≤ 4 * b1 + 2 by omega)
  exact eval_run_ucTypedPushSystem_of_cost P.toProtocol (dummyAdversary 2 _ _) C₀
    (corruptServerEnv S₁ sched uid sid pwd) κ z hcost
    (dummyAdversary_isExtQueryBounded_one κ C₀) (by omega)

/-- Ideal-world zero-timeout persistence for `corruptClientEnv` against any `tS1`-bounded simulator
`S1` once `2 * b0 * (tS1 + 1) + 7 <= fuel`. -/
theorem eval_run_corruptClientEnv_typedPush_ideal_none_eq_zero {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    {S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    {κ b0 tS₁ fuel : ℕ}
    (h0 : OracleComp.IsCostBounded (schedServerCost NetQ0 NetQ1) (sched κ) b0)
    (hS₁ : (S₁ κ {1}).IsBounded tS₁) (hfuel : 2 * b0 * (tS₁ + 1) + 7 ≤ fuel) (z : List Bool) :
    (run (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol S₁ {1}
      (corruptClientEnv P sched uid sid pwd) κ) z fuel).eval none = 0 := by
  have hcost := (isCostBounded_corruptClientEnv_steps P uid sid pwd h0 2 (2 * (tS₁ + 1)) z).mono
    (show 3 * 2 + b0 * (2 * (tS₁ + 1)) ≤ 2 * b0 * (tS₁ + 1) + 6 by
      rw [← Nat.mul_assoc, Nat.mul_comm b0 2]; omega)
  rw [eval_run_ucTypedPushSystem_of_cost (fapake sampleKey keyDom).toProtocol S₁ {1}
    (corruptClientEnv P sched uid sid pwd) κ z hcost
    (isExtQueryBounded_of_isBounded hS₁) (by omega)]
  simp [PMF.map_apply]

/-- Ideal-world zero-timeout persistence for `corruptServerEnv` against any `tS0`-bounded simulator
`S0` once `2 * b1 * (tS0 + 1) + 3 <= fuel`. -/
theorem eval_run_corruptServerEnv_typedPush_ideal_none_eq_zero {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    {S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool)
    (C₀ : Finset (Fin 2)) {κ b1 tS₀ fuel : ℕ}
    (h1 : OracleComp.IsCostBounded (schedClientCost NetQ0 NetQ1) (sched κ) b1)
    (hS₀ : (S₀ κ C₀).IsBounded tS₀) (hfuel : 2 * b1 * (tS₀ + 1) + 3 ≤ fuel) (z : List Bool) :
    (run (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol S₀ C₀
      (corruptServerEnv S₁ sched uid sid pwd) κ) z fuel).eval none = 0 := by
  have hcost := (isCostBounded_corruptServerEnv_steps S₁ uid sid pwd h1 2 (2 * (tS₀ + 1)) z).mono
    (show 2 + b1 * (2 * (tS₀ + 1)) ≤ 2 * b1 * (tS₀ + 1) + 2 by
      rw [← Nat.mul_assoc, Nat.mul_comm b1 2]; omega)
  rw [eval_run_ucTypedPushSystem_of_cost (fapake sampleKey keyDom).toProtocol S₀ C₀
    (corruptServerEnv S₁ sched uid sid pwd) κ z hcost
    (isExtQueryBounded_of_isBounded hS₀) (by omega)]
  simp [PMF.map_apply]

/-! ### Concrete and asymptotic `UC.TypedPush` impossibility -/

/-- **Concrete `UC.TypedPush` Plain-Model aPAKE Trade-Off (arbitrary ideal fuels):** once the real
dummy-adversary fuels meet `4 * b0 + 7 <= fuel1Real` and `4 * b1 + 3 <= fuel2Real`, for **every**
ideal fuel pair `fuel1Ideal, fuel2Ideal : Nat` (no lower bound on ideal fuels, no budget on `S0`),
every `S1`, `S0`, and every `C0` with `1 notin C0`,
`avgServerAcceptProb <= 2 / (n + 1) + adv_TP(C = {1}) + adv_TP(C0)`. -/
theorem avgServerAcceptProb_le_two_div_add_typedPush_advantage
    {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    (hpwd : Function.Injective pwd) {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀)
    {κ b0 b1 fuel₁Real fuel₂Real : ℕ}
    (h0 : OracleComp.IsCostBounded (schedServerCost NetQ0 NetQ1) (sched κ) b0)
    (h1 : OracleComp.IsCostBounded (schedClientCost NetQ0 NetQ1) (sched κ) b1)
    (hf₁ : 4 * b0 + 7 ≤ fuel₁Real) (hf₂ : 4 * b1 + 3 ≤ fuel₂Real)
    (fuel₁Ideal fuel₂Ideal : ℕ) (z : List Bool) :
    avgServerAcceptProb P sched κ uid sid pwd ≤
      (2 : ℝ≥0) / (n + 1 : ℝ≥0) +
      Game.advantage
        (typedPushGame (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptClientEnv P sched uid sid pwd) κ) z fuel₁Real)
        (typedPushGame (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol S₁ {1}
          (corruptClientEnv P sched uid sid pwd) κ) z fuel₁Ideal) +
      Game.advantage
        (typedPushGame (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) C₀
          (corruptServerEnv S₁ sched uid sid pwd) κ) z fuel₂Real)
        (typedPushGame (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol S₀ C₀
          (corruptServerEnv S₁ sched uid sid pwd) κ) z fuel₂Ideal) := by
  have hr1 : typedPushGame (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptClientEnv P sched uid sid pwd) κ) z fuel₁Real =
      (UC.exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (honestServerDictEnv sched uid sid pwd) κ []).eval := by
    rw [typedPushGame, eval_exec,
      eval_run_corruptClientEnv_typedPush_real P uid sid pwd h0 hf₁ z, PMF.map_comp,
      show (fun x : Option Bool => x.getD false) ∘ some = id from rfl, PMF.map_id]
  have hr2 : typedPushGame (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) C₀
      (corruptServerEnv S₁ sched uid sid pwd) κ) z fuel₂Real =
      (UC.exec P.toProtocol (dummyAdversary 2 _ _) C₀
        (corruptServerEnv S₁ sched uid sid pwd) κ z).eval := by
    rw [typedPushGame, eval_exec,
      eval_run_corruptServerEnv_typedPush_real P S₁ uid sid pwd C₀ h1 hf₂ z, PMF.map_comp,
      show (fun x : Option Bool => x.getD false) ∘ some = id from rfl, PMF.map_id]
  have hstep1 : avgServerAcceptProb P sched κ uid sid pwd ≤
      Game.succProbability (typedPushGame (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol
        S₁ {1} (corruptClientEnv P sched uid sid pwd) κ) z fuel₁Ideal) +
      Game.advantage
        (typedPushGame (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptClientEnv P sched uid sid pwd) κ) z fuel₁Real)
        (typedPushGame (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol S₁ {1}
          (corruptClientEnv P sched uid sid pwd) κ) z fuel₁Ideal) := by
    rw [avgServerAcceptProb, ← hr1]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  have hpull1 := succProbability_typedPush_le_pull
    (fapake sampleKey keyDom).toProtocol S₁ {1}
    (corruptClientEnv P sched uid sid pwd) κ z fuel₁Ideal
  have hlink2 := succProbability_ideal_corruptClientEnv_le_real_corruptServerEnv
    P sampleKey keyDom S₁ sched uid sid pwd hC₀ κ z z
  have hstep2 : Game.succProbability (UC.exec P.toProtocol (dummyAdversary 2 _ _) C₀
        (corruptServerEnv S₁ sched uid sid pwd) κ z).eval ≤
      Game.succProbability (typedPushGame (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol
        S₀ C₀ (corruptServerEnv S₁ sched uid sid pwd) κ) z fuel₂Ideal) +
      Game.advantage
        (typedPushGame (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) C₀
          (corruptServerEnv S₁ sched uid sid pwd) κ) z fuel₂Real)
        (typedPushGame (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol S₀ C₀
          (corruptServerEnv S₁ sched uid sid pwd) κ) z fuel₂Ideal) := by
    rw [← hr2]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  have hpull2 := succProbability_typedPush_le_pull
    (fapake sampleKey keyDom).toProtocol S₀ C₀
    (corruptServerEnv S₁ sched uid sid pwd) κ z fuel₂Ideal
  have hlink3 := succProbability_ideal_corruptServerEnv_le
    sampleKey keyDom S₁ S₀ sched uid sid hpwd hC₀ κ z
  rw [← NNReal.coe_le_coe]
  rw [← NNReal.coe_le_coe] at hstep1 hpull1 hlink2 hstep2 hpull2 hlink3
  push_cast at hstep1 hpull1 hlink2 hstep2 hpull2 hlink3 ⊢
  linarith

/-- **Concrete `ucTypedPushGame` `Game.IndistinguishableWithin` Refutation:** if `eps1` and `eps0`
bound `ucTypedPushGame` on `C = {1}` and `C0` (`1 notin C0`) at real fuels `fuel1Real >= 4 * b0 + 7`
and `fuel2Real >= 4 * b1 + 3` and arbitrary ideal fuels `fuel1Ideal, fuel2Ideal`, then
`2 / (n + 1) + eps1 kappa (bInit + bIn + bSched * (bNet + 1) + 4) +
  eps0 kappa (tS + bSched * (tS + 1) + 2) < avgServerAcceptProb` is impossible. -/
theorem not_indistinguishableWithin_fapake_typedPush {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    {S₁ S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1}
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    (hpwd : Function.Injective pwd) {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀)
    {κ bInit bIn bNet bSched b0 b1 tS : ℕ} (z : List Bool)
    (fuel₁Real fuel₁Ideal fuel₂Real fuel₂Ideal : ℕ → ℕ)
    (hInit : OracleComp.IsQueryBounded (P.initClient κ) bInit)
    (hIn : ∀ x s, OracleComp.IsQueryBounded ((P.clientInput κ x).run s) bIn)
    (hNet : ∀ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) bNet)
    (hSched : OracleComp.IsQueryBounded (sched κ) bSched)
    (h0 : OracleComp.IsCostBounded (schedServerCost NetQ0 NetQ1) (sched κ) b0)
    (h1 : OracleComp.IsCostBounded (schedClientCost NetQ0 NetQ1) (sched κ) b1)
    (hS : (S₁ κ {1}).IsBounded tS)
    (hf₁ : 4 * b0 + 7 ≤ fuel₁Real κ) (hf₂ : 4 * b1 + 3 ≤ fuel₂Real κ)
    {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (hgap : (2 : ℝ≥0) / (n + 1 : ℝ≥0) +
      ε₁ κ (bInit + bIn + bSched * (bNet + 1) + 4) +
      ε₀ κ (tS + bSched * (tS + 1) + 2) <
      avgServerAcceptProb P sched κ uid sid pwd) :
    ¬ (Game.IndistinguishableWithin
        (fun (Z : UC.Environment 2 APAKEInput (APAKEOutput Key)
          (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) κ' =>
          typedPushGame (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) {1} Z κ') z
            (fuel₁Real κ'))
        (fun Z κ' =>
          typedPushGame (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol S₁ {1} Z κ') z
            (fuel₁Ideal κ'))
        (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₁ ∧
      Game.IndistinguishableWithin
        (fun (Z : UC.Environment 2 APAKEInput (APAKEOutput Key)
          (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) κ' =>
          typedPushGame (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) C₀ Z κ') z
            (fuel₂Real κ'))
        (fun Z κ' =>
          typedPushGame (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol S₀ C₀ Z κ') z
            (fuel₂Ideal κ'))
        (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₀) := by
  rintro ⟨hi1, hi0⟩
  refine not_lt_of_ge ?_ hgap
  have htr := avgServerAcceptProb_le_two_div_add_typedPush_advantage
    P sampleKey keyDom S₁ S₀ uid sid hpwd hC₀ h0 h1 hf₁ hf₂ (fuel₁Ideal κ) (fuel₂Ideal κ) z
  have ha1 := hi1 κ (bInit + bIn + bSched * (bNet + 1) + 4)
    (corruptClientEnv P sched uid sid pwd)
    (isQueryBounded_corruptClientEnv hInit hIn hNet hSched z)
  have ha0 := hi0 κ (tS + bSched * (tS + 1) + 2)
    (corruptServerEnv S₁ sched uid sid pwd)
    (isQueryBounded_corruptServerEnv hS hSched z)
  exact htr.trans (add_le_add (add_le_add le_rfl ha1) ha0)

/-- **Asymptotic `UC.TypedPush` Refutation:** no `Adversary.PolyBounded` simulator `S` can make
the embedded `ucTypedPushSystem` distinguishing advantage negligible for every polynomial-call
bounded environment once real-side fuels meet `4 * b0(kappa) + 7` and `4 * b1(kappa) + 3` and
honest acceptance eventually exceeds `2 / (n + 1) + c` (`c > 0`). -/
theorem not_negligible_fapake_typedPush {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    (hpwd : Function.Injective pwd)
    {pInit pIn pNet pSched p0 p1 : Polynomial ℕ}
    (hInit : ∀ κ, OracleComp.IsQueryBounded (P.initClient κ) (pInit.eval κ))
    (hIn : ∀ κ x s, OracleComp.IsQueryBounded ((P.clientInput κ x).run s) (pIn.eval κ))
    (hNet : ∀ κ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) (pNet.eval κ))
    (hSched : ∀ κ, OracleComp.IsQueryBounded (sched κ) (pSched.eval κ))
    (h0 : ∀ κ, OracleComp.IsCostBounded (schedServerCost NetQ0 NetQ1) (sched κ) (p0.eval κ))
    (h1 : ∀ κ, OracleComp.IsCostBounded (schedClientCost NetQ0 NetQ1) (sched κ) (p1.eval κ))
    (fuelReal fuelIdeal : Polynomial ℕ → ℕ → ℕ)
    (hf₁ : ∀ κ, 4 * p0.eval κ + 7 ≤ fuelReal (pInit + pIn + pSched * (pNet + 1) + 4) κ)
    (hf₂ : ∀ pS κ, 4 * p1.eval κ + 3 ≤ fuelReal (pS + pSched * (pS + 1) + 2) κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      (2 : ℝ≥0) / (n + 1 : ℝ≥0) + c ≤ avgServerAcceptProb P sched κ uid sid pwd) :
    ¬ ∃ (S : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1) (pS : Polynomial ℕ),
        S.PolyBounded pS ∧
        ∀ (pZ : Polynomial ℕ), ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
          ∀ (C : Finset (Fin 2)) (Z : UC.Environment 2 APAKEInput (APAKEOutput Key)
              (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
              Game.advantage
                (typedPushGame (ucTypedPushSystem P.toProtocol (dummyAdversary 2 _ _) C Z κ) z
                  (fuelReal pZ κ))
                (typedPushGame (ucTypedPushSystem (fapake sampleKey keyDom).toProtocol S C Z κ) z
                  (fuelIdeal pZ κ)) ≤ ε κ := by
  rintro ⟨S, pS, hS_poly, hsim⟩
  let pZ₁ := pInit + pIn + pSched * (pNet + 1) + 4
  let pZ₀ := pS + pSched * (pS + 1) + 2
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim pZ₁
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim pZ₀
  have ht : Filter.Tendsto (fun κ => ε₁ κ + ε₀ κ) Filter.atTop (nhds 0) := by
    simpa using (hε₁_neg.add hε₀_neg) 0
  obtain ⟨κ, hκ_complete, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  have hC0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt ((2 : ℝ≥0) / (n + 1 : ℝ≥0)))
  have htr := avgServerAcceptProb_le_two_div_add_typedPush_advantage
    P sampleKey keyDom S S uid sid hpwd hC0 (h0 κ) (h1 κ) (hf₁ κ) (hf₂ pS κ)
    (fuelIdeal pZ₁ κ) (fuelIdeal pZ₀ κ) []
  have ha1 := hε₁ {1} (corruptClientEnv P sched uid sid pwd)
    (corruptClientEnv_polyBounded hInit hIn hNet hSched) κ []
  have ha0 := hε₀ {0} (corruptServerEnv S sched uid sid pwd)
    (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) hSched) κ []
  calc
    (2 : ℝ≥0) / (n + 1 : ℝ≥0) + c ≤ avgServerAcceptProb P sched κ uid sid pwd := hκ_complete
    _ ≤ (2 : ℝ≥0) / (n + 1 : ℝ≥0) + ε₁ κ + ε₀ κ :=
      htr.trans (add_le_add (add_le_add le_rfl ha1) ha0)
    _ = (2 : ℝ≥0) / (n + 1 : ℝ≥0) + (ε₁ κ + ε₀ κ) := add_assoc _ _ _

/-! ### Exact scheduler-fuel sharpness on `cleartextAPAKE` -/

/-- **Exact `10` vs. `11` scheduler-fuel sharpness on `cleartextAPAKE`:** in `ucTypedPushSystem`
at `C = {1}`, `corruptClientEnv cleartextAPAKE (cleartextSched sid) uid sid pwd` completes with
`PMF.pure (some true)` for every `11 <= fuel` and times out with `PMF.pure none` for every
`fuel <= 10`. -/
theorem cleartextAPAKE_corruptClient_typedPush_fuel_sharpness (uid : APAKEUserId)
    (sid : PAKESessionId) {n : ℕ} (pwd : Fin (n + 1) → List Bool) (κ : ℕ) (z : List Bool) :
    (∀ fuel, 11 ≤ fuel →
      (run (ucTypedPushSystem cleartextAPAKE.toProtocol (dummyAdversary 2 _ _) {1}
        (corruptClientEnv cleartextAPAKE (cleartextSched sid) uid sid pwd) κ) z fuel).eval =
      PMF.pure (some true)) ∧
    (∀ fuel, fuel ≤ 10 →
      (run (ucTypedPushSystem cleartextAPAKE.toProtocol (dummyAdversary 2 _ _) {1}
        (corruptClientEnv cleartextAPAKE (cleartextSched sid) uid sid pwd) κ) z fuel).eval =
      PMF.pure none) := by
  have hdone : ∀ fuel, 11 ≤ fuel →
      (run (ucTypedPushSystem cleartextAPAKE.toProtocol (dummyAdversary 2 _ _) {1}
        (corruptClientEnv cleartextAPAKE (cleartextSched sid) uid sid pwd) κ) z fuel).eval =
      PMF.pure (some true) := fun fuel hfuel => by
    rw [eval_run_corruptClientEnv_typedPush_real cleartextAPAKE uid sid pwd
      (cleartextSched_budgets sid κ).2.1 (by omega) z]
    have hacc := cleartextAPAKE_avgServerAcceptProb κ uid sid pwd
    have htrue : (UC.exec cleartextAPAKE.toProtocol (dummyAdversary 2 _ _) ∅
        (honestServerDictEnv (cleartextSched sid) uid sid pwd) κ []).eval = PMF.pure true := by
      have h1 : (UC.exec cleartextAPAKE.toProtocol (dummyAdversary 2 _ _) ∅
          (honestServerDictEnv (cleartextSched sid) uid sid pwd) κ []).eval true = 1 := by
        simpa only [avgServerAcceptProb, Game.succProbability,
          ENNReal.toNNReal_eq_one_iff] using hacc
      have hsupp := (PMF.apply_eq_one_iff _ true).mp h1
      ext b
      cases b
      · have hnot : false ∉ (UC.exec cleartextAPAKE.toProtocol (dummyAdversary 2 _ _) ∅
            (honestServerDictEnv (cleartextSched sid) uid sid pwd) κ []).eval.support := by
          rw [hsupp]; decide
        rw [PMF.pure_apply, ite_eq_right (by decide)]
        exact (PMF.apply_eq_zero_iff _ _).mpr hnot
      · simpa using h1
    rw [htrue, PMF.pure_map]
  refine ⟨hdone, fun fuel hfuel => ?_⟩
  refine eval_run_ucTypedPushSystem_dummy_eq_none_of_true _ {1} _ κ z ?_ (hdone 11 le_rfl) hfuel
  unfold corruptClientEnv corruptClientEnvFixed runSchedWithLocalClient cleartextSched
  simp only [StateT.run, cleartextAPAKE, ProbOracleComp.sample_pure, pure_bind,
    map_eq_bind_pure_comp, Function.comp_def]
  intro _
  exact .query_party fun _ => .query_party fun _ => .query_adv fun _ => .query_party fun _ =>
    .pure_zero _

/-! ### Closed non-vacuous `UC.TypedPush` witness examples -/

/-- Closed non-vacuous witness: `cleartextAPAKE` fails asymptotic `UC.TypedPush` realization of
`fapakeUniform keyLen` at the sharp real-side fuel schedule `4 * 1 + 7 = 11`. -/
private example (keyLen : ℕ → ℕ) (fuelIdeal : Polynomial ℕ → ℕ → ℕ) :
    ¬ ∃ (S : PlainAPAKESim (List Bool) (PAKESessionId × List Bool) PUnit
          PAKESessionId (Option (List Bool))) (pS : Polynomial ℕ),
        S.PolyBounded pS ∧
        ∀ (pZ : Polynomial ℕ), ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
          ∀ (C : Finset (Fin 2)) (Z : UC.Environment 2 APAKEInput (APAKEOutput (List Bool))
              (PlainAPAKERoutedQ (PAKESessionId × List Bool) PAKESessionId)
              (PlainAPAKERoutedR (List Bool) PUnit (Option (List Bool)))),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
              Game.advantage
                (typedPushGame (ucTypedPushSystem cleartextAPAKE.toProtocol
                  (dummyAdversary 2 _ _) C Z κ) z 11)
                (typedPushGame (ucTypedPushSystem (fapakeUniform keyLen).toProtocol S C Z κ) z
                  (fuelIdeal pZ κ)) ≤ ε κ := by
  refine not_negligible_fapake_typedPush
    (fun κ => BitString.uniformBits (keyLen κ)) (fun κ k => decide (k.length = keyLen κ))
    ⟨[]⟩ ⟨[]⟩ threePasswords_injective
    (pInit := 0) (pIn := 0) (pNet := 0) (pSched := Polynomial.C 2) (p0 := 1) (p1 := 1)
    (fun _ => by rw [Polynomial.eval_zero]; exact .pure _ 0)
    (fun _ x _ => by rw [Polynomial.eval_zero]; cases x <;> exact .pure _ 0)
    (fun _ _ _ => by rw [Polynomial.eval_zero]; exact .pure _ 0)
    (fun κ => by simpa only [Polynomial.eval_C] using (cleartextSched_budgets ⟨[]⟩ κ).1)
    (fun κ => by simpa only [Polynomial.eval_one] using (cleartextSched_budgets ⟨[]⟩ κ).2.1)
    (fun κ => by simpa only [Polynomial.eval_one] using (cleartextSched_budgets ⟨[]⟩ κ).2.2)
    (fun _ _ => 11) fuelIdeal
    (fun _ => by simp) (fun _ _ => by simp) (c := (1 : ℝ≥0) / 3) (by positivity)
    (Filter.Eventually.of_forall fun κ => ?_)
  rw [cleartextAPAKE_avgServerAcceptProb]
  norm_num

end Cslib.Crypto.Protocols.UC.TypedPush
