/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Concrete fail-stop operational MPC bounds, `r = 0`, and honest-majority separation

This module develops finite-resource `Game.IndistinguishableWithin` security bounds, zero-round
characterizations, and exact threshold separations for the operational `MPC.Protocol` fail-stop
coin-flipping model in `CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty`:

1. **Concrete fail-stop security and step-budget lower bounds:** `failStopPartitionGame`,
   `failStopQuitGame`, and `WithinCoalitionStep` lift `mpc_cleve_partition_bias` and
   `mpc_cleve_half_corrupt_bias` into `Game.IndistinguishableWithin` refutations and explicit
   lower bounds on the schedule length `sc.length` in terms of target bias and allowed error
   (`mpc_cleve_partition_advantage_lower_bound`,
   `mpc_cleve_half_corrupt_not_indistinguishableWithin`,
   `mpc_cleve_half_corrupt_steps_lower_bound`, `mpc_cleve_half_steps_lower_bound_fair`).
2. **Exact `r = 0` (`sc = []`) operational multiparty characterization:** over arbitrary `Coins`
   types (without `[Finite (Coins i)]`), zero-round protocols have independent party outputs
   (`zeroRound_agree_sub_half`), forcing every party individually to suffer at least the
   honest-agreement advantage (`zeroRound_agree_bias_le`), while honest fair coins achieve exact
   `0`-error fail-stop security alongside `agree = 1 / 2`
   (`zeroRound_indistinguishableWithin_of_honest_coin`).
3. **Honest-majority vs. dishonest-majority separation on one protocol (`m = 3`):**
   `fairCoin3Protocol` (`12` point-to-point rounds, no oracles) achieves exact `100%` honest
   agreement (even under early abort) and `0`-error fail-stop fairness against every coalition of
   size `≤ 1 < 3 / 2` (`fairCoin3Protocol_agree_le_one_quit`, `fairCoin3Protocol_fair_le_one_quit`,
   `fairCoin3Protocol_fair_le_one_failStop`), while `mpc_cleve_half_corrupt_bias` forces bias
   `≥ 1 / 50` against `t = 2 = ⌈3 / 2⌉` corruptions on the same protocol
   (`fairCoin3Protocol_dishonest_majority_not_indistinguishableWithin`).

## Scope and gaps

* Leaves `CslibFrontier/Crypto/Protocols/MPC/CleveMultiparty.lean` untouched and imposes no
  `[Finite (Coins i)]` hypothesis on general `MPC.Protocol` results (`CleveMultiparty`'s concrete
  `Game.IndistinguishableWithin` bounds remain distinct from the Turing-machine computational
  bounds in `CslibFrontier/Crypto/Protocols/MPC/CleveComputational/Concrete.lean`).
* Honest-majority fairness on `fairCoin3Protocol` is proved for `m = 3, t = 1` over `Bool × Bool`
  pairwise coin shares (`12` rounds), contrasting with `t = 2` on the exact same schedule.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.failStopPartitionGame`, `.failStopQuitGame`:
  concrete `Game` experiments for partitioned fail-stop strategies and fixed early-quit coalitions.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.WithinCoalitionStep`: admissibility predicate
  bounding corrupt coalition size and schedule length.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.zeroRoundFairProtocol`, `.zeroRoundConstProtocol`:
  zero-round witness protocols realizing `0`-error fairness (`agree = 1 / 2`) and constant
  `agree = 1`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.fairCoin3Schedule`, `.fairCoin3Protocol`,
  `.fairCoin3Quit`: `3`-party `12`-round secret-shared coin-flipping protocol with honest-relay
  reconstruction.

## Main results

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_partition_advantage_lower_bound`:
  concrete `Game.advantage` bias lower bound against arbitrary `target : Game`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.mpc_cleve_half_corrupt_not_indistinguishableWithin`,
  `.mpc_cleve_half_corrupt_steps_lower_bound`, `.mpc_cleve_half_steps_lower_bound_fair`:
  concrete `Game.IndistinguishableWithin` refutation and step-budget lower bounds at `t = ⌈m / 2⌉`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.zeroRound_agree_sub_half`,
  `.zeroRound_agree_bias_le`, `.zeroRound_indistinguishableWithin_of_honest_coin`: exact `r = 0`
  operational multiparty trade-off and `0`-error fairness sufficiency.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.fairCoin3Protocol_agree_det`,
  `.fairCoin3Protocol_agree_le_one_quit`, `.fairCoin3Protocol_fair_le_one_quit`,
  `.fairCoin3Protocol_fair_le_one_failStop`,
  `.fairCoin3Protocol_dishonest_majority_not_indistinguishableWithin`: sharp `t = 1` vs `t = 2`
  threshold separation on `fairCoin3Protocol`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.CleveLowerBound

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

section ConcreteFailStopBounds

/-- Concrete fail-stop coin-flip experiment induced by running `proto` under
`protocolOutFailStop` for partition `side : Fin m → Fin 2` and representatives `(rep₀, rep₁)`. -/
@[expose] noncomputable def failStopPartitionGame {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1) :
    AbortStrategy sc.length → ℕ → Game :=
  fun strat _ =>
    (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
      (protocolOutFailStop proto q side rep₀ hrep₀ rep₁ hrep₁ strat)

/-- Concrete early-quit fail-stop experiment for a fixed corrupt indicator `corrupt : Fin m → Bool`
and honest party `honestParty : Fin m`, indexed by cutoff round `quitFrom : ℕ`. -/
@[expose] noncomputable def failStopQuitGame {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (corrupt : Fin m → Bool) (honestParty : Fin m) :
    ℕ → ℕ → Game :=
  fun quitFrom _ =>
    (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map fun coins =>
      protocolOutQuit proto q corrupt quitFrom coins honestParty

/-- Admissibility predicate bounding the fail-stop corrupt coalition cardinality (`≤ budget.1`)
and the protocol schedule length (`≤ budget.2`). -/
@[expose] def WithinCoalitionStep {m : ℕ} {sc : Schedule m noOracleSpec} (side : Fin m → Fin 2) :
    ℕ → ℕ × ℕ → AbortStrategy sc.length → Prop :=
  fun _ budget strat => (strat.corruptCoalition side).card ≤ budget.1 ∧ sc.length ≤ budget.2

/-- Fair-coin success probability equals `1 / 2`. -/
@[simp] theorem succProbability_uniform_bool :
    Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
  apply NNReal.eq
  rw [Game.coe_succProbability, PMF.uniformOfFintype_apply]
  norm_num

private theorem coe_advantage_failStopPartitionGame {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1)
    (strat : AbortStrategy sc.length) (target : Game) (n : ℕ) :
    (Game.advantage (failStopPartitionGame proto q side rep₀ hrep₀ rep₁ hrep₁ strat n)
        target : ℝ) =
      |(((ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
          (protocolOutFailStop proto q side rep₀ hrep₀ rep₁ hrep₁ strat)) true).toReal -
        (target.succProbability : ℝ)| := by
  rw [Game.coe_advantage, Game.coe_succProbability, failStopPartitionGame]

private theorem card_corruptCoalition_halfSide_le {m : ℕ} {sc : Schedule m noOracleSpec}
    (strat : AbortStrategy sc.length) :
    (strat.corruptCoalition (halfSide m)).card ≤ (m + 1) / 2 := by
  cases strat <;> rw [AbortStrategy.corruptCoalition, card_halfSide_filter] <;> split_ifs <;> omega

/-- Concrete `Game.advantage` lower bound for partitioned fail-stop protocols against any target
coin distribution `target : Game`. -/
theorem mpc_cleve_partition_advantage_lower_bound {m : ℕ} {sc : Schedule m noOracleSpec}
    {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (side : Fin m → Fin 2)
    (rep₀ : Fin m) (hrep₀ : side rep₀ = 0) (rep₁ : Fin m) (hrep₁ : side rep₁ = 1)
    (target : Game) (n : ℕ) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let δ := ((eval.map fun res => decide (res.2 rep₀ ≠ res.2 rep₁)) true).toReal
    ∃ strat : AbortStrategy sc.length,
      (1 - 2 * δ - |2 * (target.succProbability : ℝ) - 1|) / (4 * sc.length + 2 : ℝ) ≤
        Game.advantage (failStopPartitionGame proto q side rep₀ hrep₀ rep₁ hrep₁ strat n)
          target := by
  dsimp only
  rcases mpc_cleve_partition_bias proto q side rep₀ hrep₀ rep₁ hrep₁
      (target.succProbability : ℝ) with ⟨strat, hstrat⟩
  refine ⟨strat, ?_⟩
  rwa [coe_advantage_failStopPartitionGame]

/-- Concrete `Game.IndistinguishableWithin` refutation when up to `⌈m / 2⌉` (`(m + 1) / 2`)
parties are corrupted under `halfSide m` and the error budget `ε n ((m + 1) / 2, b)` falls
strictly below `(1 - 2 * δ - |2 * target.succProbability - 1|) / (4 * sc.length + 2)`. -/
theorem mpc_cleve_half_corrupt_not_indistinguishableWithin {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (target : Game) {ε : ℕ → ℕ × ℕ → ℝ≥0} (n b : ℕ) (hb : sc.length ≤ b)
    (hε :
      let eval := proto.evalWith noOracleWorld (fun _ => ())
      let rep₀ : Fin m := ⟨0, by omega⟩
      let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
      let δ := ((eval.map fun res => decide (res.2 rep₀ ≠ res.2 rep₁)) true).toReal
      (ε n ((m + 1) / 2, b) : ℝ) <
        (1 - 2 * δ - |2 * (target.succProbability : ℝ) - 1|) / (4 * sc.length + 2 : ℝ)) :
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let hrep₀ : halfSide m rep₀ = 0 := by
      simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
      omega
    let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
    ¬ Game.IndistinguishableWithin
        (failStopPartitionGame proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => target) (WithinCoalitionStep (halfSide m)) ε := by
  dsimp only
  set rep₀ : Fin m := ⟨0, by omega⟩
  set rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
  have hrep₀ : halfSide m rep₀ = 0 := by
    simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
    omega
  have hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
  rcases mpc_cleve_partition_advantage_lower_bound proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁
      target n with ⟨strat, hstrat⟩
  refine Game.IndistinguishableWithin.not_of_lt n ((m + 1) / 2, b) strat
    ⟨card_corruptCoalition_halfSide_le strat, hb⟩ ?_
  exact_mod_cast hε.trans_le hstrat

/-- Concrete step-budget inequality: any fail-stop protocol achieving concrete security with error
bound `ε` against `(m + 1) / 2` corruptions under `halfSide m` must satisfy
`1 - 2 * δ - |2 * target.succProbability - 1| ≤ ε n ((m + 1) / 2, b) * (4 * sc.length + 2)`. -/
theorem mpc_cleve_half_corrupt_steps_lower_bound {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) (target : Game) {ε : ℕ → ℕ × ℕ → ℝ≥0} (n b : ℕ) (hb : sc.length ≤ b)
    (hsec :
      let rep₀ : Fin m := ⟨0, by omega⟩
      let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
      let hrep₀ : halfSide m rep₀ = 0 := by
        simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
        omega
      let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
      Game.IndistinguishableWithin
        (failStopPartitionGame proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => target) (WithinCoalitionStep (halfSide m)) ε) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let δ := ((eval.map fun res => decide (res.2 rep₀ ≠ res.2 rep₁)) true).toReal
    1 - 2 * δ - |2 * (target.succProbability : ℝ) - 1| ≤
      (ε n ((m + 1) / 2, b) : ℝ) * (4 * sc.length + 2 : ℝ) := by
  dsimp only
  set rep₀ : Fin m := ⟨0, by omega⟩
  set rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
  have hrep₀ : halfSide m rep₀ = 0 := by
    simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
    omega
  have hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
  rcases mpc_cleve_partition_advantage_lower_bound proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁
      target n with ⟨strat, hstrat⟩
  have hle : (Game.advantage
      (failStopPartitionGame proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat n) target : ℝ) ≤
      (ε n ((m + 1) / 2, b) : ℝ) :=
    hsec n ((m + 1) / 2, b) strat ⟨card_corruptCoalition_halfSide_le strat, hb⟩
  have hpos : (0 : ℝ) < 4 * sc.length + 2 := by positivity
  exact (div_le_iff₀ hpos).mp (hstrat.trans hle)

/-- Concrete round-message lower bound for fair coin flipping against `⌈m / 2⌉` corruptions: any
protocol achieving positive concrete error `0 < ε` with honest agreement probability `agree` needs
`((agree - 1 / 2) / ε - 1) / 2 ≤ sc.length`. -/
theorem mpc_cleve_half_steps_lower_bound_fair {m : ℕ} (hm : 2 ≤ m)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs sc) {ε : ℕ → ℕ × ℕ → ℝ≥0} (n b : ℕ) (hb : sc.length ≤ b)
    (hεpos : (0 : ℝ) < ε n ((m + 1) / 2, b))
    (hsec :
      let rep₀ : Fin m := ⟨0, by omega⟩
      let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
      let hrep₀ : halfSide m rep₀ = 0 := by
        simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
        omega
      let hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
      Game.IndistinguishableWithin
        (failStopPartitionGame proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => PMF.uniformOfFintype Bool) (WithinCoalitionStep (halfSide m)) ε) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let rep₀ : Fin m := ⟨0, by omega⟩
    let rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
    let agree := ((eval.map fun res => decide (res.2 rep₀ = res.2 rep₁)) true).toReal
    ((agree - 1 / 2) / (ε n ((m + 1) / 2, b) : ℝ) - 1) / 2 ≤ sc.length := by
  dsimp only
  set rep₀ : Fin m := ⟨0, by omega⟩
  set rep₁ : Fin m := ⟨(m + 1) / 2, by omega⟩
  have hrep₀ : halfSide m rep₀ = 0 := by
    simp only [halfSide, rep₀, ite_eq_left_iff, not_lt]
    omega
  have hrep₁ : halfSide m rep₁ = 1 := by simp [halfSide, rep₁]
  rcases mpc_cleve_half_corrupt_bias hm proto q with ⟨strat, hcard, -, hbias⟩
  have hadv : (Game.advantage
      (failStopPartitionGame proto q (halfSide m) rep₀ hrep₀ rep₁ hrep₁ strat n)
      (PMF.uniformOfFintype Bool) : ℝ) ≤ (ε n ((m + 1) / 2, b) : ℝ) :=
    hsec n ((m + 1) / 2, b) strat ⟨hcard, hb⟩
  rw [coe_advantage_failStopPartitionGame, succProbability_uniform_bool] at hadv
  push_cast at hadv
  have hpos : (0 : ℝ) < 2 * sc.length + 1 := by positivity
  have hmul : (((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 rep₀ = res.2 rep₁)) true).toReal - 1 / 2 ≤
      (2 * (sc.length : ℝ) + 1) * (ε n ((m + 1) / 2, b) : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hpos).mp (hbias.trans hadv)
  have hdiv : ((((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 rep₀ = res.2 rep₁)) true).toReal - 1 / 2) /
      (ε n ((m + 1) / 2, b) : ℝ) ≤ 2 * (sc.length : ℝ) + 1 :=
    (div_le_iff₀ hεpos).mpr hmul
  linarith

end ConcreteFailStopBounds

section ZeroRoundCharacterization

private theorem eval_pi_map_single :
    ∀ {m : ℕ} {Coins : Fin m → Type} {α : Type} (samp : (k : Fin m) → ProbComp (Coins k))
      (i : Fin m) (f : Coins i → α),
      (ProbComp.eval (OracleComp.pi samp)).map (fun c => f (c i)) =
        (ProbComp.eval (samp i)).map f
  | 0, _, _, _, i, _ => i.elim0
  | k + 1, Coins, α, samp, i, f => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [OracleComp.pi_succ, ProbComp.eval_bind, PMF.map_bind]
      simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, Fin.cons_zero]
      have hconst : ∀ a : Coins 0,
          (ProbComp.eval (OracleComp.pi fun i : Fin k => samp i.succ)).map (fun _ => f a) =
            PMF.pure (f a) := fun a => by
        change (ProbComp.eval _).map (Function.const _ (f a)) = _
        exact PMF.map_const _ _
      simp_rw [hconst]
      exact (PMF.bind_pure_comp f (ProbComp.eval (samp 0))).symm
    · rw [OracleComp.pi_succ, ProbComp.eval_bind, PMF.map_bind]
      have hconst : ∀ c₀ : Coins 0,
          ((ProbComp.eval ((fun b => Fin.cons c₀ b) <$>
            OracleComp.pi fun a : Fin k => samp a.succ)).map
            (fun rest => f (rest j.succ))) =
            (ProbComp.eval (samp j.succ)).map f := fun c₀ => by
        rw [ProbComp.eval_map, PMF.map_comp]
        simpa [Function.comp_def, Fin.cons_succ] using
          eval_pi_map_single (fun a : Fin k => samp a.succ) j f
      simp only [hconst, PMF.bind_const]

private theorem eval_pi_map_pair :
    ∀ {m : ℕ} {Coins : Fin m → Type} {α β : Type} (samp : (k : Fin m) → ProbComp (Coins k))
      {i j : Fin m}, i ≠ j → ∀ (f : Coins i → α) (g : Coins j → β),
      (ProbComp.eval (OracleComp.pi samp)).map (fun c => (f (c i), g (c j))) =
        ((ProbComp.eval (samp i)).map f).bind fun a =>
          ((ProbComp.eval (samp j)).map g).map (a, ·)
  | 0, _, _, _, _, i, _, _, _, _ => i.elim0
  | k + 1, Coins, α, β, samp, i, j, hij, f, g => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (Ne.symm hij)
      rw [OracleComp.pi_succ, ProbComp.eval_bind, PMF.map_bind, ← PMF.bind_pure_comp,
        PMF.bind_bind]
      refine congrArg (PMF.bind (ProbComp.eval (samp 0))) (funext fun c₀ => ?_)
      rw [Function.comp_def, PMF.pure_bind, ProbComp.eval_map, PMF.map_comp]
      have h1 := eval_pi_map_single (fun a : Fin k => samp a.succ) j' (fun c => (f c₀, g c))
      have h1' : (ProbComp.eval (OracleComp.pi fun a : Fin k => samp a.succ)).map
          ((fun c => (f (c 0), g (c j'.succ))) ∘ Fin.cons c₀) =
          (ProbComp.eval (samp j'.succ)).map (fun c => (f c₀, g c)) := by
        simpa [Function.comp_def, Fin.cons_zero, Fin.cons_succ] using h1
      rw [h1', PMF.map_comp]
      rfl
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rw [OracleComp.pi_succ, ProbComp.eval_bind, PMF.map_bind]
        have hstep : ∀ c₀ : Coins 0,
            ((ProbComp.eval ((fun b => Fin.cons c₀ b) <$>
              OracleComp.pi fun a : Fin k => samp a.succ)).map
              (fun rest => (f (rest i'.succ), g (rest 0)))) =
              ((ProbComp.eval (samp i'.succ)).map f).bind fun a =>
                PMF.pure (a, g c₀) := fun c₀ => by
          rw [ProbComp.eval_map, PMF.map_comp]
          have h1 := eval_pi_map_single (fun a : Fin k => samp a.succ) i' (fun c => (f c, g c₀))
          have h1' : (ProbComp.eval (OracleComp.pi fun a : Fin k => samp a.succ)).map
              ((fun rest => (f (rest i'.succ), g (rest 0))) ∘ Fin.cons c₀) =
              (ProbComp.eval (samp i'.succ)).map (fun c => (f c, g c₀)) := by
            simpa [Function.comp_def, Fin.cons_succ, Fin.cons_zero] using h1
          rw [h1']
          change (ProbComp.eval (samp i'.succ)).map ((fun a => (a, g c₀)) ∘ f) = _
          rw [← PMF.map_comp]
          exact (PMF.bind_pure_comp (fun a => (a, g c₀))
            ((ProbComp.eval (samp i'.succ)).map f)).symm
        simp_rw [hstep]
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind ((ProbComp.eval (samp i'.succ)).map f)) (funext fun a => ?_)
        change (ProbComp.eval (samp 0)).bind (fun x => PMF.pure (a, g x)) =
          PMF.map (a, ·) (PMF.map g (ProbComp.eval (samp 0)))
        rw [PMF.map_comp]
        exact (PMF.bind_pure_comp (fun x => (a, g x)) (ProbComp.eval (samp 0))).symm
      · have hne' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
        rw [OracleComp.pi_succ, ProbComp.eval_bind, PMF.map_bind]
        have hstep : ∀ c₀ : Coins 0,
            ((ProbComp.eval ((fun b => Fin.cons c₀ b) <$>
              OracleComp.pi fun a : Fin k => samp a.succ)).map
              (fun rest => (f (rest i'.succ), g (rest j'.succ)))) =
              ((ProbComp.eval (samp i'.succ)).map f).bind fun a =>
                ((ProbComp.eval (samp j'.succ)).map g).map (a, ·) := fun c₀ => by
          rw [ProbComp.eval_map, PMF.map_comp]
          simpa [Function.comp_def, Fin.cons_succ] using
            eval_pi_map_pair (fun a : Fin k => samp a.succ) hne' f g
        simp_rw [hstep, PMF.bind_const]

/-- For a zero-round protocol (`sc = []`), quitting is a no-op: every coalition and cutoff yields
the deterministic honest output. -/
@[simp] theorem protocolOutQuit_nil {m : ℕ} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec [] (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs ([] : Schedule m noOracleSpec)) (corrupt : Fin m → Bool) (quitFrom : ℕ)
    (coins : (i : Fin m) → Coins i) (i : Fin m) :
    protocolOutQuit proto q corrupt quitFrom coins i =
      protocolOutDet proto (fun _ => ()) coins i := by
  have hsteps : ∀ (steps : Steps (fun i => Unit × Coins i) (fun _ => Bool) [])
      (q' : QuitMsgs ([] : Schedule m noOracleSpec)) (st : (i : Fin m) → Unit × Coins i),
      stepsExecQuit q' corrupt quitFrom steps st = fun _ => () := by
    intro steps q' _
    cases steps
    cases q'
    rfl
  simp only [protocolOutQuit, protocolOutDet, Protocol.outputOfView, protocolViewDet,
    hsteps proto.steps q]

private theorem evalWith_nil_eq_map {m : ℕ} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec [] (fun _ => Unit) Coins (fun _ => Bool))
    (output : (i : Fin m) → Unit × Coins i → Bool)
    (hsteps : proto.steps = .done output) {α : Type} (h : ((i : Fin m) → Bool) → α) :
    ((proto.evalWith noOracleWorld (fun _ => ())).map fun res => h res.2) =
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
        fun coins => h fun i => output i ((), coins i) := by
  rw [Protocol.evalWith_eq]
  simp only [Protocol.outputOfView, hsteps, Steps.evalWith_done, Steps.outputAt, pmf_norm]
  rfl

/-- Exact `r = 0` (`sc = []`) operational multiparty trade-off for arbitrary coin spaces: for any
distinct parties `i ≠ j`, honest agreement satisfies
`agree - 1 / 2 = 2 * (p_i - 1 / 2) * (p_j - 1 / 2)`. -/
theorem zeroRound_agree_sub_half {m : ℕ} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec [] (fun _ => Unit) Coins (fun _ => Bool))
    {i j : Fin m} (hij : i ≠ j) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let agree := ((eval.map fun res => decide (res.2 i = res.2 j)) true).toReal
    let pᵢ := ((eval.map fun res => res.2 i) true).toReal
    let pⱼ := ((eval.map fun res => res.2 j) true).toReal
    agree - 1 / 2 = 2 * (pᵢ - 1 / 2) * (pⱼ - 1 / 2) := by
  dsimp only
  cases hsteps : proto.steps with
  | done output =>
    let μᵢ : Game := (ProbComp.eval (proto.sampleCoins i)).map (fun c => output i ((), c))
    let μⱼ : Game := (ProbComp.eval (proto.sampleCoins j)).map (fun c => output j ((), c))
    have hi : ((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 i) = μᵢ := by
      rw [evalWith_nil_eq_map proto output hsteps (fun out => out i)]
      exact eval_pi_map_single proto.sampleCoins i (fun c => output i ((), c))
    have hj : ((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 j) = μⱼ := by
      rw [evalWith_nil_eq_map proto output hsteps (fun out => out j)]
      exact eval_pi_map_single proto.sampleCoins j (fun c => output j ((), c))
    have hag : ((proto.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 i = res.2 j)) =
        μᵢ.bind fun a => μⱼ.map fun b => decide (a = b) := by
      rw [evalWith_nil_eq_map proto output hsteps (fun out => decide (out i = out j))]
      have hpair := eval_pi_map_pair proto.sampleCoins hij
        (fun c => output i ((), c)) (fun c => output j ((), c))
      calc (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
            (fun coins => decide (output i ((), coins i) = output j ((), coins j)))
          = PMF.map (fun p : Bool × Bool => decide (p.1 = p.2))
              ((ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
                (fun c => (output i ((), c i), output j ((), c j)))) := by
              rw [PMF.map_comp]
              rfl
        _ = PMF.map (fun p : Bool × Bool => decide (p.1 = p.2))
              (μᵢ.bind fun a => μⱼ.map (a, ·)) := congrArg (PMF.map _) hpair
        _ = μᵢ.bind fun a => μⱼ.map fun b => decide (a = b) := by
            simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hi, hj, hag, PMF.bind_apply, tsum_bool]
    have hfalse : ((μⱼ.map fun b => decide (false = b)) true) = μⱼ false := by
      rw [PMF.map_apply, tsum_eq_single false] <;> simp
    have htrue : ((μⱼ.map fun b => decide (true = b)) true) = μⱼ true := by
      rw [PMF.map_apply, tsum_eq_single true] <;> simp
    rw [hfalse, htrue, ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)) (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hi_sum : (μᵢ true).toReal + (μᵢ false).toReal = 1 := by
      simpa [Game.coe_succProbability, Game.coe_failProbability] using
        congrArg (fun x : ℝ≥0 => (x : ℝ)) (Game.succProbability_add_failProbability μᵢ)
    have hj_sum : (μⱼ true).toReal + (μⱼ false).toReal = 1 := by
      simpa [Game.coe_succProbability, Game.coe_failProbability] using
        congrArg (fun x : ℝ≥0 => (x : ℝ)) (Game.succProbability_add_failProbability μⱼ)
    have hfi : (μᵢ false).toReal = 1 - (μᵢ true).toReal := by linarith
    have hfj : (μⱼ false).toReal = 1 - (μⱼ true).toReal := by linarith
    rw [hfi, hfj]
    ring

/-- Without any corruption (`r = 0`), every distinct party pair `(i, j)` forces party `i`'s honest
guessing bias to be at least `agree - 1 / 2` (and symmetrically for `j`). -/
theorem zeroRound_agree_bias_le {m : ℕ} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec [] (fun _ => Unit) Coins (fun _ => Bool))
    {i j : Fin m} (hij : i ≠ j) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let agree := ((eval.map fun res => decide (res.2 i = res.2 j)) true).toReal
    agree - 1 / 2 ≤ Game.guessingAdvantage (eval.map fun res => res.2 i) ∧
      agree - 1 / 2 ≤ Game.guessingAdvantage (eval.map fun res => res.2 j) := by
  let eval := proto.evalWith noOracleWorld (fun _ => ())
  let μᵢ : Game := eval.map fun res => res.2 i
  let μⱼ : Game := eval.map fun res => res.2 j
  have hid := zeroRound_agree_sub_half proto hij
  have hi_le : (μᵢ true).toReal ≤ 1 := by
    rw [← Game.coe_succProbability]
    exact Game.succProbability_le_one μᵢ
  have hj_le : (μⱼ true).toReal ≤ 1 := by
    rw [← Game.coe_succProbability]
    exact Game.succProbability_le_one μⱼ
  have hi_nn : (0 : ℝ) ≤ (μᵢ true).toReal := ENNReal.toReal_nonneg
  have hj_nn : (0 : ℝ) ≤ (μⱼ true).toReal := ENNReal.toReal_nonneg
  have hbi : |(μᵢ true).toReal - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbj : |(μⱼ true).toReal - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  change _ ≤ (Game.guessingAdvantage μᵢ : ℝ) ∧ _ ≤ (Game.guessingAdvantage μⱼ : ℝ)
  rw [Game.coe_guessingAdvantage, Game.coe_guessingAdvantage, Game.coe_succProbability,
    Game.coe_succProbability]
  refine ⟨?_, ?_⟩
  · calc _ ≤ |2 * ((μᵢ true).toReal - 1 / 2) * ((μⱼ true).toReal - 1 / 2)| :=
          hid ▸ le_abs_self _
      _ = 2 * |(μᵢ true).toReal - 1 / 2| * |(μⱼ true).toReal - 1 / 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ 2 * |(μᵢ true).toReal - 1 / 2| * (1 / 2) :=
        mul_le_mul_of_nonneg_left hbj (by positivity)
      _ = _ := by ring
  · calc _ ≤ |2 * ((μᵢ true).toReal - 1 / 2) * ((μⱼ true).toReal - 1 / 2)| :=
          hid ▸ le_abs_self _
      _ = 2 * |(μᵢ true).toReal - 1 / 2| * |(μⱼ true).toReal - 1 / 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ 2 * (1 / 2) * |(μⱼ true).toReal - 1 / 2| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbi (by norm_num)) (abs_nonneg _)
      _ = _ := by ring

/-- Exact `r = 0` (`sc = []`) fail-stop sufficiency: when every party's honest local computation
produces `PMF.uniformOfFintype Bool`, BOTH the partitioned fail-stop game and the fixed early-quit
game equal `PMF.uniformOfFintype Bool` (`0` distinguishing advantage against every coalition and
strategy), while honest agreement is `1 / 2` between any two distinct parties. -/
theorem zeroRound_indistinguishableWithin_of_honest_coin {m : ℕ} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec [] (fun _ => Unit) Coins (fun _ => Bool))
    (q : QuitMsgs ([] : Schedule m noOracleSpec))
    (hunif : ∀ k : Fin m,
      ((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 k) =
        PMF.uniformOfFintype Bool) :
    (∀ side rep₀ hrep₀ rep₁ hrep₁,
      Game.IndistinguishableWithin
        (failStopPartitionGame proto q side rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => PMF.uniformOfFintype Bool)
        (fun (_ : ℕ) (_ : Unit) (_ : AbortStrategy ([] : Schedule m noOracleSpec).length) => True)
        (fun _ _ => 0)) ∧
    (∀ corrupt honest,
      Game.IndistinguishableWithin (failStopQuitGame proto q corrupt honest)
        (fun _ _ => PMF.uniformOfFintype Bool)
        (fun (_ : ℕ) (_ : Unit) (_ : ℕ) => True) (fun _ _ => 0)) ∧
    (∀ {i j : Fin m}, i ≠ j →
      (((proto.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 i = res.2 j)) true).toReal = 1 / 2) := by
  cases hsteps : proto.steps with
  | done output =>
    have hmarg (k : Fin m) :
        (ProbComp.eval (proto.sampleCoins k)).map (fun c => output k ((), c)) =
          PMF.uniformOfFintype Bool := by
      have h := hunif k
      rw [evalWith_nil_eq_map proto output hsteps (fun out => out k),
        eval_pi_map_single proto.sampleCoins k (fun c => output k ((), c))] at h
      exact h
    have hdet (k : Fin m) :
        (ProbComp.eval (OracleComp.pi proto.sampleCoins)).map
          (fun coins => protocolOutDet proto (fun _ => ()) coins k) =
          PMF.uniformOfFintype Bool := by
      have heq : (fun coins => protocolOutDet proto (fun _ => ()) coins k) =
          fun coins => output k ((), coins k) := funext fun coins => by
        simp [protocolOutDet, Protocol.outputOfView, hsteps, Steps.outputAt, protocolViewDet]
      rw [heq]
      exact (eval_pi_map_single proto.sampleCoins k _).trans (hmarg k)
    refine ⟨?_, ?_, ?_⟩
    · intro side rep₀ hrep₀ rep₁ hrep₁ n _ strat _
      have hlaw : failStopPartitionGame proto q side rep₀ hrep₀ rep₁ hrep₁ strat n =
          PMF.uniformOfFintype Bool := by
        cases strat with
        | abortInitial c =>
          cases c using Fin.cases with
          | zero => exact hdet rep₁
          | succ c' =>
            obtain rfl : c' = 0 := Subsingleton.elim _ _
            exact hdet rep₀
        | condAbort t _ => exact Fin.elim0 t
      change Game.advantage (failStopPartitionGame proto q side rep₀ hrep₀ rep₁ hrep₁ strat n) _ ≤ 0
      rw [hlaw, Game.advantage_self]
    · intro corrupt honest n _ quitFrom _
      have hlaw : failStopQuitGame proto q corrupt honest quitFrom n =
          PMF.uniformOfFintype Bool := by
        simp [failStopQuitGame, hdet]
      change Game.advantage (failStopQuitGame proto q corrupt honest quitFrom n) _ ≤ 0
      rw [hlaw, Game.advantage_self]
    · intro i j hij
      have hsub := zeroRound_agree_sub_half proto hij
      dsimp only at hsub
      rw [hunif i] at hsub
      have hp : ((PMF.uniformOfFintype Bool) true).toReal = 1 / 2 := by
        simp [PMF.uniformOfFintype_apply]
      rw [hp] at hsub
      linarith

/-- Zero-round (`r = 0`) independent-fair-coin `m`-party witness. -/
@[expose] noncomputable def zeroRoundFairProtocol (m : ℕ) :
    Protocol m noOracleSpec [] (fun _ => Unit) (fun _ => Bool) (fun _ => Bool) where
  sampleCoins _ := ProbComp.uniform Bool
  steps := .done fun _ (_, b) => b

/-- Zero-round (`r = 0`) constant-output `m`-party witness with output `b`. -/
@[expose] noncomputable def zeroRoundConstProtocol (m : ℕ) (b : Bool) :
    Protocol m noOracleSpec [] (fun _ => Unit) (fun _ => Unit) (fun _ => Bool) where
  sampleCoins _ := pure ()
  steps := .done fun _ _ => b

/-- Witness verifying the sharp `r = 0` trade-off: `zeroRoundFairProtocol m` achieves `0`-error
fail-stop security against all partitions and early-quit coalitions while having honest agreement
`1 / 2`; `zeroRoundConstProtocol m b` achieves honest agreement `1` with `0` advantage against
`PMF.pure b`. -/
theorem zeroRound_sharp_witnesses {m : ℕ} (hm : 2 ≤ m) (b : Bool) :
    (∀ side rep₀ hrep₀ rep₁ hrep₁,
      Game.IndistinguishableWithin
        (failStopPartitionGame (zeroRoundFairProtocol m) () side rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => PMF.uniformOfFintype Bool)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    ((((zeroRoundFairProtocol m).evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 ⟨0, by omega⟩ = res.2 ⟨1, by omega⟩)) true).toReal = 1 / 2 ∧
    ((((zeroRoundConstProtocol m b).evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 ⟨0, by omega⟩ = res.2 ⟨1, by omega⟩)) true).toReal = 1 ∧
    ∀ side rep₀ hrep₀ rep₁ hrep₁,
      Game.IndistinguishableWithin
        (failStopPartitionGame (zeroRoundConstProtocol m b) () side rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => PMF.pure b) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  have hunif (k : Fin m) :
      (((zeroRoundFairProtocol m).evalWith noOracleWorld (fun _ => ())).map
        fun res => res.2 k) = PMF.uniformOfFintype Bool := by
    rw [evalWith_nil_eq_map (zeroRoundFairProtocol m) (fun _ (_, c) => c) rfl (fun out => out k),
      eval_pi_map_single (zeroRoundFairProtocol m).sampleCoins k (fun c => c)]
    simp only [zeroRoundFairProtocol, ProbComp.eval_uniform]
    exact PMF.map_id _
  rcases zeroRound_indistinguishableWithin_of_honest_coin (zeroRoundFairProtocol m) () hunif with
    ⟨hpart, -, hagree⟩
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h => by
    have hval := congrArg Fin.val h
    simp at hval
  refine ⟨hpart, hagree h01, ?_, ?_⟩
  · rw [evalWith_nil_eq_map (zeroRoundConstProtocol m b) (fun _ _ => b) rfl
      (fun out => decide (out ⟨0, by omega⟩ = out ⟨1, by omega⟩))]
    have hc : (fun _ : Fin m → Unit => decide (b = b)) = Function.const _ true :=
      funext fun _ => by simp
    rw [hc, PMF.map_const]
    simp
  · intro side rep₀ hrep₀ rep₁ hrep₁ n _ strat _
    have hconst : failStopPartitionGame (zeroRoundConstProtocol m b) () side rep₀ hrep₀ rep₁
        hrep₁ strat n = PMF.pure b := by
      cases strat with
      | abortInitial c =>
        cases c using Fin.cases with
        | zero =>
          change (ProbComp.eval _).map (Function.const _ b) = _
          exact PMF.map_const _ _
        | succ c' =>
          obtain rfl : c' = 0 := Subsingleton.elim _ _
          change (ProbComp.eval _).map (Function.const _ b) = _
          exact PMF.map_const _ _
      | condAbort t _ => exact Fin.elim0 t
    change Game.advantage (failStopPartitionGame _ _ _ _ _ _ _ strat n) (PMF.pure b) ≤ 0
    rw [hconst, Game.advantage_self]

end ZeroRoundCharacterization

section HonestMajoritySeparation

/-- Phase-2 relay payload sent by party `d` to both peers: its coin XOR `(coins d).1 ^^ (coins d).2`
together with the shares `u_{d+1 → d}` and `u_{d+2 → d}` it received in Phase 1. -/
abbrev FairCoin3Phase2Msg := Bool × Option Bool × Option Bool

/-- `12`-round point-to-point schedule for `fairCoin3Protocol` (`6` Phase-1 share distributions,
followed by `6` Phase-2 coin/relay broadcasts). -/
@[expose] def fairCoin3Schedule : Schedule 3 noOracleSpec :=
  [ .message 0 1 (Option Bool)
  , .message 0 2 (Option Bool)
  , .message 1 2 (Option Bool)
  , .message 1 0 (Option Bool)
  , .message 2 0 (Option Bool)
  , .message 2 1 (Option Bool)
  , .message 0 1 (Option FairCoin3Phase2Msg)
  , .message 0 2 (Option FairCoin3Phase2Msg)
  , .message 1 2 (Option FairCoin3Phase2Msg)
  , .message 1 0 (Option FairCoin3Phase2Msg)
  , .message 2 0 (Option FairCoin3Phase2Msg)
  , .message 2 1 (Option FairCoin3Phase2Msg) ]

/-- Canonical early-quit message profile for `fairCoin3Schedule`: `none` at every round. -/
@[expose] def fairCoin3Quit : QuitMsgs fairCoin3Schedule :=
  (none, none, none, none, none, none, none, none, none, none, none, none, ())

/-- Local output decoder used by every party in `fairCoin3Protocol`. -/
@[expose] def fairCoin3DecodeParty (own : Bool × Bool) (uNext uPrev : Option Bool)
    (pNext pPrev : Option FairCoin3Phase2Msg) : Bool :=
  let (own0, own1) := own
  let shareSelf := own0 ^^ own1
  let shareNext := match pNext with
    | some (s, _, _) => s
    | none => uNext.getD false ^^ (pPrev.bind fun (_, _, rPrev) => rPrev).getD false
  let sharePrev := match pPrev with
    | some (s, _, _) => s
    | none => uPrev.getD false ^^ (pNext.bind fun (_, rNext, _) => rNext).getD false
  shareSelf ^^ shareNext ^^ sharePrev

private def fairCoin3Steps :
    Steps (fun _ : Fin 3 => Unit × (Bool × Bool)) (fun _ => Bool) fairCoin3Schedule :=
  .message (fun (_, own) => some own.1) <|
  .message (fun ((_, own), _) => some own.2) <|
  .message (fun (((_, own), _), _) => some own.1) <|
  .message (fun ((((_, own), _), _), _) => some own.2) <|
  .message (fun (((((_, own), _), _), _), _) => some own.1) <|
  .message (fun ((((((_, own), _), _), _), _), _) => some own.2) <|
  .message (fun (((((((_, own), _), _), _), u10), u20), _) =>
    some (own.1 ^^ own.2, u10 rfl, u20 rfl)) <|
  .message (fun ((((((((_, own), _), _), _), u10), u20), _), _) =>
    some (own.1 ^^ own.2, u10 rfl, u20 rfl)) <|
  .message (fun (((((((((_, own), u01), _), _), _), _), u21), _), _) =>
    some (own.1 ^^ own.2, u21 rfl, u01 rfl)) <|
  .message (fun ((((((((((_, own), u01), _), _), _), _), u21), _), _), _) =>
    some (own.1 ^^ own.2, u21 rfl, u01 rfl)) <|
  .message (fun (((((((((((_, own), _), u02), u12), _), _), _), _), _), _), _) =>
    some (own.1 ^^ own.2, u02 rfl, u12 rfl)) <|
  .message (fun ((((((((((((_, own), _), u02), u12), _), _), _), _), _), _), _), _) =>
    some (own.1 ^^ own.2, u02 rfl, u12 rfl)) <|
  .done fun i st =>
    let (((((((((((((_, own), u01), u02), u12), u10), u20), u21), p01), p02), p12), p10),
      p20), p21) := st
    if h0 : i = 0 then
      fairCoin3DecodeParty own (u10 h0) (u20 h0) (p10 h0) (p20 h0)
    else if h1 : i = 1 then
      fairCoin3DecodeParty own (u21 h1) (u01 h1) (p21 h1) (p01 h1)
    else
      have h2 : i = 2 := by omega
      fairCoin3DecodeParty own (u02 h2) (u12 h2) (p02 h2) (p12 h2)

/-- Three-party secret-shared coin-flipping protocol along `fairCoin3Schedule` with `0`-error
fail-stop security against `t = 1 < 3 / 2` corruptions. -/
noncomputable def fairCoin3Protocol :
    Protocol 3 noOracleSpec fairCoin3Schedule (fun _ => Unit) (fun _ => Bool × Bool)
      (fun _ => Bool) where
  sampleCoins _ := ProbComp.uniform (Bool × Bool)
  steps := fairCoin3Steps

/-- Target fair coin computed honestly by `fairCoin3Protocol`: XOR of all six independent bits. -/
@[expose] def fairCoin3Xor (coins : Fin 3 → Bool × Bool) : Bool :=
  (coins 0).1 ^^ (coins 0).2 ^^ (coins 1).1 ^^ (coins 1).2 ^^ (coins 2).1 ^^ (coins 2).2

private def finNext3 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

private def finPrev3 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

private def fairCoin3SingleContrib (c : Fin 3) (q : ℕ) (pair : Bool × Bool) : Bool :=
  if q ≤ 2 * c.val then false
  else if q ≤ 2 * c.val + 1 then pair.1
  else pair.1 ^^ pair.2

private def fairCoin3FlipNext (c : Fin 3) : (Fin 3 → Bool × Bool) ≃ (Fin 3 → Bool × Bool) where
  toFun coins k := if k = finNext3 c then (!(coins k).1, (coins k).2) else coins k
  invFun coins k := if k = finNext3 c then (!(coins k).1, (coins k).2) else coins k
  left_inv coins := funext fun k => by by_cases h : k = finNext3 c <;> simp [h]
  right_inv coins := funext fun k => by by_cases h : k = finNext3 c <;> simp [h]

private theorem eval_pi_uniform {α : Type} [Fintype α] [Nonempty α] :
    ∀ {m : ℕ},
      ProbComp.eval (OracleComp.pi fun _ : Fin m => ProbComp.uniform α) =
        PMF.uniformOfFintype (Fin m → α)
  | 0 => by
    ext x
    simp only [OracleComp.pi_zero, ProbComp.eval_pure, PMF.pure_apply,
      PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one,
      inv_one, ite_eq_left_iff]
    exact fun h => (h (Subsingleton.elim _ _)).elim
  | k + 1 => by
    classical
    have ih := eval_pi_uniform (α := α) (m := k)
    ext x
    rw [OracleComp.pi_succ, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
    have hinner : ∀ a : α,
        (ProbComp.eval ((fun b => Fin.cons a b) <$>
          OracleComp.pi fun _ : Fin k => ProbComp.uniform α)) x =
        if a = x 0 then (Fintype.card (Fin k → α) : ℝ≥0∞)⁻¹ else 0 := fun a => by
      rw [ProbComp.eval_map, ih, PMF.map_apply]
      by_cases ha : a = x 0
      · subst ha
        rw [tsum_eq_single (Fin.tail x)]
        · simp [PMF.uniformOfFintype_apply, Fin.cons_self_tail]
        · intro r hr
          have hne : x ≠ Fin.cons (x 0) r := fun h => hr (funext fun j => by
            simpa [Fin.tail] using congrFun h.symm j.succ)
          simp [hne]
      · simp only [ha, ↓reduceIte]
        exact tsum_eq_zero_iff.mpr fun r => by
          simp only [show x ≠ Fin.cons a r from fun h =>
            ha (by simpa only [Fin.cons_zero] using congrFun h.symm 0), ↓reduceIte]
    simp_rw [hinner, PMF.uniformOfFintype_apply, mul_ite, mul_zero]
    rw [tsum_ite_eq (x 0)
      (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹ * (Fintype.card (Fin k → α) : ℝ≥0∞)⁻¹)]
    simp only [Fintype.card_fun, Fintype.card_fin, pow_succ',
      Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]

private theorem fairCoin3_eval_pi :
    ProbComp.eval (OracleComp.pi fairCoin3Protocol.sampleCoins) =
      PMF.uniformOfFintype (Fin 3 → Bool × Bool) :=
  eval_pi_uniform (α := Bool × Bool) (m := 3)

private theorem stepsExecQuit_false :
    ∀ {m : ℕ} {State Out : Fin m → Type} {sc : Schedule m noOracleSpec}
      (steps : Steps State Out sc) (q : QuitMsgs sc) (quitFrom : ℕ)
      (st : (i : Fin m) → State i),
      stepsExecQuit q (fun _ => false) quitFrom steps st = stepsExecDet steps st
  | _, _, _, [], .done _, _, _, _ => rfl
  | _, _, _, .message _ _ _ :: _, .message _ next, (_, qRest), quitFrom, st => by
    simp only [stepsExecQuit, stepsExecDet, Bool.false_eq_true, and_false, ↓reduceIte]
    funext i
    exact Prod.ext rfl (congrFun (stepsExecQuit_false next qRest (quitFrom - 1) _) i)
  | _, _, _, .oracle op _ :: _, .oracle .., _, _, _ => op.elim

private theorem stepsExecQuit_ge_length' {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m noOracleSpec} (steps : Steps State Out sc) (q : QuitMsgs sc)
    (corrupt : Fin m → Bool) {quitFrom : ℕ} (hge : sc.length ≤ quitFrom)
    (st : (i : Fin m) → State i) :
    stepsExecQuit q corrupt quitFrom steps st = stepsExecDet steps st := by
  induction steps generalizing quitFrom with
  | done _ =>
    cases q
    rfl
  | message send next ih =>
    rcases q with ⟨qMsg, qRest⟩
    cases quitFrom with
    | zero => simp at hge
    | succ q' =>
      simp only [stepsExecQuit, stepsExecDet, Nat.succ_ne_zero, false_and, ↓reduceIte]
      funext i
      exact Prod.ext rfl (congrFun (ih qRest (by
        simp at hge
        omega) _) i)
  | oracle => cases ‹noOracleSpec.Op›

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) :
    P x := by
  fin_cases x <;> assumption

private theorem fairCoin3_det_eq (coins : Fin 3 → Bool × Bool) (i : Fin 3) :
    protocolOutDet fairCoin3Protocol (fun _ => ()) coins i = fairCoin3Xor coins := by
  cases i using fin3_cases <;>
    simp only [protocolOutDet, Protocol.outputOfView, protocolViewDet, fairCoin3Protocol,
      fairCoin3Steps, Steps.outputAt, fairCoin3DecodeParty, fairCoin3Xor,
      Round.deliverMessage_apply, stepsExecDet] <;>
    (split_ifs <;> try contradiction) <;>
    simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc]

private theorem fairCoin3_quit_c0 (j : Fin 3) (hj : j ≠ 0) {q : ℕ} (hlt : q < 12)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == 0) q coins j =
      (fairCoin3SingleContrib 0 q (coins 0) ^^
        (coins (finNext3 0)).1 ^^ (coins (finNext3 0)).2 ^^
        (coins (finPrev3 0)).1 ^^ (coins (finPrev3 0)).2) := by
  cases j using fin3_cases <;>
    (try exact absurd rfl hj) <;>
    interval_cases q <;>
    simp only [protocolOutQuit, fairCoin3Protocol, fairCoin3Steps, fairCoin3Quit,
      fairCoin3SingleContrib, fairCoin3DecodeParty, finNext3, finPrev3, stepsExecQuit,
      Steps.outputAt, Round.deliverMessage_apply] <;>
    simp [Bool.xor_comm, Bool.xor_left_comm]

private theorem fairCoin3_quit_c1 (j : Fin 3) (hj : j ≠ 1) {q : ℕ} (hlt : q < 12)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == 1) q coins j =
      (fairCoin3SingleContrib 1 q (coins 1) ^^
        (coins (finNext3 1)).1 ^^ (coins (finNext3 1)).2 ^^
        (coins (finPrev3 1)).1 ^^ (coins (finPrev3 1)).2) := by
  cases j using fin3_cases <;>
    (try exact absurd rfl hj) <;>
    interval_cases q <;>
    simp only [protocolOutQuit, fairCoin3Protocol, fairCoin3Steps, fairCoin3Quit,
      fairCoin3SingleContrib, fairCoin3DecodeParty, finNext3, finPrev3, stepsExecQuit,
      Steps.outputAt, Round.deliverMessage_apply] <;>
    simp [Bool.xor_comm, Bool.xor_left_comm]

private theorem fairCoin3_quit_c2 (j : Fin 3) (hj : j ≠ 2) {q : ℕ} (hlt : q < 12)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == 2) q coins j =
      (fairCoin3SingleContrib 2 q (coins 2) ^^
        (coins (finNext3 2)).1 ^^ (coins (finNext3 2)).2 ^^
        (coins (finPrev3 2)).1 ^^ (coins (finPrev3 2)).2) := by
  cases j using fin3_cases <;>
    (try exact absurd rfl hj) <;>
    interval_cases q <;>
    simp only [protocolOutQuit, fairCoin3Protocol, fairCoin3Steps, fairCoin3Quit,
      fairCoin3SingleContrib, fairCoin3DecodeParty, finNext3, finPrev3, stepsExecQuit,
      Steps.outputAt, Round.deliverMessage_apply] <;>
    simp [Bool.xor_comm, Bool.xor_left_comm]

private theorem fairCoin3_quit_single_aux (c j : Fin 3) (hjc : j ≠ c) {q : ℕ} (hlt : q < 12)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q coins j =
      (fairCoin3SingleContrib c q (coins c) ^^
        (coins (finNext3 c)).1 ^^ (coins (finNext3 c)).2 ^^
        (coins (finPrev3 c)).1 ^^ (coins (finPrev3 c)).2) := by
  cases c using fin3_cases
  · exact fairCoin3_quit_c0 j hjc hlt coins
  · exact fairCoin3_quit_c1 j hjc hlt coins
  · exact fairCoin3_quit_c2 j hjc hlt coins

private theorem fairCoin3_quit_single_eq (c j : Fin 3) (hjc : j ≠ c) (q : ℕ)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q coins j =
      (fairCoin3SingleContrib c q (coins c) ^^
        (coins (finNext3 c)).1 ^^ (coins (finNext3 c)).2 ^^
        (coins (finPrev3 c)).1 ^^ (coins (finPrev3 c)).2) := by
  rcases Nat.lt_or_ge q 12 with hlt | hge
  · exact fairCoin3_quit_single_aux c j hjc hlt coins
  · have hlarge :
        protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q coins j =
          fairCoin3Xor coins := by
      rw [protocolOutQuit, ← fairCoin3_det_eq coins j, protocolOutDet, Protocol.outputOfView,
        protocolViewDet]
      rw [stepsExecQuit_ge_length' fairCoin3Protocol.steps fairCoin3Quit _ hge]
    rw [hlarge]
    cases c using fin3_cases <;>
      simp only [fairCoin3SingleContrib, fairCoin3Xor, finNext3, finPrev3] <;>
      (split_ifs <;> try omega) <;>
      simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc]

private theorem fairCoin3_quit_single_flipNext (c j : Fin 3) (hjc : j ≠ c) (q : ℕ)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q (fairCoin3FlipNext c coins)
        j =
      !(protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k == c) q coins j) := by
  rw [fairCoin3_quit_single_eq c j hjc q, fairCoin3_quit_single_eq c j hjc q]
  fin_cases c <;>
    simp [fairCoin3FlipNext, finNext3, finPrev3]

private theorem fairCoin3_cond_flipNext (c : Fin 3) (q : ℕ) (hq : q < 6)
    (coins : Fin 3 → Bool × Bool) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k != c) q (fairCoin3FlipNext c coins)
        c =
      protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun k => k != c) q coins c := by
  fin_cases c <;> interval_cases q <;>
    simp [protocolOutQuit, fairCoin3Protocol, fairCoin3Steps,
      fairCoin3Quit, fairCoin3DecodeParty, fairCoin3FlipNext, finNext3, stepsExecQuit,
      Steps.outputAt, Round.deliverMessage_apply]

private theorem fairCoin3_xor_flipNext (c : Fin 3) (coins : Fin 3 → Bool × Bool) :
    fairCoin3Xor (fairCoin3FlipNext c coins) = !(fairCoin3Xor coins) := by
  fin_cases c <;>
    simp [fairCoin3Xor, fairCoin3FlipNext, finNext3]

private theorem pmf_map_eq_uniform_bool_of_invol {α : Type*}
    (μ : PMF α) (e : α ≃ α) (f : α → Bool) (hinv : μ.map e = μ)
    (hflip : ∀ a, f (e a) = !(f a)) :
    μ.map f = PMF.uniformOfFintype Bool := by
  have hnot : (μ.map f).map Bool.not = μ.map f := by
    rw [PMF.map_comp]
    have hcomp : Bool.not ∘ f = f ∘ e := funext fun a => (hflip a).symm
    rw [hcomp, ← PMF.map_comp, hinv]
  have htf : (μ.map f) true = (μ.map f) false := by
    have h0 := congrArg (fun ν : PMF Bool => ν true) hnot
    simpa [PMF.map_apply, tsum_bool] using h0.symm
  have hsum : (μ.map f) true + (μ.map f) false = 1 := by
    simpa [tsum_bool] using (μ.map f).tsum_coe
  have htwo : (2 : ℝ≥0∞) * (μ.map f) true = 1 := by
    rw [two_mul]
    conv_rhs => rw [← hsum]
    rw [htf]
  have hhalf : (μ.map f) true = (2 : ℝ≥0∞)⁻¹ := by
    have hmul := congrArg ((2 : ℝ≥0∞)⁻¹ * ·) htwo
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, mul_one] at hmul
    exact hmul
  ext b
  cases b <;> simp [PMF.uniformOfFintype_apply, ← htf, hhalf]

private theorem corrupt_le_one_cases {m : ℕ} (corrupt : Fin m → Bool)
    (hcard : (Finset.univ.filter fun k => corrupt k).card ≤ 1) :
    (corrupt = fun _ => false) ∨ (∃ c : Fin m, corrupt = fun k => k == c) := by
  by_cases hempty : (Finset.univ.filter fun k => corrupt k) = ∅
  · left
    ext k
    have hk : k ∉ Finset.univ.filter fun j => corrupt j := hempty ▸ Finset.notMem_empty k
    simpa using hk
  · right
    obtain ⟨c, hc⟩ := Finset.ne_empty_iff_nonempty.mp hempty
    refine ⟨c, funext fun k => ?_⟩
    have hc' : corrupt c = true := (Finset.mem_filter.mp hc).2
    by_cases hkc : k = c
    · subst hkc
      simp [hc']
    · by_contra hne
      have hkt : corrupt k = true := by cases h : corrupt k <;> simp [h, hkc] at hne ⊢
      have hkmem : k ∈ Finset.univ.filter fun j => corrupt j := by simp [hkt]
      have h2 : 1 < (Finset.univ.filter fun j => corrupt j).card :=
        Finset.one_lt_card.mpr ⟨c, hc, k, hkmem, Ne.symm hkc⟩
      omega

private theorem fairCoin3_evalWith_map {α : Type} (h : (Fin 3 → Bool) → α) :
    ((fairCoin3Protocol.evalWith noOracleWorld (fun _ => ())).map fun res => h res.2) =
      (ProbComp.eval (OracleComp.pi fairCoin3Protocol.sampleCoins)).map
        fun coins => h fun i => protocolOutDet fairCoin3Protocol (fun _ => ()) coins i := by
  rw [Protocol.evalWith_eq]
  simp only [stepsEvalWith_noOracle_eq_pure, protocolOutDet, protocolViewDet, pmf_norm]
  rfl

/-- Honest execution of `fairCoin3Protocol` achieves exact `100%` agreement across all parties;
uniformity is established separately by `fairCoin3Protocol_fair_le_one_quit`. -/
theorem fairCoin3Protocol_agree_det (i j : Fin 3) :
    (((fairCoin3Protocol.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 i = res.2 j)) true).toReal = 1 := by
  have heq : ((fairCoin3Protocol.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 i = res.2 j)) = PMF.pure true := by
    rw [fairCoin3_evalWith_map (fun out => decide (out i = out j))]
    have hcongr : (fun coins : Fin 3 → Bool × Bool =>
        decide (protocolOutDet fairCoin3Protocol (fun _ => ()) coins i =
          protocolOutDet fairCoin3Protocol (fun _ => ()) coins j)) = Function.const _ true :=
      funext fun coins => by
        rw [fairCoin3_det_eq, fairCoin3_det_eq]
        simp
    rw [hcongr, PMF.map_const]
  rw [heq]
  simp

/-- Honest-majority early-abort agreement (`t ≤ 1 < 3 / 2`): under every early-quit coalition
of cardinality at most `1`, all honest parties output the exact same bit at every cutoff round. -/
theorem fairCoin3Protocol_agree_le_one_quit (corrupt : Fin 3 → Bool)
    (hcard : (Finset.univ.filter fun k => corrupt k).card ≤ 1) (quitFrom : ℕ)
    (coins : Fin 3 → Bool × Bool) {i j : Fin 3} (hi : corrupt i = false)
    (hj : corrupt j = false) :
    protocolOutQuit fairCoin3Protocol fairCoin3Quit corrupt quitFrom coins i =
      protocolOutQuit fairCoin3Protocol fairCoin3Quit corrupt quitFrom coins j := by
  rcases corrupt_le_one_cases corrupt hcard with rfl | ⟨c, rfl⟩
  · have hnone (p : Fin 3) :
        protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun _ => false) quitFrom coins p =
          fairCoin3Xor coins := by
      rw [← fairCoin3_det_eq coins p, protocolOutQuit, protocolOutDet, Protocol.outputOfView,
        protocolViewDet, stepsExecQuit_false]
    rw [hnone i, hnone j]
  · have hic : i ≠ c := fun h => by
      subst h
      simp at hi
    have hjc : j ≠ c := fun h => by
      subst h
      simp at hj
    rw [fairCoin3_quit_single_eq c i hic quitFrom coins,
      fairCoin3_quit_single_eq c j hjc quitFrom coins]

/-- Honest-majority early-quit fairness (`t ≤ 1 < 3 / 2`): against every coalition `corrupt` of size
at most `1` and every honest party `honest`, every cutoff round `quitFrom` produces an exact
uniform coin (`0` distinguishing advantage). -/
theorem fairCoin3Protocol_fair_le_one_quit (corrupt : Fin 3 → Bool)
    (hcard : (Finset.univ.filter fun k => corrupt k).card ≤ 1)
    {honest : Fin 3} (hhonest : corrupt honest = false) :
    (∀ quitFrom n,
      failStopQuitGame fairCoin3Protocol fairCoin3Quit corrupt honest quitFrom n =
        PMF.uniformOfFintype Bool) ∧
    Game.IndistinguishableWithin (failStopQuitGame fairCoin3Protocol fairCoin3Quit corrupt honest)
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun (_ : ℕ) (_ : Unit) (_ : ℕ) => True) (fun _ _ => 0) := by
  have hlaw : ∀ quitFrom n,
      failStopQuitGame fairCoin3Protocol fairCoin3Quit corrupt honest quitFrom n =
        PMF.uniformOfFintype Bool := by
    intro quitFrom _
    rw [failStopQuitGame, fairCoin3_eval_pi]
    rcases corrupt_le_one_cases corrupt hcard with rfl | ⟨c, rfl⟩
    · refine pmf_map_eq_uniform_bool_of_invol _ (fairCoin3FlipNext 0) _
        (PMF.uniformOfFintype_map_equiv _) fun coins => ?_
      have heq (coins' : Fin 3 → Bool × Bool) :
          protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun _ => false) quitFrom coins' honest =
            fairCoin3Xor coins' := by
        rw [← fairCoin3_det_eq coins' honest, protocolOutQuit, protocolOutDet,
          Protocol.outputOfView, protocolViewDet, stepsExecQuit_false]
      rw [heq, heq, fairCoin3_xor_flipNext]
    · have hhc : honest ≠ c := fun h => by
        subst h
        simp at hhonest
      exact pmf_map_eq_uniform_bool_of_invol _ (fairCoin3FlipNext c) _
        (PMF.uniformOfFintype_map_equiv _)
        (fairCoin3_quit_single_flipNext c honest hhc quitFrom)
  refine ⟨hlaw, fun n _ quitFrom _ => ?_⟩
  rw [hlaw quitFrom n, Game.advantage_self]

private theorem fairCoin3_failStop_condAbort_lt6 (side : Fin 3 → Fin 2)
    (rep₀ : Fin 3) (hrep₀ : side rep₀ = 0) (rep₁ : Fin 3) (hrep₁ : side rep₁ = 1)
    (t : Fin fairCoin3Schedule.length) (trigger : Bool) (ht6 : t.val < 6)
    (huniq : ∀ i : Fin 3, side i = side (roundSender (fairCoin3Schedule.get t)) ↔
      i = roundSender (fairCoin3Schedule.get t)) :
    (PMF.uniformOfFintype (Fin 3 → Bool × Bool)).map
        (protocolOutFailStop fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁
          (.condAbort t trigger)) =
      PMF.uniformOfFintype Bool := by
  set c : Fin 3 := roundSender (fairCoin3Schedule.get t)
  refine pmf_map_eq_uniform_bool_of_invol _ (fairCoin3FlipNext c) _
    (PMF.uniformOfFintype_map_equiv _) fun coins => ?_
  rw [protocolOutFailStop_eq, protocolOutFailStop_eq]
  by_cases hs : side c = 0
  · have hneq : rep₁ ≠ c := fun h => by
      have h01 := h ▸ hrep₁
      omega
    have h0eq : (fun i => side i == 0) = fun i => i == c := funext fun i =>
      Bool.eq_iff_iff.mpr (by
        simp only [beq_iff_eq]
        rw [← huniq i, hs])
    have h1eq : (fun i => side i == 1) = fun i => i != c := funext fun i =>
      Bool.eq_iff_iff.mpr (by
        have h2 : side i = 0 ∨ side i = 1 := by omega
        simp only [bne_iff_ne, ne_eq, beq_iff_eq]
        rw [← huniq i, hs]
        omega)
    have hrep0c : rep₀ = c := (huniq rep₀).mp (hs ▸ hrep₀)
    have hs' : side (roundSender (fairCoin3Schedule.get t)) = 0 := hs
    simp only [hs', ↓reduceIte]
    rw [h0eq, h1eq, hrep0c, fairCoin3_cond_flipNext c t.val ht6]
    split_ifs <;> exact fairCoin3_quit_single_flipNext c rep₁ hneq _ coins
  · have hs1 : side c = 1 := by omega
    have hneq : rep₀ ≠ c := fun h => by
      have h10 := h ▸ hrep₀
      omega
    have h1eq : (fun i => side i == 1) = fun i => i == c := funext fun i =>
      Bool.eq_iff_iff.mpr (by
        simp only [beq_iff_eq]
        rw [← huniq i, hs1])
    have h0eq : (fun i => side i == 0) = fun i => i != c := funext fun i =>
      Bool.eq_iff_iff.mpr (by
        have h2 : side i = 0 ∨ side i = 1 := by omega
        simp only [bne_iff_ne, ne_eq, beq_iff_eq]
        rw [← huniq i, hs1]
        omega)
    have hrep1c : rep₁ = c := (huniq rep₁).mp (hs1 ▸ hrep₁)
    have hs' : ¬ side (roundSender (fairCoin3Schedule.get t)) = 0 := hs
    simp only [hs', ↓reduceIte]
    rw [h0eq, h1eq, hrep1c, fairCoin3_cond_flipNext c t.val ht6]
    split_ifs <;> exact fairCoin3_quit_single_flipNext c rep₀ hneq _ coins

private theorem fairCoin3_failStop_condAbort_ge6 (side : Fin 3 → Fin 2)
    (rep₀ : Fin 3) (hrep₀ : side rep₀ = 0) (rep₁ : Fin 3) (hrep₁ : side rep₁ = 1)
    (t : Fin fairCoin3Schedule.length) (trigger : Bool) (ht6 : 6 ≤ t.val)
    (huniq : ∀ i : Fin 3, side i = side (roundSender (fairCoin3Schedule.get t)) ↔
      i = roundSender (fairCoin3Schedule.get t)) :
    (PMF.uniformOfFintype (Fin 3 → Bool × Bool)).map
        (protocolOutFailStop fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁
          (.condAbort t trigger)) =
      PMF.uniformOfFintype Bool := by
  set c : Fin 3 := roundSender (fairCoin3Schedule.get t)
  have hconst : ∀ coins, protocolOutFailStop fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀
      rep₁ hrep₁ (.condAbort t trigger) coins = fairCoin3Xor coins := fun coins => by
    rw [protocolOutFailStop_eq]
    have hbig : ∀ (c' j : Fin 3) (_ : j ≠ c') (q : ℕ), 6 ≤ q →
        protocolOutQuit fairCoin3Protocol fairCoin3Quit (fun i => i == c') q coins j =
          fairCoin3Xor coins := fun c' j hjc q hq => by
      rw [fairCoin3_quit_single_eq c' j hjc q]
      cases c' using fin3_cases <;>
        simp only [fairCoin3SingleContrib, fairCoin3Xor, finNext3, finPrev3] <;>
        (split_ifs <;> try omega) <;>
        simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc]
    by_cases hs : side c = 0
    · have hneq : rep₁ ≠ c := fun h => by
        have h01 := h ▸ hrep₁
        omega
      have h0eq : (fun i => side i == 0) = fun i => i == c := funext fun i =>
        Bool.eq_iff_iff.mpr (by
          simp only [beq_iff_eq]
          rw [← huniq i, hs])
      have hs' : side (roundSender (fairCoin3Schedule.get t)) = 0 := hs
      simp only [hs', ↓reduceIte]
      rw [h0eq]
      split_ifs <;> exact hbig c rep₁ hneq _ (by omega)
    · have hs1 : side c = 1 := by omega
      have hneq : rep₀ ≠ c := fun h => by
        have h10 := h ▸ hrep₀
        omega
      have h1eq : (fun i => side i == 1) = fun i => i == c := funext fun i =>
        Bool.eq_iff_iff.mpr (by
          simp only [beq_iff_eq]
          rw [← huniq i, hs1])
      have hs' : ¬ side (roundSender (fairCoin3Schedule.get t)) = 0 := hs
      simp only [hs', ↓reduceIte]
      rw [h1eq]
      split_ifs <;> exact hbig c rep₀ hneq _ (by omega)
  rw [show protocolOutFailStop fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁
      (.condAbort t trigger) = fairCoin3Xor from funext hconst]
  exact pmf_map_eq_uniform_bool_of_invol _ (fairCoin3FlipNext 0) _
    (PMF.uniformOfFintype_map_equiv _) (fairCoin3_xor_flipNext 0)

private theorem fairCoin3_failStop_condAbort (side : Fin 3 → Fin 2)
    (rep₀ : Fin 3) (hrep₀ : side rep₀ = 0) (rep₁ : Fin 3) (hrep₁ : side rep₁ = 1)
    (t : Fin fairCoin3Schedule.length) (trigger : Bool)
    (hcard : (AbortStrategy.condAbort t trigger |>.corruptCoalition side).card ≤ 1) :
    (PMF.uniformOfFintype (Fin 3 → Bool × Bool)).map
        (protocolOutFailStop fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁
          (.condAbort t trigger)) =
      PMF.uniformOfFintype Bool := by
  set c : Fin 3 := roundSender (fairCoin3Schedule.get t)
  have hcard' : (Finset.univ.filter fun i => side i = side c).card ≤ 1 := by
    simpa [AbortStrategy.corruptCoalition, c] using hcard
  have huniq : ∀ i : Fin 3, side i = side c ↔ i = c := fun i => ⟨fun hi => by
    by_contra hic
    have h2 : 1 < (Finset.univ.filter fun k => side k = side c).card :=
      Finset.one_lt_card.mpr ⟨c, by simp, i, by simp [hi], Ne.symm hic⟩
    omega, fun hi => hi ▸ rfl⟩
  rcases Nat.lt_or_ge t.val 6 with ht6 | ht6
  · exact fairCoin3_failStop_condAbort_lt6 side rep₀ hrep₀ rep₁ hrep₁ t trigger ht6 huniq
  · exact fairCoin3_failStop_condAbort_ge6 side rep₀ hrep₀ rep₁ hrep₁ t trigger ht6 huniq

/-- Honest-majority adaptive fail-stop fairness (`t ≤ 1 < 3 / 2`): for every coalition partition
`side : Fin 3 → Fin 2` and every `AbortStrategy` corrupting at most `1` party,
`failStopPartitionGame` yields an exact uniform coin (`0`-error `Game.IndistinguishableWithin`). -/
theorem fairCoin3Protocol_fair_le_one_failStop (side : Fin 3 → Fin 2)
    (rep₀ : Fin 3) (hrep₀ : side rep₀ = 0) (rep₁ : Fin 3) (hrep₁ : side rep₁ = 1) :
    (∀ strat : AbortStrategy fairCoin3Schedule.length,
      (strat.corruptCoalition side).card ≤ 1 → ∀ n,
        failStopPartitionGame fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁ strat n =
          PMF.uniformOfFintype Bool) ∧
    Game.IndistinguishableWithin
      (failStopPartitionGame fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁)
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun n (b : ℕ) strat => WithinCoalitionStep side n (1, b) strat) (fun _ _ => 0) := by
  have hlaw : ∀ strat : AbortStrategy fairCoin3Schedule.length,
      (strat.corruptCoalition side).card ≤ 1 → ∀ n,
        failStopPartitionGame fairCoin3Protocol fairCoin3Quit side rep₀ hrep₀ rep₁ hrep₁ strat n =
          PMF.uniformOfFintype Bool := by
    intro strat hcard _
    rw [failStopPartitionGame, fairCoin3_eval_pi]
    cases strat with
    | abortInitial s =>
      have hcard' : (Finset.univ.filter fun i => side i == s).card ≤ 1 := by
        simpa [AbortStrategy.corruptCoalition] using hcard
      have hne : (Finset.univ.filter fun i => side i == s).Nonempty := by
        fin_cases s
        · exact ⟨rep₀, by simp [hrep₀]⟩
        · exact ⟨rep₁, by simp [hrep₁]⟩
      rcases corrupt_le_one_cases (fun i => side i == s) hcard' with h0 | ⟨c, hc⟩
      · obtain ⟨w, hw⟩ := hne
        have hwt : (side w == s) = true := (Finset.mem_filter.mp hw).2
        have hwf := congrFun h0 w
        simp [hwt] at hwf
      · revert hc
        cases s using Fin.cases with
        | zero =>
          intro hc
          have hne' : rep₁ ≠ c := fun h => by
            have h01 := congrFun hc rep₁
            subst h
            simp [hrep₁] at h01
          refine pmf_map_eq_uniform_bool_of_invol _ (fairCoin3FlipNext c) _
            (PMF.uniformOfFintype_map_equiv _) fun coins => ?_
          simp only [protocolOutFailStop]
          rw [hc]
          exact fairCoin3_quit_single_flipNext c rep₁ hne' 0 coins
        | succ s' =>
          obtain rfl : s' = 0 := Subsingleton.elim _ _
          have h1 : (Fin.succ 0 : Fin 2) = 1 := rfl
          intro hc
          rw [h1] at hc
          have hne' : rep₀ ≠ c := fun h => by
            have h10 := congrFun hc rep₀
            subst h
            simp [hrep₀] at h10
          refine pmf_map_eq_uniform_bool_of_invol _ (fairCoin3FlipNext c) _
            (PMF.uniformOfFintype_map_equiv _) fun coins => ?_
          simp only [protocolOutFailStop, h1]
          rw [hc]
          exact fairCoin3_quit_single_flipNext c rep₀ hne' 0 coins
    | condAbort t trigger =>
      exact fairCoin3_failStop_condAbort side rep₀ hrep₀ rep₁ hrep₁ t trigger hcard
  refine ⟨hlaw, fun n b strat ⟨hcard, _⟩ => ?_⟩
  rw [hlaw strat hcard n, Game.advantage_self]

/-- Dishonest-majority (`t = 2 = ⌈3 / 2⌉`) impossibility on `fairCoin3Protocol`: under `halfSide 3`
(`{0, 1}` vs `{2}`), some fail-stop strategy corrupting at most `2` parties achieves bias
`≥ 1 / 50`, refuting `Game.IndistinguishableWithin` for any budget `< 1 / 50`. -/
theorem fairCoin3Protocol_dishonest_majority_not_indistinguishableWithin
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (n b : ℕ) (hb : 12 ≤ b) (hε : (ε n (2, b) : ℝ) < 1 / 50) :
    let rep₀ : Fin 3 := ⟨0, by decide⟩
    let rep₁ : Fin 3 := ⟨2, by decide⟩
    let hrep₀ : halfSide 3 rep₀ = 0 := by decide
    let hrep₁ : halfSide 3 rep₁ = 1 := by decide
    ¬ Game.IndistinguishableWithin
        (failStopPartitionGame fairCoin3Protocol fairCoin3Quit (halfSide 3) rep₀ hrep₀ rep₁ hrep₁)
        (fun _ _ => PMF.uniformOfFintype Bool) (WithinCoalitionStep (halfSide 3)) ε := by
  dsimp only
  have hdis : (((fairCoin3Protocol.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 ⟨0, by decide⟩ ≠ res.2 ⟨2, by decide⟩)) true).toReal = 0 := by
    rw [fairCoin3_evalWith_map (fun out => decide (out ⟨0, by decide⟩ ≠ out ⟨2, by decide⟩))]
    have h0 : (fun coins : Fin 3 → Bool × Bool =>
        decide (protocolOutDet fairCoin3Protocol (fun _ => ()) coins ⟨0, by decide⟩ ≠
          protocolOutDet fairCoin3Protocol (fun _ => ()) coins ⟨2, by decide⟩)) =
        Function.const _ false := funext fun coins => by
      rw [fairCoin3_det_eq, fairCoin3_det_eq]
      simp
    rw [h0, PMF.map_const]
    simp
  have hgoal := mpc_cleve_half_corrupt_not_indistinguishableWithin (by decide : 2 ≤ 3)
    fairCoin3Protocol fairCoin3Quit (PMF.uniformOfFintype Bool) (ε := ε) n b hb
  dsimp only at hgoal
  rw [hdis, succProbability_uniform_bool] at hgoal
  apply hgoal
  norm_num [fairCoin3Schedule] at hε ⊢
  exact hε

end HonestMajoritySeparation

end Cslib.Crypto.Protocols.MPC.CleveLowerBound
