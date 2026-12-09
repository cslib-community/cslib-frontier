/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.PrefixView
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Two-Party Fail-Stop Coin-Flipping Bias Lower Bound

This module proves an information-theoretic two-party `r`-message fail-stop coin-flipping bias
lower bound after [Cleve1986], together with impossibility of zero-bias two-party coin flipping
and a bridge to two-party point-to-point protocols in `Cslib.Crypto.Protocols.MPC.Protocol`.

## Scope and model

Compared to the full results of [Cleve1986], this module proves the unconditional two-party
`r`-message single-message fail-stop step: it does not certify Turing-machine / `IsPPT` running
times for the aborting strategies, does not treat approximate honest agreement, and does not
reduce multi-party `n = 2t` protocols to the two-party case (`#12939`).

A `TwoPartyCoinFlip r` models `r` sequential single-message rounds over independent finite private
coin distributions `coins₀ : PMF Coins₀` and `coins₁ : PMF Coins₁`, equipped with **abstract
backup output tables** `out₀, out₁ : Fin (r + 1) → Coins₀ × Coins₁ → Bool` satisfying three
invariants: initial independence (`out₀ 0` depends only on `Coins₀`, `out₁ 0` only on `Coins₁`),
constancy on a party's own send rounds, and exact honest agreement on the product support
`coins₀.support × coins₁.support`. Because `out₀` and `out₁` take the full pair `(c₀, c₁)`, these
abstract invariants alone still permit a receiving party's table to depend on an unsent private
coin; the operational prefix-view causality interpretation enters in the `PrefixBackup` bridge for
`MPC.Protocol 2 noOracleSpec`, where the corrupt sender's abort decision reads its own prefix view
and the honest party outputs from its selected prefix view (`PrefixBackup.abortOutOfViews`).

On the abstract tables, `AbortStrategy r` specifies either an initial abort before round `0`
(`abortInitial corrupt`) or, at round `t : Fin r`, comparing `sender t`'s pre-round backup entry
to `trigger : Bool` and selecting the other party's pre-round entry on equality and post-round
entry otherwise (`condAbort t trigger`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.TwoPartyCoinFlip`: abstract `r`-message two-party
  coin-flipping backup tables with independent finite private coins, initial independence,
  send-round constancy, and support agreement.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.AbortStrategy`: explicit fail-stop abort strategies
  (`abortInitial` and `condAbort`).
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.TwoPartyCoinFlip.jointCoins`, `.honestProb`,
  `.abortOut`, `.abortProb`, `.honestBias`: joint coin law, honest output probability, post-abort
  honest output bit and probability, and absolute bias.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.roundSender`, `.roundReceiver`, `.PrefixBackup`,
  `.PrefixBackup.abortOutOfViews`: prefix-view fallback interface for
  `MPC.Protocol 2 noOracleSpec` (built on `CslibFrontier.Crypto.Protocols.MPC.PrefixView`).
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.twoPartyCoinFlipOfMpcProtocol`: bridge from a
  self-message-free `MPC.Protocol 2 noOracleSpec` with `PrefixBackup` and support agreement to
  `TwoPartyCoinFlip sc.length`.

## Main results

* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_telescope_bound`: quantitative bias sum bound
  `1 - |2 * honestProb - 1| ≤ 2 * honestBias (.abortInitial corrupt) + 2 * ∑ t, ...`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_exists_biasing_abort`: for every `r : ℕ` and
  `P : TwoPartyCoinFlip r`, some `strat : AbortStrategy r` satisfies
  `(1 - |2 * P.honestProb - 1|) / (4 * r + 2) ≤ P.honestBias strat`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_balanced_bias`: balanced (`honestProb = 1 / 2`)
  specialization yielding bias at least `1 / (4 * r + 2)`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.cleve_zero_round_trivial`: every `0`-message
  backup-table instance with agreement has `honestProb = 0 ∨ honestProb = 1`.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.not_exists_perfectly_fair_twoParty_coinFlip`: no
  `r`-message `TwoPartyCoinFlip r` with `honestProb = p ∈ (0, 1)` achieves zero abort bias.
* `Cslib.Crypto.Protocols.MPC.CleveLowerBound.honestProb_twoPartyCoinFlipOfMpcProtocol`,
  `.abortProb_twoPartyCoinFlipOfMpcProtocol`, `.mpc_cleve_exists_biasing_abort`: probability
  transport and bias lower bound stated directly on the evaluated view distribution of
  `MPC.Protocol 2 noOracleSpec`.

## References

* [R. Cleve, *Limits on the Security of Coin Flips when Half the Processors Are Faulty*][Cleve1986].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.CleveLowerBound

open Cslib.BitString Cslib.Crypto.Protocols.MPC Cslib.Probability.PMF
open scoped ENNReal

universe u v

/-! ### Private finite-sum and signed-bit helpers -/

private theorem fin_sum_telescope {r : ℕ} (g : Fin (r + 1) → ℝ) :
    ∑ t : Fin r, (g t.succ - g t.castSucc) = g (Fin.last r) - g 0 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun k : Fin (n + 1) => g k.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h
    rw [h]
    change g (Fin.last n).castSucc - g 0 + (g (Fin.last (n + 1)) - g (Fin.last n).castSucc) =
      g (Fin.last (n + 1)) - g 0
    ring

private theorem toReal_map_true_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (b : α → Bool) :
    (μ.map b true).toReal = ∑ a, (μ a).toReal * bitVal ℝ (b a) := by
  rw [map_apply_toReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases b a <;> simp

private theorem signVal_step_pointwise (a b₀ b₁ : Bool) :
    signVal a * signVal b₁ - signVal a * signVal b₀ =
      2 * (bitVal ℝ (if a = false then b₀ else b₁) -
           bitVal ℝ (if a = true then b₀ else b₁)) := by
  cases a <;> cases b₀ <;> cases b₁ <;> norm_num

/-! ### Abstract backup tables with invariants -/

/-- Abstract backup output tables for an `r`-message two-party coin flip over independent finite
private coin spaces. Because `out₀` and `out₁` read the full pair `Coins₀ × Coins₁`, the fields
here record only the three invariants needed for the telescoping inequality (initial independence,
constancy on a party's own send rounds, and exact agreement on the product support), without
enforcing message-level causality; operational prefix-view causality is enforced by
`PrefixBackup` in the `MPC.Protocol 2 noOracleSpec` bridge below. -/
structure TwoPartyCoinFlip (r : ℕ) where
  /-- Private coin space of party `0`. -/
  Coins₀ : Type u
  /-- Private coin space of party `1`. -/
  Coins₁ : Type v
  /-- Finiteness of party `0`'s coin space. -/
  [fintypeCoins₀ : Fintype Coins₀]
  /-- Finiteness of party `1`'s coin space. -/
  [fintypeCoins₁ : Fintype Coins₁]
  /-- Independent private coin distribution of party `0`. -/
  coins₀ : PMF Coins₀
  /-- Independent private coin distribution of party `1`. -/
  coins₁ : PMF Coins₁
  /-- Party sending message `t : Fin r`. -/
  sender : Fin r → Fin 2
  /-- Party `0`'s fallback output bit after `t` messages have been delivered. -/
  out₀ : Fin (r + 1) → Coins₀ × Coins₁ → Bool
  /-- Party `1`'s fallback output bit after `t` messages have been delivered. -/
  out₁ : Fin (r + 1) → Coins₀ × Coins₁ → Bool
  /-- Before any messages are exchanged, party `0`'s fallback bit depends only on `Coins₀`. -/
  out₀_zero_indep : ∃ f : Coins₀ → Bool, ∀ c₀ c₁, out₀ 0 (c₀, c₁) = f c₀
  /-- Before any messages are exchanged, party `1`'s fallback bit depends only on `Coins₁`. -/
  out₁_zero_indep : ∃ g : Coins₁ → Bool, ∀ c₀ c₁, out₁ 0 (c₀, c₁) = g c₁
  /-- Party `0`'s fallback bit stays fixed in rounds where party `0` sends. -/
  out₀_step_const : ∀ t : Fin r, sender t = 0 → ∀ c, out₀ t.succ c = out₀ t.castSucc c
  /-- Party `1`'s fallback bit stays fixed in rounds where party `1` sends. -/
  out₁_step_const : ∀ t : Fin r, sender t = 1 → ∀ c, out₁ t.succ c = out₁ t.castSucc c
  /-- Exact honest agreement on the final output bit over the product coin support. -/
  agreement : ∀ c₀ ∈ coins₀.support, ∀ c₁ ∈ coins₁.support,
    out₀ (Fin.last r) (c₀, c₁) = out₁ (Fin.last r) (c₀, c₁)

attribute [instance] TwoPartyCoinFlip.fintypeCoins₀ TwoPartyCoinFlip.fintypeCoins₁

/-- Explicit fail-stop abort strategies for an `r`-message two-party coin-flipping protocol. -/
inductive AbortStrategy (r : ℕ) : Type
  /-- The `corrupt` party aborts before round `0`; the honest party outputs its initial backup bit.
  -/
  | abortInitial (corrupt : Fin 2)
  /-- At round `t`, the corrupt `sender t` compares its pre-round backup bit to `trigger`, aborting
  before sending message `t` on equality and immediately after sending otherwise. -/
  | condAbort (t : Fin r) (trigger : Bool)
  deriving DecidableEq

instance (r : ℕ) : Nonempty (AbortStrategy r) := ⟨.abortInitial 0⟩

namespace TwoPartyCoinFlip

variable {r : ℕ}

/-- Independent joint private coin distribution `coins₀ ⊗ coins₁`. -/
noncomputable def jointCoins (P : TwoPartyCoinFlip.{u, v} r) : PMF (P.Coins₀ × P.Coins₁) :=
  P.coins₀.bind fun c₀ => P.coins₁.map (c₀, ·)

/-- Pointwise mass of `jointCoins` is the product of the two marginal coin masses. -/
@[simp] theorem jointCoins_apply (P : TwoPartyCoinFlip.{u, v} r) (c : P.Coins₀ × P.Coins₁) :
    P.jointCoins c = P.coins₀ c.1 * P.coins₁ c.2 :=
  bind_map_prodMk_apply P.coins₀ (fun _ => P.coins₁) c

private theorem agreement_of_mem_support (P : TwoPartyCoinFlip.{u, v} r)
    {c : P.Coins₀ × P.Coins₁} (hc : c ∈ P.jointCoins.support) :
    P.out₀ (Fin.last r) c = P.out₁ (Fin.last r) c := by
  rcases c with ⟨c₀, c₁⟩
  simp only [PMF.mem_support_iff, jointCoins_apply, ne_eq, mul_eq_zero, not_or] at hc
  exact P.agreement c₀ ((PMF.mem_support_iff _ _).mpr hc.1) c₁ ((PMF.mem_support_iff _ _).mpr hc.2)

/-- Probability that party `0` (equivalently party `1`, by `agreement`) outputs `true` in an
honest execution of `P`. -/
noncomputable def honestProb (P : TwoPartyCoinFlip.{u, v} r) : ℝ :=
  (P.jointCoins.map (P.out₀ (Fin.last r)) true).toReal

/-- Sum expansion of `honestProb` over joint coin profiles. -/
theorem honestProb_eq (P : TwoPartyCoinFlip.{u, v} r) :
    P.honestProb = ∑ c, (P.jointCoins c).toReal * (if P.out₀ (Fin.last r) c then 1 else 0) := by
  rw [honestProb, toReal_map_true_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases P.out₀ (Fin.last r) c <;> simp

/-- By honest agreement on the support, `honestProb` equally measures party `1`'s final bit. -/
theorem honestProb_eq_out₁ (P : TwoPartyCoinFlip.{u, v} r) :
    P.honestProb = (P.jointCoins.map (P.out₁ (Fin.last r)) true).toReal := by
  rw [honestProb, toReal_map_true_eq_sum, toReal_map_true_eq_sum]
  exact sum_toReal_mul_congr_support P.jointCoins fun c hc => by
    rw [P.agreement_of_mem_support hc]

/-- `honestProb` is nonnegative. -/
theorem honestProb_nonneg (P : TwoPartyCoinFlip.{u, v} r) : 0 ≤ P.honestProb :=
  ENNReal.toReal_nonneg

/-- `honestProb` is at most `1`. -/
theorem honestProb_le_one (P : TwoPartyCoinFlip.{u, v} r) : P.honestProb ≤ 1 :=
  toReal_apply_le_one _ _

/-- Output bit produced by the honest party when the corrupt party plays `strat` on `c`. -/
@[expose] def abortOut (P : TwoPartyCoinFlip.{u, v} r) :
    AbortStrategy r → P.Coins₀ × P.Coins₁ → Bool
  | .abortInitial 0, c => P.out₁ 0 c
  | .abortInitial 1, c => P.out₀ 0 c
  | .condAbort t trigger, c =>
    if P.sender t = 0 then
      if P.out₀ t.castSucc c = trigger then P.out₁ t.castSucc c else P.out₁ t.succ c
    else
      if P.out₁ t.castSucc c = trigger then P.out₀ t.castSucc c else P.out₀ t.succ c

/-- Probability that the honest party outputs `true` under fail-stop strategy `strat`. -/
noncomputable def abortProb (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) : ℝ :=
  (P.jointCoins.map (P.abortOut strat) true).toReal

/-- Sum expansion of `abortProb` over joint coin profiles. -/
theorem abortProb_eq (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    P.abortProb strat = ∑ c, (P.jointCoins c).toReal * (if P.abortOut strat c then 1 else 0) := by
  rw [abortProb, toReal_map_true_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases P.abortOut strat c <;> simp

/-- `abortProb` is nonnegative. -/
theorem abortProb_nonneg (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    0 ≤ P.abortProb strat :=
  ENNReal.toReal_nonneg

/-- `abortProb` is at most `1`. -/
theorem abortProb_le_one (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    P.abortProb strat ≤ 1 :=
  toReal_apply_le_one _ _

/-- Absolute bias induced on the honest party's output probability by strategy `strat`. -/
noncomputable def honestBias (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) : ℝ :=
  |P.abortProb strat - P.honestProb|

/-- Definitional equation for `honestBias`. -/
theorem honestBias_eq (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    P.honestBias strat = |P.abortProb strat - P.honestProb| := by
  rfl

/-- `honestBias` is nonnegative. -/
theorem honestBias_nonneg (P : TwoPartyCoinFlip.{u, v} r) (strat : AbortStrategy r) :
    0 ≤ P.honestBias strat :=
  abs_nonneg _

private noncomputable def expect (P : TwoPartyCoinFlip.{u, v} r) (f : P.Coins₀ × P.Coins₁ → ℝ) :
    ℝ :=
  ∑ c, (P.jointCoins c).toReal * f c

private theorem expect_signVal_eq (P : TwoPartyCoinFlip.{u, v} r) (b : P.Coins₀ × P.Coins₁ → Bool) :
    P.expect (fun c => signVal (b c)) = 1 - 2 * (P.jointCoins.map b true).toReal := by
  rw [toReal_map_true_eq_sum, expect]
  simp_rw [signVal_eq_one_sub_two_mul_bitVal, mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

private theorem abs_expect_signVal_le_one (P : TwoPartyCoinFlip.{u, v} r)
    (b : P.Coins₀ × P.Coins₁ → Bool) :
    |P.expect (fun c => signVal (b c))| ≤ 1 := by
  calc |P.expect (fun c => signVal (b c))|
      ≤ ∑ c, |(P.jointCoins c).toReal * signVal (b c)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c, (P.jointCoins c).toReal := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_signVal, mul_one]
    _ = 1 := sum_toReal P.jointCoins

private theorem sum_toReal_mul_marg {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (ν : PMF β) (h : α → ℝ) :
    ∑ a, ∑ b, (μ a).toReal * (ν b).toReal * h a = ∑ a, (μ a).toReal * h a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ b, (μ a).toReal * (ν b).toReal * h a
      = (μ a).toReal * h a * ∑ b, (ν b).toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (μ a).toReal * h a := by rw [sum_toReal, mul_one]

private theorem expect_prod_indep (P : TwoPartyCoinFlip.{u, v} r)
    (f : P.Coins₀ → ℝ) (g : P.Coins₁ → ℝ) :
    P.expect (fun (c₀, c₁) => f c₀ * g c₁) =
      P.expect (fun (c₀, _) => f c₀) * P.expect (fun (_, c₁) => g c₁) := by
  have h1 : P.expect (fun (c₀, _) => f c₀) = ∑ c₀, (P.coins₀ c₀).toReal * f c₀ := by
    simpa only [expect, jointCoins_apply, ENNReal.toReal_mul, Fintype.sum_prod_type] using
      sum_toReal_mul_marg P.coins₀ P.coins₁ f
  have h2 : P.expect (fun (_, c₁) => g c₁) = ∑ c₁, (P.coins₁ c₁).toReal * g c₁ := by
    simp only [expect, jointCoins_apply, ENNReal.toReal_mul, Fintype.sum_prod_type_right,
      mul_comm (P.coins₀ _).toReal]
    exact sum_toReal_mul_marg P.coins₁ P.coins₀ g
  rw [h1, h2, Finset.sum_mul_sum]
  simp only [expect, jointCoins_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem expect_signVal_step_eq (P : TwoPartyCoinFlip.{u, v} r) (t : Fin r) :
    P.expect (fun c => signVal (P.out₀ t.succ c) * signVal (P.out₁ t.succ c)) -
        P.expect (fun c => signVal (P.out₀ t.castSucc c) * signVal (P.out₁ t.castSucc c)) =
      2 * (P.abortProb (.condAbort t false) - P.abortProb (.condAbort t true)) := by
  have hpt : ∀ c, signVal (P.out₀ t.succ c) * signVal (P.out₁ t.succ c) -
        signVal (P.out₀ t.castSucc c) * signVal (P.out₁ t.castSucc c) =
      2 * (bitVal ℝ (P.abortOut (.condAbort t false) c) -
           bitVal ℝ (P.abortOut (.condAbort t true) c)) := by
    intro c
    by_cases hs : P.sender t = 0
    · rw [P.out₀_step_const t hs c]
      simp only [abortOut, hs, ↓reduceIte]
      exact signVal_step_pointwise _ _ _
    · have hs1 : P.sender t = 1 := by omega
      rw [P.out₁_step_const t hs1 c]
      simp only [abortOut, hs, ↓reduceIte]
      rw [mul_comm (signVal (P.out₀ t.succ c)), mul_comm (signVal (P.out₀ t.castSucc c))]
      exact signVal_step_pointwise _ _ _
  simp only [expect, abortProb, toReal_map_true_eq_sum, ← Finset.sum_sub_distrib, ← mul_sub,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hpt c]
  ring

private theorem telescope_abort_eq (P : TwoPartyCoinFlip.{u, v} r) :
    1 - P.expect (fun c => signVal (P.out₀ 0 c)) * P.expect (fun c => signVal (P.out₁ 0 c)) =
      2 * ∑ t : Fin r, (P.abortProb (.condAbort t false) - P.abortProb (.condAbort t true)) := by
  rcases P.out₀_zero_indep with ⟨f, hf⟩
  rcases P.out₁_zero_indep with ⟨g, hg⟩
  have h0 : P.expect (fun c => signVal (P.out₀ 0 c) * signVal (P.out₁ 0 c)) =
      P.expect (fun c => signVal (P.out₀ 0 c)) * P.expect (fun c => signVal (P.out₁ 0 c)) := by
    have hfun : (fun c => signVal (P.out₀ 0 c) * signVal (P.out₁ 0 c)) =
        fun (c₀, c₁) => signVal (f c₀) * signVal (g c₁) :=
      funext fun ⟨c₀, c₁⟩ => by rw [hf c₀ c₁, hg c₀ c₁]
    have hf' : (fun c => signVal (P.out₀ 0 c)) = fun (c₀, _) => signVal (f c₀) :=
      funext fun ⟨c₀, c₁⟩ => by rw [hf c₀ c₁]
    have hg' : (fun c => signVal (P.out₁ 0 c)) = fun (_, c₁) => signVal (g c₁) :=
      funext fun ⟨c₀, c₁⟩ => by rw [hg c₀ c₁]
    rw [hfun, hf', hg']
    exact P.expect_prod_indep (fun c₀ => signVal (f c₀)) (fun c₁ => signVal (g c₁))
  have hlast : P.expect (fun c =>
      signVal (P.out₀ (Fin.last r) c) * signVal (P.out₁ (Fin.last r) c)) = 1 := by
    calc P.expect (fun c => signVal (P.out₀ (Fin.last r) c) * signVal (P.out₁ (Fin.last r) c))
        = ∑ c, (P.jointCoins c).toReal * 1 :=
          sum_toReal_mul_congr_support P.jointCoins fun c hc => by
            rw [P.agreement_of_mem_support hc, signVal_mul_self]
      _ = 1 := by simp only [mul_one, sum_toReal]
  rw [← h0, ← hlast, ← fin_sum_telescope fun k =>
      P.expect (fun c => signVal (P.out₀ k c) * signVal (P.out₁ k c)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => P.expect_signVal_step_eq t

end TwoPartyCoinFlip

/-! ### Quantitative bias lower bound and fairness impossibility -/

/-- Quantitative telescoping bias bound on abstract `r`-message backup tables `TwoPartyCoinFlip r`
(the core information-theoretic inequality behind [Cleve1986], valid for either choice of
`corrupt : Fin 2` in the initial abort). Operational prefix-view causality is added by the
`PrefixBackup` bridge (`mpc_cleve_exists_biasing_abort`). -/
theorem cleve_telescope_bound {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) (corrupt : Fin 2) :
    1 - |2 * P.honestProb - 1| ≤
      2 * P.honestBias (.abortInitial corrupt) +
        2 * ∑ t : Fin r,
          (P.honestBias (.condAbort t false) + P.honestBias (.condAbort t true)) := by
  have htri (q : ℝ) : |1 - 2 * q| ≤ |2 * P.honestProb - 1| + 2 * |q - P.honestProb| := by
    have hsplit : 1 - 2 * q = -(2 * P.honestProb - 1) - 2 * (q - P.honestProb) := by ring
    rw [hsplit]
    calc |-(2 * P.honestProb - 1) - 2 * (q - P.honestProb)|
        ≤ |-(2 * P.honestProb - 1)| + |2 * (q - P.honestProb)| := abs_sub _ _
      _ = |2 * P.honestProb - 1| + 2 * |q - P.honestProb| := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hprod (b₁ b₂ : P.Coins₀ × P.Coins₁ → Bool) :
      P.expect (fun c => signVal (b₁ c)) * P.expect (fun c => signVal (b₂ c)) ≤
        |2 * P.honestProb - 1| + 2 * |(P.jointCoins.map b₁ true).toReal - P.honestProb| := by
    calc P.expect (fun c => signVal (b₁ c)) * P.expect (fun c => signVal (b₂ c))
        ≤ |P.expect (fun c => signVal (b₁ c)) * P.expect (fun c => signVal (b₂ c))| :=
          le_abs_self _
      _ = |P.expect (fun c => signVal (b₁ c))| * |P.expect (fun c => signVal (b₂ c))| :=
          abs_mul _ _
      _ ≤ |P.expect (fun c => signVal (b₁ c))| * 1 :=
          mul_le_mul_of_nonneg_left (P.abs_expect_signVal_le_one b₂) (abs_nonneg _)
      _ = |1 - 2 * (P.jointCoins.map b₁ true).toReal| := by rw [mul_one, P.expect_signVal_eq]
      _ ≤ |2 * P.honestProb - 1| + 2 * |(P.jointCoins.map b₁ true).toReal - P.honestProb| :=
          htri _
  have hinit : P.expect (fun c => signVal (P.out₀ 0 c)) *
        P.expect (fun c => signVal (P.out₁ 0 c)) ≤
      |2 * P.honestProb - 1| + 2 * P.honestBias (.abortInitial corrupt) := by
    match corrupt with
    | 0 =>
      rw [mul_comm]
      exact hprod (P.out₁ 0) (P.out₀ 0)
    | 1 =>
      exact hprod (P.out₀ 0) (P.out₁ 0)
  have hsteps :
      ∑ t : Fin r, (P.abortProb (.condAbort t false) - P.abortProb (.condAbort t true)) ≤
        ∑ t : Fin r, (P.honestBias (.condAbort t false) + P.honestBias (.condAbort t true)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    simp only [TwoPartyCoinFlip.honestBias]
    linarith [le_abs_self (P.abortProb (.condAbort t false) - P.honestProb),
      neg_le_abs (P.abortProb (.condAbort t true) - P.honestProb)]
  linarith [P.telescope_abort_eq]

/-- Information-theoretic fail-stop bias lower bound on abstract `r`-message backup tables
`TwoPartyCoinFlip r` after [Cleve1986] (unconditional step without `IsPPT` certification; see
`mpc_cleve_exists_biasing_abort` for the prefix-view causal `MPC.Protocol` statement): for every
`r : ℕ` (including `r = 0`) and `P : TwoPartyCoinFlip r`, some `strat : AbortStrategy r` satisfies
`(1 - |2 * P.honestProb - 1|) / (4 * r + 2) ≤ P.honestBias strat`. -/
theorem cleve_exists_biasing_abort {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r) :
    ∃ strat : AbortStrategy r,
      (1 - |2 * P.honestProb - 1|) / (4 * r + 2 : ℝ) ≤ P.honestBias strat := by
  by_contra h
  push Not at h
  set δ : ℝ := (1 - |2 * P.honestProb - 1|) / (4 * r + 2 : ℝ)
  have hsum :
      ∑ t : Fin r, (P.honestBias (.condAbort t false) + P.honestBias (.condAbort t true)) ≤
        2 * (r : ℝ) * δ := by
    calc ∑ t : Fin r, (P.honestBias (.condAbort t false) + P.honestBias (.condAbort t true))
        ≤ ∑ _t : Fin r, (δ + δ) :=
          Finset.sum_le_sum fun t _ => add_le_add (le_of_lt (h _)) (le_of_lt (h _))
      _ = 2 * (r : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hdenom : (0 : ℝ) < 4 * r + 2 := by positivity
  have hmul : (4 * r + 2 : ℝ) * δ = 1 - |2 * P.honestProb - 1| := by
    simp only [δ]
    field_simp
  linarith [cleve_telescope_bound P 1, h (.abortInitial 1)]

/-- Balanced specialization (`honestProb = 1 / 2`) of `cleve_exists_biasing_abort`: some explicit
fail-stop strategy achieves bias at least `1 / (4 * r + 2)`. -/
theorem cleve_balanced_bias {r : ℕ} (P : TwoPartyCoinFlip.{u, v} r)
    (hp : P.honestProb = 1 / 2) :
    ∃ strat : AbortStrategy r, 1 / (4 * r + 2 : ℝ) ≤ P.honestBias strat := by
  simpa [hp] using cleve_exists_biasing_abort P

/-- Zero-message abstract backup tables (`TwoPartyCoinFlip 0`) with exact support agreement are
trivial: the honest output probability must be `0` or `1`. -/
theorem cleve_zero_round_trivial (P : TwoPartyCoinFlip.{u, v} 0) :
    P.honestProb = 0 ∨ P.honestProb = 1 := by
  have hbias1 : P.honestBias (.abortInitial 1) = 0 := by
    have heq : P.abortProb (.abortInitial 1) = P.honestProb := rfl
    rw [TwoPartyCoinFlip.honestBias, heq, sub_self, abs_zero]
  have hbound := cleve_telescope_bound P 1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hbias1, mul_zero, add_zero] at hbound
  rcases le_or_gt (2 * P.honestProb - 1) 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hbound
    exact Or.inl (by linarith [P.honestProb_nonneg])
  · rw [abs_of_pos hpos] at hbound
    exact Or.inr (by linarith [P.honestProb_le_one])

/-- Impossibility of zero-bias fail-stop abort on abstract `r`-message backup tables
`TwoPartyCoinFlip r` for any non-trivial target probability `p ∈ (0, 1)` (unconditional step
after [Cleve1986]). -/
theorem not_exists_perfectly_fair_twoParty_coinFlip (r : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ∃ P : TwoPartyCoinFlip.{u, v} r,
        P.honestProb = p ∧ ∀ strat : AbortStrategy r, P.honestBias strat = 0 := by
  rintro ⟨P, rfl, hzero⟩
  rcases cleve_exists_biasing_abort P with ⟨strat, hstrat⟩
  rw [hzero strat] at hstrat
  have habs : |2 * P.honestProb - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpos : 0 < (1 - |2 * P.honestProb - 1|) / (4 * r + 2 : ℝ) := by positivity
  linarith

/-! ### Bridge to `Cslib.Crypto.Protocols.MPC.Protocol 2 noOracleSpec` -/

/-- Sender of a round in a plain point-to-point schedule (`noOracleSpec`). -/
@[expose] def roundSender {m : ℕ} : Round m noOracleSpec → Fin m
  | .message sender _ _ => sender
  | .oracle op _ => op.elim

/-- Receiver of a round in a plain point-to-point schedule (`noOracleSpec`). -/
@[expose] def roundReceiver {m : ℕ} : Round m noOracleSpec → Fin m
  | .message _ receiver _ => receiver
  | .oracle op _ => op.elim

private def execStepsNoOracle {m : ℕ} {State Out : Fin m → Type} {sc : Schedule m noOracleSpec}
    (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    (i : Fin m) → sc.Received i :=
  match steps with
  | .done _ => fun _ => ()
  | .message (sender := sender) send next =>
    let rHead : (i : Fin m) → _ := Round.deliverMessage (send (st sender))
    let rTail := execStepsNoOracle next (fun i => (st i, rHead i))
    fun i => (rHead i, rTail i)
  | .oracle (op := op) _ _ => op.elim

private theorem steps_evalWith_noOracle {m : ℕ} {State Out : Fin m → Type}
    {sc : Schedule m noOracleSpec} (steps : Steps State Out sc)
    (st : (i : Fin m) → State i) :
    steps.evalWith noOracleWorld st = PMF.pure (execStepsNoOracle steps st) := by
  induction steps with
  | done _ => simp [execStepsNoOracle]
  | message send next ih => simp [execStepsNoOracle, ih]
  | @oracle _ _ op _ _ _ _ _ => exact op.elim

/-- Prefix-view backup (fallback) output rules for a two-party inputless Boolean protocol over
`noOracleSpec`. -/
structure PrefixBackup {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) where
  /-- Fallback bit computed by party `i` from its view after `t` messages. -/
  eval : (i : Fin 2) → (t : Fin (sc.length + 1)) →
    PartyView (fun _ => Unit) Coins (sc.take t.val) i → Bool
  /-- In a round where party `i` is not the receiver, its fallback bit depends only on its
  length-`t` prefix view. -/
  step_const_of_ne_receiver :
    ∀ (i : Fin 2) (t : Fin sc.length)
      (v : PartyView (fun _ => Unit) Coins (sc.take (t.val + 1)) i),
      i ≠ roundReceiver (sc.get t) →
      eval i t.succ v = eval i t.castSucc (restrictPrefixView sc t.val v)
  /-- At completion (`t = sc.length`), the fallback bit matches `proto.outputOfView`. -/
  final_eq :
    ∀ (i : Fin 2) (v : PartyView (fun _ => Unit) Coins sc i),
      eval i (Fin.last sc.length) (prefixView sc.length v) = proto.outputOfView i v

/-- Honest party's output bit under `backup` and fail-stop strategy `strat`, extracted from the
full honest pair of views `views`. -/
@[expose] def PrefixBackup.abortOutOfViews {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    {proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)}
    (backup : PrefixBackup proto) (strat : AbortStrategy sc.length)
    (views : (i : Fin 2) → PartyView (fun _ => Unit) Coins sc i) : Bool :=
  match strat with
  | .abortInitial 0 => backup.eval 1 0 (prefixView 0 (views 1))
  | .abortInitial 1 => backup.eval 0 0 (prefixView 0 (views 0))
  | .condAbort t trigger =>
    if roundSender (sc.get t) = 0 then
      if backup.eval 0 t.castSucc (prefixView t.val (views 0)) = trigger then
        backup.eval 1 t.castSucc (prefixView t.val (views 1))
      else
        backup.eval 1 t.succ (prefixView (t.val + 1) (views 1))
    else
      if backup.eval 1 t.castSucc (prefixView t.val (views 1)) = trigger then
        backup.eval 0 t.castSucc (prefixView t.val (views 0))
      else
        backup.eval 0 t.succ (prefixView (t.val + 1) (views 0))

private def pairToFin2 {Coins : Fin 2 → Type} (c : Coins 0 × Coins 1) : (i : Fin 2) → Coins i :=
  Fin.cons c.1 (Fin.cons c.2 fun i => i.elim0)

private theorem eval_pi_two {Coins : Fin 2 → Type} (samp : (i : Fin 2) → ProbComp (Coins i)) :
    ProbComp.eval (OracleComp.pi samp) =
      ((ProbComp.eval (samp 0)).bind fun c₀ =>
        (ProbComp.eval (samp 1)).map (c₀, ·)).map pairToFin2 := by
  simp only [OracleComp.pi_succ, OracleComp.pi_zero, pmf_norm]
  rfl

private def mpcViews {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (c : Coins 0 × Coins 1) (i : Fin 2) : PartyView (fun _ => Unit) Coins sc i :=
  ⟨(), pairToFin2 c i, execStepsNoOracle proto.steps (fun j => ((), pairToFin2 c j)) i⟩

private theorem protocol_evalWith_noOracle_two {sc : Schedule 2 noOracleSpec}
    {Coins : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) :
    proto.evalWith noOracleWorld (fun _ => ()) =
      ((ProbComp.eval (proto.sampleCoins 0)).bind fun c₀ =>
        (ProbComp.eval (proto.sampleCoins 1)).map (c₀, ·)).map
        (fun c => (mpcViews proto c, fun i => proto.outputOfView i (mpcViews proto c i))) := by
  rw [Protocol.evalWith_eq, eval_pi_two, PMF.bind_map]
  simp_rw [steps_evalWith_noOracle, PMF.pure_map]
  rfl

/-- Convert a two-party inputless Boolean `MPC.Protocol 2 noOracleSpec` (without self-messages,
with causal `PrefixBackup` rules and honest agreement on the execution support) into a
`TwoPartyCoinFlip sc.length`. -/
noncomputable def twoPartyCoinFlipOfMpcProtocol
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    [Fintype (Coins 0)] [Fintype (Coins 1)]
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t))
    (hagree : ∀ res ∈ (proto.evalWith noOracleWorld (fun _ => ())).support,
      res.2 0 = res.2 1) :
    TwoPartyCoinFlip sc.length where
  Coins₀ := Coins 0
  Coins₁ := Coins 1
  coins₀ := ProbComp.eval (proto.sampleCoins 0)
  coins₁ := ProbComp.eval (proto.sampleCoins 1)
  sender t := roundSender (sc.get t)
  out₀ t c := backup.eval 0 t (prefixView t.val (mpcViews proto c 0))
  out₁ t c := backup.eval 1 t (prefixView t.val (mpcViews proto c 1))
  out₀_zero_indep := ⟨fun c₀ => backup.eval 0 0 ⟨(), c₀, ()⟩, fun _ _ => rfl⟩
  out₁_zero_indep :=
    ⟨fun c₁ => backup.eval 1 0 ⟨(), c₁, ()⟩, fun _ _ => by
      simp [prefixView, takeReceived, mpcViews, pairToFin2]⟩
  out₀_step_const t hs c := by
    have hne : (0 : Fin 2) ≠ roundReceiver (sc.get t) := by
      rw [← hs]
      exact hneq t
    simpa [restrictPrefixView_prefixView] using
      backup.step_const_of_ne_receiver 0 t (prefixView (t.val + 1) (mpcViews proto c 0)) hne
  out₁_step_const t hs c := by
    have hne : (1 : Fin 2) ≠ roundReceiver (sc.get t) := by
      rw [← hs]
      exact hneq t
    simpa [restrictPrefixView_prefixView] using
      backup.step_const_of_ne_receiver 1 t (prefixView (t.val + 1) (mpcViews proto c 1)) hne
  agreement c₀ hc₀ c₁ hc₁ := by
    simp only [Fin.val_last, backup.final_eq]
    have hc : (c₀, c₁) ∈ ((ProbComp.eval (proto.sampleCoins 0)).bind fun a =>
        (ProbComp.eval (proto.sampleCoins 1)).map (a, ·)).support := by
      rw [PMF.mem_support_iff, bind_map_prodMk_apply]
      exact mul_ne_zero ((PMF.mem_support_iff _ _).mp hc₀) ((PMF.mem_support_iff _ _).mp hc₁)
    have hmem :
        (mpcViews proto (c₀, c₁), fun i => proto.outputOfView i (mpcViews proto (c₀, c₁) i)) ∈
          (proto.evalWith noOracleWorld (fun _ => ())).support := by
      rw [protocol_evalWith_noOracle_two, PMF.mem_support_map_iff]
      exact ⟨(c₀, c₁), hc, rfl⟩
    exact hagree _ hmem

/-- The `honestProb` of `twoPartyCoinFlipOfMpcProtocol` equals the real probability that party
`0` outputs `true` under `proto.evalWith noOracleWorld (fun _ => ())`. -/
theorem honestProb_twoPartyCoinFlipOfMpcProtocol
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    [Fintype (Coins 0)] [Fintype (Coins 1)]
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t))
    (hagree : ∀ res ∈ (proto.evalWith noOracleWorld (fun _ => ())).support,
      res.2 0 = res.2 1) :
    (twoPartyCoinFlipOfMpcProtocol proto backup hneq hagree).honestProb =
      (((proto.evalWith noOracleWorld (fun _ => ())).map fun res => res.2 0) true).toReal := by
  rw [protocol_evalWith_noOracle_two, PMF.map_comp]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
  refine congrArg (fun f => PMF.map f _) (funext fun c => ?_)
  simpa only [twoPartyCoinFlipOfMpcProtocol, Fin.val_last, Function.comp_def] using
    backup.final_eq 0 (mpcViews proto c 0)

/-- The `abortProb` of `twoPartyCoinFlipOfMpcProtocol` equals the real probability that
`backup.abortOutOfViews strat` yields `true` on the honest views of `proto`. -/
theorem abortProb_twoPartyCoinFlipOfMpcProtocol
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    [Fintype (Coins 0)] [Fintype (Coins 1)]
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t))
    (hagree : ∀ res ∈ (proto.evalWith noOracleWorld (fun _ => ())).support,
      res.2 0 = res.2 1)
    (strat : AbortStrategy sc.length) :
    (twoPartyCoinFlipOfMpcProtocol proto backup hneq hagree).abortProb strat =
      (((proto.evalWith noOracleWorld (fun _ => ())).map
        fun res => backup.abortOutOfViews strat res.1) true).toReal := by
  rw [protocol_evalWith_noOracle_two, PMF.map_comp]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ?_
  refine congrArg (fun f => PMF.map f _) (funext fun c => ?_)
  cases strat with
  | abortInitial corrupt =>
    match corrupt with
    | 0 => rfl
    | 1 => rfl
  | condAbort t trigger =>
    rfl

/-- Information-theoretic fail-stop bias lower bound for `MPC.Protocol 2 noOracleSpec` after
[Cleve1986] (unconditional two-party `sc.length`-message step without `IsPPT` certification),
stated directly on the protocol's evaluated view distribution: the corrupt sender decides whether
to abort from its own prefix view and the honest party outputs from its selected prefix view
(`backup.abortOutOfViews`). Every self-message-free two-party inputless Boolean protocol with
causal `PrefixBackup` rules and support agreement admits `strat : AbortStrategy sc.length` whose
post-abort output probability differs from the honest probability `p` by at least
`(1 - |2 * p - 1|) / (4 * sc.length + 2)`. -/
theorem mpc_cleve_exists_biasing_abort
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    [Finite (Coins 0)] [Finite (Coins 1)]
    (proto : Protocol 2 noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (backup : PrefixBackup proto)
    (hneq : ∀ t : Fin sc.length, roundSender (sc.get t) ≠ roundReceiver (sc.get t))
    (hagree : ∀ res ∈ (proto.evalWith noOracleWorld (fun _ => ())).support,
      res.2 0 = res.2 1) :
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    let p := ((eval.map fun res => res.2 0) true).toReal
    ∃ strat : AbortStrategy sc.length,
      (1 - |2 * p - 1|) / (4 * sc.length + 2 : ℝ) ≤
        |((eval.map fun res => backup.abortOutOfViews strat res.1) true).toReal - p| := by
  let : Fintype (Coins 0) := Fintype.ofFinite (Coins 0)
  let : Fintype (Coins 1) := Fintype.ofFinite (Coins 1)
  dsimp only
  rcases cleve_exists_biasing_abort (twoPartyCoinFlipOfMpcProtocol proto backup hneq hagree) with
    ⟨strat, hstrat⟩
  refine ⟨strat, ?_⟩
  rwa [TwoPartyCoinFlip.honestBias_eq, honestProb_twoPartyCoinFlipOfMpcProtocol,
    abortProb_twoPartyCoinFlipOfMpcProtocol] at hstrat

end Cslib.Crypto.Protocols.MPC.CleveLowerBound
