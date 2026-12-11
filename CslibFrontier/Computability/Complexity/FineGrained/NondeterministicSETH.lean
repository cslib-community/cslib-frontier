/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.PrepareReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run.FirstStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nondeterministic extensions of ETH/SETH (`NETH`, `NSETH`) and fine-grained oracle simulation

This module formalizes the parameterized nondeterministic/co-nondeterministic time classes,
the hypotheses `NETH` and `NSETH` of Carmosino, Gao, Impagliazzo, Mihajlin, Paturi, and Schneider
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], and **unconditional** linear-time native
`MultiTapeTM` simulations of adaptive deterministic and zero-error (Las Vegas) fine-grained
oracle Turing reductions to targets in `NTIME ∩ coNTIME`:

1. **Parameterized nondeterministic and co-nondeterministic time:**
   `Cslib.Complexity.NondetDecidableInTimeO`, `CoNondetDecidableInTimeO`,
   `NondetDecidableInExpTime`, `CoNondetDecidableInExpTime`, and `CoNondetDecidableInSubexpTime`,
   stated on native multi-tape verifier machines (`Turing.MultiTapeTM.ComputableInO`) and bridged
   to `Cslib.Complexity.NTIME`, `DecidableInTimeO`, and `SolvesWithErrorInTimeO`.
2. **Hypotheses and deterministic implications:** `NETH` and `NSETH`, with `ETH_of_NETH` and
   `SETH_of_NSETH`.
3. **Unconditional linear-time oracle-trace simulation (main headlines):**
   for any finite oracle machine `M : Turing.MultiTapePTM k Bool State Unit` deciding `A`
   deterministically or with zero-error randomness relative to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)`
   within step budget and aggregate query verification cost `∑_j T_B(y_j)` bounded by
   `O(2 ^ (δ * μA a) * poly(|encA a|))`, a dedicated linear-time native `MultiTapeTM` trace
   controller paired with `ComputableInTimeAndSpace.streamFold_sum` constructively places
   `A` (and `Aᶜ`) in `NondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`) with zero
   polynomial blowup in `T_M` or `∑ T_B`.

**Refutation status.** On `main`, `Cslib.Complexity.CountingNativeEndpoint.not_ETH` and
`Cslib.Complexity.CountingNativeEndpoint.not_SETH` refute `ETH` and `SETH`; combined with
`Cslib.Complexity.ETH_of_NETH` and `Cslib.Complexity.SETH_of_NSETH`, both `NETH` and `NSETH` are
refuted outright. Consequently, the contrapositive corollaries
`Cslib.Complexity.not_NSETH_of_fineGrainedOracleReduction_to_NTIME_inter_coNTIME` and
`Cslib.Complexity.not_NSETH_of_zeroErrorFineGrainedOracleReduction_to_NTIME_inter_coNTIME` hold
unconditionally regardless of their reduction hypotheses. The substantive, unconditional headlines
of this module are the constructive simulation transfer theorems
`Cslib.Complexity.nondetDecidableInExpTime_of_fineGrainedOracleReduction`,
`Cslib.Complexity.coNondetDecidableInExpTime_of_fineGrainedOracleReduction`, and
`Cslib.Complexity.coNondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction`.

**Oracle replay semantics.** `Cslib.Complexity.FineGrainedOracleReduction` is stated directly
through the canonical coin-fixed replay API in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean`
(`Turing.MultiTapePTM.oracleReplies`, `replayConfig`, `replayPrefix`, `replayOutput`,
`pendingQuery`, `pendingRequest`, the same API used in
`CslibFrontier/Computability/Complexity/Classes/Oracle/Lowness.lean` for
`PWithOracle_subset_NP_inter_coNP`). Because
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean` hardcodes
`false` coins at every step, `Cslib.Complexity.ZeroErrorFineGrainedOracleReduction` uses canonical
`Turing.MultiTapePTM.runConfigFromCoins`
(`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/CoinTape.lean`) for halting
and output together with `Cslib.Complexity.oracleQueryLog` to record the coin-indexed
`(query, answer)` log, bridged to
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean` on
all-`false` coins by `Cslib.Complexity.oracleQueryLog_replicate_false`. Internally, the verifier
cannot reuse `replayConfig_pt` from
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean` because
polynomial replay overhead would destroy the exponential rate `δ`; it instead uses a linear-time
`MultiTapeTM` trace controller.
For the zero-error case (which is part of [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]),
`ZeroErrorFineGrainedOracleReduction.exists_good_coins` requires a single halting coin sequence
within the step and aggregate query budgets rather than an expected-time bound.

## Main definitions

* `Cslib.Complexity.NondetDecidableInTimeO`, `Cslib.Complexity.CoNondetDecidableInTimeO`,
  `Cslib.Complexity.NondetDecidableInExpTime`, `Cslib.Complexity.CoNondetDecidableInExpTime`,
  `Cslib.Complexity.CoNondetDecidableInSubexpTime`: native verifier-based parameterized
  nondeterministic and co-nondeterministic time.
* `Cslib.Complexity.NETH`, `Cslib.Complexity.NSETH`: nondeterministic exponential time hypotheses
  (both refuted on `main` via `CountingNativeEndpoint.not_ETH` / `not_SETH`).
* `Cslib.Complexity.oracleQueryLogFrom`, `Cslib.Complexity.oracleQueryLog`: coin-indexed
  `(query, answer)` log of a saved-coin `MultiTapePTM` execution, bridged to
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean`.
* `Cslib.Complexity.FineGrainedOracleReduction`,
  `Cslib.Complexity.ZeroErrorFineGrainedOracleReduction`: adaptive deterministic (via
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean`) and
  zero-error (via `runConfigFromCoins` and `oracleQueryLog`) fine-grained Turing reductions on
  canonical `Turing.MultiTapePTM`.

## Main results

* `Cslib.Complexity.nondetDecidableInExpTime_of_fineGrainedOracleReduction`,
  `Cslib.Complexity.coNondetDecidableInExpTime_of_fineGrainedOracleReduction`,
  `Cslib.Complexity.coNondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction`:
  unconditional constructive native `MultiTapeTM` `NTIME` / `coNTIME` simulation of adaptive
  deterministic and zero-error fine-grained Turing reductions.
* `Cslib.Complexity.oracleQueryLog_replicate_false`: exact agreement of coin-indexed
  `oracleQueryLog` on all-`false` coins with `Turing.MultiTapePTM.oracleReplies` and
  `replayPrefix`.
* `Cslib.Complexity.NondetDecidableInTimeO.mem_NTIME`,
  `Cslib.Complexity.DecidableInExpTime.coNondetDecidableInExpTime`,
  `Cslib.Complexity.SolvesWithErrorInTimeO.nondetDecidableInTimeO`,
  `Cslib.Complexity.SolvesWithErrorInTimeO.coNondetDecidableInTimeO`: parameterized class bridges.
* `Cslib.Complexity.ETH_of_NETH`, `Cslib.Complexity.SETH_of_NSETH`: hypothesis implications.
* Secondary contrapositive corollaries (vacuous on `main` because `NSETH` is refuted):
  `Cslib.Complexity.not_NSETH_of_fineGrainedOracleReduction_to_NTIME_inter_coNTIME`,
  `Cslib.Complexity.not_NSETH_of_zeroErrorFineGrainedOracleReduction_to_NTIME_inter_coNTIME`.

## References

* [M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, S. Schneider,
  *Nondeterministic Extensions of the Strong Exponential Time Hypothesis and Consequences for
  Non-reducibility*][CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], ITCS 2016, pp. 261–270.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  PromiseProblem

/-! ### Part 1: Parameterized nondeterministic and co-nondeterministic time -/

section ParameterizedClasses

variable {α : Type} {enc : α ↪ List Bool} {A : Set α} {T T' : α → ℝ}

/-- `A` is nondeterministically decidable within time `O(T a)` on native `MultiTapeTM` verifiers:
a unary witness-length map `ℓ` and a deterministic verifier `V` run jointly within `O(T a)` on
witnesses of length `ℓ a`, and `a ∈ A` iff some length-`ℓ a` witness is accepted. -/
@[expose] def NondetDecidableInTimeO (A : Set α) (enc : α ↪ List Bool) (T : α → ℝ) : Prop :=
  ∃ (ℓ : α → ℕ) (V : α × List Bool → Bool) (Tℓ Sℓ : α → ℕ) (Tv Sv : α × List Bool → ℕ) (c : ℕ),
    ComputableInO ℓ enc encUnary Tℓ Sℓ ∧
    ComputableInO V (encProd enc encBits) encBool Tv Sv ∧
    (∀ a w, w.length = ℓ a → ((enc a).length + Tℓ a + Tv (a, w) : ℝ) ≤ c * T a + c) ∧
    (∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = ℓ a ∧ V (a, w) = true)

/-- Co-nondeterministic parameterized time `coNTIME(O(T a))`: `Aᶜ` is nondeterministically
decidable in time `O(T a)`. -/
@[expose] def CoNondetDecidableInTimeO (A : Set α) (enc : α ↪ List Bool) (T : α → ℝ) : Prop :=
  NondetDecidableInTimeO Aᶜ enc T

/-- Nondeterministic exponential time `NTIME(2 ^ (δ * μ a) * poly(|enc a|))`. -/
@[expose] def NondetDecidableInExpTime (A : Set α) (enc : α ↪ List Bool)
    (μ : α → ℕ) (δ : ℝ) : Prop :=
  ∃ e : ℕ, NondetDecidableInTimeO A enc fun a => 2 ^ (δ * μ a) * ((enc a).length + 1) ^ e

/-- Co-nondeterministic exponential time `coNTIME(2 ^ (δ * μ a) * poly(|enc a|))`. -/
@[expose] def CoNondetDecidableInExpTime (A : Set α) (enc : α ↪ List Bool)
    (μ : α → ℕ) (δ : ℝ) : Prop :=
  NondetDecidableInExpTime Aᶜ enc μ δ

/-- Co-nondeterministic subexponential time in `μ`. -/
@[expose] def CoNondetDecidableInSubexpTime (A : Set α) (enc : α ↪ List Bool) (μ : α → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → CoNondetDecidableInExpTime A enc μ δ

/-- Weakening the time bound in `NondetDecidableInTimeO` up to constants. -/
theorem NondetDecidableInTimeO.mono (h : NondetDecidableInTimeO A enc T) (c : ℕ)
    (hT : ∀ a, T a ≤ c * T' a + c) (hT' : ∀ a, 0 ≤ T' a) :
    NondetDecidableInTimeO A enc T' := by
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c₀, hℓ, hV, ht, hA⟩ := h
  refine ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c₀ * c + c₀, hℓ, hV, fun a w hw => (ht a w hw).trans ?_, hA⟩
  have h1 := mul_le_mul_of_nonneg_left (hT a) (Nat.cast_nonneg c₀)
  have h2 := mul_nonneg (Nat.cast_nonneg c₀) (hT' a)
  push_cast
  nlinarith

/-- Larger exponential rates allow more nondeterministically decidable problems. -/
theorem NondetDecidableInExpTime.mono {μ : α → ℕ} {δ δ' : ℝ}
    (h : NondetDecidableInExpTime A enc μ δ) (hδ : δ ≤ δ') :
    NondetDecidableInExpTime A enc μ δ' := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, h.mono 1 (fun a => (two_rpow_mul_pow_le_two_rpow_mul_pow
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)) le_rfl).trans (by simp))
    fun _ => by positivity⟩

/-- Rescaling the parameter linearly rescales the nondeterministic exponential rate. -/
theorem NondetDecidableInExpTime.mono_measure {μ μ' : α → ℕ} {c : ℕ}
    (hμ : ∀ a, μ a ≤ c * μ' a + c) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : NondetDecidableInExpTime A enc μ δ) :
    NondetDecidableInExpTime A enc μ' (c * δ) :=
  let ⟨e, h⟩ := h
  ⟨e, h.mono _ (fun a => two_rpow_mul_pow_le_natCeil_mul_add hδ (hμ a)) fun _ => by positivity⟩

/-- Larger exponential rates allow more co-nondeterministically decidable problems. -/
theorem CoNondetDecidableInExpTime.mono {μ : α → ℕ} {δ δ' : ℝ}
    (h : CoNondetDecidableInExpTime A enc μ δ) (hδ : δ ≤ δ') :
    CoNondetDecidableInExpTime A enc μ δ' :=
  NondetDecidableInExpTime.mono h hδ

/-- **Bridge to canonical `NTIME`**: a length-based `NondetDecidableInTimeO` verifier yields
membership in `Cslib.Complexity.NTIME enc t` via `setOf_exists_mem_NTIME`. -/
theorem NondetDecidableInTimeO.mem_NTIME {t : ℕ → ℕ}
    (h : NondetDecidableInTimeO A enc fun a => (t (enc a).length : ℝ)) :
    A ∈ NTIME enc t := by
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, hA⟩ := h
  have heq : A = {a | ∃ w : List Bool, w.length = ℓ a ∧ V (a, w) = true} := Set.ext hA
  rw [heq]
  exact setOf_exists_mem_NTIME hℓ hV (C := c) fun a w hw => by
    have h1 := ht a w hw
    dsimp only at h1
    exact_mod_cast h1

/-- Every deterministic decider within `O(T a)` (when `|enc a| ≤ T a`) is nondeterministic with
an empty witness `ℓ _ = 0`. -/
theorem DecidableInTimeO.nondetDecidableInTimeO (h : DecidableInTimeO A enc T)
    (hL : ∀ a, ((enc a).length : ℝ) ≤ T a) :
    NondetDecidableInTimeO A enc T := by
  obtain ⟨g, t, c, hg, hA, ht⟩ := h.exists_computableInO
  have hT_nn : ∀ a, 0 ≤ T a := fun a => (Nat.cast_nonneg _).trans (hL a)
  refine ⟨fun _ => 0, fun p => g p.1, _, _, _, _, c + 4, ComputableInO.constZero 0,
    hg.comp (ComputableInO.fst enc encBits), fun a w hw => ?_, fun a => ?_⟩
  · have hwnil : w = [] := List.length_eq_zero_iff.mp hw
    simp only [hwnil, length_encProd, encBits, Function.Embedding.refl_apply, List.length_nil,
      add_zero]
    have h1 := hL a; have h2 := ht a; have h3 := hT_nn a
    push_cast; linarith only [h1, h2, h3]
  · simp only [hA]
    exact ⟨fun hg' => ⟨[], rfl, hg'⟩, fun ⟨_, _, hg'⟩ => hg'⟩

/-- Complementing a deterministic decider preserves `DecidableInTimeO` when `0 ≤ T a`. -/
private theorem DecidableInTimeO.compl (h : DecidableInTimeO A enc T) (hT : ∀ a, 0 ≤ T a) :
    DecidableInTimeO Aᶜ enc T := by
  obtain ⟨g, t, c, hg, hA, ht⟩ := h.exists_computableInO
  refine (DecidableInTimeO.of_computableInO hg.not'
    (fun a => by simp [hA])
    (fun a => le_rfl : ∀ a, ((t a : ℕ) : ℝ) ≤ _)).mono (c + 1) (fun a => ?_) hT
  have h1 := ht a; have h2 := hT a
  push_cast; linarith only [h1, h2]

private theorem enc_length_le_two_rpow_mul_pow {μ : α → ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (e : ℕ) (a : α) :
    ((enc a).length : ℝ) ≤ 2 ^ (δ * μ a) * ((enc a).length + 1) ^ (max e 1) := by
  have h1 := pow_le_two_rpow_mul_pow (L := (enc a).length) (d := 1) (e := max e 1)
    (mul_nonneg hδ (Nat.cast_nonneg (μ a))) (le_max_right e 1)
  rw [pow_one] at h1
  linarith only [h1]

/-- Deterministic exponential time implies nondeterministic exponential time (`δ ≥ 0`). -/
theorem DecidableInExpTime.nondetDecidableInExpTime {μ : α → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : DecidableInExpTime A enc μ δ) :
    NondetDecidableInExpTime A enc μ δ := by
  obtain ⟨e, h⟩ := h
  refine ⟨max e 1, (h.mono 1 (fun a => (two_rpow_mul_pow_le_two_rpow_mul_pow le_rfl
    (le_max_left e 1)).trans (by simp)) fun _ => by positivity).nondetDecidableInTimeO
    (enc_length_le_two_rpow_mul_pow hδ e)⟩

/-- Deterministic exponential time implies co-nondeterministic exponential time (`δ ≥ 0`). -/
theorem DecidableInExpTime.coNondetDecidableInExpTime {μ : α → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : DecidableInExpTime A enc μ δ) :
    CoNondetDecidableInExpTime A enc μ δ := by
  obtain ⟨e, h⟩ := h
  refine ⟨max e 1, ((h.compl fun _ => by positivity).mono 1
    (fun a => (two_rpow_mul_pow_le_two_rpow_mul_pow le_rfl (le_max_left e 1)).trans (by simp))
    fun _ => by positivity).nondetDecidableInTimeO (enc_length_le_two_rpow_mul_pow hδ e)⟩

/-- Every one-sided `RP`-error solver (`noErr = 0`, `yesErr < 1`) yields a nondeterministic
decider in the exact same time bound. -/
theorem SolvesWithErrorInTimeO.nondetDecidableInTimeO {ε : ℝ} {h0 : 0 ≤ ε} {h1 : ε < 1}
    (h : SolvesWithErrorInTimeO (ofSet A) enc (ErrorModel.oneSidedRP ε h0 h1) T) :
    NondetDecidableInTimeO A enc T := by
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, hyes, hno⟩ := h
  refine ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, fun a => ⟨fun ha => ?_, fun ⟨w, hw, hVw⟩ => ?_⟩⟩
  · have hy := hyes a ha
    have hsum : (acceptCount V a (ℓ a) : ℝ) + acceptCount (fun p => !V p) a (ℓ a) =
        (2 : ℝ) ^ ℓ a := by exact_mod_cast acceptCount_add_acceptCount_not V a (ℓ a)
    have hpow : (0 : ℝ) < (2 : ℝ) ^ ℓ a := by positivity
    have hposR : (0 : ℝ) < (acceptCount V a (ℓ a) : ℝ) := by
      dsimp only [ErrorModel.oneSidedRP] at hy; nlinarith
    have hpos : 0 < acceptCount V a (ℓ a) := by exact_mod_cast hposR
    exact acceptCount_pos_iff.mp hpos
  · by_contra hna
    have hn := hno a hna
    dsimp only [ErrorModel.oneSidedRP] at hn
    rw [zero_mul] at hn
    have hzero : acceptCount V a (ℓ a) = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    have hpos : 0 < acceptCount V a (ℓ a) := acceptCount_pos_iff.mpr ⟨w, hw, hVw⟩
    omega

/-- Every one-sided `coRP`-error solver (`yesErr = 0`, `noErr < 1`) yields a co-nondeterministic
decider in the exact same time bound. -/
theorem SolvesWithErrorInTimeO.coNondetDecidableInTimeO {ε : ℝ} {h0 : 0 ≤ ε} {h1 : ε < 1}
    (h : SolvesWithErrorInTimeO (ofSet A) enc (ErrorModel.oneSidedCoRP ε h0 h1) T) :
    CoNondetDecidableInTimeO A enc T := by
  have hc := h.compl
  rw [ErrorModel.symm_oneSidedCoRP] at hc
  have hof : (ofSet A)ᶜ = ofSet Aᶜ := by ext a <;> simp [PromiseProblem.ofSet]
  rw [hof] at hc
  exact hc.nondetDecidableInTimeO

end ParameterizedClasses

/-! ### Part 2: `NETH`, `NSETH`, and deterministic implications -/

/-- **Nondeterministic Exponential Time Hypothesis (`NETH`)**
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]: for some `δ > 0`, `3`-SAT cannot be refuted
in nondeterministic time `2 ^ (δ * n) * poly(L)`.

**Refutation status.** Refuted on `main` by `Cslib.Complexity.CountingNativeEndpoint.not_ETH` via
`Cslib.Complexity.ETH_of_NETH`. -/
@[expose] def NETH : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ¬CoNondetDecidableInExpTime ThreeSAT encCNF CNF.numVars δ

/-- **Nondeterministic Strong Exponential Time Hypothesis (`NSETH`)**
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]: for every `ε > 0`, some width `k` has
`k`-SAT outside `coNTIME(2 ^ ((1 - ε) * n) * poly(L))`.

**Refutation status.** Refuted on `main` by `Cslib.Complexity.CountingNativeEndpoint.not_SETH` via
`Cslib.Complexity.SETH_of_NSETH`. -/
@[expose] def NSETH : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ¬CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε)

/-- `NETH` is the negation of co-nondeterministic subexponential-time `3`-SAT. -/
theorem NETH_iff_not_coNondetDecidableInSubexpTime :
    NETH ↔ ¬CoNondetDecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  simp only [NETH, CoNondetDecidableInSubexpTime, not_forall, exists_prop]

/-- **`NETH → ETH`**: deterministic algorithms are co-nondeterministic algorithms with empty
witness. -/
theorem ETH_of_NETH (h : NETH) : ETH := by
  obtain ⟨δ, hδ, hnot⟩ := h
  intro hsub
  exact hnot ((hsub δ hδ).coNondetDecidableInExpTime hδ.le)

/-- **`NSETH → SETH`**: deterministic algorithms are co-nondeterministic algorithms with empty
witness. -/
theorem SETH_of_NSETH (h : NSETH) : SETH := by
  intro ε hε
  by_cases h1 : ε ≤ 1
  · obtain ⟨k, hk⟩ := h ε hε
    exact ⟨k, fun hdec => hk (hdec.coNondetDecidableInExpTime (by linarith))⟩
  · obtain ⟨k, hk⟩ := h (1 / 2) (by norm_num)
    exact ⟨k, fun hdec => hk ((hdec.mono (by linarith)).coNondetDecidableInExpTime (by norm_num))⟩

/-! ### Part 3: Native linear-time oracle-trace simulation -/

section OracleTrace

/-- Internal step-by-step execution trace and final configuration of a `Unit`-oracle `MultiTapePTM`
on a saved coin list `coins` against one-bit oracle `g`. -/
private def oracleExecTrace {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool) :
    List Bool → Config k Bool State Unit input →
      List (Bool ⊕ (Bool × List Bool × Bool)) × Config k Bool State Unit input
  | [], cfg => ([], cfg)
  | bit :: coins, cfg =>
    match cfg.tapes.state with
    | none => ([], cfg)
    | some state =>
      match machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | .step action sym move =>
        let res := oracleExecTrace machine g coins (cfg.step action sym move)
        (.inl bit :: res.1, res.2)
      | .query () next =>
        let q := (cfg.channels ()).queryBuffer
        let ans := g q
        let res := oracleExecTrace machine g coins (cfg.receive () next [ans])
        (.inr (bit, q, ans) :: res.1, res.2)

/-- The sequence of `(query, answer)` pairs asked during a saved-coin execution of a `Unit`-oracle
`MultiTapePTM` from configuration `cfg` against one-bit oracle `g`.

Unlike `Turing.MultiTapePTM.oracleReplies` in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean` (which
fixes every coin to `false`), this records queries along arbitrary saved coin sequences `coins`
needed for zero-error (Las Vegas) oracle reductions. On all-`false` coins
`List.replicate fuel false`, it agrees with `Turing.MultiTapePTM.oracleReplies`
(`oracleQueryLog_replicate_false`). -/
@[expose] def oracleQueryLogFrom {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool) :
    List Bool → Config k Bool State Unit input → List (List Bool × Bool)
  | [], _ => []
  | bit :: coins, cfg =>
    match cfg.tapes.state with
    | none => []
    | some state =>
      match machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | .step action sym move =>
        oracleQueryLogFrom machine g coins (cfg.step action sym move)
      | .query () next =>
        let q := (cfg.channels ()).queryBuffer
        let ans := g q
        (q, ans) :: oracleQueryLogFrom machine g coins (cfg.receive () next [ans])

/-- The sequence of `(query, answer)` pairs asked during a saved-coin execution of a `Unit`-oracle
`MultiTapePTM` from `machine.initialConfig input` against one-bit oracle `g`. -/
@[expose] def oracleQueryLog {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins input : List Bool) : List (List Bool × Bool) :=
  oracleQueryLogFrom machine g coins (machine.initialConfig input)

private theorem oracleExecTrace_filterMap_eq_oracleQueryLogFrom {k : ℕ} {State : Type}
    {input : List Bool} (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins : List Bool) (cfg : Config k Bool State Unit input) :
    ((oracleExecTrace machine g coins cfg).1.filterMap fun
      | .inl _ => none
      | .inr (_, q, ans) => some (q, ans)) = oracleQueryLogFrom machine g coins cfg := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit coins ih =>
    simp only [oracleExecTrace, oracleQueryLogFrom]
    cases hs : cfg.tapes.state with
    | none => rfl
    | some state =>
      cases ht : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action sym move =>
        simp only [ht, List.filterMap_cons]
        exact ih (cfg.step action sym move)
      | query op next =>
        cases op
        simp only [ht, List.filterMap_cons]
        congr 1
        exact ih (cfg.receive () next [g (cfg.channels ()).queryBuffer])

/-- `oracleExecTrace` matches `MultiTapePTM.runConfigFromCoins` interpreted against `g`. -/
private theorem oracleExecTrace_snd_eq_interpret_runConfigFromCoins {k : ℕ} {State : Type}
    {input : List Bool} (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins : List Bool) (cfg : Config k Bool State Unit input) :
    (oracleExecTrace machine g coins cfg).2 =
      OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [g q.2])
        (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w)) coins cfg) := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit coins ih =>
    simp only [oracleExecTrace, MultiTapePTM.runConfigFromCoins_cons, OracleComp.interpret_bind,
      MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom]
    cases hs : cfg.tapes.state with
    | none =>
      simp only [OracleComp.interpret_pure, pure_bind]
      have hconst : ∀ cs : List Bool,
          OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [g q.2])
            (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w)) cs cfg) = cfg := by
        intro cs
        induction cs with
        | nil => rfl
        | cons b cs ihc =>
          simp only [MultiTapePTM.runConfigFromCoins_cons,
            MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs, pure_bind]
          exact ihc
      exact (hconst coins).symm
    | some state =>
      simp only [map_pure, pure_bind]
      cases ht : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action sym move =>
        simp only [OracleComp.interpret_pure, pure_bind]
        exact ih (cfg.step action sym move)
      | query op next =>
        cases op
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.interpret_pure]
        exact ih (cfg.receive () next [g (cfg.channels ()).queryBuffer])

private theorem answerStep_iterate_eq_oracleExecTrace_replicate_false
    {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (finite : FiniteConfig k Bool State Unit)
    (cfg : Config k Bool State Unit finite.tapes.input) (h : finite.Represents cfg) :
    ((machine.answerStep (fun q => [g q.2]))^[fuel] finite).tapes.state =
      (oracleExecTrace machine g (List.replicate fuel false) cfg).2.tapes.state ∧
    ((machine.answerStep (fun q => [g q.2]))^[fuel] finite).tapes.output =
      (oracleExecTrace machine g (List.replicate fuel false) cfg).2.tapes.output ∧
    oracleQueryLogFrom machine g (List.replicate fuel false) cfg =
      (List.range fuel).filterMap fun i =>
        let cur := (machine.answerStep (fun q => [g q.2]))^[i] finite
        if (machine.pendingQuery cur).isSome then
          some (machine.pendingRequest cur, g (machine.pendingRequest cur))
        else none := by
  induction fuel generalizing finite cfg with
  | zero => exact ⟨h.tapes.state, h.tapes.output, rfl⟩
  | succ fuel ih =>
    simp only [List.replicate_succ, oracleExecTrace, oracleQueryLogFrom,
      List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    cases hs : cfg.tapes.state with
    | none =>
      have hfs : finite.tapes.state = none := h.tapes.state.trans hs
      have hstep : machine.answerStep (fun q => [g q.2]) finite = finite := by
        simp [MultiTapePTM.answerStep, hfs]
      have hpq : machine.pendingQuery finite = none := by
        simp [MultiTapePTM.pendingQuery, hfs]
      have hiter : ∀ m, (machine.answerStep (fun q => [g q.2]))^[m] finite = finite := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, hstep, ihm]
      refine ⟨by rw [hiter]; exact h.tapes.state, by rw [hiter]; exact h.tapes.output, ?_⟩
      simp only [Function.iterate_zero_apply, hpq, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      symm
      refine List.filterMap_eq_nil_iff.mpr fun i _ => ?_
      simp [hiter, hpq]
    | some state =>
      have hfs : finite.tapes.state = some state := h.tapes.state.trans hs
      have hin : finite.tapes.inputSymbol = cfg.tapes.inputSymbol := h.tapes.inputSymbol
      have hwk : finite.tapes.workTapeSymbols = cfg.tapes.workTapeSymbols :=
        h.tapes.workTapeSymbols
      have hans : finite.answerSymbols = cfg.answerSymbols := h.answerSymbols
      cases ht : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols false with
      | step action sym move =>
        simp only [ht]
        have hstep : machine.answerStep (fun q => [g q.2]) finite =
            finite.step action sym move := by
          simp [MultiTapePTM.answerStep, hfs, hin, hwk, hans, ht]
        have hpq : machine.pendingQuery finite = none := by
          simp [MultiTapePTM.pendingQuery, hfs, hin, hwk, hans, ht]
        obtain ⟨hst', hout', hlog'⟩ := ih (finite.step action sym move) (cfg.step action sym move)
          (h.step action sym move)
        refine ⟨by rw [Function.iterate_succ_apply, hstep]; exact hst',
          by rw [Function.iterate_succ_apply, hstep]; exact hout', ?_⟩
        simp only [Function.iterate_zero_apply, hpq, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte]
        refine Eq.trans hlog' (List.filterMap_congr rfl fun i _ => ?_)
        simp only [Function.comp_apply, Function.iterate_succ_apply, hstep]
      | query op next =>
        cases op
        simp only [ht]
        have hq : (finite.channels ()).1 = (cfg.channels ()).queryBuffer := h.queries ()
        have hstep : machine.answerStep (fun q => [g q.2]) finite =
            finite.receive () next [g (cfg.channels ()).queryBuffer] := by
          simp [MultiTapePTM.answerStep, hfs, hin, hwk, hans, ht, hq]
        have hpq : machine.pendingQuery finite = some ((), next) := by
          simp [MultiTapePTM.pendingQuery, hfs, hin, hwk, hans, ht]
        have hpr : machine.pendingRequest finite = (cfg.channels ()).queryBuffer := by
          simp [MultiTapePTM.pendingRequest, hpq, hq]
        obtain ⟨hst', hout', hlog'⟩ := ih
          (finite.receive () next [g (cfg.channels ()).queryBuffer])
          (cfg.receive () next [g (cfg.channels ()).queryBuffer])
          (h.receive () next [g (cfg.channels ()).queryBuffer])
        refine ⟨by rw [Function.iterate_succ_apply, hstep]; exact hst',
          by rw [Function.iterate_succ_apply, hstep]; exact hout', ?_⟩
        simp only [Function.iterate_zero_apply, hpq, Option.isSome_some, ↓reduceIte, hpr]
        congr 1
        refine Eq.trans hlog' (List.filterMap_congr rfl fun i _ => ?_)
        simp only [Function.comp_apply, Function.iterate_succ_apply, hstep]

private theorem replayConfig_oracleReplies_eq_oracleExecTrace_replicate_false
    {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (input : List Bool) :
    (machine.replayConfig input (machine.oracleReplies g fuel input)).tapes.state =
      (oracleExecTrace machine g (List.replicate fuel false)
        (machine.initialConfig input)).2.tapes.state ∧
    machine.replayOutput input (machine.oracleReplies g fuel input) =
      (oracleExecTrace machine g (List.replicate fuel false)
        (machine.initialConfig input)).2.tapes.output := by
  have h := answerStep_iterate_eq_oracleExecTrace_replicate_false machine g fuel
    (FiniteConfig.init machine.initial input) (machine.initialConfig input)
    (FiniteConfig.represents_init machine.initial input)
  rw [MultiTapePTM.replayOutput, machine.replayConfig_oracleReplies]
  exact ⟨h.1, h.2.1⟩

/-- **Bridge to canonical deterministic oracle replay:**
on an all-`false` coin sequence of length `fuel`, `oracleQueryLog` records the exact
`(pendingRequest, reply)` pairs observed at query steps along `Turing.MultiTapePTM.oracleReplies`
and `Turing.MultiTapePTM.replayPrefix`. -/
theorem oracleQueryLog_replicate_false {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (input : List Bool) :
    oracleQueryLog machine g (List.replicate fuel false) input =
      let answers := machine.oracleReplies g fuel input
      (List.range fuel).filterMap fun i =>
        let cfg := machine.replayPrefix input answers i
        if (machine.pendingQuery cfg).isSome then
          some (machine.pendingRequest cfg, answers.getD i false)
        else none := by
  have h := (answerStep_iterate_eq_oracleExecTrace_replicate_false machine g fuel
    (FiniteConfig.init machine.initial input) (machine.initialConfig input)
    (FiniteConfig.represents_init machine.initial input)).2.2
  refine Eq.trans h (List.filterMap_congr rfl fun i hi => ?_)
  have hi_lt : i < fuel := List.mem_range.mp hi
  have hpre : machine.replayPrefix input (machine.oracleReplies g fuel input) i =
      (machine.answerStep (fun q => [g q.2]))^[i] (FiniteConfig.init machine.initial input) := by
    rw [machine.replayPrefix_oracleReplies, Nat.min_eq_left hi_lt.le]
  have hget := machine.getD_oracleReplies g fuel input i hi_lt
  dsimp only at hget ⊢
  rw [hpre] at hget ⊢
  split_ifs with hq
  · simp only [hq, ↓reduceIte] at hget
    rw [hget]
  · rfl

private theorem length_oracleExecTrace_le {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins : List Bool) (cfg : Config k Bool State Unit input) :
    (oracleExecTrace machine g coins cfg).1.length ≤ coins.length := by
  induction coins generalizing cfg with
  | nil => simp [oracleExecTrace]
  | cons bit coins ih =>
    simp only [oracleExecTrace]
    cases hs : cfg.tapes.state with
    | none => simp
    | some state =>
      cases ht : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action sym move =>
        simp only [ht, List.length_cons]
        exact Nat.succ_le_succ (ih (cfg.step action sym move))
      | query op next =>
        cases op
        simp only [ht, List.length_cons]
        exact Nat.succ_le_succ (ih (cfg.receive () next [g (cfg.channels ()).queryBuffer]))

private theorem sum_queryLength_oracleExecTrace_le {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins : List Bool) (cfg : Config k Bool State Unit input) :
    ((oracleExecTrace machine g coins cfg).1.map fun
      | .inl _ => 0
      | .inr (_, q, _) => q.length).sum ≤ (cfg.channels ()).queryBuffer.length + coins.length := by
  induction coins generalizing cfg with
  | nil => simp [oracleExecTrace]
  | cons bit coins ih =>
    simp only [oracleExecTrace]
    cases hs : cfg.tapes.state with
    | none => simp
    | some state =>
      cases ht : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action sym move =>
        simp only [ht, List.map_cons, List.sum_cons, zero_add, List.length_cons]
        have h := ih (cfg.step action sym move)
        have hbuf : ((cfg.step action sym move).channels ()).queryBuffer.length ≤
            (cfg.channels ()).queryBuffer.length + 1 := by
          simp only [Config.step, List.length_append]
          cases sym () <;> simp
        omega
      | query op next =>
        cases op
        simp only [ht, List.map_cons, List.sum_cons, List.length_cons]
        have h := ih (cfg.receive () next [g (cfg.channels ()).queryBuffer])
        have hq0 :
            ((cfg.receive () next [g (cfg.channels ()).queryBuffer]).channels ()).queryBuffer.length
              = 0 := by
          simp [Config.receive]
        rw [hq0, zero_add] at h
        omega

/-- Token of an interleaved oracle-execution trace: either a local coin step `.inl coin`, or a
query step `.inr (coin, q, ans, aux)` where `aux` carries the framed certificate and verifier
clocks. -/
private abbrev TraceToken := Bool ⊕ (Bool × List Bool × Bool × List Bool)

private def encTraceToken : TraceToken → List Bool
  | .inl coin => [false, coin]
  | .inr (coin, q, ans, aux) => [true, coin] ++ delimit q ++ [ans] ++ delimit aux

private theorem encTraceToken_ne_nil (t : TraceToken) : encTraceToken t ≠ [] := by
  cases t <;> simp [encTraceToken]

private theorem delimit_append_inj {a₁ a₂ b₁ b₂ : List Bool}
    (h : delimit a₁ ++ b₁ = delimit a₂ ++ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := congrArg undelimit h
  have h2 := congrArg dropDelimited h
  simp only [undelimit_delimit_append, dropDelimited_delimit_append] at h1 h2
  exact ⟨h1, h2⟩

private theorem encTraceToken_append_inj {t₁ t₂ : TraceToken} {r₁ r₂ : List Bool}
    (h : encTraceToken t₁ ++ r₁ = encTraceToken t₂ ++ r₂) : t₁ = t₂ ∧ r₁ = r₂ := by
  rcases t₁ with c₁ | ⟨c₁, q₁, a₁, u₁⟩ <;> rcases t₂ with c₂ | ⟨c₂, q₂, a₂, u₂⟩ <;>
    simp only [encTraceToken, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq] at h
  · exact ⟨congrArg Sum.inl h.2.1, h.2.2⟩
  · exact Bool.noConfusion h.1
  · exact Bool.noConfusion h.1
  · rcases h with ⟨_, rfl, hrest⟩
    obtain ⟨rfl, hrest2⟩ := delimit_append_inj hrest
    simp only [List.cons.injEq] at hrest2
    rcases hrest2 with ⟨rfl, hrest3⟩
    obtain ⟨rfl, rfl⟩ := delimit_append_inj hrest3
    exact ⟨rfl, rfl⟩

private def encTraceTokenEmb : TraceToken ↪ List Bool where
  toFun := encTraceToken
  inj' _ _ h := (encTraceToken_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

private def encTraceList (ts : List TraceToken) : List Bool :=
  ts.flatMap encTraceToken

private theorem encTraceList_injective : Function.Injective encTraceList := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons t₂ l₂ =>
      simp only [encTraceList, List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (encTraceToken_ne_nil t₂)
  | cons t₁ l₁ ih =>
    cases l₂ with
    | nil =>
      simp only [encTraceList, List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (encTraceToken_ne_nil t₁)
    | cons t₂ l₂ =>
      simp only [encTraceList, List.flatMap_cons] at h
      obtain ⟨rfl, hrest⟩ := encTraceToken_append_inj h
      exact congrArg (t₁ :: ·) (ih hrest)

private def encTraceEmb : List TraceToken ↪ List Bool :=
  ⟨encTraceList, encTraceList_injective⟩

/-- Eight-state input reader parsing one `encTraceToken` verbatim from left to right. -/
private def traceTokenReader : InputReader Bool (Fin 8) where
  q₀ := 0
  step q b :=
    match q.val with
    | 0 => if b then (some 2, some true) else (some 1, some false)
    | 1 => (none, some b)
    | 2 => (some 3, some b)
    | 3 => if b then (some 4, some true) else (some 5, some false)
    | 4 => (some 3, some b)
    | 5 => (some 6, some b)
    | 6 => if b then (some 7, some true) else (none, some false)
    | _ => (some 6, some b)

private theorem traceTokenReader_read_frame3 (q rest : List Bool) :
    traceTokenReader.read 3 (delimit q ++ rest) =
      (delimit q ++ (traceTokenReader.read 5 rest).1,
        (delimit q).length + (traceTokenReader.read 5 rest).2) := by
  induction q with
  | nil =>
    rw [delimit_nil]
    simp only [List.cons_append, List.nil_append, List.length_singleton]
    rw [traceTokenReader.read_cons_of_some _ (q' := 5) rfl]
    simp [traceTokenReader, Nat.add_comm]
  | cons b q ih =>
    rw [delimit_cons]
    simp only [List.cons_append, List.length_cons]
    rw [traceTokenReader.read_cons_of_some _ (q' := 4) rfl,
      traceTokenReader.read_cons_of_some _ (q' := 3) rfl, ih]
    simp only [traceTokenReader]
    exact Prod.ext rfl (by omega)

private theorem traceTokenReader_read_frame6 (u rest : List Bool) :
    traceTokenReader.read 6 (delimit u ++ rest) = (delimit u, (delimit u).length) := by
  induction u with
  | nil =>
    rw [delimit_nil]
    simp only [List.cons_append, List.nil_append, List.length_singleton]
    rw [traceTokenReader.read_cons_of_none _ rfl]
    rfl
  | cons b u ih =>
    rw [delimit_cons]
    simp only [List.cons_append, List.length_cons]
    rw [traceTokenReader.read_cons_of_some _ (q' := 7) rfl,
      traceTokenReader.read_cons_of_some _ (q' := 6) rfl, ih]
    simp only [traceTokenReader]
    exact Prod.ext rfl (by omega)

private theorem traceTokenReader_read_encTraceToken (t : TraceToken) (rest : List Bool) :
    traceTokenReader.read traceTokenReader.q₀ (encTraceToken t ++ rest) =
      (encTraceToken t, (encTraceToken t).length) := by
  rcases t with coin | ⟨coin, q, ans, aux⟩
  · simp only [encTraceToken, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil]
    rw [traceTokenReader.read_cons_of_some _ (q' := 1) rfl,
      traceTokenReader.read_cons_of_none _ rfl]
    rfl
  · simp only [encTraceToken, List.cons_append, List.nil_append, List.append_assoc,
      List.length_append, List.length_cons]
    rw [traceTokenReader.read_cons_of_some _ (q' := 2) rfl,
      traceTokenReader.read_cons_of_some _ (q' := 3) rfl,
      traceTokenReader_read_frame3,
      traceTokenReader.read_cons_of_some _ (q' := 6) rfl,
      traceTokenReader_read_frame6]
    simp only [traceTokenReader]
    exact Prod.ext rfl (by omega)

/-- Nine-state transducer deciding whether a raw bit string is a valid concatenation of
`encTraceToken` words (`state = 0` at end of input). -/
private def validTraceTransducer : Transducer Bool (Fin 9) where
  q₀ := 0
  step q b :=
    match q.val with
    | 0 => (if b then 2 else 1, [])
    | 1 => (0, [])
    | 2 => (3, [])
    | 3 => (if b then 4 else 5, [])
    | 4 => (3, [])
    | 5 => (6, [])
    | 6 => (if b then 7 else 0, [])
    | 7 => (6, [])
    | _ => (8, [])
  final q := [decide (q.val = 0)]
  length_step_le q b := by fin_cases q <;> cases b <;> decide
  length_final_le q := by fin_cases q <;> decide

private def validTraceStep (q : Fin 9) (w : List Bool) : Fin 9 :=
  w.foldl (fun s b => (validTraceTransducer.step s b).1) q

private theorem validTraceTransducer_run (q : Fin 9) (w : List Bool) :
    validTraceTransducer.run q w = [decide ((validTraceStep q w).val = 0)] := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    have hemit : (validTraceTransducer.step q b).2 = [] := by
      fin_cases q <;> cases b <;> rfl
    simp only [Transducer.run, hemit, List.nil_append, validTraceStep, List.foldl_cons]
    exact ih _

private def validTraceBool (w : List Bool) : Bool :=
  decide ((validTraceStep 0 w).val = 0)

private theorem validTraceStep_frame3 (u rest : List Bool) :
    validTraceStep 3 (delimit u ++ rest) = validTraceStep 5 rest := by
  induction u with
  | nil => rw [delimit_nil]; rfl
  | cons b u ih =>
    rw [delimit_cons]
    change validTraceStep 3 (delimit u ++ rest) = _
    exact ih

private theorem validTraceStep_frame6 (u rest : List Bool) :
    validTraceStep 6 (delimit u ++ rest) = validTraceStep 0 rest := by
  induction u with
  | nil => rw [delimit_nil]; rfl
  | cons b u ih =>
    rw [delimit_cons]
    change validTraceStep 6 (delimit u ++ rest) = _
    exact ih

private theorem validTraceStep_encTraceToken (t : TraceToken) (rest : List Bool) :
    validTraceStep 0 (encTraceToken t ++ rest) = validTraceStep 0 rest := by
  rcases t with coin | ⟨coin, q, ans, aux⟩
  · rfl
  · simp only [encTraceToken, List.append_assoc, List.cons_append, List.nil_append]
    change validTraceStep 3 (delimit q ++ (ans :: (delimit aux ++ rest))) = _
    rw [validTraceStep_frame3]
    change validTraceStep 6 (delimit aux ++ rest) = _
    exact validTraceStep_frame6 aux rest

private theorem validTraceBool_encTraceList (ts : List TraceToken) :
    validTraceBool (encTraceList ts) = true := by
  unfold validTraceBool
  suffices validTraceStep 0 (encTraceList ts) = 0 by simp [this]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change validTraceStep 0 (encTraceToken t ++ encTraceList ts) = 0
    rw [validTraceStep_encTraceToken, ih]

private theorem exists_encTraceList_of_validTraceStep (w : List Bool) :
    (validTraceStep 0 w = 0 → ∃ ts : List TraceToken, encTraceList ts = w) ∧
    (validTraceStep 1 w = 0 → ∃ c ts, w = c :: encTraceList ts) ∧
    (validTraceStep 2 w = 0 → ∃ c q a u ts,
      w = c :: (delimit q ++ (a :: (delimit u ++ encTraceList ts)))) ∧
    (validTraceStep 3 w = 0 → ∃ q a u ts,
      w = delimit q ++ (a :: (delimit u ++ encTraceList ts))) ∧
    (validTraceStep 4 w = 0 → ∃ b q a u ts,
      w = b :: (delimit q ++ (a :: (delimit u ++ encTraceList ts)))) ∧
    (validTraceStep 5 w = 0 → ∃ a u ts, w = a :: (delimit u ++ encTraceList ts)) ∧
    (validTraceStep 6 w = 0 → ∃ u ts, w = delimit u ++ encTraceList ts) ∧
    (validTraceStep 7 w = 0 → ∃ b u ts, w = b :: (delimit u ++ encTraceList ts)) := by
  induction w with
  | nil =>
    refine ⟨fun _ => ⟨[], rfl⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  | cons x w ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · cases x
      · obtain ⟨c, ts, rfl⟩ := ih1 h
        exact ⟨.inl c :: ts, rfl⟩
      · obtain ⟨c, q, a, u, ts, rfl⟩ := ih2 h
        exact ⟨.inr (c, q, a, u) :: ts, by simp [encTraceList, encTraceToken]⟩
    · obtain ⟨ts, rfl⟩ := ih0 h
      exact ⟨x, ts, rfl⟩
    · obtain ⟨q, a, u, ts, rfl⟩ := ih3 h
      exact ⟨x, q, a, u, ts, rfl⟩
    · cases x
      · obtain ⟨a, u, ts, rfl⟩ := ih5 h
        exact ⟨[], a, u, ts, by rw [delimit_nil]; rfl⟩
      · obtain ⟨b, q, a, u, ts, rfl⟩ := ih4 h
        exact ⟨b :: q, a, u, ts, by rw [delimit_cons]; rfl⟩
    · obtain ⟨q, a, u, ts, rfl⟩ := ih3 h
      exact ⟨x, q, a, u, ts, rfl⟩
    · obtain ⟨u, ts, rfl⟩ := ih6 h
      exact ⟨x, u, ts, rfl⟩
    · cases x
      · obtain ⟨ts, rfl⟩ := ih0 h
        exact ⟨[], ts, by rw [delimit_nil]; rfl⟩
      · obtain ⟨b, u, ts, rfl⟩ := ih7 h
        exact ⟨b :: u, ts, by rw [delimit_cons]; rfl⟩
    · obtain ⟨u, ts, rfl⟩ := ih6 h
      exact ⟨x, u, ts, rfl⟩

private theorem validTraceBool_iff (w : List Bool) :
    validTraceBool w = true ↔ ∃ ts : List TraceToken, encTraceList ts = w := by
  refine ⟨fun h => ?_, fun ⟨ts, hts⟩ => hts ▸ validTraceBool_encTraceList ts⟩
  have h0 : validTraceStep 0 w = 0 := Fin.ext (of_decide_eq_true h)
  exact (exists_encTraceList_of_validTraceStep w).1 h0

private theorem computableInO_validTraceBool :
    ComputableInO validTraceBool encBits encBool
      (fun w => w.length) (fun w => w.length) := by
  have ht := validTraceTransducer.computableInTimeAndSpace (encIn := encBits) (encOut := encBool)
    (f := validTraceBool) fun w => by
      rw [validTraceTransducer_run]; rfl
  exact ComputableInO.of_bounds ht 8 (fun w => by simp; omega) (fun _ => by omega)
    (fun _ => by simp; omega)

/-- Linear-time total decoding of a raw bit string into a `List TraceToken` (`[]` if invalid). -/
private noncomputable def parseTrace (w : List Bool) : List TraceToken :=
  open Classical in if h : ∃ ts, encTraceList ts = w then Classical.choose h else []

private theorem encTraceList_parseTrace (w : List Bool) :
    encTraceList (parseTrace w) = if validTraceBool w then w else [] := by
  classical
  by_cases hv : validTraceBool w = true
  · have hex : ∃ ts, encTraceList ts = w := (validTraceBool_iff w).mp hv
    simp only [parseTrace, hv, hex, ↓reduceDIte, ↓reduceIte]
    exact Classical.choose_spec hex
  · have hnex : ¬ ∃ ts, encTraceList ts = w := fun hex => hv ((validTraceBool_iff w).mpr hex)
    simp only [parseTrace, hv, hnex, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem parseTrace_encTraceList (ts : List TraceToken) :
    parseTrace (encTraceList ts) = ts :=
  encTraceList_injective (by rw [encTraceList_parseTrace, validTraceBool_encTraceList]; rfl)

private theorem computableInO_parseTrace :
    ComputableInO parseTrace encBits encTraceEmb
      (fun w => w.length) (fun w => w.length) := by
  have hclean : ComputableInO (fun w : List Bool => if validTraceBool w then w else [])
      encBits encBits (fun w => w.length + if validTraceBool w then w.length else w.length)
      (fun w => w.length + if validTraceBool w then w.length else w.length) :=
    computableInO_validTraceBool.ite (ComputableInO.id')
      (ComputableInO.const (encMid := encBits) [])
  refine (hclean.mono 4 (fun w => by split_ifs <;> omega)
    (fun w => by split_ifs <;> omega)).of_enc_eq fun w => ?_
  simpa only [encTraceEmb, Function.Embedding.coeFn_mk, encBits_apply] using
    encTraceList_parseTrace w

/-! #### Clocked linear-time execution of any `MultiTapeTM` via `MultiTapePTM.ofDeterministic` -/

private theorem runClosedConfigFromCoins_ofDeterministic {k : ℕ} {State : Type}
    {input : List Bool} (tm : MultiTapeTM k Bool State) (coins : List Bool)
    (cfg : Config k Bool State Empty input) :
    (MultiTapePTM.ofDeterministic tm).runClosedConfigFromCoins coins cfg =
      { cfg with tapes := tm.runFrom cfg.tapes coins.length } := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit coins ih =>
    simp only [MultiTapePTM.runClosedConfigFromCoins, List.foldl_cons, List.length_cons]
    have hstep : ((MultiTapePTM.ofDeterministic tm).withCoin bit).step cfg =
        { cfg with tapes := tm.step cfg.tapes } := by
      simp only [MultiTapePTM.withCoin, MultiTapeMachine.step, MultiTapePTM.ofDeterministic]
      cases hs : cfg.tapes.state with
      | none =>
        rw [MultiTapeTM.step_of_halt hs]
      | some state =>
        rw [MultiTapeTM.step_of_state hs]
        simp [Config.step]
    rw [hstep]
    change (MultiTapePTM.ofDeterministic tm).runClosedConfigFromCoins coins _ = _
    rw [ih]
    simp [MultiTapeTM.runFrom, Function.iterate_succ_apply]

private theorem runClosedCoins_ofDeterministic {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (coins input : List Bool) :
    (MultiTapePTM.ofDeterministic tm).runClosedCoins coins input =
      (tm.runFrom (tm.initCfg input) coins.length).output := by
  simp only [MultiTapePTM.runClosedCoins, runClosedConfigFromCoins_ofDeterministic]
  rfl

private theorem tm_output_prefix_of_le {k : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeTM k Bool State) (cfg : Cfg k Bool State input) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (tm.runFrom cfg t₁).output <+: (tm.runFrom cfg t₂).output := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact List.prefix_rfl
  | succ d ih =>
    refine ih.trans ?_
    rw [← Nat.add_assoc, MultiTapeTM.runFrom_add _ (t₁ + d) 1, MultiTapeTM.runFrom_one]
    set c := tm.runFrom cfg (t₁ + d)
    cases hs : c.state with
    | none =>
      rw [MultiTapeTM.step_of_halt hs]
    | some st =>
      rw [MultiTapeTM.step_of_state hs]
      simp only [Action.apply, List.prefix_append]

private theorem runClosedCoins_ofDeterministic_eq_true_imp {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {input : List Bool} {b : Bool} {t₀ : ℕ}
    (hhalt : (tm.runFrom (tm.initCfg input) t₀).Halted)
    (hout : (tm.runFrom (tm.initCfg input) t₀).output = [b]) (coins : List Bool)
    (hres : (MultiTapePTM.ofDeterministic tm).runClosedCoins coins input = [true]) :
    b = true := by
  rw [runClosedCoins_ofDeterministic] at hres
  rcases le_total coins.length t₀ with hle | hle
  · have hpre := tm_output_prefix_of_le tm (tm.initCfg input) hle
    rw [hres, hout] at hpre
    exact (List.singleton_inj.mp (hpre.eq_of_length (by simp))).symm
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hfix : tm.runFrom (tm.initCfg input) coins.length = tm.runFrom (tm.initCfg input) t₀ := by
      rw [hd, MultiTapeTM.runFrom_add]
      exact Function.iterate_fixed (MultiTapeTM.step_of_halt hhalt) d
    rw [hfix, hout] at hres
    exact List.singleton_inj.mp hres

private theorem runClosedCoins_ofDeterministic_eq_unary_false_imp {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {input : List Bool} {m m' t₀ : ℕ}
    (hhalt : (tm.runFrom (tm.initCfg input) t₀).Halted)
    (hout : (tm.runFrom (tm.initCfg input) t₀).output = List.replicate m true ++ [false])
    (coins : List Bool)
    (hres : (MultiTapePTM.ofDeterministic tm).runClosedCoins coins input =
      List.replicate m' true ++ [false]) :
    m' = m := by
  rw [runClosedCoins_ofDeterministic] at hres
  have hpre_eq : ∀ {a b : ℕ},
      List.replicate a true ++ [false] <+: List.replicate b true ++ [false] → a = b := by
    intro a b hpre
    have hlen : a + 1 ≤ b + 1 := by
      have := hpre.length_le
      simp only [List.length_append, List.length_replicate, List.length_singleton] at this
      exact this
    by_contra hne
    have hlt : a < b := by omega
    have hget := hpre.getElem (i := a) (by simp)
    simp only [List.getElem_append_right (by simp : (List.replicate a true).length ≤ a),
      List.length_replicate, Nat.sub_self, List.getElem_singleton,
      List.getElem_append_left (by simp [hlt] : a < (List.replicate b true).length),
      List.getElem_replicate] at hget
    exact Bool.false_ne_true hget
  rcases le_total coins.length t₀ with hle | hle
  · have hpre := tm_output_prefix_of_le tm (tm.initCfg input) hle
    rw [hres, hout] at hpre
    exact hpre_eq hpre
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hfix : tm.runFrom (tm.initCfg input) coins.length = tm.runFrom (tm.initCfg input) t₀ := by
      rw [hd, MultiTapeTM.runFrom_add]
      exact Function.iterate_fixed (MultiTapeTM.step_of_halt hhalt) d
    rw [hfix, hout] at hres
    exact hpre_eq (hres ▸ List.prefix_rfl)

/-! #### Linear-time trace-certificate checker via `streamFold_sum` -/

/-- Check one `TraceToken`: local steps check `requireFalse → coin = false`; query steps unpack
`aux = frame cert ++ frame ticksL ++ ticksV`, check `cert.length = ℓ_{ans}(q)` via the terminated
clocked unary machine `tmL_{ans}`, and check `V_{ans}(q, cert) = true` via clocked `tmV_{ans}`. -/
private noncomputable def verifyOneToken {kLy kVy kLn kVn : ℕ} {SLy SVy SLn SVn : Type}
    (requireDet : Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn)
    (tok : TraceToken) : Bool :=
  match tok with
  | .inl coin => (!requireDet) || (!coin)
  | .inr (coin, q, ans, aux) =>
    let cert := undelimit aux
    let rest1 := dropDelimited aux
    let ticksL := undelimit rest1
    let ticksV := dropDelimited rest1
    let lenWord := List.replicate cert.length true ++ [false]
    ((!requireDet) || (!coin)) &&
      if ans then
        decide ((MultiTapePTM.ofDeterministic tmLy).runClosedCoins ticksL q = lenWord) &&
        decide ((MultiTapePTM.ofDeterministic tmVy).runClosedCoins ticksV (delimit q ++ cert) =
          [true])
      else
        decide ((MultiTapePTM.ofDeterministic tmLn).runClosedCoins ticksL q = lenWord) &&
        decide ((MultiTapePTM.ofDeterministic tmVn).runClosedCoins ticksV (delimit q ++ cert) =
          [true])

/-- Two-state zip transducer deciding exact equality of two bit strings in linear time. -/
private def eqBitsZip : ZipTransducer Bool where
  q₀ := true
  step q xy := (q && decide (xy.1 = xy.2), [])
  final q := [q]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem eqBitsZip_run (q : Bool) (u v : List Bool) :
    eqBitsZip.run q u v = [q && decide (u = v)] := by
  induction u generalizing q v with
  | nil =>
    cases v with
    | nil => simp [eqBitsZip]
    | cons b v =>
      rw [ZipTransducer.run_nil_cons]
      have h0 : eqBitsZip.step q (none, some b) = (false, []) := by
        cases q <;> simp [eqBitsZip]
      rw [h0, List.nil_append]
      induction v with
      | nil => simp [eqBitsZip]
      | cons c v ihv =>
        rw [ZipTransducer.run_nil_cons]
        have h1 : eqBitsZip.step false (none, some c) = (false, []) := by simp [eqBitsZip]
        rw [h1, List.nil_append]; exact ihv
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      have h0 : eqBitsZip.step q (some a, none) = (false, []) := by
        cases q <;> simp [eqBitsZip]
      rw [h0, List.nil_append, ih false []]
      simp
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      have h0 : eqBitsZip.step q (some a, some b) = (q && decide (a = b), []) := by
        simp [eqBitsZip]
      rw [h0, List.nil_append, ih (q && decide (a = b)) v]
      cases q <;> cases a <;> cases b <;> simp

private theorem computableInDegree_eqBits :
    ComputableInDegree (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool 1 1 :=
  eqBitsZip.computableInDegree fun p => by
    rw [encBool_apply, encBits_apply, encBits_apply]
    change [decide (p.1 = p.2)] = eqBitsZip.run true p.1 p.2
    simpa only [Bool.true_and] using (eqBitsZip_run true p.1 p.2).symm

/-- One-state transducer mapping a bit string `w` to `List.replicate w.length true ++ [false]`. -/
private def unaryTermTransducer : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [true])
  final _ := [false]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem unaryTermTransducer_run (w : List Bool) :
    unaryTermTransducer.run () w = List.replicate w.length true ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [Transducer.run, unaryTermTransducer, List.length_cons, List.replicate_succ,
      List.cons_append, List.nil_append]
    exact congrArg (true :: ·) ih

private theorem computableInDegree_unaryTerm :
    ComputableInDegree (fun w : List Bool => List.replicate w.length true ++ [false])
      encBits encBits 1 1 := by
  have hts := unaryTermTransducer.computableInTimeAndSpace (encIn := encBits) (encOut := encBits)
    (f := fun w => List.replicate w.length true ++ [false]) fun w => by
      rw [encBits_apply, encBits_apply]
      change _ = unaryTermTransducer.run () w
      exact (unaryTermTransducer_run w).symm
  exact ComputableInDegree.of_bounds
    ⟨8, fun w => by simp only [encBits_apply, pow_one]; omega⟩
    ⟨4, fun w => by simp only [encBits_apply, pow_one]; omega⟩ hts

private theorem computableInO_verifyOneToken {kLy kVy kLn kVn : ℕ} {SLy SVy SLn SVn : Type}
    [Finite SLy] [Finite SVy] [Finite SLn] [Finite SVn]
    (requireDet : Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn) :
    ComputableInO (verifyOneToken requireDet tmLy tmVy tmLn tmVn) encTraceTokenEmb encBool
      (fun t => (encTraceToken t).length) (fun t => (encTraceToken t).length) := by
  have hraw : ComputableInDegree (fun t : TraceToken => encTraceToken t)
      encTraceTokenEmb encBits 1 1 := .of_eq fun _ => rfl
  have hisQ : ComputableInDegree (fun t : TraceToken => (encTraceToken t).headD false)
      encTraceTokenEmb encBool 1 1 :=
    ((ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).comp hraw).mono
      (d' := 1) (e' := 1)
  have ht1 : ComputableInDegree (fun t : TraceToken => (encTraceToken t).tail)
      encTraceTokenEmb encBits 1 1 :=
    ((ComputableInDegree.tail (enc₁ := encBool) (enc := encBits)).comp hraw).mono
      (d' := 1) (e' := 1)
  have hcoin : ComputableInDegree (fun t : TraceToken => (encTraceToken t).tail.headD false)
      encTraceTokenEmb encBool 1 1 :=
    ((ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).comp ht1).mono
      (d' := 1) (e' := 1)
  have ht2 : ComputableInDegree (fun t : TraceToken => (encTraceToken t).tail.tail)
      encTraceTokenEmb encBits 1 1 :=
    ((ComputableInDegree.tail (enc₁ := encBool) (enc := encBits)).comp ht1).mono (d' := 1) (e' := 1)
  have hq : ComputableInDegree (fun t : TraceToken => undelimit (encTraceToken t).tail.tail)
      encTraceTokenEmb encBits 1 1 :=
    (Internal.DecoderWords.undelimit_degree.comp ht2).mono (d' := 1) (e' := 1)
  have hdfq : ComputableInDegree (fun t : TraceToken => dropDelimited (encTraceToken t).tail.tail)
      encTraceTokenEmb encBits 1 1 :=
    (Internal.DecoderWords.dropDelimited_degree.comp ht2).mono (d' := 1) (e' := 1)
  have hans : ComputableInDegree
      (fun t : TraceToken => (dropDelimited (encTraceToken t).tail.tail).headD false)
      encTraceTokenEmb encBool 1 1 :=
    ((ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).comp hdfq).mono
      (d' := 1) (e' := 1)
  have hauxF : ComputableInDegree
      (fun t : TraceToken => (dropDelimited (encTraceToken t).tail.tail).tail)
      encTraceTokenEmb encBits 1 1 :=
    ((ComputableInDegree.tail (enc₁ := encBool) (enc := encBits)).comp hdfq).mono
      (d' := 1) (e' := 1)
  have haux : ComputableInDegree
      (fun t : TraceToken => undelimit (dropDelimited (encTraceToken t).tail.tail).tail)
      encTraceTokenEmb encBits 1 1 :=
    (Internal.DecoderWords.undelimit_degree.comp hauxF).mono (d' := 1) (e' := 1)
  have hcert : ComputableInDegree
      (fun t : TraceToken => undelimit (undelimit (dropDelimited (encTraceToken t).tail.tail).tail))
      encTraceTokenEmb encBits 1 1 :=
    (Internal.DecoderWords.undelimit_degree.comp haux).mono (d' := 1) (e' := 1)
  have hr1 : ComputableInDegree
      (fun t : TraceToken =>
        dropDelimited (undelimit (dropDelimited (encTraceToken t).tail.tail).tail))
      encTraceTokenEmb encBits 1 1 :=
    (Internal.DecoderWords.dropDelimited_degree.comp haux).mono (d' := 1) (e' := 1)
  have hticksL : ComputableInDegree
      (fun t : TraceToken =>
        undelimit (dropDelimited (undelimit (dropDelimited (encTraceToken t).tail.tail).tail)))
      encTraceTokenEmb encBits 1 1 :=
    (Internal.DecoderWords.undelimit_degree.comp hr1).mono (d' := 1) (e' := 1)
  have hticksV : ComputableInDegree
      (fun t : TraceToken =>
        dropDelimited (dropDelimited (undelimit (dropDelimited (encTraceToken t).tail.tail).tail)))
      encTraceTokenEmb encBits 1 1 :=
    (Internal.DecoderWords.dropDelimited_degree.comp hr1).mono (d' := 1) (e' := 1)
  have hlenW : ComputableInDegree
      (fun t : TraceToken =>
        List.replicate
          (undelimit (undelimit (dropDelimited (encTraceToken t).tail.tail).tail)).length true ++
          [false])
      encTraceTokenEmb encBits 1 1 :=
    (computableInDegree_unaryTerm.comp hcert).mono (d' := 1) (e' := 1)
  have hpairQC : ComputableInDegree
      (fun t : TraceToken =>
        delimit (undelimit (encTraceToken t).tail.tail) ++
          undelimit (undelimit (dropDelimited (encTraceToken t).tail.tail).tail))
      encTraceTokenEmb encBits 1 1 :=
    ((hq.prod hcert).of_enc_eq fun _ => rfl).mono (d' := 1) (e' := 1)
  have hrun {k' : ℕ} {S' : Type} [Finite S'] (tm : MultiTapeTM k' Bool S')
      {fC fI : TraceToken → List Bool}
      (hfC : ComputableInDegree fC encTraceTokenEmb encBits 1 1)
      (hfI : ComputableInDegree fI encTraceTokenEmb encBits 1 1) :
      ComputableInDegree
        (fun t => (MultiTapePTM.ofDeterministic tm).runClosedCoins (fC t) (fI t))
        encTraceTokenEmb encBits 1 1 :=
    ((MultiTapePTM.computableInDegree_runClosedCoins (MultiTapePTM.ofDeterministic tm)).comp
      (hfC.prod hfI)).mono (d' := 1) (e' := 1)
  have heq_deg {f₁ f₂ : TraceToken → List Bool}
      (h₁ : ComputableInDegree f₁ encTraceTokenEmb encBits 1 1)
      (h₂ : ComputableInDegree f₂ encTraceTokenEmb encBits 1 1) :
      ComputableInDegree (fun t => decide (f₁ t = f₂ t)) encTraceTokenEmb encBool 1 1 :=
    (computableInDegree_eqBits.comp (h₁.prod h₂)).mono (d' := 1) (e' := 1)
  have hboolAnd {f₁ f₂ : TraceToken → Bool}
      (h₁ : ComputableInDegree f₁ encTraceTokenEmb encBool 1 1)
      (h₂ : ComputableInDegree f₂ encTraceTokenEmb encBool 1 1) :
      ComputableInDegree (fun t => f₁ t && f₂ t) encTraceTokenEmb encBool 1 1 :=
    ((ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
      fun p : Bool × Bool => p.1 && p.2).comp (h₁.prod h₂)).mono (d' := 1) (e' := 1)
  have hboolIte {fc f₁ f₂ : TraceToken → Bool}
      (hc : ComputableInDegree fc encTraceTokenEmb encBool 1 1)
      (h₁ : ComputableInDegree f₁ encTraceTokenEmb encBool 1 1)
      (h₂ : ComputableInDegree f₂ encTraceTokenEmb encBool 1 1) :
      ComputableInDegree (fun t => if fc t then f₁ t else f₂ t) encTraceTokenEmb encBool 1 1 :=
    ((ComputableInDegree.of_finite (encIn := encProd encBool (encProd encBool encBool))
      (encMid := encBool) fun p : Bool × Bool × Bool => if p.1 then p.2.1 else p.2.2).comp
      (hc.prod (h₁.prod h₂))).mono (d' := 1) (e' := 1)
  have hcoinOk : ComputableInDegree
      (fun t => (!requireDet) || (!(encTraceToken t).tail.headD false))
      encTraceTokenEmb encBool 1 1 :=
    ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
      fun b => (!requireDet) || (!b)).comp hcoin).mono (d' := 1) (e' := 1)
  have htrueConst : ComputableInDegree (fun _ : TraceToken => ([true] : List Bool))
      encTraceTokenEmb encBits 1 1 :=
    (ComputableInDegree.const ([true] : List Bool)).mono (d' := 1) (e' := 1)
  have hYesOk := hboolAnd
    (heq_deg (hrun tmLy hticksL hq) hlenW)
    (heq_deg (hrun tmVy hticksV hpairQC) htrueConst)
  have hNoOk := hboolAnd
    (heq_deg (hrun tmLn hticksL hq) hlenW)
    (heq_deg (hrun tmVn hticksV hpairQC) htrueConst)
  have hQOk := hboolAnd hcoinOk (hboolIte hans hYesOk hNoOk)
  have hAll : ComputableInDegree (verifyOneToken requireDet tmLy tmVy tmLn tmVn)
      encTraceTokenEmb encBool 1 1 :=
    (hboolIte hisQ hQOk hcoinOk).of_enc_eq fun t => by
      congr 1
      rcases t with coin | ⟨coin, q, ans, aux⟩
      · simp [encTraceToken, verifyOneToken]
      · simp only [encTraceToken, List.cons_append, List.nil_append, List.append_assoc,
          List.headD_cons, List.tail_cons, undelimit_delimit_append, dropDelimited_delimit_append,
          ↓reduceIte, verifyOneToken]
        cases ans <;> simp
  exact hAll.inO_one.mono 1
    (fun t => by change (encTraceToken t).length ≤ 1 * ((encTraceToken t).length + 1); omega)
    (fun t => by change (encTraceToken t).length ≤ 1 * ((encTraceToken t).length + 1); omega)

private theorem sum_length_encTraceToken (ts : List TraceToken) :
    (∑ j ∈ Finset.range ts.length, (encTraceToken (ts[j]?.getD (.inl false))).length) =
      (encTraceList ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons, Finset.sum_range_succ', encTraceList, List.flatMap_cons,
      List.length_append]
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    rw [← encTraceList, ← ih, Nat.add_comm]

private theorem two_le_length_encTraceToken (t : TraceToken) : 2 ≤ (encTraceToken t).length := by
  rcases t with _ | ⟨_, _, _, _⟩ <;> simp [encTraceToken]

private theorem length_le_encTraceList (ts : List TraceToken) :
    ts.length ≤ (encTraceList ts).length := by
  induction ts with
  | nil => simp [encTraceList]
  | cons t ts ih =>
    simp only [encTraceList, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have := two_le_length_encTraceToken t; omega

private theorem computableInO_verifyTokens {kLy kVy kLn kVn : ℕ} {SLy SVy SLn SVn : Type}
    [Finite SLy] [Finite SVy] [Finite SLn] [Finite SVn]
    (requireDet : Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn) :
    ComputableInO
      (fun ts : List TraceToken => ts.all (verifyOneToken requireDet tmLy tmVy tmLn tmVn))
      encTraceEmb encBool
      (fun ts => (encTraceList ts).length) (fun ts => (encTraceList ts).length) := by
  let v := verifyOneToken requireDet tmLy tmVy tmLn tmVn
  have hv := computableInO_verifyOneToken requireDet tmLy tmVy tmLn tmVn
  have hnextO : ComputableInO (fun p : Bool × TraceToken => p.1 && v p.2)
      (encProd encBool encTraceTokenEmb) encBool
      (fun p => (encProd encBool encTraceTokenEmb p).length)
      (fun p => (encProd encBool encTraceTokenEmb p).length) := by
    have hf := ComputableInO.fst encBool encTraceTokenEmb
    have hs := hv.comp_linear (ComputableInO.snd encBool encTraceTokenEmb)
    have hand : ComputableInO (fun p : Bool × Bool => p.1 && p.2) (encProd encBool encBool)
        encBool (fun p => (encProd encBool encBool p).length)
        (fun p => (encProd encBool encBool p).length) :=
      (ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
        fun p : Bool × Bool => p.1 && p.2).inO_one
    refine (hand.comp_linear (hf.prod hs)).mono 8 (fun p => ?_) (fun p => ?_)
    all_goals enc_len
  obtain ⟨cN, hN_ts, -⟩ := hnextO
  obtain ⟨cI0, hI_ts, -⟩ := (ComputableInO.const (encIn := encTraceEmb) (encMid := encBool) true)
  obtain ⟨cE0, hE_ts, -⟩ :=
    (ComputableInO.const (encIn := encProd encBool encTraceTokenEmb) (encMid := encUnit) ())
  obtain ⟨cF0, hF_ts, -⟩ := (@ComputableInO.id' Bool encBool)
  let M : ℕ := cN + cE0 + 8
  let K : ℕ := 24 * M
  have hfold := ComputableInTimeAndSpace.streamFold_sum (encA := encTraceTokenEmb)
    (encS := encBool) (encE := encUnit) (encF := encBool) (encIn := encTraceEmb)
    (encOut := encBool) traceTokenReader encTraceToken encTraceToken_ne_nil
    traceTokenReader_read_encTraceToken id (fun _ => rfl)
    (init := fun _ => true) (next := fun p => p.1 && v p.2) (emit := fun _ => ())
    (finish := id) (g := fun ts => ts.all v) hI_ts hN_ts hE_ts hF_ts
    (fun ts => by
      simp only [encUnit_apply, streamEmit_const_nil, List.nil_append, id_eq]
      congr 1
      have hfold_all : ∀ (b : Bool) (l : List TraceToken),
          l.foldl (fun s a => s && v a) b = (b && l.all v) := by
        intro b l
        induction l generalizing b with
        | nil => simp
        | cons a l ih => simp [ih, Bool.and_assoc]
      simpa only [streamState, List.take_length, Bool.true_and] using (hfold_all true ts).symm)
    (roundCost := fun ts j => K * ((encTraceToken (ts[j]?.getD (.inl false))).length + 1))
    (sMax := fun ts => 16 * M * ((encTraceList ts).length + 4))
    (lMax := fun ts => (encTraceList ts).length + 1)
    (fun ts j hj => by
      dsimp only [id_eq] at hj ⊢
      have hlen_p : (encProd encBool encTraceTokenEmb
          (streamState true (fun p => p.1 && v p.2) ts j, ts[j])).length =
          3 + (encTraceToken ts[j]).length := by
        rw [length_encProd, encBool_apply, List.length_singleton]
        change 2 * 1 + 1 + (encTraceToken ts[j]).length = 3 + (encTraceToken ts[j]).length
        omega
      have hget : ts[j]?.getD (.inl false) = ts[j] := by
        rw [List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hget]
      have htok_eq : (encTraceTokenEmb ts[j]).length = (encTraceToken ts[j]).length := rfl
      simp only [encBool_apply, List.length_singleton, hlen_p, htok_eq]
      have hN_le : cN * (3 + (encTraceToken ts[j]).length + 1) ≤
          4 * cN * ((encTraceToken ts[j]).length + 1) := by nlinarith
      have hE_le : cE0 * (3 + (encTraceToken ts[j]).length + 1) ≤
          4 * cE0 * ((encTraceToken ts[j]).length + 1) := by nlinarith
      have hM_le : 4 * (cN + cE0) + 4 ≤ K := by dsimp only [K, M]; omega
      nlinarith)
    (fun ts j hj => by
      dsimp only [id_eq] at hj ⊢
      have hlen_le : (encTraceToken ts[j]).length ≤ (encTraceList ts).length := by
        have hmem : ts[j] ∈ ts := List.getElem_mem hj
        obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
        have hflat : (encTraceList ts).length =
            (encTraceList l₁).length + (encTraceToken ts[j]).length + (encTraceList l₂).length := by
          conv_lhs => rw [hl]
          simp [encTraceList, Nat.add_assoc]
        omega
      have hlen_p : (encProd encBool encTraceTokenEmb
          (streamState true (fun p => p.1 && v p.2) ts j, ts[j])).length =
          3 + (encTraceToken ts[j]).length := by
        rw [length_encProd, encBool_apply, List.length_singleton]
        change 2 * 1 + 1 + (encTraceToken ts[j]).length = 3 + (encTraceToken ts[j]).length
        omega
      rw [hlen_p]
      have hM_ge : cN + cE0 ≤ 16 * M := by dsimp only [M]; omega
      nlinarith)
    (fun ts j _ => by simp only [encBool_apply, List.length_singleton]; omega)
    (fun ts j hj => by
      dsimp only [id_eq] at hj ⊢
      have hmem : ts[j] ∈ ts := List.getElem_mem hj
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
      have hflat : (encTraceList ts).length =
          (encTraceList l₁).length + (encTraceToken ts[j]).length + (encTraceList l₂).length := by
        conv_lhs => rw [hl]
        simp [encTraceList, Nat.add_assoc]
      change (encTraceToken ts[j]).length ≤ (encTraceList ts).length + 1
      omega)
  obtain ⟨cS, hS⟩ := hfold
  let B_m : ℕ := 16 * (cI0 + cF0 + K + 8 * M + 8)
  let Ctot : ℕ := cS * B_m
  refine ComputableInO.of_bounds hS (Ctot + 1)
    (fun ts => ?_) (fun ts => ?_)
    (fun _ => by simp only [encBool_apply, List.length_singleton]; nlinarith)
  · have hsum : (∑ j ∈ Finset.range ts.length,
        K * ((encTraceToken (ts[j]?.getD (.inl false))).length + 1)) ≤
        2 * K * (encTraceList ts).length := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_length_encTraceToken,
        Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have := length_le_encTraceList ts
      nlinarith
    dsimp only [id_eq]
    have hemb : (encTraceEmb ts).length = (encTraceList ts).length := rfl
    rw [hemb]
    simp only [encBool_apply, List.length_singleton]
    have hB_ge : cI0 + 2 * cF0 + 2 * K + 4 ≤ B_m := by
      dsimp only [B_m]; omega
    have hinner : cI0 * ((encTraceList ts).length + 1) +
        cF0 * (1 + 1) + (encTraceList ts).length +
        (∑ j ∈ Finset.range ts.length,
          K * ((encTraceToken (ts[j]?.getD (.inl false))).length + 1)) +
        ((encTraceList ts).length + 1) + 1 ≤ B_m * ((encTraceList ts).length + 1) := by
      nlinarith
    calc cS * _ ≤ cS * (B_m * ((encTraceList ts).length + 1)) := Nat.mul_le_mul_left cS hinner
      _ ≤ (Ctot + 1) * ((encTraceList ts).length + 1) := by
        dsimp only [Ctot]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · dsimp only
    have hemb : (encTraceEmb ts).length = (encTraceList ts).length := rfl
    rw [hemb]
    simp only [encBool_apply, List.length_singleton]
    have hM_le : 16 * M * ((encTraceList ts).length + 4) ≤
        64 * M * ((encTraceList ts).length + 1) := by nlinarith
    have hB_ge : cI0 + 2 * cF0 + 64 * M + 2 ≤ B_m := by
      dsimp only [B_m]; nlinarith
    have hinner : cI0 * ((encTraceList ts).length + 1) +
        cF0 * (1 + 1) +
        16 * M * ((encTraceList ts).length + 4) +
        ((encTraceList ts).length + 1) + 1 ≤ B_m * ((encTraceList ts).length + 1) := by
      nlinarith
    calc cS * _ ≤ cS * (B_m * ((encTraceList ts).length + 1)) := Nat.mul_le_mul_left cS hinner
      _ ≤ (Ctot + 1) * ((encTraceList ts).length + 1) := by
        dsimp only [Ctot]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)

/-! #### Native linear-time oracle-trace simulation controller (`oracleTraceSim`) -/

/-- Pure specification of whether a `List TraceToken` is a valid execution trace of `machine` on
`input` terminating in a halted configuration with output `[target]`. -/
private def traceMatchesFrom {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool) :
    List TraceToken → Config k Bool State Unit input → Bool
  | [], cfg => decide (cfg.tapes.state = none ∧ cfg.tapes.output = [target])
  | .inl coin :: ts, cfg =>
    match cfg.tapes.state with
    | none => false
    | some st =>
      match machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols coin with
      | .step action sym move =>
        traceMatchesFrom machine target ts (cfg.step action sym move)
      | .query _ _ => false
  | .inr (coin, q, ans, _) :: ts, cfg =>
    match cfg.tapes.state with
    | none => false
    | some st =>
      match machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols coin with
      | .step _ _ _ => false
      | .query () next =>
        decide ((cfg.channels ()).queryBuffer = q) &&
          traceMatchesFrom machine target ts (cfg.receive () next [ans])

private def traceMatchesMachine {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (input : List Bool) (ts : List TraceToken) : Bool :=
  traceMatchesFrom machine target ts (machine.initialConfig input)

private def liftTraceWithAux (auxOf : List Bool → Bool → List Bool) :
    List (Bool ⊕ (Bool × List Bool × Bool)) → List TraceToken
  | [] => []
  | .inl c :: rest => .inl c :: liftTraceWithAux auxOf rest
  | .inr (c, q, a) :: rest => .inr (c, q, a, auxOf q a) :: liftTraceWithAux auxOf rest

private theorem traceMatchesFrom_complete {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool) (target : Bool)
    (auxOf : List Bool → Bool → List Bool) (coins : List Bool)
    (cfg : Config k Bool State Unit input)
    (hhalt : (oracleExecTrace machine g coins cfg).2.tapes.state = none)
    (hout : (oracleExecTrace machine g coins cfg).2.tapes.output = [target]) :
    traceMatchesFrom machine target
      (liftTraceWithAux auxOf (oracleExecTrace machine g coins cfg).1) cfg = true := by
  induction coins generalizing cfg with
  | nil =>
    simp only [oracleExecTrace, liftTraceWithAux, traceMatchesFrom,
      decide_eq_true_eq] at hhalt hout ⊢
    exact ⟨hhalt, hout⟩
  | cons bit coins ih =>
    simp only [oracleExecTrace] at hhalt hout ⊢
    cases hs : cfg.tapes.state with
    | none =>
      simp only [hs, liftTraceWithAux, traceMatchesFrom, decide_eq_true_eq] at hhalt hout ⊢
      exact ⟨hhalt, hout⟩
    | some st =>
      simp only [hs] at hhalt hout ⊢
      cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action sym move =>
        simp only [ht, liftTraceWithAux, traceMatchesFrom, hs] at hhalt hout ⊢
        exact ih _ hhalt hout
      | query op next =>
        cases op
        simp only [ht, liftTraceWithAux, traceMatchesFrom, hs, decide_true, Bool.true_and]
          at hhalt hout ⊢
        exact ih _ hhalt hout

namespace OracleTraceSim

/-- Output summary tracked in finite control (4 values). -/
private inductive OutView where
  | empty | one (b : Bool) | other
  deriving DecidableEq

private instance : Finite OutView :=
  Finite.of_equiv (Unit ⊕ Bool ⊕ Unit)
    { toFun := fun | .inl () => .empty | .inr (.inl b) => .one b | .inr (.inr ()) => .other
      invFun := fun | .empty => .inl () | .one b => .inr (.inl b) | .other => .inr (.inr ())
      left_inv := fun x => by rcases x with ⟨⟩ | b | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

private def OutView.ofList : List Bool → OutView
  | [] => .empty
  | [b] => .one b
  | _ :: _ :: _ => .other

private def OutView.emit (v : OutView) : Option Bool → OutView
  | none => v
  | some b => match v with | .empty => .one b | _ => .other

private theorem OutView.emit_ofList (l : List Bool) (o : Option Bool) :
    (OutView.ofList l).emit o = OutView.ofList (l ++ o.toList) := by
  cases o with
  | none => simp [OutView.emit]
  | some b => cases l with
    | nil => rfl
    | cons a l => cases l <;> rfl

/-- Finite control states of the direct linear-time oracle-trace simulation machine. -/
private inductive SimState (State : Type) where
  | init
  | dispatch (st : Option State) (out : OutView) (ansSign : SignType)
  | localCoin (st : Option State) (out : OutView) (ansSign : SignType)
  | queryCoin (st : Option State) (out : OutView) (ansSign : SignType)
  | rewindAns (next : State) (out : OutView) (ansSign : SignType)
  | rewindQueryStep (next : State) (out : OutView)
  | rewindQueryLoop (next : State) (out : OutView)
  | matchTag (next : State) (out : OutView)
  | matchBit (next : State) (out : OutView)
  | readAns (next : State) (out : OutView)
  | clearQueryStep (next : State) (out : OutView)
  | clearQueryLoop (next : State) (out : OutView)
  | skipCertTag (next : State) (out : OutView)
  | skipCertBit (next : State) (out : OutView)
  | reject

private instance instFiniteSimState {State : Type} [Finite State] : Finite (SimState State) := by
  let S := Unit ⊕ (Fin 3 × Option State × OutView × SignType) ⊕
    (State × OutView × SignType) ⊕ (Fin 9 × State × OutView) ⊕ Unit
  have : Finite S := inferInstance
  refine Finite.of_surjective (f := fun s : S =>
    match s with
    | .inl () => .init
    | .inr (.inl (i, st, o, sg)) =>
      match i.val with
      | 0 => .dispatch st o sg
      | 1 => .localCoin st o sg
      | _ => .queryCoin st o sg
    | .inr (.inr (.inl (nx, o, sg))) => .rewindAns nx o sg
    | .inr (.inr (.inr (.inl (j, nx, o)))) =>
      match j.val with
      | 0 => .rewindQueryStep nx o
      | 1 => .rewindQueryLoop nx o
      | 2 => .matchTag nx o
      | 3 => .matchBit nx o
      | 4 => .readAns nx o
      | 5 => .clearQueryStep nx o
      | 6 => .clearQueryLoop nx o
      | 7 => .skipCertTag nx o
      | _ => .skipCertBit nx o
    | .inr (.inr (.inr (.inr ()))) => .reject) fun x => by
    cases x with
    | init => exact ⟨.inl (), rfl⟩
    | dispatch st o sg => exact ⟨.inr (.inl (0, st, o, sg)), rfl⟩
    | localCoin st o sg => exact ⟨.inr (.inl (1, st, o, sg)), rfl⟩
    | queryCoin st o sg => exact ⟨.inr (.inl (2, st, o, sg)), rfl⟩
    | rewindAns nx o sg => exact ⟨.inr (.inr (.inl (nx, o, sg))), rfl⟩
    | rewindQueryStep nx o => exact ⟨.inr (.inr (.inr (.inl (0, nx, o)))), rfl⟩
    | rewindQueryLoop nx o => exact ⟨.inr (.inr (.inr (.inl (1, nx, o)))), rfl⟩
    | matchTag nx o => exact ⟨.inr (.inr (.inr (.inl (2, nx, o)))), rfl⟩
    | matchBit nx o => exact ⟨.inr (.inr (.inr (.inl (3, nx, o)))), rfl⟩
    | readAns nx o => exact ⟨.inr (.inr (.inr (.inl (4, nx, o)))), rfl⟩
    | clearQueryStep nx o => exact ⟨.inr (.inr (.inr (.inl (5, nx, o)))), rfl⟩
    | clearQueryLoop nx o => exact ⟨.inr (.inr (.inr (.inl (6, nx, o)))), rfl⟩
    | skipCertTag nx o => exact ⟨.inr (.inr (.inr (.inl (7, nx, o)))), rfl⟩
    | skipCertBit nx o => exact ⟨.inr (.inr (.inr (.inl (8, nx, o)))), rfl⟩
    | reject => exact ⟨.inr (.inr (.inr (.inr ()))), rfl⟩

/-- Construct an action on `k + 4` work tapes from the `k` source actions and 4 auxiliary actions
`(queryTape, answerTape, anchorTape, traceTape)`. -/
private def mkAct {k : ℕ} {State : Type} (inpMove : SignType)
    (src : Fin k → Option (Option Bool) × SignType)
    (qAct aAct ancAct trAct : Option (Option Bool) × SignType)
    (out : Option Bool) (next : Option (SimState State)) :
    Turing.Action (k + 4) Bool (SimState State) where
  inputTape := inpMove
  workTapes i :=
    if h : i.val < k then src ⟨i.val, h⟩
    else if i.val = k then qAct
    else if i.val = k + 1 then aAct
    else if i.val = k + 2 then ancAct
    else trAct
  output := out
  state := next

private def idleAct {k : ℕ} {State : Type}
    (qAct aAct ancAct trAct : Option (Option Bool) × SignType)
    (out : Option Bool) (next : Option (SimState State)) :
    Turing.Action (k + 4) Bool (SimState State) :=
  mkAct 0 (fun _ => (none, 0)) qAct aAct ancAct trAct out next

private abbrev nop : Option (Option Bool) × SignType := (none, 0)

/-- Direct linear-time `MultiTapeTM` controller simulating `machine` along a preloaded `traceTape`
(`Fin.last (k + 3)`) and deciding `traceMatchesMachine machine target input`. -/
private def simTM {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool) :
    MultiTapeTM (k + 4) Bool (SimState State) :=
  MultiTapeTM.ofTr SimState.init fun st inpSym work =>
    let qSym := work ⟨k, by omega⟩
    let aSym := work ⟨k + 1, by omega⟩
    let ancSym := work ⟨k + 2, by omega⟩
    let trSym := work (Fin.last (k + 3))
    let srcWork (i : Fin k) := work ⟨i.val, by omega⟩
    match st with
    | .init =>
      idleAct nop nop (some (some true), 0) nop none
        (some (.dispatch (some machine.initial) .empty 0))
    | .dispatch ms out sg =>
      match trSym with
      | none =>
        idleAct nop nop nop nop
          (some (decide (ms = none ∧ out = .one target))) none
      | some false =>
        idleAct nop nop nop (none, 1) none (some (.localCoin ms out sg))
      | some true =>
        idleAct nop nop nop (none, 1) none (some (.queryCoin ms out sg))
    | .localCoin ms out sg =>
      match ms, trSym with
      | some s, some bit =>
        match machine.tr s inpSym srcWork (fun () => aSym) bit with
        | .step action sym move =>
          let d := move ()
          let qAct := match sym () with | none => nop | some b => (some (some b), 1)
          let sg' := if ancSym = some true then d else sg
          mkAct action.inputTape action.workTapes qAct (none, d) (none, d) (none, 1) none
            (some (.dispatch action.state (out.emit action.output) sg'))
        | .query _ _ => idleAct nop nop nop nop none (some .reject)
      | _, _ => idleAct nop nop nop nop none (some .reject)
    | .queryCoin ms out sg =>
      match ms, trSym with
      | some s, some bit =>
        match machine.tr s inpSym srcWork (fun () => aSym) bit with
        | .step _ _ _ => idleAct nop nop nop nop none (some .reject)
        | .query () next =>
          idleAct nop nop nop (none, 1) none (some (.rewindAns next out sg))
      | _, _ => idleAct nop nop nop nop none (some .reject)
    | .rewindAns next out sg =>
      if ancSym = some true then
        idleAct nop (some none, 0) nop nop none (some (.rewindQueryStep next out))
      else
        let d : SignType := -sg
        idleAct nop (none, d) (none, d) nop none (some (.rewindAns next out sg))
    | .rewindQueryStep next out =>
      idleAct (none, -1) nop nop nop none (some (.rewindQueryLoop next out))
    | .rewindQueryLoop next out =>
      match qSym with
      | some _ => idleAct (none, -1) nop nop nop none (some (.rewindQueryLoop next out))
      | none => idleAct (none, 1) nop nop nop none (some (.matchTag next out))
    | .matchTag next out =>
      match trSym with
      | some true => idleAct nop nop nop (none, 1) none (some (.matchBit next out))
      | some false =>
        match qSym with
        | none => idleAct nop nop nop (none, 1) none (some (.readAns next out))
        | some _ => idleAct nop nop nop nop none (some .reject)
      | none => idleAct nop nop nop nop none (some .reject)
    | .matchBit next out =>
      match trSym, qSym with
      | some b, some qb =>
        if b = qb then idleAct (none, 1) nop nop (none, 1) none (some (.matchTag next out))
        else idleAct nop nop nop nop none (some .reject)
      | _, _ => idleAct nop nop nop nop none (some .reject)
    | .readAns next out =>
      match trSym with
      | some ans =>
        idleAct nop (some (some ans), 0) nop (none, 1) none (some (.clearQueryStep next out))
      | none => idleAct nop nop nop nop none (some .reject)
    | .clearQueryStep next out =>
      idleAct (none, -1) nop nop nop none (some (.clearQueryLoop next out))
    | .clearQueryLoop next out =>
      match qSym with
      | some _ => idleAct (some none, -1) nop nop nop none (some (.clearQueryLoop next out))
      | none => idleAct (none, 1) nop nop nop none (some (.skipCertTag next out))
    | .skipCertTag next out =>
      match trSym with
      | some true => idleAct nop nop nop (none, 1) none (some (.skipCertBit next out))
      | some false =>
        idleAct nop nop nop (none, 1) none (some (.dispatch (some next) out 0))
      | none => idleAct nop nop nop nop none (some .reject)
    | .skipCertBit next out =>
      match trSym with
      | some _ => idleAct nop nop nop (none, 1) none (some (.skipCertTag next out))
      | none => idleAct nop nop nop nop none (some .reject)
    | .reject => idleAct nop nop nop nop (some false) none

/-- Configuration builder relating a native oracle configuration `cfg` to `simTM`. -/
private def simCfg {k : ℕ} {State : Type} {input : List Bool}
    (cfg : Config k Bool State Unit input) (st : Option (SimState State))
    (qTape : ℤ → Option Bool) (qPos : ℤ)
    (aTape : ℤ → Option Bool) (ancTape : ℤ → Option Bool) (aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) (out : List Bool) :
    Cfg (k + 4) Bool (SimState State) input where
  state := st
  inputPos := cfg.tapes.inputPos
  workTapes i :=
    if h : i.val < k then cfg.tapes.workTapes ⟨i.val, h⟩
    else if i.val = k then qTape
    else if i.val = k + 1 then aTape
    else if i.val = k + 2 then ancTape
    else trTape
  workTapePos i :=
    if h : i.val < k then cfg.tapes.workTapePos ⟨i.val, h⟩
    else if i.val = k then qPos
    else if i.val = k + 1 then aPos
    else if i.val = k + 2 then aPos
    else trPos
  output := out

private def listTape (l : List Bool) (z : ℤ) : Option Bool :=
  if 0 ≤ z then l[z.toNat]? else none

private def anchorTapeFn (z : ℤ) : Option Bool :=
  if z = 0 then some true else none

private def SignOK (pos : ℤ) (sg : SignType) : Prop :=
  (0 < pos → sg = 1) ∧ (pos < 0 → sg = -1)

private theorem signOK_update (pos : ℤ) (sg d : SignType) (h : SignOK pos sg) :
    SignOK (pos + d) (if pos = 0 then d else sg) := by
  by_cases hp : pos = 0
  · subst hp; simp only [↓reduceIte, zero_add]
    cases d <;> exact ⟨by decide, by decide⟩
  · simp only [hp, ↓reduceIte]
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hsg : sg = -1 := h.2 hlt
      subst hsg
      refine ⟨fun hpos => ?_, fun _ => rfl⟩
      cases d <;> simp at hpos <;> omega
    · have hsg : sg = 1 := h.1 hgt
      subst hsg
      refine ⟨fun _ => rfl, fun hneg => ?_⟩
      cases d <;> simp at hneg <;> omega

private theorem listTape_append_singleton (l : List Bool) (b : Bool) :
    Function.update (listTape l) (l.length : ℤ) (some b) = listTape (l ++ [b]) := by
  funext z
  simp only [Function.update_apply, listTape]
  by_cases hz : z = (l.length : ℤ)
  · subst hz
    simp only [↓reduceIte, Nat.cast_nonneg, Int.toNat_natCast,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  · simp only [hz, ↓reduceIte]
    split_ifs with h0
    · have hne : z.toNat ≠ l.length := fun heq => hz (by omega)
      by_cases hlt : z.toNat < l.length
      · rw [List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · rfl

private theorem listTape_erase_last (l : List Bool) (b : Bool) :
    Function.update (listTape (l ++ [b])) (l.length : ℤ) none = listTape l := by
  funext z
  simp only [Function.update_apply, listTape]
  by_cases hz : z = (l.length : ℤ)
  · subst hz
    simp only [↓reduceIte, Nat.cast_nonneg, Int.toNat_natCast, List.getElem?_eq_none le_rfl]
  · simp only [hz, ↓reduceIte]
    split_ifs with h0
    · by_cases hlt : z.toNat < l.length
      · rw [List.getElem?_append_left hlt]
      · have hgt : l.length < z.toNat := by omega
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · rfl

private theorem listTape_empty : listTape [] = fun _ => none := by
  funext z; simp [listTape]

private theorem simCfg_step_idle {k : ℕ} {State : Type} {input : List Bool}
    (cfg : Config k Bool State Unit input) (st : Option (SimState State))
    (qTape : ℤ → Option Bool) (qPos : ℤ)
    (aTape ancTape : ℤ → Option Bool) (aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) (out : List Bool)
    (qW aW ancW trW : Option (Option Bool)) (qM aM trM : SignType)
    (em : Option Bool) (st' : Option (SimState State)) :
    (idleAct (qW, qM) (aW, aM) (ancW, aM) (trW, trM) em st').apply
      (simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out) =
    simCfg cfg st'
      (match qW with | none => qTape | some v => Function.update qTape qPos v) (qPos + qM)
      (match aW with | none => aTape | some v => Function.update aTape aPos v)
      (match ancW with | none => ancTape | some v => Function.update ancTape aPos v)
      (aPos + aM)
      (match trW with | none => trTape | some v => Function.update trTape trPos v) (trPos + trM)
      (out ++ em.toList) := by
  refine Cfg.ext rfl (by simp [Action.apply, idleAct, mkAct, simCfg]) ?_ ?_ rfl
  · funext i
    simp only [Action.apply, idleAct, mkAct, simCfg]
    by_cases h0 : i.val < k
    · simp [h0]
    · by_cases h1 : i.val = k
      · cases qW <;> simp [h1]
      · by_cases h2 : i.val = k + 1
        · cases aW <;> simp [h2]
        · by_cases h3 : i.val = k + 2
          · cases ancW <;> simp [h3]
          · cases trW <;> simp [h0, h1, h2, h3]
  · funext i
    simp only [Action.apply, idleAct, mkAct, simCfg]
    by_cases h0 : i.val < k
    · simp [h0]
    · by_cases h1 : i.val = k
      · simp [h1]
      · by_cases h2 : i.val = k + 1
        · simp [h2]
        · by_cases h3 : i.val = k + 2
          · simp [h3]
          · simp [h0, h1, h2, h3]

private theorem simCfg_step_local {k : ℕ} {State : Type} {input : List Bool}
    (cfg : Config k Bool State Unit input) (st : Option (SimState State))
    (qTape : ℤ → Option Bool) (qPos : ℤ)
    (aTape ancTape : ℤ → Option Bool) (aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) (out : List Bool)
    (action : Turing.Action k Bool State) (sym : Unit → Option Bool) (move : Unit → SignType)
    (st' : Option (SimState State)) :
    let qAct := match sym () with | none => nop | some b => (some (some b), 1)
    (mkAct action.inputTape action.workTapes qAct (none, move ()) (none, move ()) (none, 1)
      none st').apply (simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out) =
    simCfg (cfg.step action sym move) st'
      (match sym () with | none => qTape | some b => Function.update qTape qPos (some b))
      (qPos + match sym () with | none => 0 | some _ => 1)
      aTape ancTape (aPos + move ()) trTape (trPos + 1) out := by
  refine Cfg.ext rfl (by simp [Action.apply, mkAct, simCfg, Config.step]) ?_ ?_
    (by simp [Action.apply, mkAct, simCfg])
  · funext i
    simp only [Action.apply, mkAct, simCfg, Config.step, nop]
    by_cases h0 : i.val < k
    · simp [h0]
    · by_cases h1 : i.val = k
      · cases sym () <;> simp [h1]
      · by_cases h2 : i.val = k + 1
        · simp [h2]
        · by_cases h3 : i.val = k + 2
          · simp [h3]
          · simp [h0, h1, h2, h3]
  · funext i
    simp only [Action.apply, mkAct, simCfg, Config.step, nop]
    by_cases h0 : i.val < k
    · simp [h0]
    · by_cases h1 : i.val = k
      · cases sym () <;> simp [h1]
      · by_cases h2 : i.val = k + 1
        · simp [h2]
        · by_cases h3 : i.val = k + 2
          · simp [h3]
          · simp [h0, h1, h2, h3]

private theorem simCfg_workTapeSymbols {k : ℕ} {State : Type} {input : List Bool}
    (cfg : Config k Bool State Unit input) (st : Option (SimState State))
    (qTape : ℤ → Option Bool) (qPos : ℤ)
    (aTape ancTape : ℤ → Option Bool) (aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) (out : List Bool) :
    let c := simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out
    c.workTapeSymbols ⟨k, by omega⟩ = qTape qPos ∧
    c.workTapeSymbols ⟨k + 1, by omega⟩ = aTape aPos ∧
    c.workTapeSymbols ⟨k + 2, by omega⟩ = ancTape aPos ∧
    c.workTapeSymbols (Fin.last (k + 3)) = trTape trPos ∧
    (fun i : Fin k => c.workTapeSymbols ⟨i.val, by omega⟩) = cfg.tapes.workTapeSymbols := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Cfg.workTapeSymbols, simCfg]
  · simp [Cfg.workTapeSymbols, simCfg]
  · simp [Cfg.workTapeSymbols, simCfg]
  · simp [Cfg.workTapeSymbols, simCfg, Fin.last]
  · funext i
    simp [Cfg.workTapeSymbols, simCfg, i.isLt]

private theorem simCfg_inputSymbol {k : ℕ} {State : Type} {input : List Bool}
    (cfg : Config k Bool State Unit input) (st : Option (SimState State))
    (qTape : ℤ → Option Bool) (qPos : ℤ)
    (aTape ancTape : ℤ → Option Bool) (aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) (out : List Bool) :
    (simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out).inputSymbol =
      cfg.tapes.inputSymbol := rfl

private theorem runFrom_succ_step {k : ℕ} {State : Type} {input : List Bool}
    (tm : MultiTapeTM k Bool State) (c : Cfg k Bool State input) (n : ℕ) :
    tm.runFrom c (n + 1) = tm.runFrom (tm.step c) n := by
  rw [Nat.add_comm, MultiTapeTM.runFrom_add _ 1 n, MultiTapeTM.runFrom_one]

private theorem runFrom_rewindAns {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (cfg : Config k Bool State Unit input) (next : State) (outV : OutView)
    (qTape : ℤ → Option Bool) (qPos : ℤ) (aTape : ℤ → Option Bool) (aPos : ℤ)
    (sg : SignType) (hsg : SignOK aPos sg) (trTape : ℤ → Option Bool) (trPos : ℤ)
    (haTape : ∀ z, z ≠ 0 → aTape z = none) :
    (simTM machine target).runFrom
      (simCfg cfg (some (.rewindAns next outV sg)) qTape qPos aTape anchorTapeFn aPos
        trTape trPos []) (aPos.natAbs + 1) =
    simCfg cfg (some (.rewindQueryStep next outV)) qTape qPos (fun _ => none) anchorTapeFn 0
      trTape trPos [] := by
  induction hn : aPos.natAbs generalizing aPos with
  | zero =>
    have ha0 : aPos = 0 := Int.natAbs_eq_zero.mp hn
    subst ha0
    rw [zero_add, MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
    have hws := simCfg_workTapeSymbols cfg (some (.rewindAns next outV sg)) qTape qPos aTape
      anchorTapeFn 0 trTape trPos []
    simp only [simTM, MultiTapeTM.tr_ofTr, hws.2.2.1, anchorTapeFn, ↓reduceIte]
    rw [simCfg_step_idle]
    simp only [SignType.coe_zero, add_zero]
    congr 1
    funext z
    by_cases hz : z = 0
    · subst hz; simp
    · simp [hz, haTape z hz]
  | succ m ih =>
    have hne : aPos ≠ 0 := fun h0 => by simp [h0] at hn
    rw [show m + 1 + 1 = 1 + (m + 1) by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one,
      MultiTapeTM.step_of_state rfl]
    have hws := simCfg_workTapeSymbols cfg (some (.rewindAns next outV sg)) qTape qPos aTape
      anchorTapeFn aPos trTape trPos []
    simp only [simTM, MultiTapeTM.tr_ofTr, hws.2.2.1, anchorTapeFn, hne, ↓reduceIte,
      reduceCtorEq]
    rw [simCfg_step_idle]
    simp only [SignType.coe_zero, add_zero]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsg' : sg = -1 := hsg.2 hlt
      subst hsg'
      have hpos' : (aPos + ((-(-1 : SignType) : SignType) : ℤ)).natAbs = m := by
        change (aPos + 1).natAbs = m; omega
      have hok' : SignOK (aPos + ((-(-1 : SignType) : SignType) : ℤ)) (-1) :=
        ⟨fun hp => by change 0 < aPos + 1 at hp; omega, fun _ => rfl⟩
      exact ih (aPos + ((-(-1 : SignType) : SignType) : ℤ)) hok' hpos'
    · have hsg' : sg = 1 := hsg.1 hgt
      subst hsg'
      have hpos' : (aPos + ((-(1 : SignType) : SignType) : ℤ)).natAbs = m := by
        change (aPos + -1).natAbs = m; omega
      have hok' : SignOK (aPos + ((-(1 : SignType) : SignType) : ℤ)) 1 :=
        ⟨fun _ => rfl, fun hp => by change aPos + -1 < 0 at hp; omega⟩
      exact ih (aPos + ((-(1 : SignType) : SignType) : ℤ)) hok' hpos'

private theorem runFrom_rewindQueryLoop {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (cfg : Config k Bool State Unit input) (next : State) (outV : OutView)
    (q : List Bool) (aTape ancTape : ℤ → Option Bool) (aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) (idx : ℕ) (hidx : idx ≤ q.length) :
    (simTM machine target).runFrom
      (simCfg cfg (some (.rewindQueryLoop next outV)) (listTape q) ((idx : ℤ) - 1)
        aTape ancTape aPos trTape trPos []) (idx + 1) =
    simCfg cfg (some (.matchTag next outV)) (listTape q) 0 aTape ancTape aPos trTape trPos [] := by
  induction idx with
  | zero =>
    rw [zero_add, MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
    have hws := simCfg_workTapeSymbols cfg (some (.rewindQueryLoop next outV)) (listTape q)
      ((0 : ℕ) - 1 : ℤ) aTape ancTape aPos trTape trPos []
    have hqnone : listTape q ((0 : ℕ) - 1 : ℤ) = none := by simp [listTape]
    simp only [simTM, MultiTapeTM.tr_ofTr, hws.1, hqnone]
    rw [simCfg_step_idle]
    simp
  | succ j ih =>
    rw [show j + 1 + 1 = 1 + (j + 1) by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one,
      MultiTapeTM.step_of_state rfl]
    have hws := simCfg_workTapeSymbols cfg (some (.rewindQueryLoop next outV)) (listTape q)
      (((j + 1 : ℕ) : ℤ) - 1) aTape ancTape aPos trTape trPos []
    have hqsome : listTape q (((j + 1 : ℕ) : ℤ) - 1) = some q[j] := by
      have hj : j < q.length := by omega
      have heq : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by omega
      rw [heq]; simp [listTape, hj]
    simp only [simTM, MultiTapeTM.tr_ofTr, hws.1, hqsome]
    rw [simCfg_step_idle]
    simp only [SignType.coe_zero, add_zero]
    have hpos : (((j + 1 : ℕ) : ℤ) - 1) + ((-1 : SignType) : ℤ) = (j : ℤ) - 1 := by
      change (((j + 1 : ℕ) : ℤ) - 1) + (-1) = (j : ℤ) - 1; omega
    rw [hpos]
    exact ih (by omega)

private theorem runFrom_clearQueryLoop {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (cfg : Config k Bool State Unit input) (next : State) (outV : OutView)
    (q : List Bool) (aTape ancTape : ℤ → Option Bool) (aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) :
    (simTM machine target).runFrom
      (simCfg cfg (some (.clearQueryLoop next outV)) (listTape q) ((q.length : ℤ) - 1)
        aTape ancTape aPos trTape trPos []) (q.length + 1) =
    simCfg cfg (some (.skipCertTag next outV)) (fun _ => none) 0
      aTape ancTape aPos trTape trPos [] := by
  induction q using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, zero_add]
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
    have hws := simCfg_workTapeSymbols cfg (some (.clearQueryLoop next outV)) (listTape [])
      ((0 : ℕ) - 1 : ℤ) aTape ancTape aPos trTape trPos []
    have hqnone : listTape [] ((0 : ℕ) - 1 : ℤ) = none := by simp [listTape]
    simp only [simTM, MultiTapeTM.tr_ofTr, hws.1, hqnone]
    rw [simCfg_step_idle]
    simp [listTape_empty]
  | append_singleton q b ih =>
    simp only [List.length_append, List.length_singleton]
    rw [show q.length + 1 + 1 = 1 + (q.length + 1) by omega, MultiTapeTM.runFrom_add,
      MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
    have hws := simCfg_workTapeSymbols cfg (some (.clearQueryLoop next outV)) (listTape (q ++ [b]))
      (((q.length + 1 : ℕ) : ℤ) - 1) aTape ancTape aPos trTape trPos []
    have heq : (((q.length + 1 : ℕ) : ℤ) - 1) = (q.length : ℤ) := by omega
    have hqsome : listTape (q ++ [b]) (((q.length + 1 : ℕ) : ℤ) - 1) = some b := by
      rw [heq]; simp [listTape]
    simp only [simTM, MultiTapeTM.tr_ofTr, hws.1, hqsome]
    rw [simCfg_step_idle]
    simp only [SignType.coe_zero, add_zero]
    rw [heq, listTape_erase_last]
    have hpos : (q.length : ℤ) + ((-1 : SignType) : ℤ) = (q.length : ℤ) - 1 := rfl
    rw [hpos]
    exact ih

private theorem runFrom_skipCert {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (cfg : Config k Bool State Unit input) (next : State) (outV : OutView)
    (qTape aTape ancTape : ℤ → Option Bool) (qPos aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) (aux : List Bool)
    (haux : ∀ i < (delimit aux).length, trTape (trPos + i) = (delimit aux)[i]?) :
    (simTM machine target).runFrom
      (simCfg cfg (some (.skipCertTag next outV)) qTape qPos aTape ancTape aPos trTape trPos [])
      (delimit aux).length =
    simCfg cfg (some (.dispatch (some next) outV 0)) qTape qPos aTape ancTape aPos
      trTape (trPos + (delimit aux).length) [] := by
  induction aux generalizing trPos with
  | nil =>
    rw [delimit_nil] at haux ⊢
    simp only [List.length_singleton]
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
    have hws := simCfg_workTapeSymbols cfg (some (.skipCertTag next outV)) qTape qPos aTape
      ancTape aPos trTape trPos []
    have htr : trTape trPos = some false := by simpa using haux 0 (by simp)
    simp only [simTM, MultiTapeTM.tr_ofTr, hws.2.2.2.1, htr]
    rw [simCfg_step_idle]
    simp
  | cons b aux ih =>
    rw [delimit_cons] at haux ⊢
    simp only [List.length_cons] at haux ⊢
    rw [runFrom_succ_step, MultiTapeTM.step_of_state rfl]
    have hws1 := simCfg_workTapeSymbols cfg (some (.skipCertTag next outV)) qTape qPos aTape
      ancTape aPos trTape trPos []
    have htr0 : trTape trPos = some true := by simpa using haux 0 (by omega)
    have htr1 : trTape (trPos + 1) = some b := by simpa using haux 1 (by omega)
    simp only [simTM, MultiTapeTM.tr_ofTr, hws1.2.2.2.1, htr0]
    rw [simCfg_step_idle]
    simp only [SignType.coe_zero, SignType.coe_one, Option.toList_none, List.append_nil, add_zero]
    rw [runFrom_succ_step, MultiTapeTM.step_of_state rfl]
    have hws2 := simCfg_workTapeSymbols cfg (some (.skipCertBit next outV)) qTape qPos aTape
      ancTape aPos trTape (trPos + 1) []
    simp only [MultiTapeTM.tr_ofTr, hws2.2.2.2.1, htr1]
    rw [simCfg_step_idle]
    simp only [SignType.coe_zero, SignType.coe_one, Option.toList_none, List.append_nil, add_zero]
    have htail : ∀ i < (delimit aux).length, trTape ((trPos + 1 + 1) + i) = (delimit aux)[i]? := by
      intro i hi
      have h := haux (i + 2) (by omega)
      have heq : trPos + ((i + 2 : ℕ) : ℤ) = (trPos + 1 + 1) + (i : ℤ) := by omega
      rw [← heq]; simpa only [List.getElem?_cons_succ] using h
    exact (ih (trPos + 1 + 1) htail).trans (by congr 1; omega)

private theorem runFrom_matchQuery {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (cfg : Config k Bool State Unit input) (next : State) (outV : OutView)
    (qBuf qExp : List Bool) (aTape ancTape : ℤ → Option Bool) (aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) (idx : ℕ) (hidx : idx ≤ qBuf.length)
    (hframe : ∀ i < (delimit qExp).length, trTape (trPos + i) = (delimit qExp)[i]?) :
    if qBuf.drop idx = qExp then
      (simTM machine target).runFrom
        (simCfg cfg (some (.matchTag next outV)) (listTape qBuf) idx aTape ancTape aPos
          trTape trPos []) (delimit qExp).length =
      simCfg cfg (some (.readAns next outV)) (listTape qBuf) qBuf.length aTape ancTape aPos
        trTape (trPos + (delimit qExp).length) []
    else
      ∃ t ≤ (delimit qExp).length + 1,
        let f := (simTM machine target).runFrom
          (simCfg cfg (some (.matchTag next outV)) (listTape qBuf) idx aTape ancTape aPos
            trTape trPos []) t
        f.state = none ∧ f.output = [false] := by
  induction qExp generalizing idx trPos with
  | nil =>
    rw [delimit_nil] at hframe ⊢
    simp only [List.length_singleton]
    have htr0 : trTape trPos = some false := by simpa using hframe 0 (by simp)
    have hws := simCfg_workTapeSymbols cfg (some (.matchTag next outV)) (listTape qBuf) idx
      aTape ancTape aPos trTape trPos []
    by_cases hdrop : qBuf.drop idx = []
    · simp only [hdrop, ↓reduceIte]
      have hlen : idx = qBuf.length := by have := List.drop_eq_nil_iff.mp hdrop; omega
      have hqnone : listTape qBuf idx = none := by simp [listTape, hlen]
      rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
      simp only [simTM, MultiTapeTM.tr_ofTr, hws.2.2.2.1, hws.1, htr0, hqnone]
      rw [simCfg_step_idle]; simp [hlen]
    · simp only [hdrop, ↓reduceIte]
      have hlt : idx < qBuf.length := by
        by_contra hge; exact hdrop (List.drop_eq_nil_of_le (Nat.le_of_not_lt hge))
      have hqsome : listTape qBuf idx = some qBuf[idx] := by simp [listTape, hlt]
      refine ⟨2, le_rfl, ?_⟩
      rw [runFrom_succ_step, MultiTapeTM.step_of_state rfl]
      simp only [simTM, MultiTapeTM.tr_ofTr, hws.2.2.2.1, hws.1, htr0, hqsome]
      rw [simCfg_step_idle]
      simp only [SignType.coe_zero, add_zero]
      rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
      simp only [MultiTapeTM.tr_ofTr]
      rw [simCfg_step_idle]
      exact ⟨rfl, rfl⟩
  | cons b qExp ih =>
    rw [delimit_cons] at hframe ⊢
    simp only [List.length_cons] at hframe ⊢
    have htr0 : trTape trPos = some true := by simpa using hframe 0 (by omega)
    have htr1 : trTape (trPos + 1) = some b := by simpa using hframe 1 (by omega)
    have hws1 := simCfg_workTapeSymbols cfg (some (.matchTag next outV)) (listTape qBuf) idx
      aTape ancTape aPos trTape trPos []
    have hstep1 : (simTM machine target).runFrom
        (simCfg cfg (some (.matchTag next outV)) (listTape qBuf) idx aTape ancTape aPos
          trTape trPos []) 1 =
      simCfg cfg (some (.matchBit next outV)) (listTape qBuf) idx aTape ancTape aPos
        trTape (trPos + 1) [] := by
      rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
      simp only [simTM, MultiTapeTM.tr_ofTr, hws1.2.2.2.1, htr0]
      rw [simCfg_step_idle]; simp
    have hws2 := simCfg_workTapeSymbols cfg (some (.matchBit next outV)) (listTape qBuf) idx
      aTape ancTape aPos trTape (trPos + 1) []
    by_cases hlt : idx < qBuf.length
    · have hqsome : listTape qBuf idx = some qBuf[idx] := by simp [listTape, hlt]
      have hdrop_eq : qBuf.drop idx = qBuf[idx] :: qBuf.drop (idx + 1) :=
        List.drop_eq_getElem_cons hlt
      by_cases hbq : b = qBuf[idx]
      · have hstep2 : (simTM machine target).runFrom
            (simCfg cfg (some (.matchTag next outV)) (listTape qBuf) idx aTape ancTape aPos
              trTape trPos []) 2 =
          simCfg cfg (some (.matchTag next outV)) (listTape qBuf) (idx + 1 : ℕ) aTape ancTape aPos
            trTape (trPos + 1 + 1) [] := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, MultiTapeTM.runFrom_add, hstep1,
            MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
          simp only [simTM, MultiTapeTM.tr_ofTr, hws2.2.2.2.1, hws2.1, htr1, hqsome, hbq,
            ↓reduceIte]
          rw [simCfg_step_idle]; simp [Nat.cast_add]
        have htail : ∀ i < (delimit qExp).length,
            trTape ((trPos + 1 + 1) + i) = (delimit qExp)[i]? := by
          intro i hi
          have h := hframe (i + 2) (by omega)
          have heq : trPos + ((i + 2 : ℕ) : ℤ) = (trPos + 1 + 1) + (i : ℤ) := by omega
          rw [← heq]; simpa only [List.getElem?_cons_succ] using h
        have hrec := ih (trPos + 1 + 1) (idx + 1) (by omega) htail
        by_cases htail_eq : qBuf.drop (idx + 1) = qExp
        · have hfull : qBuf.drop idx = b :: qExp := by rw [hdrop_eq, hbq, htail_eq]
          simp only [hfull, htail_eq, ↓reduceIte] at hrec ⊢
          rw [show (delimit qExp).length + 1 + 1 = 2 + (delimit qExp).length by omega,
            MultiTapeTM.runFrom_add, hstep2, hrec]
          congr 1; omega
        · have hfull : qBuf.drop idx ≠ b :: qExp := by
            rw [hdrop_eq]; intro heq; exact htail_eq (List.cons.inj heq).2
          simp only [hfull, htail_eq, ↓reduceIte] at hrec ⊢
          obtain ⟨t, ht, hst, hout⟩ := hrec
          refine ⟨2 + t, by omega, ?_⟩
          rw [MultiTapeTM.runFrom_add, hstep2]
          exact ⟨hst, hout⟩
      · have hne : qBuf.drop idx ≠ b :: qExp := by
          rw [hdrop_eq]; intro heq; exact hbq (List.cons.inj heq).1.symm
        simp only [hne, ↓reduceIte]
        refine ⟨3, by omega, ?_⟩
        rw [show (3 : ℕ) = 1 + 2 from rfl, MultiTapeTM.runFrom_add, hstep1,
          runFrom_succ_step, MultiTapeTM.step_of_state rfl]
        simp only [simTM, MultiTapeTM.tr_ofTr, hws2.2.2.2.1, hws2.1, htr1, hqsome, hbq, ↓reduceIte]
        rw [simCfg_step_idle]
        simp only [SignType.coe_zero, add_zero]
        rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
        simp only [MultiTapeTM.tr_ofTr]
        rw [simCfg_step_idle]
        exact ⟨rfl, rfl⟩
    · have hqnone : listTape qBuf idx = none := by simp [listTape, Nat.le_of_not_lt hlt]
      have hne : qBuf.drop idx ≠ b :: qExp := by
        rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt)]; simp
      simp only [hne, ↓reduceIte]
      refine ⟨3, by omega, ?_⟩
      rw [show (3 : ℕ) = 1 + 2 from rfl, MultiTapeTM.runFrom_add, hstep1,
        runFrom_succ_step, MultiTapeTM.step_of_state rfl]
      simp only [simTM, MultiTapeTM.tr_ofTr, hws2.2.2.2.1, hws2.1, htr1, hqnone]
      rw [simCfg_step_idle]
      simp only [SignType.coe_zero, add_zero]
      rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
      simp only [MultiTapeTM.tr_ofTr]
      rw [simCfg_step_idle]
      exact ⟨rfl, rfl⟩

/-- Main amortized linear-time correctness theorem for `simTM` on any valid token list `ts`. -/
private theorem runFrom_dispatch {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (ts : List TraceToken) (cfg : Config k Bool State Unit input) (sg : SignType)
    (hsg : SignOK (cfg.channels ()).answerPos sg)
    (hansLen : (cfg.channels ()).answer.length ≤ 1)
    (trTape : ℤ → Option Bool) (trPos : ℤ)
    (htr : ∀ i < (encTraceList ts).length, trTape (trPos + i) = (encTraceList ts)[i]?)
    (hstop : trTape (trPos + (encTraceList ts).length) = none) :
    ∃ t ≤ 4 * (encTraceList ts).length + (cfg.channels ()).answerPos.natAbs +
        (cfg.channels ()).queryBuffer.length + 2,
      let f := (simTM machine target).runFrom
        (simCfg cfg (some (.dispatch cfg.tapes.state (OutView.ofList cfg.tapes.output) sg))
          (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
          (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
          trTape trPos []) t
      f.state = none ∧ f.output = [traceMatchesFrom machine target ts cfg] := by
  induction ts generalizing cfg sg trPos with
  | nil =>
    refine ⟨1, by omega, ?_⟩
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
    have hws := simCfg_workTapeSymbols cfg
      (some (.dispatch cfg.tapes.state (OutView.ofList cfg.tapes.output) sg))
      (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
      (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
      trTape trPos []
    have hnone : trTape trPos = none := by simpa [encTraceList] using hstop
    simp only [simTM, MultiTapeTM.tr_ofTr, hws.2.2.2.1, hnone]
    rw [simCfg_step_idle]
    refine ⟨rfl, ?_⟩
    have hout_iff :
        OutView.ofList cfg.tapes.output = .one target ↔ cfg.tapes.output = [target] := by
      cases h : cfg.tapes.output with
      | nil => simp [OutView.ofList]
      | cons a l => cases l <;> simp [OutView.ofList]
    simp only [simCfg, List.nil_append, Option.toList_some, traceMatchesFrom, hout_iff]
  | cons tok ts ih =>
    have hlen_cons : (encTraceList (tok :: ts)).length =
        (encTraceToken tok).length + (encTraceList ts).length := by
      simp [encTraceList]
    have hws0 := simCfg_workTapeSymbols cfg
      (some (.dispatch cfg.tapes.state (OutView.ofList cfg.tapes.output) sg))
      (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
      (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
      trTape trPos []
    have hans_eq : (fun () => listTape (cfg.channels ()).answer (cfg.channels ()).answerPos) =
        cfg.answerSymbols := by
      funext u; cases u; rfl
    rcases tok with coin | ⟨coin, q, ans, aux⟩
    · have htr0 : trTape trPos = some false := by
        simpa [encTraceList, encTraceToken] using htr 0 (by rw [hlen_cons]; simp [encTraceToken])
      have htr1 : trTape (trPos + 1) = some coin := by
        simpa [encTraceList, encTraceToken] using
          htr 1 (by rw [hlen_cons]; simp [encTraceToken]; omega)
      have hstep1 : (simTM machine target).runFrom
          (simCfg cfg (some (.dispatch cfg.tapes.state (OutView.ofList cfg.tapes.output) sg))
            (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
            (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
            trTape trPos []) 1 =
        simCfg cfg (some (.localCoin cfg.tapes.state (OutView.ofList cfg.tapes.output) sg))
          (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
          (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
          trTape (trPos + 1) [] := by
        rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
        simp only [simTM, MultiTapeTM.tr_ofTr, hws0.2.2.2.1, htr0]
        rw [simCfg_step_idle]; simp
      have hws1 := simCfg_workTapeSymbols cfg
        (some (.localCoin cfg.tapes.state (OutView.ofList cfg.tapes.output) sg))
        (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
        (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
        trTape (trPos + 1) []
      cases hs : cfg.tapes.state with
      | none =>
        rw [hs] at hstep1
        refine ⟨3, by rw [hlen_cons]; simp [encTraceToken]; omega, ?_⟩
        dsimp only
        rw [show (3 : ℕ) = 1 + 2 from rfl, MultiTapeTM.runFrom_add, hstep1,
          runFrom_succ_step, MultiTapeTM.step_of_state rfl]
        simp only [simTM, MultiTapeTM.tr_ofTr]
        rw [simCfg_step_idle]
        simp only [SignType.coe_zero, Option.toList_none, List.append_nil, add_zero]
        rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
        simp only [MultiTapeTM.tr_ofTr]
        rw [simCfg_step_idle]
        simp only [traceMatchesFrom, hs]
        exact ⟨rfl, rfl⟩
      | some st =>
        rw [hs] at hstep1 hws1
        have hans_w : (fun () => (simCfg cfg
            (some (.localCoin (some st) (OutView.ofList cfg.tapes.output) sg))
            (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
            (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
            trTape (trPos + 1) []).workTapeSymbols ⟨k + 1, by omega⟩) = cfg.answerSymbols := by
          funext u; cases u; simp [hws1.2.1]; rfl
        cases htrM : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols coin with
        | query op next =>
          refine ⟨3, by rw [hlen_cons]; simp [encTraceToken]; omega, ?_⟩
          dsimp only
          rw [show (3 : ℕ) = 1 + 2 from rfl, MultiTapeTM.runFrom_add, hstep1,
            runFrom_succ_step, MultiTapeTM.step_of_state rfl]
          simp only [simTM, MultiTapeTM.tr_ofTr, simCfg_inputSymbol, hws1.2.2.2.1, htr1,
            hws1.2.2.2.2, hans_w, htrM]
          rw [simCfg_step_idle]
          simp only [SignType.coe_zero, Option.toList_none, List.append_nil, add_zero]
          rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
          simp only [MultiTapeTM.tr_ofTr]
          rw [simCfg_step_idle]
          simp only [traceMatchesFrom, hs, htrM]
          exact ⟨rfl, rfl⟩
        | step action sym move =>
          have hstep2 : (simTM machine target).runFrom
              (simCfg cfg (some (.dispatch (some st) (OutView.ofList cfg.tapes.output) sg))
                (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
                (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
                trTape trPos []) 2 =
            simCfg (cfg.step action sym move)
              (some (.dispatch (cfg.step action sym move).tapes.state
                (OutView.ofList (cfg.step action sym move).tapes.output)
                (if (cfg.channels ()).answerPos = 0 then move () else sg)))
              (listTape ((cfg.step action sym move).channels ()).queryBuffer)
              ((cfg.step action sym move).channels ()).queryBuffer.length
              (listTape ((cfg.step action sym move).channels ()).answer) anchorTapeFn
              ((cfg.step action sym move).channels ()).answerPos
              trTape (trPos + 2) [] := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, MultiTapeTM.runFrom_add, hstep1,
              MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
            simp only [simTM, MultiTapeTM.tr_ofTr, simCfg_inputSymbol, hws1.2.2.2.1, htr1,
              hws1.2.2.2.2, hans_w, hws1.2.2.1, htrM]
            rw [simCfg_step_local]
            have hanc_iff : (anchorTapeFn (cfg.channels ()).answerPos = some true) ↔
                (cfg.channels ()).answerPos = 0 := by simp [anchorTapeFn]
            have hite : (if anchorTapeFn (cfg.channels ()).answerPos = some true then move ()
                else sg) = (if (cfg.channels ()).answerPos = 0 then move () else sg) :=
              if_congr hanc_iff rfl rfl
            rw [hite, OutView.emit_ofList cfg.tapes.output action.output,
              show trPos + 1 + 1 = trPos + 2 by omega]
            cases hsy : sym () with
            | none => simp [Config.step, hsy]
            | some b =>
              simp only [Config.step, hsy, Option.toList_some, List.length_append,
                List.length_singleton, Nat.cast_add, Nat.cast_one, listTape_append_singleton]
              rfl
          have htail : ∀ i < (encTraceList ts).length,
              trTape ((trPos + 2) + i) = (encTraceList ts)[i]? := by
            intro i hi
            have h := htr (2 + i) (by rw [hlen_cons]; simp [encTraceToken]; omega)
            have heq : trPos + ((2 + i : ℕ) : ℤ) = (trPos + 2) + (i : ℤ) := by omega
            rw [← heq]
            simpa only [encTraceList, encTraceToken, List.flatMap_cons, List.cons_append,
              List.nil_append, show 2 + i = i + 1 + 1 by omega, List.getElem?_cons_succ] using h
          have hstop' : trTape ((trPos + 2) + (encTraceList ts).length) = none := by
            have heq : (trPos + 2) + ((encTraceList ts).length : ℤ) =
                trPos + ((encTraceList (.inl coin :: ts)).length : ℤ) := by
              rw [hlen_cons]; simp [encTraceToken]; omega
            rw [heq]; exact hstop
          obtain ⟨t', ht', hst', hout'⟩ := ih (cfg.step action sym move)
            (if (cfg.channels ()).answerPos = 0 then move () else sg)
            (signOK_update _ sg (move ()) hsg) hansLen (trPos + 2) htail hstop'
          have hpos_le : ((cfg.step action sym move).channels ()).answerPos.natAbs ≤
              (cfg.channels ()).answerPos.natAbs + 1 := by
            cases hm : move () <;> simp [Config.step, hm] <;> omega
          have hq_le : ((cfg.step action sym move).channels ()).queryBuffer.length ≤
              (cfg.channels ()).queryBuffer.length + 1 := by
            simp only [Config.step, List.length_append]
            cases sym () <;> simp
          refine ⟨2 + t', ?_, ?_⟩
          · rw [hlen_cons]; simp only [encTraceToken, List.length_cons, List.length_nil]; omega
          · dsimp only
            rw [MultiTapeTM.runFrom_add, hstep2]
            simpa only [traceMatchesFrom, hs, htrM] using And.intro hst' hout'
    · have htok_len : (encTraceToken (.inr (coin, q, ans, aux))).length =
          2 + (delimit q).length + 1 + (delimit aux).length := by
        simp only [encTraceToken, List.length_append, List.length_cons, List.length_nil]
      have htr0 : trTape trPos = some true := by
        simpa [encTraceList, encTraceToken] using htr 0 (by rw [hlen_cons, htok_len]; omega)
      have htr1 : trTape (trPos + 1) = some coin := by
        simpa [encTraceList, encTraceToken] using htr 1 (by rw [hlen_cons, htok_len]; omega)
      have hstep1 : (simTM machine target).runFrom
          (simCfg cfg (some (.dispatch cfg.tapes.state (OutView.ofList cfg.tapes.output) sg))
            (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
            (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
            trTape trPos []) 1 =
        simCfg cfg (some (.queryCoin cfg.tapes.state (OutView.ofList cfg.tapes.output) sg))
          (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
          (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
          trTape (trPos + 1) [] := by
        rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
        simp only [simTM, MultiTapeTM.tr_ofTr, hws0.2.2.2.1, htr0]
        rw [simCfg_step_idle]; simp
      have hws1 := simCfg_workTapeSymbols cfg
        (some (.queryCoin cfg.tapes.state (OutView.ofList cfg.tapes.output) sg))
        (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
        (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
        trTape (trPos + 1) []
      cases hs : cfg.tapes.state with
      | none =>
        rw [hs] at hstep1
        refine ⟨3, by rw [hlen_cons, htok_len]; omega, ?_⟩
        dsimp only
        rw [show (3 : ℕ) = 1 + 2 from rfl, MultiTapeTM.runFrom_add, hstep1,
          runFrom_succ_step, MultiTapeTM.step_of_state rfl]
        simp only [simTM, MultiTapeTM.tr_ofTr]
        rw [simCfg_step_idle]
        simp only [SignType.coe_zero, Option.toList_none, List.append_nil, add_zero]
        rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
        simp only [MultiTapeTM.tr_ofTr]
        rw [simCfg_step_idle]
        simp only [traceMatchesFrom, hs]
        exact ⟨rfl, rfl⟩
      | some st =>
        rw [hs] at hstep1 hws1
        have hans_w : (fun () => (simCfg cfg
            (some (.queryCoin (some st) (OutView.ofList cfg.tapes.output) sg))
            (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
            (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
            trTape (trPos + 1) []).workTapeSymbols ⟨k + 1, by omega⟩) = cfg.answerSymbols := by
          funext u; cases u; simp [hws1.2.1]; rfl
        cases htrM : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols coin with
        | step action sym move =>
          refine ⟨3, by rw [hlen_cons, htok_len]; omega, ?_⟩
          dsimp only
          rw [show (3 : ℕ) = 1 + 2 from rfl, MultiTapeTM.runFrom_add, hstep1,
            runFrom_succ_step, MultiTapeTM.step_of_state rfl]
          simp only [simTM, MultiTapeTM.tr_ofTr, simCfg_inputSymbol, hws1.2.2.2.1, htr1,
            hws1.2.2.2.2, hans_w, htrM]
          rw [simCfg_step_idle]
          simp only [SignType.coe_zero, Option.toList_none, List.append_nil, add_zero]
          rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
          simp only [MultiTapeTM.tr_ofTr]
          rw [simCfg_step_idle]
          simp only [traceMatchesFrom, hs, htrM]
          exact ⟨rfl, rfl⟩
        | query op next =>
          cases op
          have hstep2 : (simTM machine target).runFrom
              (simCfg cfg (some (.dispatch (some st) (OutView.ofList cfg.tapes.output) sg))
                (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
                (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
                trTape trPos []) 2 =
            simCfg cfg (some (.rewindAns next (OutView.ofList cfg.tapes.output) sg))
              (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
              (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
              trTape (trPos + 2) [] := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, MultiTapeTM.runFrom_add, hstep1,
              MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
            simp only [simTM, MultiTapeTM.tr_ofTr, simCfg_inputSymbol, hws1.2.2.2.1, htr1,
              hws1.2.2.2.2, hans_w, htrM]
            rw [simCfg_step_idle]
            simp only [SignType.coe_zero, SignType.coe_one, Option.toList_none, List.append_nil,
              add_zero]
            congr 1; omega
          have haTape_zero : ∀ z, z ≠ 0 → listTape (cfg.channels ()).answer z = none := by
            intro z hz
            simp only [listTape]
            split_ifs with h0
            · exact List.getElem?_eq_none (by omega)
            · rfl
          have hstep3 := runFrom_rewindAns machine target cfg next (OutView.ofList cfg.tapes.output)
            (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
            (listTape (cfg.channels ()).answer) (cfg.channels ()).answerPos sg hsg trTape
            (trPos + 2) haTape_zero
          have hstep4a : (simTM machine target).runFrom
              (simCfg cfg (some (.rewindQueryStep next (OutView.ofList cfg.tapes.output)))
                (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
                (fun _ => none) anchorTapeFn 0 trTape (trPos + 2) []) 1 =
            simCfg cfg (some (.rewindQueryLoop next (OutView.ofList cfg.tapes.output)))
              (listTape (cfg.channels ()).queryBuffer)
              (((cfg.channels ()).queryBuffer.length : ℤ) - 1)
              (fun _ => none) anchorTapeFn 0 trTape (trPos + 2) [] := by
            rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
            simp only [simTM, MultiTapeTM.tr_ofTr]
            rw [simCfg_step_idle]
            simp only [SignType.coe_neg, SignType.coe_one, SignType.coe_zero, add_zero]
            rfl
          have hstep4b := runFrom_rewindQueryLoop machine target cfg next
            (OutView.ofList cfg.tapes.output) (cfg.channels ()).queryBuffer (fun _ => none)
            anchorTapeFn 0 trTape (trPos + 2) (cfg.channels ()).queryBuffer.length le_rfl
          set tPre := 2 + ((cfg.channels ()).answerPos.natAbs + 1) +
            (1 + ((cfg.channels ()).queryBuffer.length + 1))
          have hpre : (simTM machine target).runFrom
              (simCfg cfg (some (.dispatch (some st) (OutView.ofList cfg.tapes.output) sg))
                (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
                (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
                trTape trPos []) tPre =
            simCfg cfg (some (.matchTag next (OutView.ofList cfg.tapes.output)))
              (listTape (cfg.channels ()).queryBuffer) 0 (fun _ => none) anchorTapeFn 0
              trTape (trPos + 2) [] := by
            dsimp only [tPre]
            rw [MultiTapeTM.runFrom_add _ (2 + ((cfg.channels ()).answerPos.natAbs + 1)) _,
              MultiTapeTM.runFrom_add _ 2 _, hstep2, hstep3,
              MultiTapeTM.runFrom_add _ 1 _, hstep4a, hstep4b]
          have hframe_q : ∀ i < (delimit q).length, trTape ((trPos + 2) + i) = (delimit q)[i]? := by
            intro i hi
            have h := htr (2 + i) (by rw [hlen_cons, htok_len]; omega)
            have heq : trPos + ((2 + i : ℕ) : ℤ) = (trPos + 2) + (i : ℤ) := by omega
            rw [← heq]
            simp only [encTraceList, List.flatMap_cons, encTraceToken, List.cons_append,
              List.nil_append, List.append_assoc] at h
            conv_rhs at h => rw [show 2 + i = i + 1 + 1 by omega]
            simpa only [List.getElem?_cons_succ, List.getElem?_append_left hi] using h
          have hmatch := runFrom_matchQuery machine target cfg next
            (OutView.ofList cfg.tapes.output) (cfg.channels ()).queryBuffer q
            (fun _ => none) anchorTapeFn 0 trTape (trPos + 2) 0 (Nat.zero_le _) hframe_q
          simp only [List.drop_zero, Nat.cast_zero] at hmatch
          by_cases hqeq : (cfg.channels ()).queryBuffer = q
          · simp only [hqeq, ↓reduceIte] at hmatch
            have htr_ans : trTape (trPos + 2 + (delimit q).length) = some ans := by
              have h := htr (2 + (delimit q).length) (by rw [hlen_cons, htok_len]; omega)
              have heq : trPos + ((2 + (delimit q).length : ℕ) : ℤ) =
                  trPos + 2 + ((delimit q).length : ℤ) := by omega
              rw [← heq]
              simp only [encTraceList, List.flatMap_cons, encTraceToken, List.cons_append,
                List.nil_append, List.append_assoc] at h
              conv_rhs at h =>
                rw [show 2 + (delimit q).length = (delimit q).length + 1 + 1 by omega]
              simpa only [List.getElem?_cons_succ, List.getElem?_append_right le_rfl,
                Nat.sub_self, List.getElem?_cons_zero] using h
            have hws_ra := simCfg_workTapeSymbols cfg
              (some (.readAns next (OutView.ofList cfg.tapes.output)))
              (listTape q) q.length (fun _ => none) anchorTapeFn 0
              trTape (trPos + 2 + (delimit q).length) []
            have hstep6a : (simTM machine target).runFrom
                (simCfg cfg (some (.readAns next (OutView.ofList cfg.tapes.output)))
                  (listTape q) q.length (fun _ => none) anchorTapeFn 0
                  trTape (trPos + 2 + (delimit q).length) []) 1 =
              simCfg cfg (some (.clearQueryStep next (OutView.ofList cfg.tapes.output)))
                (listTape q) q.length (listTape [ans]) anchorTapeFn 0
                trTape (trPos + 2 + (delimit q).length + 1) [] := by
              rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
              simp only [simTM, MultiTapeTM.tr_ofTr, hws_ra.2.2.2.1, htr_ans]
              rw [simCfg_step_idle]
              simp only [SignType.coe_zero, SignType.coe_one, add_zero]
              congr 1
              funext z
              by_cases hz : z = 0
              · subst hz; simp [listTape]
              · simp only [Function.update_apply, hz, ↓reduceIte, listTape]
                split_ifs with h0
                · exact (List.getElem?_eq_none (by simp; omega)).symm
                · rfl
            have hstep6b : (simTM machine target).runFrom
                (simCfg cfg (some (.clearQueryStep next (OutView.ofList cfg.tapes.output)))
                  (listTape q) q.length (listTape [ans]) anchorTapeFn 0
                  trTape (trPos + 2 + (delimit q).length + 1) []) 1 =
              simCfg cfg (some (.clearQueryLoop next (OutView.ofList cfg.tapes.output)))
                (listTape q) ((q.length : ℤ) - 1) (listTape [ans]) anchorTapeFn 0
                trTape (trPos + 2 + (delimit q).length + 1) [] := by
              rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
              simp only [simTM, MultiTapeTM.tr_ofTr]
              rw [simCfg_step_idle]
              simp only [SignType.coe_neg, SignType.coe_one, SignType.coe_zero, add_zero]
              rfl
            have hstep6c := runFrom_clearQueryLoop machine target cfg next
              (OutView.ofList cfg.tapes.output) q (listTape [ans]) anchorTapeFn 0
              trTape (trPos + 2 + (delimit q).length + 1)
            have hframe_aux : ∀ i < (delimit aux).length,
                trTape ((trPos + 2 + (delimit q).length + 1) + i) = (delimit aux)[i]? := by
              intro i hi
              have h := htr (2 + (delimit q).length + 1 + i) (by rw [hlen_cons, htok_len]; omega)
              have heq : trPos + ((2 + (delimit q).length + 1 + i : ℕ) : ℤ) =
                  (trPos + 2 + (delimit q).length + 1) + (i : ℤ) := by omega
              rw [← heq]
              simp only [encTraceList, List.flatMap_cons, encTraceToken, List.cons_append,
                List.nil_append, List.append_assoc] at h
              conv_rhs at h =>
                rw [show 2 + (delimit q).length + 1 + i =
                  ((delimit q).length + 1 + i) + 1 + 1 by omega]
              let tail := delimit q ++ ans :: (delimit aux ++ List.flatMap encTraceToken ts)
              have hrw : tail[(delimit q).length + 1 + i]? = (delimit aux)[i]? := by
                dsimp only [tail]
                rw [List.getElem?_append_right (by omega),
                  show (delimit q).length + 1 + i - (delimit q).length = i + 1 by omega,
                  List.getElem?_cons_succ, List.getElem?_append_left hi]
              simpa only [List.getElem?_cons_succ, tail, hrw] using h
            have hstep6d := runFrom_skipCert machine target cfg next
              (OutView.ofList cfg.tapes.output) (fun _ => none) (listTape [ans]) anchorTapeFn 0 0
              trTape (trPos + 2 + (delimit q).length + 1) aux hframe_aux
            set trPos' := trPos + 2 + (delimit q).length + 1 + (delimit aux).length
            have htail : ∀ i < (encTraceList ts).length,
                trTape (trPos' + i) = (encTraceList ts)[i]? := by
              intro i hi
              have h := htr ((encTraceToken (.inr (coin, q, ans, aux))).length + i)
                (by rw [hlen_cons]; omega)
              have heq : trPos + (((encTraceToken (.inr (coin, q, ans, aux))).length + i : ℕ) : ℤ) =
                  trPos' + (i : ℤ) := by dsimp only [trPos']; rw [htok_len]; omega
              rw [← heq]
              rw [encTraceList, List.flatMap_cons,
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
              exact h
            have hstop' : trTape (trPos' + (encTraceList ts).length) = none := by
              have heq : trPos' + ((encTraceList ts).length : ℤ) =
                  trPos + ((encTraceList (.inr (coin, q, ans, aux) :: ts)).length : ℤ) := by
                dsimp only [trPos']; rw [hlen_cons, htok_len]; omega
              rw [heq]; exact hstop
            let cfg' := cfg.receive () next [ans]
            have hcfg'_eq :
                simCfg cfg (some (.dispatch (some next) (OutView.ofList cfg.tapes.output) 0))
                (fun _ => none) 0 (listTape [ans]) anchorTapeFn 0 trTape trPos' [] =
              simCfg cfg' (some (.dispatch cfg'.tapes.state (OutView.ofList cfg'.tapes.output) 0))
                (listTape (cfg'.channels ()).queryBuffer) (cfg'.channels ()).queryBuffer.length
                (listTape (cfg'.channels ()).answer) anchorTapeFn (cfg'.channels ()).answerPos
                trTape trPos' [] := by
              simp [cfg', Config.receive, simCfg, listTape_empty]
            have hsg' : SignOK (cfg'.channels ()).answerPos 0 := by
              simp only [cfg', Config.receive, SignOK, Function.update_self]
              exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
            obtain ⟨t', ht', hst', hout'⟩ := ih cfg' 0 hsg'
              (by simp [cfg', Config.receive]) trPos' htail hstop'
            set tStep := tPre + (delimit q).length + 1 + 1 + (q.length + 1) + (delimit aux).length
            have hfq : (delimit q).length = 2 * q.length + 1 := length_delimit q
            have hfaux : (delimit aux).length = 2 * aux.length + 1 := length_delimit aux
            have hcfg'_zero : (cfg'.channels ()).answerPos.natAbs = 0 ∧
                (cfg'.channels ()).queryBuffer.length = 0 := by simp [cfg', Config.receive]
            refine ⟨tStep + t', ?_, ?_⟩
            · dsimp only [tStep, tPre]
              rw [hlen_cons, htok_len, hfq, hfaux]
              rw [hcfg'_zero.1, hcfg'_zero.2] at ht'
              rw [hqeq]; omega
            · dsimp only
              rw [MultiTapeTM.runFrom_add _ tStep t']
              have hreach : (simTM machine target).runFrom
                  (simCfg cfg (some (.dispatch (some st)
                    (OutView.ofList cfg.tapes.output) sg))
                    (listTape (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
                    (listTape (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
                    trTape trPos []) tStep =
                simCfg cfg' (some (.dispatch cfg'.tapes.state (OutView.ofList cfg'.tapes.output) 0))
                  (listTape (cfg'.channels ()).queryBuffer) (cfg'.channels ()).queryBuffer.length
                  (listTape (cfg'.channels ()).answer) anchorTapeFn (cfg'.channels ()).answerPos
                  trTape trPos' [] := by
                dsimp only [tStep]
                rw [MultiTapeTM.runFrom_add _
                    (tPre + (delimit q).length + 1 + 1 + (q.length + 1)) _,
                  MultiTapeTM.runFrom_add _ (tPre + (delimit q).length + 1 + 1) _,
                  MultiTapeTM.runFrom_add _ (tPre + (delimit q).length + 1) _,
                  MultiTapeTM.runFrom_add _ (tPre + (delimit q).length) _,
                  MultiTapeTM.runFrom_add _ tPre _, hpre]
                rw [hqeq]
                rw [hmatch, hstep6a, hstep6b, hstep6c, hstep6d, ← hcfg'_eq]
              rw [hreach]
              simpa only [traceMatchesFrom, hs, htrM, hqeq, decide_true, Bool.true_and, cfg'] using
                And.intro hst' hout'
          · simp only [hqeq, ↓reduceIte] at hmatch
            obtain ⟨tm, htm, hst, hout⟩ := hmatch
            have hfq : (delimit q).length = 2 * q.length + 1 := length_delimit q
            have hfaux : (delimit aux).length = 2 * aux.length + 1 := length_delimit aux
            refine ⟨tPre + tm, ?_, ?_⟩
            · dsimp only [tPre]; rw [hlen_cons, htok_len, hfq, hfaux]; omega
            · dsimp only
              rw [MultiTapeTM.runFrom_add _ tPre tm, hpre]
              simpa only [traceMatchesFrom, hs, htrM, decide_eq_false hqeq, Bool.false_and] using
                And.intro hst hout

private theorem runFrom_simTM {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (ts : List TraceToken) (input : List Bool) :
    ∃ t ≤ 4 * (encTraceList ts).length + 3,
      let f := (simTM machine target).runFrom
        (wordsCfg input (some (SimState.init : SimState State))
          (Fin.snoc (fun _ : Fin (k + 3) => []) (encTraceList ts)) []) t
      f.state = none ∧ f.output = [traceMatchesMachine machine target input ts] := by
  have hinit : (simTM machine target).runFrom
      (wordsCfg input (some (SimState.init : SimState State))
        (Fin.snoc (fun _ : Fin (k + 3) => []) (encTraceList ts)) []) 1 =
    simCfg (machine.initialConfig input)
      (some (.dispatch (some machine.initial) .empty 0))
      (listTape []) 0 (listTape []) anchorTapeFn 0 (tapeOfList (encTraceList ts)) 0 [] := by
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
    simp only [simTM, MultiTapeTM.tr_ofTr]
    refine Cfg.ext rfl (by simp [Action.apply, idleAct, mkAct, wordsCfg, simCfg,
        MultiTapeMachine.initialConfig, Cfg.init]) ?_ ?_
      (by simp [Action.apply, idleAct, mkAct, wordsCfg, simCfg])
    · funext i
      induction i using Fin.lastCases with
      | last =>
        simp [Action.apply, idleAct, mkAct, wordsCfg, simCfg, MultiTapeMachine.initialConfig,
          Cfg.init, nop, Fin.snoc_last]
      | cast j =>
        simp only [Action.apply, idleAct, mkAct, wordsCfg, simCfg, MultiTapeMachine.initialConfig,
          Cfg.init, nop, listTape_empty, Fin.snoc_castSucc, Fin.val_castSucc, tapeOfList_nil]
        by_cases h0 : j.val < k
        · simp [h0]
        · by_cases h1 : j.val = k
          · simp [h1]
          · by_cases h2 : j.val = k + 1
            · simp [h2]
            · have h3 : j.val = k + 2 := by omega
              simp only [h3, ↓reduceIte]
              funext z; by_cases hz : z = 0 <;> simp [hz, anchorTapeFn]
    · funext i
      simp only [Action.apply, idleAct, mkAct, wordsCfg, simCfg, MultiTapeMachine.initialConfig,
        Cfg.init, nop]
      by_cases h0 : i.val < k <;> simp [h0]
      · by_cases h1 : i.val = k <;> simp [h1]
        · by_cases h2 : i.val = k + 1 <;> simp [h2]
          · by_cases h3 : i.val = k + 2 <;> simp [h3]
  have htr : ∀ i < (encTraceList ts).length,
      tapeOfList (encTraceList ts) (0 + (i : ℤ)) = (encTraceList ts)[i]? := by
    intro i hi; simp [tapeOfList, hi]
  have hstop : tapeOfList (encTraceList ts) (0 + ((encTraceList ts).length : ℤ)) = none := by
    simp [tapeOfList]
  have hsg0 : SignOK ((machine.initialConfig input).channels ()).answerPos 0 := by
    simp only [MultiTapeMachine.initialConfig, SignOK]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  obtain ⟨t, ht, hst, hout⟩ := runFrom_dispatch machine target ts (machine.initialConfig input) 0
    hsg0 (by simp [MultiTapeMachine.initialConfig])
    (tapeOfList (encTraceList ts)) 0 htr hstop
  have ht_bd : 1 + t ≤ 4 * (encTraceList ts).length + 3 := by
    have h0 : ((machine.initialConfig input).channels ()).answerPos.natAbs = 0 ∧
        ((machine.initialConfig input).channels ()).queryBuffer.length = 0 := by
      simp [MultiTapeMachine.initialConfig]
    omega
  refine ⟨1 + t, ht_bd, ?_⟩
  dsimp only
  rw [MultiTapeTM.runFrom_add, hinit]
  exact ⟨hst, hout⟩

private theorem computableInDegree_traceMatchesMachine {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State Unit) (target : Bool) :
    ComputableInDegree
      (fun p : List TraceToken × List Bool => traceMatchesMachine machine target p.2 p.1)
      (encProd encTraceEmb encBits) encBool 1 1 := by
  obtain ⟨r, PrepareState, _, prepare, c, hp⟩ :=
    PairEncoding.exists_prepare encTraceEmb encBits (encProd encTraceEmb encBits)
  let tEmb : Fin (k + 4) ↪ Fin ((k + 3) + r + 1) :=
    Fin.Embedding.snoc ((Fin.castAddEmb r).trans Fin.castSuccEmb)
      (a := Fin.last ((k + 3) + r)) (by
        rintro ⟨i, h⟩; have : (i : ℕ) = (k + 3) + r := congrArg Fin.val h; omega)
  let compTM : MultiTapeTM ((k + 3) + r + 3) Bool
      (PrepareState ⊕ MarkWorkState ⊕ SimState State) :=
    (prepare.extendTapes (MultiTapeTM.ReplayInput.prepareTapes (k + 3) r)).seq
      ((MultiTapeTM.markFlag ((k + 3) + r + 1) (some true)).seq
        ((simTM machine target).extendTapes tEmb).inputFromTape)
  let size (p : List TraceToken × List Bool) := (encProd encTraceEmb encBits p).length + 1
  let n := (k + 3) + r + 3
  let b := (n + 1) * (c + 10)
  have hraw : ComputableInTimeAndSpace
      (fun p : List TraceToken × List Bool => traceMatchesMachine machine target p.2 p.1)
      (encProd encTraceEmb encBits) encBool (fun p => b * size p) (fun p => b * size p) := by
    refine ⟨n, PrepareState ⊕ MarkWorkState ⊕ SimState State, inferInstance, compTM, fun p => ?_⟩
    obtain ⟨tSim, htSim, hstSim, houtSim⟩ := runFrom_simTM machine target p.1 p.2
    let tTot := c * size p + (2 + tSim)
    have hembed : MultiTapeTM.embed tEmb
        (wordsCfg p.2 (some (SimState.init : SimState State))
          (Fin.snoc (fun _ : Fin (k + 3) => []) (encTraceList p.1)) [])
        (fun _ _ => none) (fun _ => 0) =
      MultiTapeTM.ReplayInput.initial (k + 3) r (encTraceList p.1) p.2
        (some (SimState.init : SimState State)) := by
      simpa only [MultiTapeTM.ReplayInput.initial, tapeOfList_nil] using
        MultiTapeTM.embed_wordsCfg (input := p.2) tEmb (ws := fun _ => [])
          (q := some (SimState.init : SimState State)) (out := [])
          (v := Fin.snoc (fun _ => []) (encTraceList p.1))
          (ws' := Fin.snoc (fun _ => []) (encTraceList p.1))
          (fun j => by induction j using Fin.lastCases <;>
            simp [tEmb, Fin.Embedding.snoc_last, Fin.Embedding.snoc_castSucc,
              Function.Embedding.trans_apply, Fin.castAddEmb_apply])
          (fun i hi => by induction i using Fin.lastCases with
            | last => exact (hi ⟨Fin.last (k + 3), by simp [tEmb, Fin.Embedding.snoc_last]⟩).elim
            | cast => simp)
    have hrun_ext : ((simTM machine target).extendTapes tEmb).runFrom
        (MultiTapeTM.ReplayInput.initial (k + 3) r (encTraceList p.1) p.2
          (some (SimState.init : SimState State))) tSim =
      MultiTapeTM.embed tEmb
        ((simTM machine target).runFrom
          (wordsCfg p.2 (some (SimState.init : SimState State))
            (Fin.snoc (fun _ => []) (encTraceList p.1)) []) tSim)
        (fun _ _ => none) (fun _ => 0) := by
      rw [← hembed, ← MultiTapeTM.embedHom_apply (simTM machine target), MultiTapeTM.runFrom_map,
        MultiTapeTM.embedHom_apply]
    have hrun_in := MultiTapeTM.runFrom_map
      (((simTM machine target).extendTapes tEmb).inCfgHom true (encProd encTraceEmb encBits p))
      (MultiTapeTM.ReplayInput.initial (k + 3) r (encTraceList p.1) p.2
        (some (SimState.init : SimState State))) tSim
    simp only [MultiTapeTM.inCfgHom_apply, hrun_ext] at hrun_in
    have hq_in : ((simTM machine target).extendTapes tEmb).inputFromTape.q₀ = .init := by
      simp [MultiTapeTM.inputFromTape, MultiTapeTM.adapt, MultiTapeTM.q₀_ofTr, simTM]
    have hs := MultiTapeTM.runFrom_seq
      (tm₁ := ((simTM machine target).extendTapes tEmb).inputFromTape)
      (MultiTapeTM.ReplayInput.runFrom_mark (k := k + 3) (r := r)
        (encTraceList p.1) p.2 (encProd encTraceEmb encBits p)) rfl
      (by simpa only [hq_in, Cfg.withState, MultiTapeTM.ReplayInput.initial, wordsCfg,
        MultiTapeTM.inCfg] using hrun_in)
      (by exact hstSim)
    have hqseq : ((MultiTapeTM.markFlag ((k + 3) + r + 1) (some true)).seq
        ((simTM machine target).extendTapes tEmb).inputFromTape).q₀ =
          Sum.inl (MultiTapeTM.markWork Bool (some true)).q₀ := by
      simp [MultiTapeTM.seq, MultiTapeTM.combine, MultiTapeTM.q₀_ofTr,
        MultiTapeTM.markFlag]
    have hcomp := MultiTapeTM.runFrom_seq
      (tm₁ := (MultiTapeTM.markFlag ((k + 3) + r + 1) (some true)).seq
        ((simTM machine target).extendTapes tEmb).inputFromTape)
      (MultiTapeTM.ReplayInput.runFrom_prepare (k := k + 3) prepare
        (encTraceList p.1) p.2 (encProd encTraceEmb encBits p)
        (c * size p) (c * size p) (hp p)) rfl
      (by simpa [hqseq, Cfg.withState, Cfg.mapState, wordsCfg] using hs)
      (by simp only [Cfg.Halted, Option.map_eq_none_iff]; exact hstSim)
    have hrun_fin : compTM.runFrom (compTM.initCfg (encProd encTraceEmb encBits p)) tTot =
        ((MultiTapeTM.inCfg true
          (MultiTapeTM.embed tEmb
            ((simTM machine target).runFrom
              (wordsCfg p.2 (some (SimState.init : SimState State))
                (Fin.snoc (fun _ => []) (encTraceList p.1)) []) tSim)
            (fun _ _ => none) (fun _ => 0))
          (encProd encTraceEmb encBits p)).mapState (Option.map .inr)).mapState
          (Option.map .inr) := by
      simpa [compTM, tTot, MultiTapeTM.initCfg_eq_wordsCfg, Cfg.mapState, wordsCfg,
        MultiTapeTM.seq, MultiTapeTM.combine, MultiTapeTM.q₀_ofTr, MultiTapeTM.inCfg] using hcomp
    have hhalted :
        (compTM.runFrom (compTM.initCfg (encProd encTraceEmb encBits p)) tTot).Halted := by
      rw [hrun_fin]; simp [Cfg.Halted, Cfg.mapState, MultiTapeTM.inCfg, MultiTapeTM.embed, hstSim]
    have hlen : (encTraceList p.1).length ≤ (encProd encTraceEmb encBits p).length := by
      have := length_le_encProd_left encTraceEmb encBits p
      simpa only [encTraceEmb, Function.Embedding.coeFn_mk] using this
    have ht₀ : tTot + 1 ≤ (c + 10) * size p := by
      dsimp only [tTot, size]; nlinarith
    have ht : tTot ≤ b * size p :=
      (Nat.le_succ _).trans (ht₀.trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left (c + 10) (Nat.succ_pos n))))
    have hs_bd : n * (tTot + 1) ≤ b * size p :=
      (Nat.mul_le_mul_left n ht₀).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ n) |>.trans_eq (Nat.mul_assoc ..).symm)
    refine ⟨⟨tTot, hhalted, ?_⟩, (runsInTime_of_halted hhalted).mono ht,
      runsInSpace_of_halted hhalted ?_⟩
    · rw [hrun_fin]; simpa [Cfg.mapState, MultiTapeTM.inCfg, MultiTapeTM.embed, encBool_apply] using
        houtSim
    · exact (MultiTapeNTM.RunPath.ofDeterministic compTM
        (compTM.initCfg (encProd encTraceEmb encBits p)) tTot).space_le_mul_time_add_one.trans hs_bd
  exact ComputableInDegree.one_one_iff.mpr ⟨b, hraw⟩

end OracleTraceSim

/-! #### Adaptive deterministic & zero-error fine-grained Turing reductions and transfer theorems -/

open Classical in
/-- An adaptive deterministic fine-grained Turing reduction from `(A, encA, μA)` to `(B, encB)` at
exponential rate `δ` with aggregate query verification budget `T_B`
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], stated directly through the canonical
coin-fixed oracle replay API (`Turing.MultiTapePTM.oracleReplies`, `replayConfig`, `replayPrefix`,
`replayOutput`, `pendingQuery`, `pendingRequest` in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean`). -/
structure FineGrainedOracleReduction {α β : Type} (A : Set α) (encA : α ↪ List Bool)
    (μA : α → ℕ) (B : Set β) (encB : β ↪ List Bool) (T_B : β → ℝ) (δ : ℝ) where
  /-- Number of work tapes of the oracle machine. -/
  k : ℕ
  /-- Finite control state type. -/
  State : Type
  /-- Finiteness of the control state type. -/
  finite_state : Finite State
  /-- The adaptive `Unit`-oracle Turing machine (executed deterministically with `false` coins). -/
  machine : MultiTapePTM k Bool State Unit
  /-- Per-instance step budget. -/
  stepBound : α → ℕ
  /-- Constant factor in the runtime and aggregate query budget. -/
  c : ℕ
  /-- Polynomial degree in `|encA a| + 1`. -/
  e : ℕ
  /-- The step budget is bounded by `O(2 ^ (δ * μA a) * (|encA a| + 1) ^ e)`. -/
  stepBound_le : ∀ a,
    (stepBound a : ℝ) ≤ c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c
  /-- Against `B`'s language oracle, the canonical `oracleReplies` run halts within `stepBound a`
  steps with `replayOutput` equal to `[indicator A a]`. -/
  halts_and_decides : ∀ a,
    let answers := machine.oracleReplies (fun w => decide (w ∈ encB '' B)) (stepBound a) (encA a)
    (machine.replayConfig (encA a) answers).tapes.state = none ∧
      machine.replayOutput (encA a) answers = [MultiTapeTM.indicator A a]
  /-- Every query submitted along the canonical `oracleReplies` run on `encA a` is a valid
  `encB`-encoding of some instance of `B`. -/
  queries_valid : ∀ a i, i < stepBound a →
    let answers := machine.oracleReplies (fun w => decide (w ∈ encB '' B)) (stepBound a) (encA a)
    let cfg := machine.replayPrefix (encA a) answers i
    (machine.pendingQuery cfg).isSome →
    ∃ y : β, encB y = machine.pendingRequest cfg
  /-- Aggregate verification budget `∑_j T_B(y_j)` across all adaptive queries made on `a`. -/
  aggregate_cost_le : ∀ a,
    let answers := machine.oracleReplies (fun w => decide (w ∈ encB '' B)) (stepBound a) (encA a)
    (((List.range (stepBound a)).map fun i =>
      let cfg := machine.replayPrefix (encA a) answers i
      if (machine.pendingQuery cfg).isSome then
        if h : ∃ y : β, encB y = machine.pendingRequest cfg then T_B h.choose else 0
      else 0).sum : ℝ) ≤
      c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c

open Classical in
/-- An adaptive **zero-error** (Las Vegas) fine-grained Turing reduction from `(A, encA, μA)` to
`(B, encB)` at exponential rate `δ` with aggregate query verification budget `T_B`
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], stated on canonical `Turing.MultiTapePTM`
via `Turing.MultiTapePTM.runConfigFromCoins` and `oracleQueryLog`:
every halted coin run against `B`'s oracle outputs the exact indicator of `A` (zero error),
every query asked along any coin run is a valid `encB`-encoding, and every instance `a` admits a
single halting coin sequence (`exists_good_coins`) of length at most `stepBound a` with aggregate
`T_B`-cost within `O(2 ^ (δ * μA a) * poly(|encA a|))` (an existential good-run condition rather
than an expected-time bound). -/
structure ZeroErrorFineGrainedOracleReduction {α β : Type} (A : Set α) (encA : α ↪ List Bool)
    (μA : α → ℕ) (B : Set β) (encB : β ↪ List Bool) (T_B : β → ℝ) (δ : ℝ) where
  /-- Number of work tapes of the oracle machine. -/
  k : ℕ
  /-- Finite control state type. -/
  State : Type
  /-- Finiteness of the control state type. -/
  finite_state : Finite State
  /-- The adaptive zero-error `Unit`-oracle probabilistic Turing machine. -/
  machine : MultiTapePTM k Bool State Unit
  /-- Per-instance step budget. -/
  stepBound : α → ℕ
  /-- Constant factor in the runtime and aggregate query budget. -/
  c : ℕ
  /-- Polynomial degree in `|encA a| + 1`. -/
  e : ℕ
  /-- The step budget is bounded by `O(2 ^ (δ * μA a) * (|encA a| + 1) ^ e)`. -/
  stepBound_le : ∀ a,
    (stepBound a : ℝ) ≤ c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c
  /-- Zero-error soundness: every halted coin run against `B`'s oracle outputs `[indicator A a]`. -/
  zero_error_sound : ∀ a (coins : List Bool),
    let final := OracleComp.interpret (m := Id)
      (fun q : Unit × List Bool => [decide (q.2 ∈ encB '' B)])
      (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w))
        coins (machine.initialConfig (encA a)))
    final.tapes.state = none → final.tapes.output = [MultiTapeTM.indicator A a]
  /-- Every query submitted on any coin sequence against `B`'s oracle is a valid `encB`-encoding. -/
  queries_valid_all : ∀ a (coins : List Bool) q,
    q ∈ (oracleQueryLog machine (fun w => decide (w ∈ encB '' B)) coins (encA a)).map Prod.fst →
    ∃ y : β, encB y = q
  /-- Existence of one good coin sequence: on every instance `a`, some coin sequence of length at
  most `stepBound a` halts with bounded aggregate `T_B`-cost (not an expected-time bound). -/
  exists_good_coins : ∀ a, ∃ coins : List Bool, coins.length ≤ stepBound a ∧
    (OracleComp.interpret (m := Id)
      (fun q : Unit × List Bool => [decide (q.2 ∈ encB '' B)])
      (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w))
        coins (machine.initialConfig (encA a)))).tapes.state = none ∧
    (((oracleQueryLog machine (fun w => decide (w ∈ encB '' B)) coins (encA a)).map fun qa =>
      if h : ∃ y : β, encB y = qa.1 then T_B h.choose else 0).sum : ℝ) ≤
      c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c

private theorem traceMatchesFrom_sound_of_validQueries {k : ℕ} {State β : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (encB : β ↪ List Bool) (g : List Bool → Bool)
    (target : Bool) (ts : List TraceToken) (cfg : Config k Bool State Unit input)
    (hmatch : traceMatchesFrom machine target ts cfg = true)
    (hvalid : ∀ q, q ∈ ((oracleExecTrace machine g
        (ts.map fun | .inl c => c | .inr (c, _, _, _) => c) cfg).1.filterMap fun
          | .inl _ => none | .inr (_, q, ans) => some (q, ans)).map Prod.fst →
      ∃ y : β, encB y = q)
    (hans : ∀ coin q ans aux, Sum.inr (coin, q, ans, aux) ∈ ts →
      (∃ y : β, encB y = q) → ans = g q) :
    let coins := ts.map fun | .inl c => c | .inr (c, _, _, _) => c
    let final := (oracleExecTrace machine g coins cfg).2
    final.tapes.state = none ∧ final.tapes.output = [target] := by
  induction ts generalizing cfg with
  | nil =>
    simpa only [traceMatchesFrom, decide_eq_true_eq, List.map_nil, oracleExecTrace] using hmatch
  | cons tok ts ih =>
    rcases tok with coin | ⟨coin, q, ans, aux⟩
    · simp only [traceMatchesFrom] at hmatch
      cases hs : cfg.tapes.state with
      | none => simp [hs] at hmatch
      | some st =>
        rw [hs] at hmatch; dsimp only at hmatch
        cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols coin with
        | query op next => simp [ht] at hmatch
        | step action sym move =>
          rw [ht] at hmatch
          simp only [List.map_cons, oracleExecTrace, hs, ht] at hvalid ⊢
          exact ih (cfg.step action sym move) hmatch
            (fun q' hq' => hvalid q' (by simpa [List.filterMap_cons] using hq'))
            (fun c' q' a' u' hm hv => hans c' q' a' u' (List.mem_cons_of_mem _ hm) hv)
    · simp only [traceMatchesFrom] at hmatch
      cases hs : cfg.tapes.state with
      | none => simp [hs] at hmatch
      | some st =>
        rw [hs] at hmatch; dsimp only at hmatch
        cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols coin with
        | step action sym move => simp [ht] at hmatch
        | query op next =>
          cases op
          rw [ht, Bool.and_eq_true, decide_eq_true_eq] at hmatch
          simp only [List.map_cons, oracleExecTrace, hs, ht] at hvalid ⊢
          have hq_mem : (cfg.channels ()).queryBuffer ∈
              (List.filterMap (fun | .inl _ => none | .inr (_, q, ans) => some (q, ans))
                (.inr (coin, (cfg.channels ()).queryBuffer, g (cfg.channels ()).queryBuffer) ::
                  (oracleExecTrace machine g
                    (ts.map fun | .inl c => c | .inr (c, _, _, _) => c)
                    (cfg.receive () next [g (cfg.channels ()).queryBuffer])).1)).map Prod.fst := by
            simp
          have hq_valid : ∃ y : β, encB y = q := hmatch.1 ▸ hvalid _ hq_mem
          have ha_eq : ans = g (cfg.channels ()).queryBuffer := by
            rw [hmatch.1]
            exact hans coin q ans aux (List.mem_cons_self ..) hq_valid
          rw [← ha_eq]
          exact ih (cfg.receive () next [ans]) hmatch.2
            (fun q' hq' => hvalid q' (by
              rw [← ha_eq]; simp [hq']))
            (fun c' q' a' u' hm hv => hans c' q' a' u' (List.mem_cons_of_mem _ hm) hv)

private theorem oracleExecTrace_replicate_prefix {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (t₁ t₂ : ℕ) (cfg : Config k Bool State Unit input)
    (hhalt₂ : (oracleExecTrace machine g (List.replicate t₂ false) cfg).2.tapes.state = none) :
    (oracleExecTrace machine g (List.replicate t₁ false) cfg).1 <+:
      (oracleExecTrace machine g (List.replicate t₂ false) cfg).1 := by
  induction t₁ generalizing t₂ cfg with
  | zero => exact List.nil_prefix
  | succ t₁ ih =>
    cases t₂ with
    | zero =>
      simp only [List.replicate_zero, oracleExecTrace] at hhalt₂ ⊢
      simp [List.replicate_succ, oracleExecTrace, hhalt₂]
    | succ t₂ =>
      simp only [List.replicate_succ, oracleExecTrace] at hhalt₂ ⊢
      cases hs : cfg.tapes.state with
      | none => simp
      | some st =>
        simp only [hs] at hhalt₂ ⊢
        cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols false with
        | step action sym move =>
          simp only [ht] at hhalt₂ ⊢
          exact List.cons_prefix_cons.mpr ⟨rfl, ih t₂ _ hhalt₂⟩
        | query op next =>
          cases op
          simp only [ht] at hhalt₂ ⊢
          exact List.cons_prefix_cons.mpr ⟨rfl, ih t₂ _ hhalt₂⟩

private theorem oracleExecTrace_replicate_halted_eq {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (t₁ t₂ : ℕ) (cfg : Config k Bool State Unit input)
    (h₁ : (oracleExecTrace machine g (List.replicate t₁ false) cfg).2.tapes.state = none)
    (h₂ : (oracleExecTrace machine g (List.replicate t₂ false) cfg).2.tapes.state = none) :
    (oracleExecTrace machine g (List.replicate t₁ false) cfg).2 =
      (oracleExecTrace machine g (List.replicate t₂ false) cfg).2 := by
  induction t₁ generalizing t₂ cfg with
  | zero =>
    simp only [List.replicate_zero, oracleExecTrace] at h₁ ⊢
    cases t₂ with
    | zero => rfl
    | succ t₂ => simp [List.replicate_succ, oracleExecTrace, h₁]
  | succ t₁ ih =>
    cases t₂ with
    | zero =>
      simp only [List.replicate_zero, oracleExecTrace] at h₂ ⊢
      simp [List.replicate_succ, oracleExecTrace, h₂]
    | succ t₂ =>
      simp only [List.replicate_succ, oracleExecTrace] at h₁ h₂ ⊢
      cases hs : cfg.tapes.state with
      | none => simp
      | some st =>
        simp only [hs] at h₁ h₂ ⊢
        cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols false with
        | step action sym move =>
          simp only [ht] at h₁ h₂ ⊢
          exact ih t₂ _ h₁ h₂
        | query op next =>
          cases op
          simp only [ht] at h₁ h₂ ⊢
          exact ih t₂ _ h₁ h₂

open Classical in
private theorem length_encTraceList_liftTraceWithAux_le {β : Type} (encB : β ↪ List Bool)
    (T_B : β → ℝ) (auxOf : List Bool → Bool → List Bool) (C_q : ℕ)
    (haux : ∀ q ans,
      (2 * (auxOf q ans).length + 2 * q.length + 6 : ℝ) ≤
        (C_q : ℝ) * ((if h : ∃ y : β, encB y = q then T_B h.choose else 0) + 1) +
          2 * q.length)
    (l : List (Bool ⊕ (Bool × List Bool × Bool))) :
    ((encTraceList (liftTraceWithAux auxOf l)).length : ℝ) ≤
      (C_q : ℝ) * (((l.filterMap fun | .inl _ => none | .inr (_, q, a) => some (q, a)).map
        fun qa => if h : ∃ y : β, encB y = qa.1 then T_B h.choose else 0).sum) +
      ((C_q + 2 : ℕ) : ℝ) * l.length +
      2 * ((l.map fun | .inl _ => 0 | .inr (_, q, _) => q.length).sum : ℕ) := by
  induction l with
  | nil => simp [liftTraceWithAux, encTraceList]
  | cons x l ih =>
    rcases x with c₀ | ⟨c₀, q₀, a₀⟩
    · simp only [liftTraceWithAux, encTraceList, List.flatMap_cons, encTraceToken,
        List.length_append, List.length_cons, List.length_nil, List.filterMap_cons,
        List.map_cons, List.sum_cons, zero_add] at ih ⊢
      push_cast at ih ⊢
      linarith [Nat.cast_nonneg (α := ℝ) C_q]
    · simp only [liftTraceWithAux, encTraceList, List.flatMap_cons, encTraceToken,
        List.length_append, List.length_cons, List.length_nil, length_delimit,
        List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
      have h1 := haux q₀ a₀
      push_cast at ih h1 ⊢
      linarith

private theorem computableInO_traceVerifier {α : Type} {encA : α ↪ List Bool}
    {k kLy kVy kLn kVn : ℕ} {State SLy SVy SLn SVn : Type}
    [Finite State] [Finite SLy] [Finite SVy] [Finite SLn] [Finite SVn]
    (machine : MultiTapePTM k Bool State Unit) (requireDet target : Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn) :
    ComputableInO
      (fun p : α × List Bool =>
        let tr := undelimit p.2
        let ts := parseTrace tr
        validTraceBool tr &&
          traceMatchesMachine machine target (encA p.1) ts &&
          ts.all (verifyOneToken requireDet tmLy tmVy tmLn tmVn))
      (encProd encA encBits) encBool
      (fun p => (encProd encA encBits p).length) (fun p => (encProd encA encBits p).length) := by
  let encP := encProd encA encBits
  have htr : ComputableInO (fun p : α × List Bool => undelimit p.2) encP encBits
      (fun p => (encP p).length) (fun p => (encP p).length) :=
    ((ComputableInO.of_linear Internal.DecoderWords.undelimit_degree).comp_linear
      (ComputableInO.snd encA encBits)).mono 4
      (fun p => by dsimp only [encP]; enc_len) (fun p => by dsimp only [encP]; enc_len)
  have hts : ComputableInO (fun p : α × List Bool => parseTrace (undelimit p.2)) encP encTraceEmb
      (fun p => (encP p).length) (fun p => (encP p).length) :=
    (computableInO_parseTrace.comp_linear htr).mono 4
      (fun p => by dsimp only [encP]; have := length_undelimit_le p.2; enc_len)
      (fun p => by dsimp only [encP]; have := length_undelimit_le p.2; enc_len)
  have hval : ComputableInO (fun p : α × List Bool => validTraceBool (undelimit p.2)) encP encBool
      (fun p => (encP p).length) (fun p => (encP p).length) :=
    (computableInO_validTraceBool.comp_linear htr).mono 4
      (fun p => by dsimp only [encP]; have := length_undelimit_le p.2; enc_len)
      (fun p => by dsimp only [encP]; have := length_undelimit_le p.2; enc_len)
  have hencA : ComputableInO (fun p : α × List Bool => encA p.1) encP encBits
      (fun p => (encP p).length) (fun p => (encP p).length) :=
    ((ComputableInO.fst encA encBits).of_enc_eq fun _ => rfl).mono 2
      (fun p => by dsimp only [encP]; enc_len) (fun p => by dsimp only [encP]; enc_len)
  have hmatch : ComputableInO
      (fun p : α × List Bool => traceMatchesMachine machine target (encA p.1)
        (parseTrace (undelimit p.2)))
      encP encBool (fun p => (encP p).length) (fun p => (encP p).length) := by
    have h := (ComputableInO.of_linear
      (OracleTraceSim.computableInDegree_traceMatchesMachine machine target)).comp_linear
      (hts.prod hencA)
    refine h.mono 8 (fun p => ?_) (fun p => ?_)
    all_goals
      dsimp only [encP]
      have h1 : (encTraceEmb (parseTrace (undelimit p.2))).length ≤ (undelimit p.2).length := by
        change (encTraceList (parseTrace (undelimit p.2))).length ≤ _
        rw [encTraceList_parseTrace]; split_ifs <;> simp
      have h2 := length_undelimit_le p.2
      enc_len
  have htoks : ComputableInO
      (fun p : α × List Bool =>
        (parseTrace (undelimit p.2)).all (verifyOneToken requireDet tmLy tmVy tmLn tmVn))
      encP encBool (fun p => (encP p).length) (fun p => (encP p).length) := by
    have h := (computableInO_verifyTokens requireDet tmLy tmVy tmLn tmVn).comp_linear hts
    refine h.mono 8 (fun p => ?_) (fun p => ?_)
    all_goals
      dsimp only [encP]
      have h1 : (encTraceList (parseTrace (undelimit p.2))).length ≤ (undelimit p.2).length := by
        rw [encTraceList_parseTrace]; split_ifs <;> simp
      have h2 := length_undelimit_le p.2
      enc_len
  have hand : ComputableInO (fun q : Bool × Bool => q.1 && q.2) (encProd encBool encBool)
      encBool (fun q => (encProd encBool encBool q).length)
      (fun q => (encProd encBool encBool q).length) :=
    (ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
      fun q : Bool × Bool => q.1 && q.2).inO_one
  have h12 : ComputableInO
      (fun p : α × List Bool =>
        validTraceBool (undelimit p.2) &&
          traceMatchesMachine machine target (encA p.1) (parseTrace (undelimit p.2)))
      encP encBool (fun p => (encP p).length) (fun p => (encP p).length) :=
    (hand.comp_linear (hval.prod hmatch)).mono 8 (fun p => by omega) (fun p => by omega)
  exact (hand.comp_linear (h12.prod htoks)).mono 8
    (fun p => by dsimp only [encP]; omega) (fun p => by dsimp only [encP]; omega)

private theorem exists_rat_exp_approx {δ δ' : ℝ} (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ') :
    ∃ pRat qRat : ℕ, 0 < qRat ∧
      (∀ n : ℕ, (2 : ℝ) ^ (δ * n) ≤ (2 : ℝ) ^ (pRat * n / qRat + 1 : ℕ)) ∧
      (∀ n : ℕ, ((2 : ℝ) ^ (pRat * n / qRat + 1 : ℕ)) ≤ 2 * (2 : ℝ) ^ (δ' * n)) := by
  let qRat : ℕ := if δ ≤ 0 then 1 else ⌈2 / (δ' - δ)⌉₊ + 1
  let pRat : ℕ := if δ ≤ 0 then 0 else ⌈δ * qRat⌉₊
  have hq_pos : 0 < qRat := by dsimp only [qRat]; split_ifs <;> omega
  refine ⟨pRat, qRat, hq_pos, fun n => ?_, fun n => ?_⟩
  · rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    by_cases hδ0 : δ ≤ 0
    · have h1 : δ * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ0 (Nat.cast_nonneg n)
      have h2 : (0 : ℝ) ≤ (pRat * n / qRat + 1 : ℕ) := Nat.cast_nonneg _
      linarith
    · push Not at hδ0
      have hp_ge : δ * qRat ≤ pRat := by simp [pRat, hδ0.not_ge, Nat.le_ceil]
      have hqR : (0 : ℝ) < qRat := by exact_mod_cast hq_pos
      have hdiv : ((pRat * n : ℕ) : ℝ) / qRat < (pRat * n / qRat + 1 : ℕ) := by
        have hlt := Nat.lt_div_mul_add hq_pos (a := pRat * n)
        have hltR : ((pRat * n : ℕ) : ℝ) < ((pRat * n / qRat : ℕ) : ℝ) * qRat + qRat := by
          exact_mod_cast hlt
        rw [div_lt_iff₀ hqR]
        push_cast at hltR ⊢; nlinarith
      have hmul : δ * n ≤ ((pRat * n : ℕ) : ℝ) / qRat := by
        rw [le_div_iff₀ hqR, Nat.cast_mul]
        have := mul_le_mul_of_nonneg_right hp_ge (Nat.cast_nonneg n)
        linarith
      linarith
  · rw [pow_succ, mul_comm _ (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    by_cases hδ0 : δ ≤ 0
    · simp only [pRat, hδ0, ↓reduceIte, zero_mul, Nat.zero_div, Nat.cast_zero]
      exact mul_nonneg hδ'_nn (Nat.cast_nonneg n)
    · push Not at hδ0
      have hqR : (0 : ℝ) < qRat := by exact_mod_cast hq_pos
      have hq_ge : 2 / (δ' - δ) < qRat := by
        simp only [qRat, hδ0.not_ge, ↓reduceIte]
        have := Nat.le_ceil (2 / (δ' - δ))
        push_cast; linarith
      have hp_lt : (pRat : ℝ) < δ * qRat + 1 := by
        simp only [pRat, hδ0.not_ge, ↓reduceIte]
        exact Nat.ceil_lt_add_one (mul_nonneg hδ0.le hqR.le)
      have hpq_le : (pRat : ℝ) / qRat ≤ δ' := by
        rw [div_le_iff₀ hqR]
        have hgap : 0 < δ' - δ := sub_pos.mpr hδ_lt
        have hinv : 1 < (δ' - δ) * qRat := by
          have := (div_lt_iff₀ hgap).mp hq_ge
          linarith
        linarith
      have hnat_div : ((pRat * n / qRat : ℕ) : ℝ) ≤ (pRat : ℝ) / qRat * n := by
        rw [← mul_div_right_comm, le_div_iff₀ hqR]
        exact_mod_cast Nat.div_mul_le_self (pRat * n) qRat
      exact hnat_div.trans (mul_le_mul_of_nonneg_right hpq_le (Nat.cast_nonneg n))

open Classical in
private theorem traceVerifier_sound {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {k kLy kVy kLn kVn : ℕ} {State SLy SVy SLn SVn : Type}
    (machine : MultiTapePTM k Bool State Unit) (requireDet target : Bool)
    (ℓy ℓn : β → ℕ) (Vy Vn : β × List Bool → Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn)
    {Tℓy Sℓy Tℓn Sℓn : β → ℕ} {Tvy Svy Tvn Svn : β × List Bool → ℕ}
    (htmLy : ∀ y, tmLy.ComputesInTimeAndSpace (encB y) (List.replicate (ℓy y) true ++ [false])
      (Tℓy y) (Sℓy y))
    (htmVy : ∀ p, tmVy.ComputesInTimeAndSpace (encProd encB encBits p) (encBool (Vy p))
      (Tvy p) (Svy p))
    (htmLn : ∀ y, tmLn.ComputesInTimeAndSpace (encB y) (List.replicate (ℓn y) true ++ [false])
      (Tℓn y) (Sℓn y))
    (htmVn : ∀ p, tmVn.ComputesInTimeAndSpace (encProd encB encBits p) (encBool (Vn p))
      (Tvn p) (Svn p))
    (hBy : ∀ y, y ∈ B ↔ ∃ w, w.length = ℓy y ∧ Vy (y, w) = true)
    (hBn : ∀ y, y ∉ B ↔ ∃ w, w.length = ℓn y ∧ Vn (y, w) = true)
    (hsound : ∀ a (coins : List Bool),
      (requireDet = true → ∀ b ∈ coins, b = false) →
      let final := (oracleExecTrace machine (fun w => decide (w ∈ encB '' B))
        coins (machine.initialConfig (encA a))).2
      final.tapes.state = none → final.tapes.output = [target] →
      MultiTapeTM.indicator A a = target)
    (hvalid_all : ∀ a (coins : List Bool) q,
      (requireDet = true → ∀ b ∈ coins, b = false) →
      q ∈ (oracleQueryLog machine (fun w => decide (w ∈ encB '' B)) coins (encA a)).map Prod.fst →
      ∃ y : β, encB y = q)
    (a : α) (w : List Bool)
    (hVw : (validTraceBool (undelimit w) &&
      traceMatchesMachine machine target (encA a) (parseTrace (undelimit w)) &&
      (parseTrace (undelimit w)).all (verifyOneToken requireDet tmLy tmVy tmLn tmVn)) = true) :
    MultiTapeTM.indicator A a = target := by
  simp only [Bool.and_eq_true] at hVw
  rcases hVw with ⟨⟨_, hmatch⟩, hall⟩
  set ts := parseTrace (undelimit w)
  have hdet : requireDet = true →
      ∀ b ∈ ts.map (fun | .inl c => c | .inr (c, _, _, _) => c), b = false := by
    intro hreq b hb
    obtain ⟨tok, htok, rfl⟩ := List.mem_map.mp hb
    have htok_ok := List.all_eq_true.mp hall tok htok
    rcases tok with c | ⟨c, q, ans, aux⟩
    · simp only [verifyOneToken, hreq, Bool.not_true, Bool.false_or] at htok_ok
      cases c <;> simp_all
    · simp only [verifyOneToken, hreq, Bool.not_true, Bool.false_or, Bool.and_eq_true] at htok_ok
      cases c <;> simp_all
  have hfin := traceMatchesFrom_sound_of_validQueries machine encB
    (fun w => decide (w ∈ encB '' B)) target ts (machine.initialConfig (encA a)) hmatch
    (fun q hq => hvalid_all a _ q hdet (by
      rwa [oracleQueryLog, ← oracleExecTrace_filterMap_eq_oracleQueryLogFrom]))
    (fun coin q ans aux hmem ⟨y, hy⟩ => by
      have htok_ok := List.all_eq_true.mp hall _ hmem
      subst hy
      have himg : (encB y ∈ encB '' B) ↔ y ∈ B :=
        ⟨fun ⟨y', hy', heq⟩ => encB.injective heq ▸ hy', fun hyB => ⟨y, hyB, rfl⟩⟩
      simp only [verifyOneToken, Bool.and_eq_true] at htok_ok
      rcases htok_ok with ⟨_, hcheck⟩
      cases ans
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcheck
        obtain ⟨⟨tL, hLh, hLo⟩, _, _⟩ := htmLn y
        have hlen_eq := runClosedCoins_ofDeterministic_eq_unary_false_imp tmLn hLh hLo
          (undelimit (dropDelimited aux)) hcheck.1
        obtain ⟨⟨tV, hVh, hVo⟩, _, _⟩ := htmVn (y, undelimit aux)
        have hVn_true := runClosedCoins_ofDeterministic_eq_true_imp tmVn hVh hVo
          (dropDelimited (dropDelimited aux)) hcheck.2
        have hy_not : y ∉ B := (hBn y).mpr ⟨undelimit aux, hlen_eq, hVn_true⟩
        simp [himg, hy_not]
      · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcheck
        obtain ⟨⟨tL, hLh, hLo⟩, _, _⟩ := htmLy y
        have hlen_eq := runClosedCoins_ofDeterministic_eq_unary_false_imp tmLy hLh hLo
          (undelimit (dropDelimited aux)) hcheck.1
        obtain ⟨⟨tV, hVh, hVo⟩, _, _⟩ := htmVy (y, undelimit aux)
        have hVy_true := runClosedCoins_ofDeterministic_eq_true_imp tmVy hVh hVo
          (dropDelimited (dropDelimited aux)) hcheck.2
        have hy_mem : y ∈ B := (hBy y).mpr ⟨undelimit aux, hlen_eq, hVy_true⟩
        simp [himg, hy_mem])
  exact hsound a _ hdet hfin.1 hfin.2

private theorem trace_frame_len_bound {tsLen rawLen qSum stepB C_q c e lenA expV C_tr : ℕ}
    {δ agg : ℝ}
    (hts : (tsLen : ℝ) ≤ (C_q : ℝ) * agg + ((C_q + 2 : ℕ) : ℝ) * rawLen + 2 * (qSum : ℝ))
    (hagg : agg ≤ c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c)
    (hstep : (stepB : ℝ) ≤ c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c)
    (hraw : rawLen ≤ stepB) (hq : qSum ≤ stepB)
    (hexp : (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ expV)
    (hCtr : 2 * (2 * C_q + 4) * (2 * c) + 2 ≤ C_tr) :
    2 * tsLen + 1 ≤ C_tr * 2 ^ expV * (lenA + 1) ^ (e + 1) := by
  have hrawR : (rawLen : ℝ) ≤ stepB := Nat.cast_le.mpr hraw
  have hqR : (qSum : ℝ) ≤ stepB := Nat.cast_le.mpr hq
  have hbase1 : (1 : ℝ) ≤ (lenA : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) lenA]
  have h2pow_pos : (1 : ℝ) ≤ (2 : ℝ) ^ expV := by exact_mod_cast Nat.one_le_two_pow
  have hpoly_ge1 : (1 : ℝ) ≤ ((lenA : ℝ) + 1) ^ (e + 1) := one_le_pow₀ hbase1
  have hpoly_mono : ((lenA : ℝ) + 1) ^ e ≤ ((lenA : ℝ) + 1) ^ (e + 1) :=
    pow_le_pow_right₀ hbase1 (Nat.le_succ e)
  have hdom : (2 : ℝ) ^ δ * ((lenA : ℝ) + 1) ^ e ≤
      (2 : ℝ) ^ expV * ((lenA : ℝ) + 1) ^ (e + 1) :=
    mul_le_mul hexp hpoly_mono (by positivity) (by positivity)
  have h1dom : (1 : ℝ) ≤ (2 : ℝ) ^ expV * ((lenA : ℝ) + 1) ^ (e + 1) :=
    one_le_mul_of_one_le_of_one_le h2pow_pos hpoly_ge1
  have hCtrR : (2 * (2 * C_q + 4) * (2 * c) + 2 : ℝ) ≤ C_tr := by exact_mod_cast hCtr
  have hlen1 : (tsLen : ℝ) ≤ (2 * C_q + 4) * (c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c) := by
    have h1 := mul_le_mul_of_nonneg_left hagg (Nat.cast_nonneg C_q)
    have h2 := mul_le_mul_of_nonneg_left (hrawR.trans hstep)
      (by positivity : (0 : ℝ) ≤ (C_q + 2 : ℕ))
    have h3 := mul_le_mul_of_nonneg_left (hqR.trans hstep) (by norm_num : (0 : ℝ) ≤ 2)
    push_cast at hts h2 ⊢
    linarith
  have hS1 : (2 * (tsLen : ℝ) + 1) ≤
      (4 * C_q + 8) * (c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c) + 1 := by linarith
  have hS2 : c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c ≤
      (2 * c : ℝ) * ((2 : ℝ) ^ expV * ((lenA : ℝ) + 1) ^ (e + 1)) := by
    have hc_nn : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hc1 := mul_le_mul_of_nonneg_left hdom hc_nn
    have hc2 := mul_le_mul_of_nonneg_left h1dom hc_nn
    linarith
  have hmul_S2 := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ 4 * C_q + 8)
  have hR : ((2 * tsLen + 1 : ℕ) : ℝ) ≤
      ((C_tr * 2 ^ expV * (lenA + 1) ^ (e + 1) : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hR

private theorem simulate_oracle_time_bound
    {lenA TexpV expFullV ℓV Cexp dexp cExpLen dExpLen e M_ℓ : ℕ}
    {δ' : ℝ} {μV : ℕ} (hδ'_nn : 0 ≤ δ')
    (hTexp_a : TexpV ≤ Cexp * (lenA + 1) ^ dexp)
    (hExpLen_a : expFullV ≤ cExpLen * (lenA + 1) ^ dExpLen)
    (hℓR : (ℓV : ℝ) ≤ (M_ℓ : ℝ) * ((2 : ℝ) ^ (δ' * μV) * ((lenA : ℝ) + 1) ^ (e + 1))) :
    let E_tot := max dexp (dExpLen + e + 1) + 1
    let K_tot := Cexp + (cExpLen + 2) * M_ℓ + 8
    ((lenA + (TexpV + (expFullV + 1) * ℓV) + (2 * lenA + 1 + ℓV) : ℕ) : ℝ) ≤
      (K_tot : ℝ) * ((2 : ℝ) ^ (δ' * μV) * ((lenA : ℝ) + 1) ^ E_tot) + K_tot := by
  intro E_tot K_tot
  have hbase1 : (1 : ℝ) ≤ (lenA : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) lenA]
  have hP1 : ((lenA : ℝ) + 1) ^ dexp ≤ ((lenA : ℝ) + 1) ^ E_tot :=
    pow_le_pow_right₀ hbase1 ((le_max_left _ _).trans (Nat.le_succ _))
  have hP2 : ((lenA : ℝ) + 1) ^ (dExpLen + (e + 1)) ≤ ((lenA : ℝ) + 1) ^ E_tot :=
    pow_le_pow_right₀ hbase1
      (by dsimp only [E_tot]; have := le_max_right dexp (dExpLen + e + 1); omega)
  have hP3 : ((lenA : ℝ) + 1) ^ (e + 1) ≤ ((lenA : ℝ) + 1) ^ E_tot :=
    pow_le_pow_right₀ hbase1
      (by dsimp only [E_tot]; have := le_max_right dexp (dExpLen + e + 1); omega)
  have hP4 : ((lenA : ℝ) + 1) ≤ ((lenA : ℝ) + 1) ^ E_tot := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase1 (show 1 ≤ E_tot by omega)
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ' * μV) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hδ'_nn (Nat.cast_nonneg _))
  set Z : ℝ := (2 : ℝ) ^ (δ' * μV) * ((lenA : ℝ) + 1) ^ E_tot
  have hTexp_Z : (TexpV : ℝ) ≤ Cexp * Z := by
    have h1 : (TexpV : ℝ) ≤ Cexp * ((lenA : ℝ) + 1) ^ dexp := by exact_mod_cast hTexp_a
    have h2 : ((lenA : ℝ) + 1) ^ dexp ≤ Z :=
      hP1.trans (le_mul_of_one_le_left (by positivity) h2ge1)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hmul_Z : ((expFullV : ℝ) + 1) * (ℓV : ℝ) ≤ ((cExpLen : ℝ) + 1) * M_ℓ * Z := by
    have h1 : ((expFullV : ℝ) + 1) ≤ ((cExpLen : ℝ) + 1) * ((lenA : ℝ) + 1) ^ dExpLen := by
      have h1' : (expFullV : ℝ) ≤ cExpLen * ((lenA : ℝ) + 1) ^ dExpLen := by
        exact_mod_cast hExpLen_a
      have hd1 : (1 : ℝ) ≤ ((lenA : ℝ) + 1) ^ dExpLen := one_le_pow₀ hbase1
      linarith
    have h2 := mul_le_mul h1 hℓR (Nat.cast_nonneg _) (by positivity)
    refine h2.trans ?_
    have hrw : ((cExpLen : ℝ) + 1) * ((lenA : ℝ) + 1) ^ dExpLen *
        ((M_ℓ : ℝ) * ((2 : ℝ) ^ (δ' * μV) * ((lenA : ℝ) + 1) ^ (e + 1))) =
        ((cExpLen : ℝ) + 1) * M_ℓ *
          ((2 : ℝ) ^ (δ' * μV) * ((lenA : ℝ) + 1) ^ (dExpLen + (e + 1))) := by
      rw [pow_add]; ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hP2 (by positivity)) (by positivity)
  have hℓ_Z : (ℓV : ℝ) ≤ (M_ℓ : ℝ) * Z :=
    hℓR.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hP3 (by positivity)) (Nat.cast_nonneg _))
  have hlen_Z : (lenA : ℝ) ≤ Z := by
    have := hP4.trans (le_mul_of_one_le_left (by positivity) h2ge1)
    linarith
  have hZ_nn : (0 : ℝ) ≤ Z := by positivity
  have hK_eq : (K_tot : ℝ) = (Cexp : ℝ) + ((cExpLen : ℝ) + 2) * M_ℓ + 8 := by
    dsimp only [K_tot]; push_cast; ring
  rw [hK_eq]
  push_cast
  nlinarith

open Classical in
private theorem simulate_oracle_reduction_core {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β} {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hTB_nn : ∀ y, 0 ≤ T_B y)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B)
    (hB_no : CoNondetDecidableInTimeO B encB T_B)
    {k : ℕ} {State : Type} [Finite State] (machine : MultiTapePTM k Bool State Unit)
    (requireDet : Bool) (target : Bool)
    {stepBound : α → ℕ} {c e : ℕ}
    (hstep : ∀ a, (stepBound a : ℝ) ≤ c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c)
    (hsound : ∀ a (coins : List Bool),
      (requireDet = true → ∀ b ∈ coins, b = false) →
      let final := (oracleExecTrace machine (fun w => decide (w ∈ encB '' B))
        coins (machine.initialConfig (encA a))).2
      final.tapes.state = none → final.tapes.output = [target] →
      MultiTapeTM.indicator A a = target)
    (hvalid_all : ∀ a (coins : List Bool) q,
      (requireDet = true → ∀ b ∈ coins, b = false) →
      q ∈ (oracleQueryLog machine (fun w => decide (w ∈ encB '' B)) coins (encA a)).map Prod.fst →
      ∃ y : β, encB y = q)
    (hcomplete : ∀ a, MultiTapeTM.indicator A a = target →
      ∃ coins : List Bool, coins.length ≤ stepBound a ∧
        (requireDet = true → ∀ b ∈ coins, b = false) ∧
        (oracleExecTrace machine (fun w => decide (w ∈ encB '' B))
          coins (machine.initialConfig (encA a))).2.tapes.state = none ∧
        (oracleExecTrace machine (fun w => decide (w ∈ encB '' B))
          coins (machine.initialConfig (encA a))).2.tapes.output = [target] ∧
        (((oracleQueryLog machine (fun w => decide (w ∈ encB '' B))
            coins (encA a)).map fun qa =>
          if h : ∃ y : β, encB y = qa.1 then T_B h.choose else 0).sum : ℝ) ≤
          c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c) :
    NondetDecidableInExpTime {a | MultiTapeTM.indicator A a = target} encA μA δ' := by
  classical
  obtain ⟨ℓy, Vy, Tℓy, Sℓy, Tvy, Svy, cy, hℓy, hVy, hty, hBy⟩ := hB_yes
  obtain ⟨ℓn, Vn, Tℓn, Sℓn, Tvn, Svn, cn, hℓn, hVn, htn, hBn⟩ := hB_no
  obtain ⟨cLy_len, hLy_len⟩ := hℓy.length_le_time
  obtain ⟨cLn_len, hLn_len⟩ := hℓn.length_le_time
  have hℓy_term : ComputableInO (fun y : β => List.replicate (ℓy y) true ++ [false]) encB encBits
      (fun y => (encB y).length + Tℓy y) (fun y => (encB y).length + Sℓy y) :=
    ((hℓy.of_enc_eq (encC := encBits) fun _ => rfl).append
      (ComputableInO.const (encMid := encBits) ([false] : List Bool)) fun _ => rfl).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hℓn_term : ComputableInO (fun y : β => List.replicate (ℓn y) true ++ [false]) encB encBits
      (fun y => (encB y).length + Tℓn y) (fun y => (encB y).length + Sℓn y) :=
    ((hℓn.of_enc_eq (encC := encBits) fun _ => rfl).append
      (ComputableInO.const (encMid := encBits) ([false] : List Bool)) fun _ => rfl).mono 4
      (fun _ => by omega) (fun _ => by omega)
  obtain ⟨cLy, ⟨kLy, SLy, _, tmLy, htmLy⟩, -⟩ := hℓy_term
  obtain ⟨cVy, ⟨kVy, SVy, _, tmVy, htmVy⟩, -⟩ := hVy
  obtain ⟨cLn, ⟨kLn, SLn, _, tmLn, htmLn⟩, -⟩ := hℓn_term
  obtain ⟨cVn, ⟨kVn, SVn, _, tmVn, htmVn⟩, -⟩ := hVn
  -- Linear-time verifier `V (a, w)`
  let V : α × List Bool → Bool := fun p =>
    let tr := undelimit p.2
    let ts := parseTrace tr
    validTraceBool tr &&
      traceMatchesMachine machine target (encA p.1) ts &&
      ts.all (verifyOneToken requireDet tmLy tmVy tmLn tmVn)
  have hV_lin : ComputableInO V (encProd encA encBits) encBool
      (fun p => (encProd encA encBits p).length) (fun p => (encProd encA encBits p).length) :=
    computableInO_traceVerifier machine requireDet target tmLy tmVy tmLn tmVn
  -- Soundness of `V (a, w) = true`
  have hV_sound : ∀ a w, V (a, w) = true → MultiTapeTM.indicator A a = target :=
    traceVerifier_sound machine requireDet target ℓy ℓn Vy Vn tmLy tmVy tmLn tmVn
      htmLy htmVy htmLn htmVn hBy hBn hsound hvalid_all
  -- Witness-length budget: choose rational `p / q` with `max 0 δ ≤ p / q ≤ δ'`
  obtain ⟨pRat, qRat, _, hexp_ge, hexp_le⟩ := exists_rat_exp_approx hδ_lt hδ'_nn
  -- Exact trace-size constants `C_q` and `C_tr` (opaque for fast arithmetic)
  obtain ⟨C_q, hCq_y, hCq_n, hCq_6⟩ : ∃ C_q : ℕ,
      (4 * cLy_len + 4 * cLy + 2 * cVy + 4) * (cy + 1) +
        (4 * cLy_len + 4 * cLy + 2 * cVy + 14) ≤ C_q ∧
      (4 * cLn_len + 4 * cLn + 2 * cVn + 4) * (cn + 1) +
        (4 * cLn_len + 4 * cLn + 2 * cVn + 14) ≤ C_q ∧
      6 ≤ C_q :=
    ⟨(4 * cLy_len + 4 * cLy + 2 * cVy + 4) * (cy + 1) +
        (4 * cLy_len + 4 * cLy + 2 * cVy + 14) +
      (4 * cLn_len + 4 * cLn + 2 * cVn + 4) * (cn + 1) +
        (4 * cLn_len + 4 * cLn + 2 * cVn + 14) + 6, by omega, by omega, by omega⟩
  obtain ⟨C_tr, hCtr_ge⟩ : ∃ C_tr : ℕ, 2 * (2 * C_q + 4) * (2 * c) + 2 ≤ C_tr :=
    ⟨2 * (2 * C_q + 4) * (2 * c) + 2, le_rfl⟩
  let expFn : α → ℕ := fun a => pRat * μA a / qRat + 1
  let expFull : α → ℕ :=
    fun a => expFn a + (e + 1) * Nat.size ((encA a).length + 1) + Nat.size C_tr
  let ℓ : α → ℕ := fun a => 2 ^ expFull a
  -- Unary computability of `ℓ` in time `O(2 ^ (δ' * μA a) * poly(|encA a|))`
  have hExp_pt : ComputableInPolyTime expFn encA encUnary := by
    have hmul : ComputableInPolyTime (fun a => pRat * μA a) encA encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const pRat) hμ_pt
    have hdiv : ComputableInPolyTime (fun a => pRat * μA a / qRat) encA encUnary :=
      (ComputableInPolyTime.unary_div_const qRat).comp hmul
    exact ComputableInPolyTime.unary_add' hdiv (ComputableInPolyTime.const 1)
  have hExpFull_pt : ComputableInPolyTime expFull encA encUnary := by
    have hsz : ComputableInPolyTime (fun a => Nat.size ((encA a).length + 1)) encA encUnary :=
      ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.encoding_length encA)
            (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hExp_pt
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (e + 1)) hsz))
      (ComputableInPolyTime.const (Nat.size C_tr))
  obtain ⟨Texp, Sexp, hTexp_poly, _, hExpFullO⟩ := hExpFull_pt.exists_computableInO
  obtain ⟨Cexp, dexp, hTexp_le⟩ := hTexp_poly.exists_le
  obtain ⟨cExpLen, dExpLen, hExpLen_le⟩ := hExpFull_pt.polyBounded_length.exists_le
  have hℓO : ComputableInO ℓ encA encUnary
      (fun a => Texp a + (expFull a + 1) * 2 ^ expFull a)
      (fun a => Sexp a + 2 ^ expFull a) :=
    ComputableInO.unary_two_pow.comp hExpFullO
  -- Bounds relating `ℓ a = 2 ^ expFull a` to `2 ^ (δ * μA a)` and `2 ^ (δ' * μA a)`
  have hℓ_ge (a : α) :
      C_tr * 2 ^ expFn a * ((encA a).length + 1) ^ (e + 1) ≤ ℓ a := by
    have hC : C_tr ≤ 2 ^ Nat.size C_tr := (Nat.lt_size_self C_tr).le
    have hL : ((encA a).length + 1) ^ (e + 1) ≤ 2 ^ ((e + 1) * Nat.size ((encA a).length + 1)) := by
      rw [mul_comm (e + 1), pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_size_self _).le (e + 1)
    have hsplit : ℓ a = 2 ^ expFn a * 2 ^ ((e + 1) * Nat.size ((encA a).length + 1)) *
        2 ^ Nat.size C_tr := by
      change 2 ^ (expFn a + (e + 1) * Nat.size ((encA a).length + 1) + Nat.size C_tr) = _
      rw [pow_add, pow_add]
    rw [hsplit]
    calc C_tr * 2 ^ expFn a * ((encA a).length + 1) ^ (e + 1)
        = 2 ^ expFn a * ((encA a).length + 1) ^ (e + 1) * C_tr := by ring
      _ ≤ 2 ^ expFn a * 2 ^ ((e + 1) * Nat.size ((encA a).length + 1)) * 2 ^ Nat.size C_tr :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hC
  have hℓ_le (a : α) :
      (ℓ a : ℝ) ≤ (2 * (2 * C_tr + 1) * 3 ^ (e + 1) : ℕ) *
        (2 ^ (δ' * μA a) * ((encA a).length + 1) ^ (e + 1)) := by
    have hC : 2 ^ Nat.size C_tr ≤ 2 * C_tr + 1 := Nat.two_pow_size_le C_tr
    have hL : 2 ^ ((e + 1) * Nat.size ((encA a).length + 1)) ≤
        3 ^ (e + 1) * ((encA a).length + 1) ^ (e + 1) := by
      rw [mul_comm (e + 1), pow_mul, ← mul_pow]
      have hsz_le : 2 ^ Nat.size ((encA a).length + 1) ≤ 3 * ((encA a).length + 1) := by
        have := Nat.two_pow_size_le ((encA a).length + 1); omega
      exact Nat.pow_le_pow_left hsz_le (e + 1)
    have hsplit : ℓ a = 2 ^ expFn a * 2 ^ ((e + 1) * Nat.size ((encA a).length + 1)) *
        2 ^ Nat.size C_tr := by
      change 2 ^ (expFn a + (e + 1) * Nat.size ((encA a).length + 1) + Nat.size C_tr) = _
      rw [pow_add, pow_add]
    have hnat : ℓ a ≤ ((2 * C_tr + 1) * 3 ^ (e + 1)) *
        (2 ^ expFn a * ((encA a).length + 1) ^ (e + 1)) := by
      rw [hsplit]
      calc 2 ^ expFn a * 2 ^ ((e + 1) * Nat.size ((encA a).length + 1)) * 2 ^ Nat.size C_tr
          ≤ 2 ^ expFn a * (3 ^ (e + 1) * ((encA a).length + 1) ^ (e + 1)) * (2 * C_tr + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hC
        _ = ((2 * C_tr + 1) * 3 ^ (e + 1)) * (2 ^ expFn a * ((encA a).length + 1) ^ (e + 1)) := by
            ring
    have hR : (ℓ a : ℝ) ≤ (((2 * C_tr + 1) * 3 ^ (e + 1) : ℕ) : ℝ) *
        (((2 : ℝ) ^ expFn a) * (((encA a).length : ℝ) + 1) ^ (e + 1)) := by exact_mod_cast hnat
    have he := hexp_le (μA a)
    have hfac := mul_le_mul_of_nonneg_right he
      (by positivity : (0 : ℝ) ≤ (((encA a).length : ℝ) + 1) ^ (e + 1))
    have hmul := mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg ((2 * C_tr + 1) * 3 ^ (e + 1)))
    refine hR.trans (hmul.trans_eq ?_)
    push_cast; ring
  -- Completeness of `V` within witness length `ℓ a`
  have hV_complete : ∀ a, MultiTapeTM.indicator A a = target →
      ∃ w : List Bool, w.length = ℓ a ∧ V (a, w) = true := by
    intro a ha
    obtain ⟨coins, hcoins_le, hcoins_det, hhalt, hout, hagg⟩ := hcomplete a ha
    let g : List Bool → Bool := fun w => decide (w ∈ encB '' B)
    let raw := (oracleExecTrace machine g coins (machine.initialConfig (encA a))).1
    let auxOf (q : List Bool) (ans : Bool) : List Bool :=
      if hq : ∃ y : β, encB y = q then
        let y := hq.choose
        if hy : y ∈ B then
          let cert := Classical.choose ((hBy y).mp hy)
          let tL := cLy * ((encB y).length + Tℓy y + 1)
          let tV := cVy * (Tvy (y, cert) + 1)
          delimit cert ++ delimit (List.replicate tL false) ++ List.replicate tV false
        else
          let cert := Classical.choose ((hBn y).mp hy)
          let tL := cLn * ((encB y).length + Tℓn y + 1)
          let tV := cVn * (Tvn (y, cert) + 1)
          delimit cert ++ delimit (List.replicate tL false) ++ List.replicate tV false
      else []
    let ts := liftTraceWithAux auxOf raw
    have hmatch : traceMatchesMachine machine target (encA a) ts = true :=
      traceMatchesFrom_complete machine g target auxOf coins (machine.initialConfig (encA a))
        hhalt hout
    have htok_all : ts.all (verifyOneToken requireDet tmLy tmVy tmLn tmVn) = true := by
      rw [List.all_eq_true]
      intro tok htok
      have hraw_mem :
          (∀ c, tok = .inl c → .inl c ∈ raw) ∧
          (∀ c q ans aux, tok = .inr (c, q, ans, aux) →
            .inr (c, q, ans) ∈ raw ∧ aux = auxOf q ans) := by
        have hlift : ∀ l, tok ∈ liftTraceWithAux auxOf l →
            (∀ c, tok = .inl c → .inl c ∈ l) ∧
            (∀ c q ans aux, tok = .inr (c, q, ans, aux) →
              .inr (c, q, ans) ∈ l ∧ aux = auxOf q ans) := by
          intro l hl
          induction l with
          | nil => cases hl
          | cons e l ih =>
            rcases e with c₀ | ⟨c₀, q₀, a₀⟩
            · simp only [liftTraceWithAux, List.mem_cons] at hl
              rcases hl with rfl | hl
              · exact ⟨fun _ h => by cases h; exact List.mem_cons_self ..,
                  fun _ _ _ _ h => by cases h⟩
              · obtain ⟨h1, h2⟩ := ih hl
                exact ⟨fun c hc => List.mem_cons_of_mem _ (h1 c hc),
                  fun c q a u hu =>
                    ⟨List.mem_cons_of_mem _ (h2 c q a u hu).1, (h2 c q a u hu).2⟩⟩
            · simp only [liftTraceWithAux, List.mem_cons] at hl
              rcases hl with rfl | hl
              · exact ⟨(fun _ h => by cases h),
                  (fun _ _ _ _ h => by
                    rcases Sum.inr.inj h with ⟨rfl, rfl, rfl, rfl⟩
                    exact ⟨List.mem_cons_self .., rfl⟩)⟩
              · obtain ⟨h1, h2⟩ := ih hl
                exact ⟨fun c hc => List.mem_cons_of_mem _ (h1 c hc),
                  fun c q a u hu =>
                    ⟨List.mem_cons_of_mem _ (h2 c q a u hu).1, (h2 c q a u hu).2⟩⟩
        exact hlift raw htok
      have hcoin_raw : ∀ (e : Bool ⊕ (Bool × List Bool × Bool)), e ∈ raw →
          (match e with | .inl c => c | .inr (c, _, _) => c) ∈ coins := by
        have haux : ∀ (cs : List Bool) (cfg : Config k Bool State Unit (encA a)) e,
            e ∈ (oracleExecTrace machine g cs cfg).1 →
            (match e with | .inl c => c | .inr (c, _, _) => c) ∈ cs := by
          intro cs
          induction cs with
          | nil => intro _ _ he; cases he
          | cons b cs ih =>
            intro cfg e he
            simp only [oracleExecTrace] at he
            cases hs : cfg.tapes.state with
            | none => simp [hs] at he
            | some st =>
              rw [hs] at he; dsimp only at he
              cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
                  cfg.answerSymbols b with
              | step action sym move =>
                rw [ht] at he
                rcases List.mem_cons.mp he with rfl | he'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (ih _ _ he')
              | query op next =>
                cases op; rw [ht] at he
                rcases List.mem_cons.mp he with rfl | he'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (ih _ _ he')
        exact haux coins (machine.initialConfig (encA a))
      have hans_raw : ∀ c q ans, .inr (c, q, ans) ∈ raw → ans = g q := by
        have haux : ∀ (cs : List Bool) (cfg : Config k Bool State Unit (encA a)) c q ans,
            .inr (c, q, ans) ∈ (oracleExecTrace machine g cs cfg).1 → ans = g q := by
          intro cs
          induction cs with
          | nil => intro _ _ _ _ he; cases he
          | cons b cs ih =>
            intro cfg c q ans he
            simp only [oracleExecTrace] at he
            cases hs : cfg.tapes.state with
            | none => simp [hs] at he
            | some st =>
              rw [hs] at he; dsimp only at he
              cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
                  cfg.answerSymbols b with
              | step action sym move =>
                rw [ht] at he
                rcases List.mem_cons.mp he with h | he'
                · cases h
                · exact ih _ _ _ _ he'
              | query op next =>
                cases op; rw [ht] at he
                rcases List.mem_cons.mp he with h | he'
                · cases h; rfl
                · exact ih _ _ _ _ he'
        exact haux coins (machine.initialConfig (encA a))
      rcases tok with c | ⟨c, q, ans, aux⟩
      · have hmem := hraw_mem.1 c rfl
        have hc : requireDet = true → c = false := fun hr => hcoins_det hr c (hcoin_raw _ hmem)
        cases requireDet <;> simp [verifyOneToken, hc]
      · obtain ⟨hmem, rfl⟩ := hraw_mem.2 c q ans aux rfl
        have hc : requireDet = true → c = false := fun hr => hcoins_det hr c (hcoin_raw _ hmem)
        have hcoinOk : ((!requireDet) || (!c)) = true := by
          cases requireDet <;> simp [hc]
        have hq_in_log : q ∈ (oracleQueryLog machine g coins (encA a)).map Prod.fst := by
          rw [oracleQueryLog, ← oracleExecTrace_filterMap_eq_oracleQueryLogFrom]
          refine List.mem_map.mpr ⟨(q, ans), ?_, rfl⟩
          exact List.mem_filterMap.mpr ⟨.inr (c, q, ans), hmem, rfl⟩
        have hq_ex : ∃ y : β, encB y = q := hvalid_all a coins q hcoins_det hq_in_log
        set y := hq_ex.choose with hy_def
        have hy_eq : encB y = q := hq_ex.choose_spec
        have hans_eq : ans = decide (y ∈ B) := by
          rw [hans_raw c q ans hmem]
          simp only [g, ← hy_eq]
          exact decide_eq_decide.mpr
            ⟨fun ⟨y', hy', heq⟩ => encB.injective heq ▸ hy', fun hyB => ⟨y, hyB, rfl⟩⟩
        simp only [verifyOneToken, hcoinOk, Bool.true_and, auxOf, hq_ex, ↓reduceDIte, ← hy_def]
        by_cases hyB : y ∈ B
        · have hans_t : ans = true := by simp [hans_eq, hyB]
          simp only [hyB, hans_t, ↓reduceDIte, ↓reduceIte, List.append_assoc,
            undelimit_delimit_append, dropDelimited_delimit_append, Bool.and_eq_true,
            decide_eq_true_eq]
          set cert := Classical.choose ((hBy y).mp hyB)
          have hcert := Classical.choose_spec ((hBy y).mp hyB)
          constructor
          · rw [runClosedCoins_ofDeterministic, List.length_replicate, ← hy_eq,
              ((htmLy y).runFrom_of_le le_rfl).2, encBits_apply, hcert.1]
          · rw [runClosedCoins_ofDeterministic, List.length_replicate, ← hy_eq]
            have h := ((htmVy (y, cert)).runFrom_of_le le_rfl).2
            rw [encProd_apply, encBits_apply, encBool_apply, hcert.2] at h
            exact h
        · have hans_f : ans = false := by simp [hans_eq, hyB]
          simp only [hyB, hans_f, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
            undelimit_delimit_append, dropDelimited_delimit_append, Bool.and_eq_true,
            decide_eq_true_eq]
          set cert := Classical.choose ((hBn y).mp hyB)
          have hcert := Classical.choose_spec ((hBn y).mp hyB)
          constructor
          · rw [runClosedCoins_ofDeterministic, List.length_replicate, ← hy_eq,
              ((htmLn y).runFrom_of_le le_rfl).2, encBits_apply, hcert.1]
          · rw [runClosedCoins_ofDeterministic, List.length_replicate, ← hy_eq]
            have h := ((htmVn (y, cert)).runFrom_of_le le_rfl).2
            rw [encProd_apply, encBits_apply, encBool_apply, hcert.2] at h
            exact h
    have haux_len_le : ∀ q ans,
        (2 * (auxOf q ans).length + 2 * q.length + 6 : ℝ) ≤
          (C_q : ℝ) * ((if h : ∃ y : β, encB y = q then T_B h.choose else 0) + 1) +
            2 * q.length := by
      intro q ans
      by_cases hq : ∃ y : β, encB y = q
      · set y := hq.choose with hy_def
        have hy_eq : encB y = q := hq.choose_spec
        have hTB0 : 0 ≤ T_B y := hTB_nn y
        simp only [auxOf, hq, ↓reduceDIte, ← hy_def]
        by_cases hyB : y ∈ B
        · simp only [hyB, ↓reduceDIte]
          set cert := Classical.choose ((hBy y).mp hyB)
          have hcert := Classical.choose_spec ((hBy y).mp hyB)
          have hclen : cert.length ≤ cLy_len * (Tℓy y + 1) := by
            rw [hcert.1]; simpa only [encUnary_apply, List.length_replicate] using hLy_len y
          have htB := hty y cert hcert.1
          have hlen_nat : (delimit cert ++
              delimit (List.replicate (cLy * ((encB y).length + Tℓy y + 1)) false) ++
              List.replicate (cVy * (Tvy (y, cert) + 1)) false).length ≤
              2 * cLy_len * (Tℓy y + 1) + 2 * cLy * ((encB y).length + Tℓy y + 1) +
                cVy * (Tvy (y, cert) + 1) + 2 := by
            simp only [List.length_append, length_delimit, List.length_replicate]; nlinarith
          have h1 : (2 * (delimit cert ++
              delimit (List.replicate (cLy * ((encB y).length + Tℓy y + 1)) false) ++
              List.replicate (cVy * (Tvy (y, cert) + 1)) false).length + 6 : ℕ) ≤
              (4 * cLy_len + 4 * cLy + 2 * cVy + 4) * ((encB y).length + Tℓy y + Tvy (y, cert)) +
                (4 * cLy_len + 4 * cLy + 2 * cVy + 14) := by
            nlinarith
          have h1R : ((2 * (delimit cert ++
              delimit (List.replicate (cLy * ((encB y).length + Tℓy y + 1)) false) ++
              List.replicate (cVy * (Tvy (y, cert) + 1)) false).length + 6 : ℕ) : ℝ) ≤
              ((4 * cLy_len + 4 * cLy + 2 * cVy + 4 : ℕ) : ℝ) *
                (((encB y).length + Tℓy y + Tvy (y, cert) : ℕ) : ℝ) +
              ((4 * cLy_len + 4 * cLy + 2 * cVy + 14 : ℕ) : ℝ) := by exact_mod_cast h1
          have hCqR : (((4 * cLy_len + 4 * cLy + 2 * cVy + 4) * (cy + 1) +
              (4 * cLy_len + 4 * cLy + 2 * cVy + 14) : ℕ) : ℝ) ≤ C_q := by exact_mod_cast hCq_y
          push_cast at h1R hCqR htB ⊢
          nlinarith
        · simp only [hyB, ↓reduceDIte]
          set cert := Classical.choose ((hBn y).mp hyB)
          have hcert := Classical.choose_spec ((hBn y).mp hyB)
          have hclen : cert.length ≤ cLn_len * (Tℓn y + 1) := by
            rw [hcert.1]; simpa only [encUnary_apply, List.length_replicate] using hLn_len y
          have htB := htn y cert hcert.1
          have hlen_nat : (delimit cert ++
              delimit (List.replicate (cLn * ((encB y).length + Tℓn y + 1)) false) ++
              List.replicate (cVn * (Tvn (y, cert) + 1)) false).length ≤
              2 * cLn_len * (Tℓn y + 1) + 2 * cLn * ((encB y).length + Tℓn y + 1) +
                cVn * (Tvn (y, cert) + 1) + 2 := by
            simp only [List.length_append, length_delimit, List.length_replicate]; nlinarith
          have h1 : (2 * (delimit cert ++
              delimit (List.replicate (cLn * ((encB y).length + Tℓn y + 1)) false) ++
              List.replicate (cVn * (Tvn (y, cert) + 1)) false).length + 6 : ℕ) ≤
              (4 * cLn_len + 4 * cLn + 2 * cVn + 4) * ((encB y).length + Tℓn y + Tvn (y, cert)) +
                (4 * cLn_len + 4 * cLn + 2 * cVn + 14) := by
            nlinarith
          have h1R : ((2 * (delimit cert ++
              delimit (List.replicate (cLn * ((encB y).length + Tℓn y + 1)) false) ++
              List.replicate (cVn * (Tvn (y, cert) + 1)) false).length + 6 : ℕ) : ℝ) ≤
              ((4 * cLn_len + 4 * cLn + 2 * cVn + 4 : ℕ) : ℝ) *
                (((encB y).length + Tℓn y + Tvn (y, cert) : ℕ) : ℝ) +
              ((4 * cLn_len + 4 * cLn + 2 * cVn + 14 : ℕ) : ℝ) := by exact_mod_cast h1
          have hCqR : (((4 * cLn_len + 4 * cLn + 2 * cVn + 4) * (cn + 1) +
              (4 * cLn_len + 4 * cLn + 2 * cVn + 14) : ℕ) : ℝ) ≤ C_q := by exact_mod_cast hCq_n
          push_cast at h1R hCqR htB ⊢
          nlinarith
      · simp only [auxOf, hq, ↓reduceDIte, List.length_nil, Nat.cast_zero, mul_zero, zero_add]
        have hCq : (6 : ℝ) ≤ C_q := by exact_mod_cast hCq_6
        linarith
    have hts_len_R : ((encTraceList ts).length : ℝ) ≤
        (C_q : ℝ) * (((oracleQueryLog machine g coins (encA a)).map fun qa =>
          if h : ∃ y : β, encB y = qa.1 then T_B h.choose else 0).sum) +
        ((C_q + 2 : ℕ) : ℝ) * raw.length +
        2 * ((raw.map fun | .inl _ => 0 | .inr (_, q, _) => q.length).sum : ℕ) := by
      rw [oracleQueryLog, ← oracleExecTrace_filterMap_eq_oracleQueryLogFrom]
      exact length_encTraceList_liftTraceWithAux_le encB T_B auxOf C_q haux_len_le raw
    have hraw_len : raw.length ≤ stepBound a :=
      (length_oracleExecTrace_le machine g coins (machine.initialConfig (encA a))).trans hcoins_le
    have hq_sum : (raw.map fun | .inl _ => 0 | .inr (_, q, _) => q.length).sum ≤ stepBound a := by
      have h := sum_queryLength_oracleExecTrace_le machine g coins (machine.initialConfig (encA a))
      simp only [MultiTapeMachine.initialConfig, List.length_nil, zero_add] at h
      exact h.trans hcoins_le
    have hframe_le : (delimit (encTraceList ts)).length ≤ ℓ a := by
      rw [length_delimit]
      exact (trace_frame_len_bound hts_len_R hagg (hstep a) hraw_len hq_sum (hexp_ge (μA a))
        hCtr_ge).trans (hℓ_ge a)
    let pad := List.replicate (ℓ a - (delimit (encTraceList ts)).length) false
    let w := delimit (encTraceList ts) ++ pad
    refine ⟨w, ?_, ?_⟩
    · simp only [w, pad, List.length_append, List.length_replicate]; omega
    · change (validTraceBool (undelimit w) &&
        traceMatchesMachine machine target (encA a) (parseTrace (undelimit w)) &&
        (parseTrace (undelimit w)).all (verifyOneToken requireDet tmLy tmVy tmLn tmVn)) = true
      have hu : undelimit w = encTraceList ts := undelimit_delimit_append _ _
      rw [hu, validTraceBool_encTraceList, parseTrace_encTraceList, hmatch, htok_all]
      rfl
  -- Assemble `NondetDecidableInExpTime` with opaque constant `M_ℓ` to keep arithmetic fast
  obtain ⟨M_ℓ, hM_ℓ⟩ : ∃ M_ℓ : ℕ, ∀ a,
      (ℓ a : ℝ) ≤ (M_ℓ : ℝ) * (2 ^ (δ' * μA a) * ((encA a).length + 1) ^ (e + 1)) :=
    ⟨2 * (2 * C_tr + 1) * 3 ^ (e + 1), hℓ_le⟩
  let E_tot : ℕ := max dexp (dExpLen + e + 1) + 1
  let K_tot : ℕ := Cexp + (cExpLen + 2) * M_ℓ + 8
  refine ⟨E_tot, ℓ, V, _, _, _, _, K_tot, hℓO, hV_lin, fun a w hw => ?_, fun a => ?_⟩
  · have hExpLen_a : expFull a ≤ cExpLen * ((encA a).length + 1) ^ dExpLen := by
      have := hExpLen_le a
      simpa only [encUnary_apply, List.length_replicate] using this
    have hpair_len : (encProd encA encBits (a, w)).length = 2 * (encA a).length + 1 + ℓ a := by
      rw [length_encProd, encBits_apply, hw]
    rw [hpair_len]
    simpa only [Nat.cast_add, K_tot, E_tot, ℓ] using
      simulate_oracle_time_bound hδ'_nn (hTexp_le a) hExpLen_a (hM_ℓ a)
  · exact ⟨fun ha => hV_complete a ha, fun ⟨w, _, hVw⟩ => hV_sound a w hVw⟩

private theorem list_sum_map_ite_eq_filterMap {α γ : Type*} (l : List α)
    (p : α → Bool) (q : α → γ) (f : γ → ℝ) :
    (l.map fun x => if p x then f (q x) else 0).sum =
      ((l.filterMap fun x => if p x then some (q x) else none).map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h, ih]

open Classical in
private theorem simulate_fineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary) (hTB_nn : ∀ y, 0 ≤ T_B y)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : FineGrainedOracleReduction A encA μA B encB T_B δ) (target : Bool) :
    NondetDecidableInExpTime {a | MultiTapeTM.indicator A a = target} encA μA δ' := by
  classical
  have := R.finite_state
  let g : List Bool → Bool := fun w => decide (w ∈ encB '' B)
  have hhalt_det : ∀ a,
      (oracleExecTrace R.machine g (List.replicate (R.stepBound a) false)
        (R.machine.initialConfig (encA a))).2.tapes.state = none ∧
      (oracleExecTrace R.machine g (List.replicate (R.stepBound a) false)
        (R.machine.initialConfig (encA a))).2.tapes.output =
        [MultiTapeTM.indicator A a] := by
    intro a
    have hrep := replayConfig_oracleReplies_eq_oracleExecTrace_replicate_false
      R.machine g (R.stepBound a) (encA a)
    have hdec := R.halts_and_decides a
    exact ⟨hrep.1.symm.trans hdec.1, hrep.2.symm.trans hdec.2⟩
  refine simulate_oracle_reduction_core hμ_pt hTB_nn hδ_lt hδ'_nn hB_yes hB_no
    R.machine true target R.stepBound_le ?_ ?_ ?_
  · intro a coins hdet
    dsimp only
    intro hhalt hout
    have hrep : coins = List.replicate coins.length false :=
      List.eq_replicate_iff.mpr ⟨rfl, hdet rfl⟩
    rw [hrep] at hhalt hout
    have heq := oracleExecTrace_replicate_halted_eq R.machine g
      coins.length (R.stepBound a) (R.machine.initialConfig (encA a)) hhalt (hhalt_det a).1
    rw [heq, (hhalt_det a).2] at hout
    exact List.singleton_inj.mp hout
  · intro a coins q hdet hq
    have hrep : coins = List.replicate coins.length false :=
      List.eq_replicate_iff.mpr ⟨rfl, hdet rfl⟩
    rw [hrep] at hq
    have hpre := oracleExecTrace_replicate_prefix R.machine g
      coins.length (R.stepBound a) (R.machine.initialConfig (encA a)) (hhalt_det a).1
    rw [oracleQueryLog, ← oracleExecTrace_filterMap_eq_oracleQueryLogFrom] at hq
    obtain ⟨pair, hp_mem, rfl⟩ := List.mem_map.mp hq
    obtain ⟨e, he_mem, he_eq⟩ := List.mem_filterMap.mp hp_mem
    have hmem_log : pair ∈ oracleQueryLog R.machine g (List.replicate (R.stepBound a) false)
        (encA a) := by
      rw [oracleQueryLog, ← oracleExecTrace_filterMap_eq_oracleQueryLogFrom]
      exact List.mem_filterMap.mpr ⟨e, hpre.subset he_mem, he_eq⟩
    rw [oracleQueryLog_replicate_false] at hmem_log
    obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hmem_log
    dsimp only at hi_eq
    split_ifs at hi_eq with hq_isSome
    have hfst : R.machine.pendingRequest
        (R.machine.replayPrefix (encA a) (R.machine.oracleReplies g (R.stepBound a) (encA a)) i) =
        pair.1 := congrArg Prod.fst (Option.some.inj hi_eq)
    rw [← hfst]
    exact R.queries_valid a i (List.mem_range.mp hi_mem) hq_isSome
  · intro a ha
    refine ⟨List.replicate (R.stepBound a) false, by simp,
      fun _ b hb => List.eq_of_mem_replicate hb,
      (hhalt_det a).1, ?_, ?_⟩
    · rw [(hhalt_det a).2, ha]
    · rw [oracleQueryLog_replicate_false]
      have hsum := list_sum_map_ite_eq_filterMap (List.range (R.stepBound a))
        (fun i => (R.machine.pendingQuery (R.machine.replayPrefix (encA a)
          (R.machine.oracleReplies g (R.stepBound a) (encA a)) i)).isSome)
        (fun i => (R.machine.pendingRequest (R.machine.replayPrefix (encA a)
          (R.machine.oracleReplies g (R.stepBound a) (encA a)) i),
          (R.machine.oracleReplies g (R.stepBound a) (encA a)).getD i false))
        (fun qa => if h : ∃ y : β, encB y = qa.1 then T_B h.choose else 0)
      dsimp only at hsum ⊢
      rw [← hsum]
      exact R.aggregate_cost_le a

/-- **Unconditional constructive `NTIME` simulation of adaptive deterministic fine-grained Turing
reductions** [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]: if `A` has an adaptive
deterministic fine-grained Turing reduction to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ`,
then `A` is in `NondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`). -/
theorem nondetDecidableInExpTime_of_fineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary) (hTB_nn : ∀ y, 0 ≤ T_B y)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : FineGrainedOracleReduction A encA μA B encB T_B δ) :
    NondetDecidableInExpTime A encA μA δ' := by
  classical
  have hset : {a | MultiTapeTM.indicator A a = true} = A := by ext a; simp [MultiTapeTM.indicator]
  exact hset ▸ simulate_fineGrainedOracleReduction hμ_pt hTB_nn hδ_lt hδ'_nn hB_yes hB_no R true

/-- **Unconditional constructive `coNTIME` simulation of adaptive deterministic fine-grained Turing
reductions** [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]: if `A` has an adaptive
deterministic fine-grained Turing reduction to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ`,
then `A` is in `CoNondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`). -/
theorem coNondetDecidableInExpTime_of_fineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary) (hTB_nn : ∀ y, 0 ≤ T_B y)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : FineGrainedOracleReduction A encA μA B encB T_B δ) :
    CoNondetDecidableInExpTime A encA μA δ' := by
  classical
  have hset : {a | MultiTapeTM.indicator A a = false} = Aᶜ := by ext a; simp [MultiTapeTM.indicator]
  change NondetDecidableInExpTime Aᶜ encA μA δ'
  exact hset ▸ simulate_fineGrainedOracleReduction hμ_pt hTB_nn hδ_lt hδ'_nn hB_yes hB_no R false

/-- **Unconditional constructive `coNTIME` simulation of adaptive zero-error fine-grained Turing
reductions** [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]: if `A` has an adaptive
zero-error fine-grained Turing reduction to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ` (with one
good halting coin sequence per instance, `ZeroErrorFineGrainedOracleReduction.exists_good_coins`),
then `A` is in `CoNondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`). -/
theorem coNondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary) (hTB_nn : ∀ y, 0 ≤ T_B y)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : ZeroErrorFineGrainedOracleReduction A encA μA B encB T_B δ) :
    CoNondetDecidableInExpTime A encA μA δ' := by
  classical
  have := R.finite_state
  have hset : {a | MultiTapeTM.indicator A a = false} = Aᶜ := by
    ext a; simp [MultiTapeTM.indicator]
  change NondetDecidableInExpTime Aᶜ encA μA δ'
  rw [← hset]
  refine simulate_oracle_reduction_core hμ_pt hTB_nn hδ_lt hδ'_nn hB_yes hB_no
    R.machine false false R.stepBound_le ?_ ?_ ?_
  · intro a coins _
    dsimp only
    intro hhalt hout
    rw [oracleExecTrace_snd_eq_interpret_runConfigFromCoins] at hhalt hout
    have heq := R.zero_error_sound a coins hhalt
    rw [heq] at hout
    exact List.singleton_inj.mp hout
  · intro a coins q _ hq
    exact R.queries_valid_all a coins q hq
  · intro a ha
    obtain ⟨coins, hlen, hhalt, hagg⟩ := R.exists_good_coins a
    have hhalt' : (oracleExecTrace R.machine (fun w => decide (w ∈ encB '' B)) coins
        (R.machine.initialConfig (encA a))).2.tapes.state = none := by
      rw [oracleExecTrace_snd_eq_interpret_runConfigFromCoins]; exact hhalt
    have hout' : (oracleExecTrace R.machine (fun w => decide (w ∈ encB '' B)) coins
        (R.machine.initialConfig (encA a))).2.tapes.output = [false] := by
      rw [oracleExecTrace_snd_eq_interpret_runConfigFromCoins, R.zero_error_sound a coins hhalt, ha]
    exact ⟨coins, hlen, (fun h => False.elim (Bool.false_ne_true h)), hhalt', hout', hagg⟩

private theorem not_NSETH_of_forall_coNondetDecidableInExpTime {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ε : ℝ, 0 < ε → 1 - δ < 1 - ε → 0 ≤ 1 - ε →
      ∀ k : ℕ, CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε)) :
    ¬NSETH := by
  intro hNSETH
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have h1_lt : 1 - δ < 1 - ε := by
    have : ε ≤ δ / 2 := min_le_left _ _
    linarith
  have h1_nn : 0 ≤ 1 - ε := by
    have : ε ≤ 1 / 2 := min_le_right _ _
    linarith
  obtain ⟨k, hk⟩ := hNSETH ε hε_pos
  exact hk (h ε hε_pos h1_lt h1_nn k)

/-- Contrapositive corollary of `coNondetDecidableInExpTime_of_fineGrainedOracleReduction`
matching the `NSETH` non-reducibility formulation of
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]: deterministic adaptive fine-grained Turing
reductions from every `KSAT k` at rate `1 - δ` (`δ > 0`) to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)`
imply `¬NSETH`.

**Refutation status.** Because `Cslib.Complexity.CountingNativeEndpoint.not_SETH` combined with
`Cslib.Complexity.SETH_of_NSETH` already proves `¬NSETH` unconditionally on `main`, this corollary
holds regardless of its reduction hypothesis; the substantive unconditional result is
`Cslib.Complexity.coNondetDecidableInExpTime_of_fineGrainedOracleReduction`. -/
theorem not_NSETH_of_fineGrainedOracleReduction_to_NTIME_inter_coNTIME {β : Type}
    {encB : β ↪ List Bool} {B : Set β} {T_B : β → ℝ} (hTB_nn : ∀ y, 0 ≤ T_B y)
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    {δ : ℝ} (hδ : 0 < δ)
    (hred : ∀ k : ℕ, FineGrainedOracleReduction (KSAT k) encCNF CNF.numVars B encB T_B (1 - δ)) :
    ¬NSETH :=
  not_NSETH_of_forall_coNondetDecidableInExpTime hδ fun _ _ h1_lt h1_nn k =>
    coNondetDecidableInExpTime_of_fineGrainedOracleReduction
      SAT.computableInPolyTime_numVars hTB_nn h1_lt h1_nn hB_yes hB_no (hred k)

/-- Contrapositive corollary of `coNondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction`
matching the zero-error `NSETH` non-reducibility formulation of
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]: adaptive zero-error fine-grained Turing
reductions from every `KSAT k` at rate `1 - δ` (`δ > 0`) to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)`
imply `¬NSETH`.

**Refutation status.** Because `Cslib.Complexity.CountingNativeEndpoint.not_SETH` combined with
`Cslib.Complexity.SETH_of_NSETH` already proves `¬NSETH` unconditionally on `main`, this corollary
holds regardless of its reduction hypothesis; the substantive unconditional result is
`Cslib.Complexity.coNondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction`. -/
theorem not_NSETH_of_zeroErrorFineGrainedOracleReduction_to_NTIME_inter_coNTIME {β : Type}
    {encB : β ↪ List Bool} {B : Set β} {T_B : β → ℝ} (hTB_nn : ∀ y, 0 ≤ T_B y)
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    {δ : ℝ} (hδ : 0 < δ)
    (hred : ∀ k : ℕ,
      ZeroErrorFineGrainedOracleReduction (KSAT k) encCNF CNF.numVars B encB T_B (1 - δ)) :
    ¬NSETH :=
  not_NSETH_of_forall_coNondetDecidableInExpTime hδ fun _ _ h1_lt h1_nn k =>
    coNondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction
      SAT.computableInPolyTime_numVars hTB_nn h1_lt h1_nn hB_yes hB_no (hred k)

end OracleTrace

end Cslib.Complexity
