/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.InteractiveCoding.BinarySim
public import CslibFrontier.Computability.Communication.InteractiveCoding.Model
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import CslibFrontier.Probability.Coding.SymmetricChannel
public import CslibFrontier.Probability.Product
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Stochastic interactive coding over the binary and q-ary symmetric channels

This module formalizes stochastic interactive execution of fixed-schedule `NoisyProtocol`s over
memoryless binary symmetric channels (`Cslib.BitString.bscNoise`) and `q`-ary symmetric channels
(`Cslib.Code.qaryNoise`), and proves Schulman's constant-rate interactive coding theorems
[Schulman1992; Schulman1993; Schulman1996]:

1. **Direct binary `BSC_p` coding for `0 ≤ p < 1/8`** (`exists_bsc_interactiveCoding_lt_eighth`):
   combining Braverman-Rao Theorem 2 (`exists_binary_interactiveCoding`) with the Hoeffding tail
   on `bscNoise` (`bscNoise_toOuterMeasure_lt_weight_toReal_le`) gives `C * (p.depth + 1)` bits
   and failure probability at most `exp (-((1/8 - p)^2 / 2) * (C * (p.depth + 1)))`.
2. **Schulman's full `BSC_p` coding for every `0 ≤ p < 1/2`** (`exists_bsc_interactiveCoding` and
   `exists_bsc_interactiveCoding_le_delta`): concatenating Braverman-Rao Theorem 1
   (`exists_constAlphabet_interactiveCoding` at `ε = 1/8`) with a constant-length binary
   repetition inner code (`exists_repBlockCode_bscNoise_le`, decoded coordinatewise by
   `Cslib.strictMajority`), bounding single-block decoding error by `1/16` via Hoeffding plus a
   union bound, and applying the multiplicative Chernoff bound
   (`Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`) over the independent block errors
   yields constant-rate binary simulation with error probability
   `≤ exp (-c * (C * (2 * p.depth + 1)))` (and `≤ δ` for any target `δ > 0` via depth padding).
3. **q-ary symmetric channel coding for `0 ≤ p < 1/4`** (`exists_qary_interactiveCoding`):
   embedding Braverman-Rao Theorem 1 into `ZMod (q + 1)` via `NoisyProtocol.mapAlphabet` and
   applying the large-deviation upper tail `qaryNoise_le_hammingNorm_le_exp` together with
   Bernoulli Pinsker (`two_mul_sq_le_binaryKL`) yields constant-rate `q`-ary simulation with
   error probability `≤ exp (-((1/4 - p)^2 / 2) * (2 * C * p.depth + C))`.

Formal-setting scope conventions matching `ConstAlphabetSim` and `BinarySim`:

* **Transcript vs. leaf label (output convention):** `bscError` and `qaryError` measure the
  probability that either Alice or Bob fails to output the reached leaf label `P₀.run x y` in
  `Protocol X Y Z`; transcript recovery follows immediately by specializing the leaf-label type `Z`
  to root-to-leaf paths (labeling each leaf with its transcript).
* **Maximum actual communication `|π|` vs. structural depth `P₀.depth`:** round lengths
  (`C * (2 * P₀.depth + 1)`, `C₁ * (2 * P₀.depth + 2 * C₂ + 1)`, `C * (P₀.depth + 1)`, and
  `2 * C * P₀.depth + C`) are explicitly bounds in structural tree depth `P₀.depth` (which may
  count branches unreachable by any input pair `(x, y)`) rather than reachable-input communication
  `|π|`.
* **Non-constructive outer codes:** outer adversarial tree-code simulations are non-constructive
  (no polynomial-time claim).

## Main definitions

* `Cslib.Communication.InteractiveCoding.CausalChannel.ofAddNoise`, `.pullbackAlphabet`: additive
  oblivious noise channels and alphabet pullback along an encoder/decoder pair.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.mapAlphabet`: wrap a noisy protocol with
  inner symbol encoding and decoding.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.bscRun`, `.bscError`: stochastic execution
  and error probability over `BSC_p`.
* `Cslib.Communication.InteractiveCoding.NoisyProtocol.qaryRun`, `.qaryError`: stochastic
  execution and error probability over the `q`-ary symmetric channel.

## Main results

* `Cslib.Communication.InteractiveCoding.NoisyProtocol.bscError_le_exp_of_resilientTo`,
  `qaryError_le_exp_of_resilientTo`, `bscError_unrollBlocks_mapAlphabet_le`:
  deterministic-to-stochastic resilience and concatenated block-coding bridges.
* `Cslib.Communication.InteractiveCoding.exists_repBlockCode_bscNoise_le`: repetition inner block
  codes achieving arbitrary error `θ > 0` over `BSC_p` for `0 ≤ p < 1/2`.
* `Cslib.Communication.InteractiveCoding.exists_bsc_interactiveCoding_lt_eighth`: direct binary
  `BSC_p` coding for `p < 1/8`.
* `Cslib.Communication.InteractiveCoding.exists_bsc_interactiveCoding`,
  `exists_bsc_interactiveCoding_le_delta`: Schulman's full `BSC_p` interactive coding theorem for
  every `0 ≤ p < 1/2` [Schulman1992; Schulman1993; Schulman1996].
* `Cslib.Communication.InteractiveCoding.exists_qary_interactiveCoding`: constant-rate `q`-ary
  symmetric channel interactive coding for `0 ≤ p < 1/4`.

## References

* [L. J. Schulman, *Communication on Noisy Channels: A Coding Theorem for Computation*]
  [Schulman1992].
* [L. J. Schulman, *Deterministic Coding for Interactive Communication*][Schulman1993].
* [L. J. Schulman, *Coding for Interactive Communication*][Schulman1996].
* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Theorems 1 and 2.
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Section 2.1.
* In-repo dependencies built upon:
  `CslibFrontier.Computability.Communication.InteractiveCoding.Model`,
  `CslibFrontier.Computability.Communication.InteractiveCoding.ConstAlphabetSim`,
  `CslibFrontier.Computability.Communication.InteractiveCoding.BinarySim`,
  `CslibFrontier.Foundations.Data.BitString.Basic`,
  `CslibFrontier.Foundations.Data.BitString.Threshold`,
  `CslibFrontier.Probability.BitString.BinarySymmetricChannel`,
  `CslibFrontier.Probability.Product`,
  `CslibFrontier.Probability.Product.Reindex`,
  `CslibFrontier.Probability.Product.Split`,
  `CslibFrontier.Probability.PMF.ToReal`, and
  `CslibFrontier.Tactic.LinarithCast` (Samuel Schlesinger);
  `CslibFrontier.Probability.Coding.SymmetricChannel` (Sam McGuire, Brandon Weeks);
  `CslibFrontier.Probability.Chernoff` (Samuel Schlesinger, Edward Lockhart);
  `CslibFrontier.Probability.PMF.Event` (Josha Dekker, Devon Tuma, Kexing Ying,
  Samuel Schlesinger, Renfei Zhou);
  `CslibFrontier.Probability.PMF.Union` (Samuel Schlesinger, Renfei Zhou).
-/

public section

namespace Cslib.Communication.InteractiveCoding

open Finset Cslib.BitString Cslib.Code Cslib.Probability
open scoped unitInterval

/-! ### Additive oblivious noise channels and alphabet adapters -/

namespace CausalChannel

variable {γ γ₁ γ₂ : Type*} {R : ℕ}

/-- Oblivious causal channel adding noise `e t` at round `t`. -/
def ofAddNoise [Add γ] (e : Fin R → γ) : CausalChannel γ R :=
  CausalChannel.ofOblivious fun t s => s + e t

/-- Coordinate formula for `CausalChannel.ofAddNoise`. -/
@[simp, scoped grind =]
theorem ofAddNoise_corrupt [Add γ] (e : Fin R → γ) (t : Fin R) (pref : Fin (t.val + 1) → γ) :
    (ofAddNoise e).corrupt t pref = pref (Fin.last t.val) + e t := by
  simp [ofAddNoise]

/-- Applying `ofAddNoise e` adds `e` coordinatewise to the transmitted transcript. -/
@[simp, scoped grind =]
theorem apply_ofAddNoise [Add γ] (e : Fin R → γ) (sent : Fin R → γ) (t : Fin R) :
    (ofAddNoise e).apply sent t = sent t + e t := by
  simp [ofAddNoise]

/-- Zero additive noise acts as the identity channel. -/
@[simp, scoped grind =]
theorem ofAddNoise_zero [AddMonoid γ] :
    (ofAddNoise (0 : Fin R → γ) : CausalChannel γ R) = CausalChannel.id := by
  ext t pref
  simp

/-- Pull back a causal channel on `γ₂` to `γ₁` through an encoder `enc` and decoder `dec`. -/
def pullbackAlphabet (enc : γ₁ → γ₂) (dec : γ₂ → γ₁) (ch : CausalChannel γ₂ R) :
    CausalChannel γ₁ R where
  corrupt t pref := dec (ch.corrupt t (enc ∘ pref))

/-- Coordinate formula for `CausalChannel.pullbackAlphabet`. -/
@[scoped grind =]
theorem pullbackAlphabet_corrupt (enc : γ₁ → γ₂) (dec : γ₂ → γ₁) (ch : CausalChannel γ₂ R)
    (t : Fin R) (pref : Fin (t.val + 1) → γ₁) :
    (ch.pullbackAlphabet enc dec).corrupt t pref = dec (ch.corrupt t (enc ∘ pref)) := by
  rfl

/-- Pulling back an oblivious channel composes it coordinatewise with `enc` and `dec`. -/
@[simp, scoped grind =]
theorem pullbackAlphabet_ofOblivious (enc : γ₁ → γ₂) (dec : γ₂ → γ₁) (f : Fin R → γ₂ → γ₂) :
    (CausalChannel.ofOblivious f).pullbackAlphabet enc dec =
      CausalChannel.ofOblivious fun t s => dec (f t (enc s)) := by
  ext t pref
  simp [pullbackAlphabet]

end CausalChannel

namespace NoisyProtocol

variable {X Y γ γ₁ γ₂ Z : Type*} {R : ℕ}

/-- Under additive noise `e` in an additive group, total execution corruptions equal
`hammingNorm e`, independent of the protocol and inputs. -/
@[simp, scoped grind =]
theorem corruptions_run_ofAddNoise [AddGroup γ] [DecidableEq γ] (P : NoisyProtocol X Y γ Z R)
    (e : Fin R → γ) (x : X) (y : Y) :
    (P.run (CausalChannel.ofAddNoise e) x y).corruptions = hammingNorm e := by
  rw [Execution.corruptions_eq, run_received_eq_apply, hammingDist, hammingNorm]
  refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
  rw [CausalChannel.apply_ofAddNoise, ne_eq, ne_eq, eq_comm, add_eq_left]

/-- Under Boolean additive noise `e`, total bit corruptions equal `Cslib.BitString.weight e`. -/
theorem corruptions_run_ofAddNoise_bool (P : NoisyProtocol X Y Bool Z R) (e : Fin R → Bool)
    (x : X) (y : Y) :
    (P.run (CausalChannel.ofAddNoise e) x y).corruptions = weight e := by
  rw [corruptions_run_ofAddNoise, weight_eq_hammingNorm]

/-- Wrap an outer protocol `P` over `γ₁` in an inner symbol encoder `enc : γ₁ → γ₂` and decoder
`dec : γ₂ → γ₁`. -/
def mapAlphabet (P : NoisyProtocol X Y γ₁ Z R) (enc : γ₁ → γ₂) (dec : γ₂ → γ₁) :
    NoisyProtocol X Y γ₂ Z R where
  speaker := P.speaker
  aliceSend t x view := enc (P.aliceSend t x fun j => dec (view j))
  bobSend t y view := enc (P.bobSend t y fun j => dec (view j))
  aliceOutput x view := P.aliceOutput x fun j => dec (view j)
  bobOutput y view := P.bobOutput y fun j => dec (view j)

/-- Relabeling the alphabet preserves the speaker schedule. -/
@[simp, scoped grind =]
theorem mapAlphabet_speaker (P : NoisyProtocol X Y γ₁ Z R) (enc : γ₁ → γ₂) (dec : γ₂ → γ₁)
    (t : Fin R) : (P.mapAlphabet enc dec).speaker t = P.speaker t := by
  rfl

private theorem mapAlphabet_run_transcripts (P : NoisyProtocol X Y γ₁ Z R) (enc : γ₁ → γ₂)
    (dec : γ₂ → γ₁) (ch : CausalChannel γ₂ R) (x : X) (y : Y) :
    ((P.mapAlphabet enc dec).run ch x y).sent =
        enc ∘ (P.run (ch.pullbackAlphabet enc dec) x y).sent ∧
      ((P.mapAlphabet enc dec).run ch x y).received =
        fun t => ch.corrupt t ((enc ∘ (P.run (ch.pullbackAlphabet enc dec) x y).sent) ∘
          Fin.castLE (Nat.succ_le_of_lt t.isLt)) := by
  set ch₁ := ch.pullbackAlphabet enc dec
  set ex₁ := P.run ch₁ x y
  let sent₂ : Fin R → γ₂ := enc ∘ ex₁.sent
  let recv₂ : Fin R → γ₂ := fun t => ch.corrupt t (sent₂ ∘ Fin.castLE (Nat.succ_le_of_lt t.isLt))
  have hdec (t : Fin R) : dec (recv₂ t) = ex₁.received t := by
    change dec (ch.corrupt t (enc ∘ (ex₁.sent ∘ Fin.castLE (Nat.succ_le_of_lt t.isLt)))) = _
    exact (NoisyProtocol.run_received_apply P ch₁ x y t).symm
  exact NoisyProtocol.run_eq_of_eq (P.mapAlphabet enc dec) ch x y
    (sent := sent₂) (received := recv₂)
    (fun t => by
      change enc (ex₁.sent t) = _
      rw [NoisyProtocol.run_sent_apply, mapAlphabet_speaker]
      by_cases hsp : P.speaker t = true
      · rw [ite_eq_left hsp, ite_eq_left hsp]
        exact congrArg enc (congrArg (P.aliceSend t x) (funext fun j => (hdec j.val).symm))
      · rw [ite_eq_right hsp, ite_eq_right hsp]
        exact congrArg enc (congrArg (P.bobSend t y) (funext fun j => (hdec j.val).symm)))
    (fun _ => rfl)

/-- Each transmitted symbol of `P.mapAlphabet enc dec` is `enc` applied to the inner run's sent
symbol. -/
@[scoped grind =]
theorem mapAlphabet_run_sent (P : NoisyProtocol X Y γ₁ Z R) (enc : γ₁ → γ₂) (dec : γ₂ → γ₁)
    (ch : CausalChannel γ₂ R) (x : X) (y : Y) (t : Fin R) :
    ((P.mapAlphabet enc dec).run ch x y).sent t =
      enc ((P.run (ch.pullbackAlphabet enc dec) x y).sent t) :=
  congrFun (mapAlphabet_run_transcripts P enc dec ch x y).1 t

/-- Decoding each received symbol of `P.mapAlphabet enc dec` recovers the inner run's received
symbol. -/
theorem mapAlphabet_run_dec_received (P : NoisyProtocol X Y γ₁ Z R) (enc : γ₁ → γ₂)
    (dec : γ₂ → γ₁) (ch : CausalChannel γ₂ R) (x : X) (y : Y) (t : Fin R) :
    dec (((P.mapAlphabet enc dec).run ch x y).received t) =
      (P.run (ch.pullbackAlphabet enc dec) x y).received t := by
  have h := congrFun (mapAlphabet_run_transcripts P enc dec ch x y).2 t
  rw [h, NoisyProtocol.run_received_apply]
  rfl

scoped grind_pattern mapAlphabet_run_dec_received =>
  ((P.mapAlphabet enc dec).run ch x y).received t

/-- Alice's output in `P.mapAlphabet enc dec` equals her output in the pulled-back inner run. -/
@[simp, scoped grind =]
theorem mapAlphabet_run_aliceOut (P : NoisyProtocol X Y γ₁ Z R) (enc : γ₁ → γ₂) (dec : γ₂ → γ₁)
    (ch : CausalChannel γ₂ R) (x : X) (y : Y) :
    ((P.mapAlphabet enc dec).run ch x y).aliceOut =
      (P.run (ch.pullbackAlphabet enc dec) x y).aliceOut := by
  rw [run_aliceOut, run_aliceOut]
  exact congrArg (P.aliceOutput x)
    (funext fun j => mapAlphabet_run_dec_received P enc dec ch x y j.val)

/-- Bob's output in `P.mapAlphabet enc dec` equals his output in the pulled-back inner run. -/
@[simp, scoped grind =]
theorem mapAlphabet_run_bobOut (P : NoisyProtocol X Y γ₁ Z R) (enc : γ₁ → γ₂) (dec : γ₂ → γ₁)
    (ch : CausalChannel γ₂ R) (x : X) (y : Y) :
    ((P.mapAlphabet enc dec).run ch x y).bobOut =
      (P.run (ch.pullbackAlphabet enc dec) x y).bobOut := by
  rw [run_bobOut, run_bobOut]
  exact congrArg (P.bobOutput y)
    (funext fun j => mapAlphabet_run_dec_received P enc dec ch x y j.val)

/-- When `dec` is a left inverse of `enc`, every corruption in the pulled-back inner run requires a
corruption in the wrapped run. -/
theorem corruptions_run_pullbackAlphabet_le [DecidableEq γ₁] [DecidableEq γ₂]
    (P : NoisyProtocol X Y γ₁ Z R) {enc : γ₁ → γ₂} {dec : γ₂ → γ₁}
    (hinv : Function.LeftInverse dec enc) (ch : CausalChannel γ₂ R) (x : X) (y : Y) :
    (P.run (ch.pullbackAlphabet enc dec) x y).corruptions ≤
      ((P.mapAlphabet enc dec).run ch x y).corruptions := by
  rw [Execution.corruptions_eq, Execution.corruptions_eq, hammingDist, hammingDist]
  refine Finset.card_le_card fun t ht => ?_
  have hne : (P.run (ch.pullbackAlphabet enc dec) x y).sent t ≠
      (P.run (ch.pullbackAlphabet enc dec) x y).received t := (Finset.mem_filter.mp ht).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun heq => hne ?_⟩
  rw [mapAlphabet_run_sent] at heq
  have hdec := congrArg dec heq
  rwa [hinv, mapAlphabet_run_dec_received P enc dec ch x y t] at hdec

/-- Wrapping a `budget`-resilient protocol in an invertible symbol encoding preserves
`budget`-resilience. -/
theorem mapAlphabet_resilientTo [DecidableEq γ₁] [DecidableEq γ₂] {P : NoisyProtocol X Y γ₁ Z R}
    {enc : γ₁ → γ₂} {dec : γ₂ → γ₁} (hinv : Function.LeftInverse dec enc) {f : X → Y → Z}
    {budget : ℕ} (hres : P.ResilientTo f budget) :
    (P.mapAlphabet enc dec).ResilientTo f budget := by
  intro x y ch hcor
  rw [mapAlphabet_run_aliceOut, mapAlphabet_run_bobOut]
  exact hres x y (ch.pullbackAlphabet enc dec)
    ((corruptions_run_pullbackAlphabet_le P hinv ch x y).trans hcor)

/-! ### Stochastic execution over `BSC_p` and the `q`-ary symmetric channel -/

/-- Distribution of executions of a binary protocol `P` over a memoryless binary symmetric channel
`BSC_p`, obtained by sampling independent bit-flip noise `e ← bscNoise p`. -/
noncomputable def bscRun (P : NoisyProtocol X Y Bool Z R) (p : I) (x : X) (y : Y) :
    PMF (Execution Bool Z R) :=
  (bscNoise p).map fun e => P.run (CausalChannel.ofAddNoise e) x y

/-- Explicit pushforward formula for `bscRun`. -/
@[scoped grind =]
theorem bscRun_eq (P : NoisyProtocol X Y Bool Z R) (p : I) (x : X) (y : Y) :
    P.bscRun p x y = (bscNoise p).map fun e => P.run (CausalChannel.ofAddNoise e) x y := by
  rfl

/-- Probability that either Alice or Bob fails to output `f x y` when `P` runs over `BSC_p`. -/
noncomputable def bscError (P : NoisyProtocol X Y Bool Z R) (f : X → Y → Z) (p : I)
    (x : X) (y : Y) : ℝ :=
  ((P.bscRun p x y).toOuterMeasure {ex | ex.aliceOut ≠ f x y ∨ ex.bobOut ≠ f x y}).toReal

/-- Express `bscError` directly as a failure event under `bscNoise p`. -/
@[scoped grind =]
theorem bscError_eq_bscNoise (P : NoisyProtocol X Y Bool Z R) (f : X → Y → Z) (p : I)
    (x : X) (y : Y) :
    P.bscError f p x y =
      ((bscNoise p).toOuterMeasure
        {e : Fin R → Bool |
          (P.run (CausalChannel.ofAddNoise e) x y).aliceOut ≠ f x y ∨
            (P.run (CausalChannel.ofAddNoise e) x y).bobOut ≠ f x y}).toReal := by
  rw [bscError, bscRun, PMF.toOuterMeasure_map_apply]
  rfl

/-- `bscError` is nonnegative. -/
theorem bscError_nonneg (P : NoisyProtocol X Y Bool Z R) (f : X → Y → Z) (p : I) (x : X) (y : Y) :
    0 ≤ P.bscError f p x y :=
  ENNReal.toReal_nonneg

/-- `bscError` is at most one. -/
theorem bscError_le_one (P : NoisyProtocol X Y Bool Z R) (f : X → Y → Z) (p : I) (x : X) (y : Y) :
    P.bscError f p x y ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

/-- A `0`-resilient binary protocol has zero error over the noiseless channel `BSC_0`. -/
theorem bscError_zero_of_resilientTo_zero {P : NoisyProtocol X Y Bool Z R} {f : X → Y → Z}
    (hres : P.ResilientTo f 0) (x : X) (y : Y) : P.bscError f 0 x y = 0 := by
  rw [bscError_eq_bscNoise]
  have hzero : (bscNoise (ι := Fin R) 0).toOuterMeasure
      {e : Fin R → Bool |
        (P.run (CausalChannel.ofAddNoise e) x y).aliceOut ≠ f x y ∨
          (P.run (CausalChannel.ofAddNoise e) x y).bobOut ≠ f x y} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro e hsupp he
    have he0 : e = 0 := funext fun t => by
      have ht : e t ∈ (Cslib.Probability.PMF.coin (0 : I)).support := by
        rw [bscNoise_eq_pi, Cslib.Probability.PMF.mem_support_pi_iff] at hsupp
        exact hsupp t
      rw [PMF.mem_support_iff, Cslib.Probability.PMF.coin_apply] at ht
      cases hval : e t
      · rfl
      · simp [hval] at ht
    subst he0
    have hok := hres x y (CausalChannel.ofAddNoise 0) (by simp)
    exact he.elim (fun h => h hok.1) (fun h => h hok.2)
  rw [hzero, ENNReal.toReal_zero]

/-- **Deterministic-to-BSC bridge**: if `P` is `budget`-resilient on `R` bits and
`R * p ≤ budget + 1`, its `BSC_p` failure probability is at most
`exp (-2 * (budget + 1 - R * p)^2 / R)`. -/
theorem bscError_le_exp_of_resilientTo {P : NoisyProtocol X Y Bool Z R} {f : X → Y → Z}
    {budget : ℕ} (hres : P.ResilientTo f budget) (p : I)
    (hp : (R : ℝ) * (p : ℝ) ≤ (budget : ℝ) + 1) (x : X) (y : Y) :
    P.bscError f p x y ≤ Real.exp (-2 * ((budget : ℝ) + 1 - (R : ℝ) * (p : ℝ)) ^ 2 / (R : ℝ)) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simpa using P.bscError_le_one f p x y
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  rw [bscError_eq_bscNoise]
  have hsub :
      {e : Fin R → Bool |
        (P.run (CausalChannel.ofAddNoise e) x y).aliceOut ≠ f x y ∨
          (P.run (CausalChannel.ofAddNoise e) x y).bobOut ≠ f x y} ⊆
      {e : Fin R → Bool | budget < weight e} := by
    intro e he
    by_contra hle
    have hcor : (P.run (CausalChannel.ofAddNoise e) x y).corruptions ≤ budget := by
      rw [corruptions_run_ofAddNoise_bool]
      exact not_lt.mp hle
    have hok := hres x y (CausalChannel.ofAddNoise e) hcor
    exact he.elim (fun h => h hok.1) (fun h => h hok.2)
  have htail := bscNoise_toOuterMeasure_lt_weight_toReal_le (ι := Fin R) p (r := budget)
    (by simpa only [Fintype.card_fin] using hp)
  rw [Fintype.card_fin] at htail
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans htail

/-- Distribution of executions of a protocol `P` over a memoryless `q`-ary symmetric channel on an
additive group alphabet `F`. -/
noncomputable def qaryRun {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F] [Nontrivial F]
    (P : NoisyProtocol X Y F Z R) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : X) (y : Y) :
    PMF (Execution F Z R) :=
  (Cslib.Probability.PMF.pi fun _ : Fin R => qaryNoise (F := F) hp).map fun e =>
    P.run (CausalChannel.ofAddNoise e) x y

/-- Explicit pushforward formula for `qaryRun`. -/
@[scoped grind =]
theorem qaryRun_eq {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F] [Nontrivial F]
    (P : NoisyProtocol X Y F Z R) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : X) (y : Y) :
    P.qaryRun hp x y =
      (Cslib.Probability.PMF.pi fun _ : Fin R => qaryNoise (F := F) hp).map fun e =>
        P.run (CausalChannel.ofAddNoise e) x y := by
  rfl

/-- Probability that either Alice or Bob fails to output `f x y` over the `q`-ary symmetric
channel. -/
noncomputable def qaryError {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F] [Nontrivial F]
    (P : NoisyProtocol X Y F Z R) (f : X → Y → Z) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : X) (y : Y) : ℝ :=
  ((P.qaryRun hp x y).toOuterMeasure {ex | ex.aliceOut ≠ f x y ∨ ex.bobOut ≠ f x y}).toReal

/-- Express `qaryError` directly as a failure event under i.i.d. `qaryNoise`. -/
@[scoped grind =]
theorem qaryError_eq_qaryNoise {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F] [Nontrivial F]
    (P : NoisyProtocol X Y F Z R) (f : X → Y → Z) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : X) (y : Y) :
    P.qaryError f hp x y =
      ((Cslib.Probability.PMF.pi fun _ : Fin R => qaryNoise (F := F) hp).toOuterMeasure
        {e : Fin R → F |
          (P.run (CausalChannel.ofAddNoise e) x y).aliceOut ≠ f x y ∨
            (P.run (CausalChannel.ofAddNoise e) x y).bobOut ≠ f x y}).toReal := by
  rw [qaryError, qaryRun, PMF.toOuterMeasure_map_apply]
  rfl

/-- `qaryError` is nonnegative. -/
theorem qaryError_nonneg {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F] [Nontrivial F]
    (P : NoisyProtocol X Y F Z R) (f : X → Y → Z) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : X) (y : Y) : 0 ≤ P.qaryError f hp x y :=
  ENNReal.toReal_nonneg

/-- `qaryError` is at most one. -/
theorem qaryError_le_one {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F] [Nontrivial F]
    (P : NoisyProtocol X Y F Z R) (f : X → Y → Z) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : X) (y : Y) : P.qaryError f hp x y ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

private theorem qaryError_eq_zero_of_forall_support {F : Type*} [Fintype F] [DecidableEq F]
    [AddGroup F] [Nontrivial F] {P : NoisyProtocol X Y F Z R} {f : X → Y → Z} {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) {x : X} {y : Y}
    (h : ∀ e ∈ (Cslib.Probability.PMF.pi fun _ : Fin R => qaryNoise (F := F) hp).support,
      (P.run (CausalChannel.ofAddNoise e) x y).aliceOut = f x y ∧
        (P.run (CausalChannel.ofAddNoise e) x y).bobOut = f x y) :
    P.qaryError f hp x y = 0 := by
  rw [qaryError_eq_qaryNoise]
  have hzero :
      (Cslib.Probability.PMF.pi fun _ : Fin R => qaryNoise (F := F) hp).toOuterMeasure
        {e : Fin R → F |
          (P.run (CausalChannel.ofAddNoise e) x y).aliceOut ≠ f x y ∨
            (P.run (CausalChannel.ofAddNoise e) x y).bobOut ≠ f x y} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro e hsupp he
    exact he.elim (fun ha => ha (h e hsupp).1) (fun hb => hb (h e hsupp).2)
  rw [hzero, ENNReal.toReal_zero]

/-- A `0`-resilient protocol has zero error over the noiseless `q`-ary channel (`p = 0`). -/
theorem qaryError_zero_of_resilientTo_zero {F : Type*} [Fintype F] [DecidableEq F]
    [AddGroup F] [Nontrivial F] {P : NoisyProtocol X Y F Z R} {f : X → Y → Z} {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hp0 : p = 0) (hres : P.ResilientTo f 0) (x : X) (y : Y) :
    P.qaryError f hp x y = 0 := by
  refine qaryError_eq_zero_of_forall_support hp fun e hsupp => ?_
  have he0 : e = 0 := funext fun t => by
    have ht : e t ∈ (qaryNoise (F := F) hp).support :=
      (Cslib.Probability.PMF.mem_support_pi_iff
        (fun _ : Fin R => qaryNoise (F := F) hp) e).mp hsupp t
    by_contra hne
    have hne' : e t ≠ 0 := hne
    have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ht) (PMF.apply_ne_top _ _)
    rw [qaryNoise_apply_toReal, ite_eq_left hne', hp0, zero_div] at hpos
    exact lt_irrefl 0 hpos
  subst he0
  exact hres x y (CausalChannel.ofAddNoise 0) (by simp)

/-- **Deterministic-to-q-ary bridge**: if `P` is `⌊θ * R⌋`-resilient for `0 ≤ p ≤ θ`, its
`q`-ary symmetric channel error probability is at most `exp (-2 * (θ - p)^2 * R)`. -/
theorem qaryError_le_exp_of_resilientTo {F : Type*} [Fintype F] [DecidableEq F] [AddGroup F]
    [Nontrivial F] {P : NoisyProtocol X Y F Z R} {f : X → Y → Z} {p θ : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hpθ : p ≤ θ)
    (hres : P.ResilientTo f (Nat.floor (θ * (R : ℝ)))) (x : X) (y : Y) :
    P.qaryError f hp x y ≤ Real.exp (-2 * (θ - p) ^ 2 * (R : ℝ)) := by
  by_cases hθ1 : θ ≤ 1
  · have hθ0 : 0 ≤ θ := hp.1.trans hpθ
    rcases hp.1.eq_or_lt with hp0 | hp0
    · rw [qaryError_zero_of_resilientTo_zero hp hp0.symm (hres.mono (Nat.zero_le _)) x y]
      exact (Real.exp_pos _).le
    · rcases hp.2.eq_or_lt with hp1 | hp1
      · have hθeq : θ = p := le_antisymm (hθ1.trans hp1.symm.le) hpθ
        rw [hθeq, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero]
        exact P.qaryError_le_one f hp x y
      · rw [qaryError_eq_qaryNoise]
        have hsub :
            {e : Fin R → F |
              (P.run (CausalChannel.ofAddNoise e) x y).aliceOut ≠ f x y ∨
                (P.run (CausalChannel.ofAddNoise e) x y).bobOut ≠ f x y} ⊆
            {e : Fin R → F | θ * (Fintype.card (Fin R) : ℝ) ≤ (hammingNorm e : ℝ)} := by
          intro e he
          have hlt : Nat.floor (θ * (R : ℝ)) < hammingNorm e := by
            by_contra hle
            have hcor : (P.run (CausalChannel.ofAddNoise e) x y).corruptions ≤
                Nat.floor (θ * (R : ℝ)) := by
              rw [corruptions_run_ofAddNoise]
              exact not_lt.mp hle
            have hok := hres x y (CausalChannel.ofAddNoise e) hcor
            exact he.elim (fun h => h hok.1) (fun h => h hok.2)
          rw [Fintype.card_fin]
          exact le_of_lt ((Nat.floor_lt (by positivity)).mp hlt)
        have hkl := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans
          (qaryNoise_le_hammingNorm_le_exp (ι := Fin R) (F := F) hp hp0 hpθ hθ1)
        rw [Fintype.card_fin] at hkl
        refine hkl.trans (Real.exp_le_exp.mpr ?_)
        have hpin := two_mul_sq_le_binaryKL (q := θ) (p := p) ⟨hθ0, hθ1⟩ hp0 hp1
        nlinarith [Nat.cast_nonneg (α := ℝ) R]
  · rw [qaryError_eq_zero_of_forall_support hp fun e _ =>
      hres x y (CausalChannel.ofAddNoise e) ((Execution.corruptions_le _).trans
        (Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) R])))]
    exact (Real.exp_pos _).le

end NoisyProtocol

/-! ### Direct binary `BSC_p` interactive coding for `0 ≤ p < 1/8` -/

/-- **Direct binary `BSC_p` interactive coding for `0 ≤ p < 1/8`**: instantiating Braverman-Rao
Theorem 2 (`exists_binary_interactiveCoding`) with the Hoeffding bound on `bscNoise` yields
constant-rate `C * (P₀.depth + 1)`-bit simulation with failure probability
`≤ exp (-((1/8 - p)^2 / 2) * (C * (P₀.depth + 1)))`. -/
theorem exists_bsc_interactiveCoding_lt_eighth (p : I) (hp8 : (p : ℝ) < 1 / 8) :
    ∃ C : ℕ, 0 < C ∧
      ∀ {X Y Z : Type*} (P₀ : Protocol X Y Z),
        ∃ P : NoisyProtocol X Y Bool Z (C * (P₀.depth + 1)),
          ∀ x y, P.bscError P₀.run p x y ≤
            Real.exp (-((1 / 8 - (p : ℝ)) ^ 2 / 2) * ((C * (P₀.depth + 1) : ℕ) : ℝ)) := by
  let ε : ℝ := (1 / 8 - (p : ℝ)) / 2
  have hε0 : 0 < ε := by
    dsimp only [ε]
    linarith
  have hε8 : ε < 1 / 8 := by
    dsimp only [ε]
    linarith [p.property.1]
  obtain ⟨C, hC0, -, hsim⟩ := exists_binary_interactiveCoding hε0 hε8
  refine ⟨C, hC0, fun P₀ => ?_⟩
  obtain ⟨P, hres⟩ := hsim P₀
  refine ⟨P, fun x y => ?_⟩
  let N : ℕ := C * (P₀.depth + 1)
  have hNpos : 0 < N := Nat.mul_pos hC0 (Nat.succ_pos _)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let r : ℕ := Nat.floor ((1 / 8 - ε) * (N : ℝ))
  have hrlt : (1 / 8 - ε) * (N : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hgap : ε * (N : ℝ) < (r : ℝ) + 1 - (N : ℝ) * (p : ℝ) := by
    dsimp only [ε] at hrlt ⊢
    linarith
  have hle : (N : ℝ) * (p : ℝ) ≤ (r : ℝ) + 1 := by
    nlinarith [hε0, hNR]
  refine (P.bscError_le_exp_of_resilientTo hres p hle x y).trans (Real.exp_le_exp.mpr ?_)
  have hsq : (ε * (N : ℝ)) ^ 2 ≤ ((r : ℝ) + 1 - (N : ℝ) * (p : ℝ)) ^ 2 := by
    nlinarith [mul_pos hε0 hNR]
  have hdiv : 2 * (ε * (N : ℝ)) ^ 2 / (N : ℝ) ≤
      2 * ((r : ℝ) + 1 - (N : ℝ) * (p : ℝ)) ^ 2 / (N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hNR.le
  have halg : 2 * (ε * (N : ℝ)) ^ 2 / (N : ℝ) = ((1 / 8 - (p : ℝ)) ^ 2 / 2) * (N : ℝ) := by
    dsimp only [ε]
    field_simp
  have hneg : -2 * ((r : ℝ) + 1 - (N : ℝ) * (p : ℝ)) ^ 2 / (N : ℝ) =
      -(2 * ((r : ℝ) + 1 - (N : ℝ) * (p : ℝ)) ^ 2 / (N : ℝ)) := by
    ring
  linarith

/-! ### Concatenated binary block coding over `BSC_p` -/

/-- **Concatenated interactive coding bridge over `BSC_p`**: given an outer protocol `P` resilient
to `⌊2 * θ * R⌋` symbol corruptions and an inner binary block code `(enc, dec)` of block length `b`
that decodes correctly outside a noise event `bad` of `BSC_p` probability `≤ θ`, unrolling
`P.mapAlphabet enc dec` yields `BSC_p` failure probability at most `exp (-θ * R / 3)`. -/
theorem NoisyProtocol.bscError_unrollBlocks_mapAlphabet_le {X Y γ Z : Type*} [DecidableEq γ]
    {R b : ℕ} (P : NoisyProtocol X Y γ Z R) {f : X → Y → Z}
    (enc : γ → Fin b → Bool) (dec : (Fin b → Bool) → γ) (bad : (Fin b → Bool) → Prop)
    (hgood : ∀ a e, ¬bad e → dec (enc a + e) = a) {θ : ℝ}
    (hres : P.ResilientTo f (Nat.floor (2 * θ * (R : ℝ)))) (p : I)
    (hblk : ((bscNoise (ι := Fin b) p).toOuterMeasure {e | bad e}).toReal ≤ θ) (x : X) (y : Y) :
    ((P.mapAlphabet enc dec).unrollBlocks).bscError f p x y ≤ Real.exp (-(θ * (R : ℝ) / 3)) := by
  classical
  have hθ0 : 0 ≤ θ := ENNReal.toReal_nonneg.trans hblk
  let toBlks : (Fin (R * b) → Bool) → Fin R → Fin b → Bool :=
    fun e r c => e (finProdFinEquiv (r, c))
  let badEvt : Set (Fin R → Fin b → Bool) :=
    {blks | (1 + 1 : ℝ) * (θ * (R : ℝ)) ≤ ∑ r : Fin R, if bad (blks r) then (1 : ℝ) else 0}
  rw [NoisyProtocol.bscError_eq_bscNoise]
  have hsub :
      {e : Fin (R * b) → Bool |
        ((P.mapAlphabet enc dec).unrollBlocks.run (CausalChannel.ofAddNoise e) x y).aliceOut ≠
            f x y ∨
          ((P.mapAlphabet enc dec).unrollBlocks.run (CausalChannel.ofAddNoise e) x y).bobOut ≠
            f x y} ⊆ toBlks ⁻¹' badEvt := by
    intro e he
    set chI := (CausalChannel.ofAddNoise e).foldBlocks.pullbackAlphabet enc dec
    have hgt : Nat.floor (2 * θ * (R : ℝ)) < (P.run chI x y).corruptions := by
      by_contra hle
      have hok := hres x y chI (not_lt.mp hle)
      simp only [Set.mem_ofPred_eq, NoisyProtocol.unrollBlocks_run_aliceOut,
        NoisyProtocol.unrollBlocks_run_bobOut, NoisyProtocol.mapAlphabet_run_aliceOut,
        NoisyProtocol.mapAlphabet_run_bobOut] at he
      exact he.elim (fun h => h hok.1) (fun h => h hok.2)
    have hcor_le : (P.run chI x y).corruptions ≤ #{r : Fin R | bad (toBlks e r)} := by
      rw [Execution.corruptions_eq, NoisyProtocol.run_received_eq_apply, hammingDist]
      refine Finset.card_le_card fun r hr => Finset.mem_filter.mpr ⟨mem_univ r, by_contra fun hg =>
        (Finset.mem_filter.mp hr).2 ?_⟩
      have happ : chI.apply (P.run chI x y).sent r =
          dec (enc ((P.run chI x y).sent r) + toBlks e r) := by
        simp only [chI, CausalChannel.ofAddNoise, CausalChannel.foldBlocks_ofOblivious,
          CausalChannel.pullbackAlphabet_ofOblivious, CausalChannel.apply_ofOblivious]
        rfl
      rw [happ]
      exact (hgood _ _ hg).symm
    have hltR : 2 * θ * (R : ℝ) < (#(univ.filter fun r : Fin R => bad (toBlks e r)) : ℝ) :=
      lt_of_lt_of_le ((Nat.floor_lt (by positivity)).mp hgt) (Nat.cast_le.mpr hcor_le)
    change (1 + 1 : ℝ) * (θ * (R : ℝ)) ≤ ∑ r : Fin R, if bad (toBlks e r) then (1 : ℝ) else 0
    rw [Finset.sum_boole]
    linarith
  have hlaw : (bscNoise (ι := Fin (R * b)) p).map toBlks =
      Cslib.Probability.PMF.pi fun _ : Fin R => bscNoise (ι := Fin b) p := by
    simp only [bscNoise_eq_pi, toBlks]
    exact Cslib.Probability.PMF.pi_map_finProdFinEquiv _ R b
  have hpush :
      ((bscNoise (ι := Fin (R * b)) p).toOuterMeasure (toBlks ⁻¹' badEvt)).toReal =
      ((Cslib.Probability.PMF.pi fun _ : Fin R => bscNoise (ι := Fin b) p).toOuterMeasure
        badEvt).toReal := by
    rw [← hlaw, PMF.toOuterMeasure_map_apply]
  have hmean : ∑ _r : Fin R, ∑ blk : Fin b → Bool,
      ((bscNoise (ι := Fin b) p) blk).toReal * (if bad blk then (1 : ℝ) else 0) ≤ θ * (R : ℝ) := by
    have hterm : ∑ blk : Fin b → Bool,
        ((bscNoise (ι := Fin b) p) blk).toReal * (if bad blk then (1 : ℝ) else 0) ≤ θ := by
      simpa only [Set.mem_ofPred_eq] using
        (Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite _ {e | bad e}).symm.trans_le hblk
    exact (Finset.sum_le_sum fun _ _ => hterm).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm])
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
    (fun _ : Fin R => bscNoise (ι := Fin b) p) (fun _ blk => if bad blk then (1 : ℝ) else 0)
    (fun _ blk _ => by split_ifs <;> simp) hmean zero_le_one le_rfl
  exact ((Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans_eq hpush).trans
    (hch.trans (Real.exp_le_exp.mpr (by linarith)))

/-! ### Repetition inner block codes and Schulman's full `BSC_p` theorem (`0 ≤ p < 1/2`) -/

private theorem strictMajority_const_add_eq {s : ℕ} (b : Bool) (e : Fin (2 * s + 1) → Bool)
    (he : weight e ≤ s) : Cslib.strictMajority (2 * s + 1) ((fun _ => b) + e) = b := by
  by_contra hne
  have hcard := Cslib.le_card_ne_of_strictMajority_ne hne
  have hfilt : #{i | ((fun _ : Fin (2 * s + 1) => b) + e) i ≠ b} = weight e :=
    congrArg Finset.card (Finset.filter_congr fun i _ => by
      change (b ^^ e i) ≠ b ↔ e i = true
      cases b <;> cases e i <;> decide)
  rw [hfilt] at hcard
  omega

private theorem bscNoise_majority_fail_le (s : ℕ) (p : I) (hp2 : (p : ℝ) < 1 / 2) :
    ((bscNoise (ι := Fin (2 * s + 1)) p).toOuterMeasure {v | s < weight v}).toReal ≤
      Real.exp (-2 * (1 / 2 - (p : ℝ)) ^ 2 * ((2 * s + 1 : ℕ) : ℝ)) := by
  set m := 2 * s + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have : Nonempty (Fin m) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have htail := bscNoise_toOuterMeasure_lt_weight_toReal_le (ι := Fin m) p (r := s) (by
    rw [Fintype.card_fin]
    dsimp only [m]
    cast_nlinarith)
  rw [Fintype.card_fin] at htail
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hgap : (1 / 2 - (p : ℝ)) * (m : ℝ) ≤ (s : ℝ) + 1 - (m : ℝ) * (p : ℝ) := by
    dsimp only [m]
    cast_linarith
  have hsq : ((1 / 2 - (p : ℝ)) * (m : ℝ)) ^ 2 ≤ ((s : ℝ) + 1 - (m : ℝ) * (p : ℝ)) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hp2) hm_pos]
  have hdiv := div_le_div_of_nonneg_right (show 2 * ((1 / 2 - (p : ℝ)) * (m : ℝ)) ^ 2 ≤
    2 * ((s : ℝ) + 1 - (m : ℝ) * (p : ℝ)) ^ 2 by linarith) hm_pos.le
  have halg : 2 * ((1 / 2 - (p : ℝ)) * (m : ℝ)) ^ 2 / (m : ℝ) =
      2 * (1 / 2 - (p : ℝ)) ^ 2 * (m : ℝ) := by field_simp
  have hneg : -2 * ((s : ℝ) + 1 - (m : ℝ) * (p : ℝ)) ^ 2 / (m : ℝ) =
      -(2 * ((s : ℝ) + 1 - (m : ℝ) * (p : ℝ)) ^ 2 / (m : ℝ)) := by ring
  linarith

/-- **Repetition inner block code existence over `BSC_p` (`0 ≤ p < 1/2`)**: for every finite
alphabet `Fin q` (`0 < q`), crossover probability `p < 1/2`, and target block failure rate `θ > 0`,
repeating each bit of the binary representation of `Fin q` enough odd times with majority decoding
yields a positive block length `b` and noise-only bad-block event of `BSC_p` probability `≤ θ`. -/
theorem exists_repBlockCode_bscNoise_le {q : ℕ} (hq : 0 < q) (p : I) (hp2 : (p : ℝ) < 1 / 2)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ (b : ℕ) (enc : Fin q → Fin b → Bool) (dec : (Fin b → Bool) → Fin q)
      (bad : (Fin b → Bool) → Prop),
      0 < b ∧ (∀ a e, ¬bad e → dec (enc a + e) = a) ∧
        ((bscNoise (ι := Fin b) p).toOuterMeasure {e | bad e}).toReal ≤ θ := by
  let k : ℕ := max 1 (Nat.clog 2 q)
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  let s : ℕ := Nat.ceil (Real.log ((k : ℝ) / θ) / (4 * (1 / 2 - (p : ℝ)) ^ 2))
  let m : ℕ := 2 * s + 1
  let enc : Fin q → Fin (k * m) → Bool :=
    fun a idx => zeroExtend (d' := k) (indexBits a) (finProdFinEquiv.symm idx).1
  let dec : (Fin (k * m) → Bool) → Fin q := fun w =>
    let n := (equivFin (Nat.clog 2 q) fun i => Cslib.strictMajority m fun j : Fin m =>
      w (finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩, j))).val
    if h : n < q then ⟨n, h⟩ else ⟨0, hq⟩
  let bad : (Fin (k * m) → Bool) → Prop :=
    fun e => ∃ i : Fin k, s < weight fun j : Fin m => e (finProdFinEquiv (i, j))
  refine ⟨k * m, enc, dec, bad, Nat.mul_pos hkpos (Nat.succ_pos _), fun a e hg => ?_, ?_⟩
  · have hbits : (fun i : Fin (Nat.clog 2 q) => Cslib.strictMajority m fun j : Fin m =>
        (enc a + e) (finProdFinEquiv
          (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩, j))) = indexBits a :=
      funext fun i => by
        let i' : Fin k := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩
        have hadd : (fun j : Fin m => (enc a + e) (finProdFinEquiv (i', j))) =
            (fun _ => indexBits a i) + fun j => e (finProdFinEquiv (i', j)) := funext fun j => by
          change (enc a (finProdFinEquiv (i', j)) ^^ e (finProdFinEquiv (i', j))) = _
          simp only [enc, finProdFinEquiv.symm_apply_apply, zeroExtend, i', i.isLt, ↓reduceDIte]
          rfl
        rw [hadd, strictMajority_const_add_eq _ _ (not_lt.mp fun hlt => hg ⟨i', hlt⟩)]
    dsimp only [dec]
    rw [hbits]
    simp only [indexBits, Equiv.apply_symm_apply, Fin.val_castLE, a.isLt, ↓reduceDIte, Fin.eta]
  · let B (i : Fin k) : Set (Fin (k * m) → Bool) :=
      {e | s < weight fun j : Fin m => e (finProdFinEquiv (i, j))}
    have hB (i : Fin k) (_ : i ∈ (univ : Finset (Fin k))) :
        ((bscNoise (ι := Fin (k * m)) p).toOuterMeasure (B i)).toReal ≤
          Real.exp (-2 * (1 / 2 - (p : ℝ)) ^ 2 * (m : ℝ)) := by
      have hmap : (bscNoise (ι := Fin (k * m)) p).map (fun e j => e (finProdFinEquiv (i, j))) =
          bscNoise (ι := Fin m) p := by
        rw [bscNoise_eq_pi, bscNoise_eq_pi]
        exact Cslib.Probability.PMF.pi_map_comp_injective _ fun _ _ h =>
          congrArg Prod.snd (finProdFinEquiv.injective h)
      rw [show (bscNoise (ι := Fin (k * m)) p).toOuterMeasure (B i) =
          (bscNoise (ι := Fin m) p).toOuterMeasure {v | s < weight v} by
        rw [← hmap, PMF.toOuterMeasure_map_apply]
        rfl]
      exact bscNoise_majority_fail_le s p hp2
    have hunion : ((bscNoise (ι := Fin (k * m)) p).toOuterMeasure {e | bad e}).toReal ≤
        (k : ℝ) * Real.exp (-2 * (1 / 2 - (p : ℝ)) ^ 2 * (m : ℝ)) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul (bscNoise (ι := Fin (k * m)) p)
          univ B (E := {e | bad e}) (fun _ ⟨i, hi⟩ => ⟨i, mem_univ i, hi⟩) hB
    have hceil := (div_le_iff₀ (by positivity : 0 < 4 * (1 / 2 - (p : ℝ)) ^ 2)).mp
      (Nat.le_ceil (Real.log ((k : ℝ) / θ) / (4 * (1 / 2 - (p : ℝ)) ^ 2)))
    have hexp : Real.exp (-2 * (1 / 2 - (p : ℝ)) ^ 2 * (m : ℝ)) ≤ ((k : ℝ) / θ)⁻¹ := by
      rw [← Real.exp_log (div_pos hkR hθ), ← Real.exp_neg]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [m, s] at hceil ⊢
      cast_nlinarith [sq_pos_of_pos (sub_pos.mpr hp2)]
    exact hunion.trans ((mul_le_mul_of_nonneg_left hexp hkR.le).trans_eq (by field_simp))

private theorem bscError_cast {X Y Z : Type*} {R₁ R₂ : ℕ} (h : R₁ = R₂)
    (P : NoisyProtocol X Y Bool Z R₁) (f : X → Y → Z) (p : I) (x : X) (y : Y) :
    (h ▸ P).bscError f p x y = P.bscError f p x y := by
  subst h
  rfl

private theorem qaryError_cast {X Y F Z : Type*} [Fintype F] [DecidableEq F] [AddGroup F]
    [Nontrivial F] {R₁ R₂ : ℕ} (h : R₁ = R₂) (P : NoisyProtocol X Y F Z R₁) (f : X → Y → Z)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : X) (y : Y) :
    (h ▸ P).qaryError f hp x y = P.qaryError f hp x y := by
  subst h
  rfl

/-- **Schulman's stochastic interactive coding theorem over `BSC_p` (`0 ≤ p < 1/2`)**
[Schulman1992; Schulman1993; Schulman1996; Gelles2017, Table B.1]: for every `p ∈ [0, 1/2)`, there
exist constants `C : ℕ` (`0 < C`) and `c : ℝ` (`0 < c`) independent of structural depth `P₀.depth`
and input/output types `X, Y, Z` such that every deterministic protocol `P₀ : Protocol X Y Z`
compiles to a binary `NoisyProtocol X Y Bool Z (C * (2 * P₀.depth + 1))` whose `BSC_p` failure
probability of recovering leaf label `P₀.run x y` on every input pair `(x, y)` is at most
`exp (-c * (C * (2 * P₀.depth + 1)))` (transcript recovery follows by specializing leaf labels `Z`
to root-to-leaf paths; round count is bounded in structural tree depth `P₀.depth`, which may count
unreachable branches; outer tree codes and nearest decoding are non-constructive). -/
theorem exists_bsc_interactiveCoding (p : I) (hp2 : (p : ℝ) < 1 / 2) :
    ∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {X Y Z : Type*} (P₀ : Protocol X Y Z),
        ∃ P : NoisyProtocol X Y Bool Z (C * (2 * P₀.depth + 1)),
          ∀ x y, P.bscError P₀.run p x y ≤
            Real.exp (-c * ((C * (2 * P₀.depth + 1) : ℕ) : ℝ)) := by
  obtain ⟨q, C₀, hq0, hC₀, -, -, hsim⟩ :=
    exists_constAlphabet_interactiveCoding (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨b, enc, dec, bad, hb0, hgood, hblk⟩ :=
    exists_repBlockCode_bscNoise_le hq0 p hp2 (θ := 1 / 16) (by norm_num)
  let C : ℕ := C₀ * b
  let c : ℝ := 1 / (48 * (b : ℝ))
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb0
  refine ⟨C, c, Nat.mul_pos hC₀ hb0, by positivity, fun P₀ => ?_⟩
  obtain ⟨P, hres⟩ := hsim P₀
  have hres' :
      P.ResilientTo P₀.run
        (Nat.floor (2 * (1 / 16 : ℝ) * ((2 * C₀ * P₀.depth + C₀ : ℕ) : ℝ))) := by
    simpa only [show (1 / 4 - (1 / 8 : ℝ)) = 2 * (1 / 16 : ℝ) by norm_num] using hres
  have hrounds : (2 * C₀ * P₀.depth + C₀) * b = C * (2 * P₀.depth + 1) := by
    dsimp only [C]
    ring
  refine ⟨hrounds ▸ (P.mapAlphabet enc dec).unrollBlocks, fun x y => ?_⟩
  rw [bscError_cast hrounds]
  refine (P.bscError_unrollBlocks_mapAlphabet_le enc dec bad hgood hres' p hblk x y).trans
    (Real.exp_le_exp.mpr ?_)
  have halg : -c * ((C * (2 * P₀.depth + 1) : ℕ) : ℝ) =
      -((1 / 16 : ℝ) * ((2 * C₀ * P₀.depth + C₀ : ℕ) : ℝ) / 3) := by
    rw [← hrounds]
    dsimp only [c]
    push_cast
    field_simp
    ring
  linarith

private def padProtocol {X Y Z : Type*} : ℕ → Protocol X Y Z → Protocol X Y Z
  | 0, P₀ => P₀
  | n + 1, P₀ => Protocol.alice (fun _ => false) (padProtocol n P₀) P₀

private theorem padProtocol_run {X Y Z : Type*} (n : ℕ) (P₀ : Protocol X Y Z) (x : X) (y : Y) :
    (padProtocol n P₀).run x y = P₀.run x y := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [padProtocol, Protocol.run] using ih

private theorem padProtocol_depth {X Y Z : Type*} (n : ℕ) (P₀ : Protocol X Y Z) :
    (padProtocol n P₀).depth = P₀.depth + n := by
  induction n with
  | zero => simp [padProtocol]
  | succ n ih =>
    simp only [padProtocol, Protocol.depth, ih, Nat.max_eq_left (Nat.le_add_right P₀.depth n)]
    omega

/-! ### Target-error `BSC_p` interactive coding (`≤ δ`) and `q`-ary symmetric channel coding -/

/-- **Target-error `BSC_p` interactive coding (`0 ≤ p < 1/2`)**: for every `p ∈ [0, 1/2)` and
target failure probability `δ > 0`, there exist constants `C₁ > 0` (independent of `δ`, structural
depth `P₀.depth`, and input/output types) and `C₂` (depending on `p` and `δ`) such that every
protocol `P₀` compiles to a `C₁ * (2 * P₀.depth + 2 * C₂ + 1)`-bit binary protocol with `BSC_p`
leaf-label failure probability (`P₀.run x y`) at most `δ` (round count in structural tree depth
`P₀.depth`; transcript recovery follows by specializing leaf labels `Z` to root-to-leaf paths). -/
theorem exists_bsc_interactiveCoding_le_delta (p : I) (hp2 : (p : ℝ) < 1 / 2) :
    ∃ C₁ : ℕ, 0 < C₁ ∧
      ∀ {δ : ℝ}, 0 < δ →
        ∃ C₂ : ℕ, ∀ {X Y Z : Type*} (P₀ : Protocol X Y Z),
          ∃ P : NoisyProtocol X Y Bool Z (C₁ * (2 * P₀.depth + 2 * C₂ + 1)),
            ∀ x y, P.bscError P₀.run p x y ≤ δ := by
  obtain ⟨C, c, hC0, hc0, hsim⟩ := exists_bsc_interactiveCoding p hp2
  have hCR : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC0
  refine ⟨C, hC0, fun {δ} hδ => ?_⟩
  let K : ℕ := Nat.ceil (Real.log (1 / δ) / (2 * c * (C : ℝ)))
  refine ⟨K, fun P₀ => ?_⟩
  obtain ⟨P, herr⟩ := hsim (padProtocol K P₀)
  have hrounds : C * (2 * (padProtocol K P₀).depth + 1) = C * (2 * P₀.depth + 2 * K + 1) := by
    rw [padProtocol_depth]
    ring
  refine ⟨hrounds ▸ P, fun x y => ?_⟩
  rw [bscError_cast hrounds]
  have hfun : (padProtocol K P₀).run = P₀.run := funext fun a => funext fun b =>
    padProtocol_run K P₀ a b
  have herr' := hfun ▸ herr x y
  refine herr'.trans ?_
  have hceil : Real.log (1 / δ) / (2 * c * (C : ℝ)) ≤ (K : ℝ) := Nat.le_ceil _
  have hlog : Real.log (1 / δ) ≤ c * ((C * (2 * (padProtocol K P₀).depth + 1) : ℕ) : ℝ) := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * c * (C : ℝ))).mp hceil
    rw [padProtocol_depth]
    cast_nlinarith [mul_pos hc0 hCR]
  calc
    Real.exp (-c * ((C * (2 * (padProtocol K P₀).depth + 1) : ℕ) : ℝ))
      ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]

/-- **q-ary symmetric channel interactive coding for `0 ≤ p < 1/4`**: embedding Braverman-Rao
Theorem 1 (`exists_constAlphabet_interactiveCoding`) into `ZMod (q + 1)` via
`NoisyProtocol.mapAlphabet` and applying `qaryNoise_le_hammingNorm_le_exp` + Bernoulli Pinsker
gives constant-rate simulation with failure probability
`≤ exp (-((1/4 - p)^2 / 2) * (2 * C * P₀.depth + C))`. -/
theorem exists_qary_interactiveCoding {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hp4 : p < 1 / 4) :
    ∃ (q C : ℕ) (_ : NeZero q) (_ : Nontrivial (ZMod q)), 2 ≤ q ∧ 0 < C ∧
      ∀ {X Y Z : Type*} (P₀ : Protocol X Y Z),
        ∃ P : NoisyProtocol X Y (ZMod q) Z (2 * C * P₀.depth + C),
          ∀ x y, P.qaryError P₀.run hp x y ≤
            Real.exp (-((1 / 4 - p) ^ 2 / 2) * ((2 * C * P₀.depth + C : ℕ) : ℝ)) := by
  let ε : ℝ := (1 / 4 - p) / 2
  have hε0 : 0 < ε := by
    dsimp only [ε]
    linarith
  have hε4 : ε < 1 / 4 := by
    dsimp only [ε]
    linarith [hp.1]
  obtain ⟨q, C, hq0, hC0, -, -, hsim⟩ := exists_constAlphabet_interactiveCoding hε0 hε4
  have hne : NeZero (q + 1) := ⟨Nat.succ_ne_zero q⟩
  have hnt : Nontrivial (ZMod (q + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [ZMod.card]
      omega)
  let enc : Fin q → ZMod (q + 1) := fun a => (a.val : ZMod (q + 1))
  let dec : ZMod (q + 1) → Fin q := fun z => if h : z.val < q then ⟨z.val, h⟩ else ⟨0, hq0⟩
  have hinv : Function.LeftInverse dec enc := fun a => by
    have hval : (enc a).val = a.val := ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt a.isLt)
    dsimp only [dec]
    rw [hval, dite_eq_left a.isLt]
  refine ⟨q + 1, C, hne, hnt, by omega, hC0, fun P₀ => ?_⟩
  obtain ⟨P, hres⟩ := hsim P₀
  refine ⟨P.mapAlphabet enc dec, fun x y => ?_⟩
  have hres' := P.mapAlphabet_resilientTo hinv hres
  have hqerr := (P.mapAlphabet enc dec).qaryError_le_exp_of_resilientTo hp
    (θ := 1 / 4 - ε)
    (by
      dsimp only [ε]
      linarith)
    hres' x y
  refine hqerr.trans (Real.exp_le_exp.mpr ?_)
  have halg : -2 * (1 / 4 - ε - p) ^ 2 * ((2 * C * P₀.depth + C : ℕ) : ℝ) =
      -((1 / 4 - p) ^ 2 / 2) * ((2 * C * P₀.depth + C : ℕ) : ℝ) := by
    dsimp only [ε]
    ring
  linarith

/-! ### Inline positive and boundary witnesses -/

-- Witness 1 (direct binary `BSC_p` at `p = 1 / 16 < 1 / 8`, boundary `d = 0`): strictly less than
-- `1` error probability via `exists_bsc_interactiveCoding_lt_eighth`.
private example :
    let p : I := ⟨1 / 16, by norm_num, by norm_num⟩
    ∃ C : ℕ, 0 < C ∧
      ∃ P : NoisyProtocol Bool Bool Bool Bool C,
        ∀ x y, P.bscError (Protocol.output true : Protocol Bool Bool Bool).run p x y < 1 := by
  intro p
  obtain ⟨C, hC0, hsim⟩ := exists_bsc_interactiveCoding_lt_eighth p (by norm_num [p])
  obtain ⟨P, herr⟩ := hsim (Protocol.output true : Protocol Bool Bool Bool)
  have h1 : C * ((Protocol.output true : Protocol Bool Bool Bool).depth + 1) = C := by
    rw [show (Protocol.output true : Protocol Bool Bool Bool).depth = 0 from rfl]
    simp
  refine ⟨C, hC0, h1 ▸ P, fun x y => ?_⟩
  rw [bscError_cast h1]
  refine (herr x y).trans_lt (Real.exp_lt_one_iff.mpr ?_)
  have hCR : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC0
  rw [h1]
  dsimp only [p]
  nlinarith

-- Witness 2 (Schulman `BSC_{1/4}` above the adversarial binary `1/8` limit): achieves error
-- `≤ 1 / 10` on interactive XOR over `BSC_{1/4}`.
private example :
    let p : I := ⟨1 / 4, by norm_num, by norm_num⟩
    let xorProto : Protocol Bool Bool Bool :=
      .alice id (.bob id (.output false) (.output true)) (.bob id (.output true) (.output false))
    ∃ (C₁ C₂ : ℕ), 0 < C₁ ∧
      ∃ P : NoisyProtocol Bool Bool Bool Bool (C₁ * (2 * xorProto.depth + 2 * C₂ + 1)),
        ∀ x y, P.bscError xorProto.run p x y ≤ 1 / 10 := by
  intro p xorProto
  obtain ⟨C₁, hC₁, hdelta⟩ := exists_bsc_interactiveCoding_le_delta p (by norm_num [p])
  obtain ⟨C₂, hsim⟩ := hdelta (δ := 1 / 10) (by norm_num)
  obtain ⟨P, herr⟩ := hsim xorProto
  exact ⟨C₁, C₂, hC₁, P, herr⟩

-- Witness 3 (q-ary symmetric channel at `p = 1 / 8 < 1 / 4`): concrete alphabet `ZMod q` (`2 ≤ q`)
-- achieves strictly `< 1` failure probability on a depth-0 protocol.
private example :
    let hp : (1 / 8 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    ∃ (q C : ℕ) (_ : NeZero q) (_ : Nontrivial (ZMod q)), 2 ≤ q ∧ 0 < C ∧
      ∃ P : NoisyProtocol Bool Bool (ZMod q) Bool C,
        ∀ x y, P.qaryError (Protocol.output true : Protocol Bool Bool Bool).run hp x y < 1 := by
  intro hp
  obtain ⟨q, C, hne, hnt, hq2, hC0, hsim⟩ := exists_qary_interactiveCoding hp (by norm_num)
  obtain ⟨P, herr⟩ := hsim (Protocol.output true : Protocol Bool Bool Bool)
  have h1 : 2 * C * (Protocol.output true : Protocol Bool Bool Bool).depth + C = C := by
    rw [show (Protocol.output true : Protocol Bool Bool Bool).depth = 0 from rfl]
    simp
  refine ⟨q, C, hne, hnt, hq2, hC0, h1 ▸ P, fun x y => ?_⟩
  rw [qaryError_cast h1]
  refine (herr x y).trans_lt (Real.exp_lt_one_iff.mpr ?_)
  have hCR : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC0
  rw [h1]
  nlinarith

-- Witness 4 (boundary `p = 0`): `NoisyProtocol.ofProtocol` has exact error `0` over `BSC_0`.
private example (p : Protocol Bool Bool Bool) (x y : Bool) :
    (NoisyProtocol.ofProtocol p).bscError p.run 0 x y = 0 :=
  NoisyProtocol.bscError_zero_of_resilientTo_zero (NoisyProtocol.ofProtocol_resilientTo_zero p) x y

end Cslib.Communication.InteractiveCoding
