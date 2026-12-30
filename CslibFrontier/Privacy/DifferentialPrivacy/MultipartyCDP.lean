/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Delimit
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.OT1N
public import CslibFrontier.Crypto.Protocols.MPC.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Privacy.DifferentialPrivacy.ComputationalDP
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.Multiparty

import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty Computational Differential Privacy via Secure Multiparty Computation

This module formalizes multiparty computational differential privacy and the reduction from
centralized computational differential privacy to multiparty computational differential privacy
via semi-honest secure multiparty computation ([Vadhan2016, §10.2, Theorem 10.2, printed
pp. 78–79 / PDF pp. 79–80]), together with the §10.2 accuracy corollary for counting queries and
normalized inner product (`O(1 / (ε n))` error).

## Overview

1. **Abstract simulator-hybrid core (`TestDifferentiallyPrivate.of_indistinguishable`,
   `TestDifferentiallyPrivate.bind_map`, `TestDifferentiallyPrivate.bind_map_circuit`):**
   Formalizes the exact 3-step triangle inequality on [Vadhan2016, p. 79]: if a protocol's view
   distribution is within distinguishing advantage `δ_sim` of a simulated distribution against test
   class `𝒯`, and the simulator is a mixture of deterministic maps whose pullbacks of `𝒯` stay in
   the centralized mechanism's test class `𝒯_M`, then the protocol view satisfies
   `TestDifferentiallyPrivate` with additive slack `δ_dp + (1 + exp ε) · δ_sim`.
2. **Multiparty computational DP and general MPC reduction (`MultipartyCompDP`,
   `testDifferentiallyPrivate_mpc_realView`, `multipartyCompDP_of_semiHonestMPC`):**
   Extends `ComputationallyDifferentiallyPrivate` (`ComputationalDP.lean`) to `m n`-party view
   families using `PartyAdjacent` (`Multiparty.lean`), and proves that any semi-honest
   `MPC.Protocol` family realizing the broadcast functionality of a computationally `ε`-DP
   centralized mechanism with polynomial-size randomized simulators and superpolynomial-size
   computational indistinguishability yields a computationally `ε`-multiparty DP protocol.
   This general theorem allows the party count `m : ℕ → ℕ` to grow with `n` (including `m n = n`)
   and holds for any `ε : ℝ`.
3. **End-to-end instantiation via polynomial-time GMW from oblivious transfer
   (`exists_multipartyCompDP_ot14_of_polyTime`, `exists_perfectSemiHonestPrivate_ot12_broadcast`):**
   Compiles uniform strict-PPT coalition simulators (`MPC.CoalitionSimulator.Family.IsPPT`) into
   polynomial-size De Morgan Boolean circuits via `IsPPTOn.exists_polyTime_coin_evaluator`,
   `exists_uniformCircuitFamily`, and `Boolean.prefixCircuit`, and instantiates
   `MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime` (`PolyTime.lean`) for every fixed
   `m ≥ 1` and every polynomial-time computable computationally `ε`-DP randomized mechanism.
   This delivers all three items of [Vadhan2016, Theorem 10.2] in the ideal `ot14World`
   ($\text{OT}_1^4$-hybrid) model:
   1. computational `ε`-multiparty differential privacy of the fixed-width delimited coalition
      view encoding (`padDelimited`);
   2. exact output-distribution equality with the centralized mechanism for every party;
   3. uniform oracle-PPT execution (`MPC.Protocol.Family.IsOraclePPT`) and uniform polynomial-time
      circuit compilation.
   Composing with `bcrOT1NProtocol 2 Bool` (`OT1N.lean`) further reduces the ideal oracle from
   `ot14World` to 1-out-of-2 bit oblivious transfer (`otWorld Bool`) with exact zero-error
   proper-coalition semi-honest privacy and identical output distribution.
4. **Counting-query and normalized inner-product `O(1 / (ε n))` accuracy corollary
   (`clampedDiscreteLaplaceCount`, `clampedDiscreteLaplaceCount_error_le`,
   `multipartyCompDP_countingQuery_accuracy`, `clampedDiscreteLaplaceInnerProduct_cdp_and_error`):**
   Clamping `addNoise` with `discreteLaplace (1 / ε)` (`DiscreteLaplace.lean`) to `{0, …, n}`
   preserves exact `(ε, 0)`-differential privacy, encodes into `Nat.clog 2 (n + 1)` bits, and
   achieves error at most `Real.log (2 / β) / (ε * n)` with probability at least `1 - β` for every
   `n ≠ 0`, `ε > 0`, and `β > 0`. `multipartyCompDP_countingQuery_accuracy` transfers this
   conditionally through `multipartyCompDP_of_semiHonestMPC` for any caller-supplied `n`-party
   semi-honest MPC protocol realizing `clampedDiscreteLaplaceCount`, while
   `clampedDiscreteLaplaceInnerProduct_cdp_and_error` proves the corresponding centralized
   computational `ε`-DP and `O(1 / (ε n))` accuracy bounds for the two-party normalized inner
   product (no existential OT protocol for `discreteLaplace` is constructed here because
   `discreteLaplace` is an ideal infinite-support `PMF` and
   `exists_multipartyCompDP_ot14_of_polyTime` fixes `m`).

## Scope and model disclosures relative to [Vadhan2016, §10.2, pp. 78–79]

* **Ideal OT-hybrid vs. plain-model computational OT:** The general theorem
  `multipartyCompDP_of_semiHonestMPC` handles arbitrary plain-model or hybrid protocols assuming
  computational semi-honest security with poly-size randomized simulators. The concrete
  polynomial-time GMW instantiation `exists_multipartyCompDP_ot14_of_polyTime` builds on
  `MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime` (`PolyTime.lean`) in the ideal
  $\text{OT}_1^4$-hybrid model (`ot14World`), where `MPC.Protocol.Family.IsOraclePPT` certifies
  the centralized joint word-level runner rather than separate per-party local PPT machines, and
  `exists_perfectSemiHonestPrivate_ot12_broadcast` reduces `ot14World` to ideal 1-out-of-2 bit OT
  (`otWorld Bool`) via `bcrOT1NProtocol 2 Bool`. Replacing the ideal OT oracle with a plain-model
  computationally secure OT protocol across polynomially many sequential rounds requires asymptotic
  computational MPC composition over growing schedules, which is not yet formalized in
  `Crypto/Protocols/MPC`.
* **Fixed vs. growing party count `m`:** `MultipartyCompDP` and
  `multipartyCompDP_of_semiHonestMPC` support arbitrary `m : ℕ → ℕ` (including `m n = n`).
  `exists_multipartyCompDP_ot14_of_polyTime` fixes `m : ℕ` (`[NeZero m]`), inherited from
  `MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime`.
* **Privacy parameter `ε`:** [Vadhan2016, Theorem 10.2] states `ε ≤ 1`, but the hybrid proof holds
  for every `ε : ℝ` since `exp ε` is a constant independent of `n`; our theorems omit `ε ≤ 1`.
* **View encoding:** `MultipartyCompDP` tests fixed-width bit strings `BitString (viewLen n)` via
  `circuitTests` (`ComputationalDP.lean`). In `exists_multipartyCompDP_ot14_of_polyTime`,
  variable-length `List Bool` coalition views `encodeCoalitionView (encGMWPartyView ...)` of
  polynomially bounded length `≤ viewBound n` are embedded injectively into
  `BitString (2 * viewBound n + 1)` via `padDelimited`.
* **Ideal vs. finite-coin noise and conditional accuracy corollary:** `clampedDiscreteLaplaceCount`
  and `clampedDiscreteLaplaceInnerProduct` use the exact `PMF ℤ` distribution `discreteLaplace`
  (`DiscreteLaplace.lean`) clamped to `{0, …, n}` rather than a finite-coin Turing-machine sampler;
  `multipartyCompDP_countingQuery_accuracy` is conditional on a caller-supplied `n`-party
  semi-honest MPC protocol realizing `clampedDiscreteLaplaceCount`, and
  `clampedDiscreteLaplaceInnerProduct_cdp_and_error` is centralized-only (no existential `n`-party
  or `2`-party `MPC.Protocol` from OT is constructed for `discreteLaplace` because `discreteLaplace`
  has infinite support and `exists_multipartyCompDP_ot14_of_polyTime` fixes `m`). The inline
  positive witness for `exists_multipartyCompDP_ot14_of_polyTime` additionally constructs an
  explicit polynomial-time finite-coin mechanism.
* **Minor printed slips in [Vadhan2016, p. 79]:** The proof sketch on printed p. 79 writes
  "changing one row of the input to party `j`" where `k` is meant (matching `P_k` and
  `x_1, …, x_{k-1}, x_{k+1}, …, x_m`), and writes `=` instead of `≤` at the start of line 2 of the
  displayed inequality chain. [Vadhan2016] cites Beimel–Nissim–Omri (2008), Mironov et al. (2009),
  Yao (1986), Goldreich–Micali–Wigderson (1987), and Goldreich (2004); only [Vadhan2016] was
  inspected directly here.

## Main definitions

* `Cslib.Privacy.MultipartyCompDP`: multiparty computational `ε`-differential privacy against
  superpolynomial-size De Morgan Boolean circuits.
* `Cslib.Privacy.padDelimited`: fixed-width delimited bit-string embedding for bounded-length
  `List Bool` words.
* `Cslib.Privacy.broadcastWord`, `Cslib.Privacy.wordMechanism`: single-output centralized word
  mechanism and its `m`-party broadcast wrapper for `MPC.wordRandomizedFunctionality`.
* `Cslib.Privacy.clampedDiscreteLaplaceCount`, `Cslib.Privacy.clampedDiscreteLaplaceInnerProduct`:
  clamped discrete Laplace counting-query and two-party inner-product mechanisms into
  `BitString (Nat.clog 2 (n + 1))`.

## Main results

* `Cslib.Privacy.TestDifferentiallyPrivate.of_indistinguishable`,
  `Cslib.Privacy.TestDifferentiallyPrivate.bind_map`,
  `Cslib.Privacy.TestDifferentiallyPrivate.bind_map_circuit`: non-asymptotic simulator-hybrid and
  randomized-simulator post-processing bounds ([Vadhan2016, §10.2, p. 79]).
* `Cslib.Privacy.testDifferentiallyPrivate_mpc_realView`,
  `Cslib.Privacy.multipartyCompDP_of_semiHonestMPC`: semi-honest MPC of a computationally `ε`-DP
  mechanism yields multiparty computational `ε`-DP ([Vadhan2016, §10.2, Theorem 10.2, pp. 78–79]).
* `Cslib.Privacy.exists_multipartyCompDP_ot14_of_polyTime`: end-to-end 3-item instantiation of
  Theorem 10.2 via polynomial-time GMW in `ot14World`.
* `Cslib.Privacy.exists_perfectSemiHonestPrivate_ot12_broadcast`: exact zero-error reduction from
  `ot14World` to 1-out-of-2 bit OT (`otWorld Bool`).
* `Cslib.Privacy.clampedDiscreteLaplaceCount_error_le`,
  `Cslib.Privacy.multipartyCompDP_countingQuery_accuracy`,
  `Cslib.Privacy.clampedDiscreteLaplaceInnerProduct_cdp_and_error`: `O(1 / (ε n))` accuracy
  corollary for counting queries (conditionally via semi-honest MPC) and centralized two-party
  normalized inner product ([Vadhan2016, §10.2, p. 79]).

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §10.2, Theorem 10.2 and
  accompanying accuracy corollary (August 9, 2016 tutorial manuscript, printed pp. 78–79 / PDF
  pp. 79–80).
-/

open scoped ENNReal NNReal BigOperators
open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

public section

namespace Cslib.Privacy

/-! ### Section 1: Non-asymptotic simulator-hybrid and randomized post-processing bounds -/

section AbstractHybrid

variable {D R R' V Ω : Type*}

/-- The probability that a deterministic Boolean test `T` accepts a draw from `p` equals the
success probability of the game `p.map T`. -/
private theorem toOuterMeasure_test_eq_map_true (p : PMF V) (T : V → Bool) :
    p.toOuterMeasure {v | T v = true} = (p.map T) true := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-- **3-step indistinguishability transfer for `TestDifferentiallyPrivate`** ([Vadhan2016, §10.2,
p. 79]): if `S` is `(ε, δ_dp)`-DP against `𝒯` and for every input `x` and test `T ∈ 𝒯`, `P x` and
`S x` have distinguishing advantage at most `δ_sim`, then `P` is
`(ε, δ_dp + (1 + exp ε) · δ_sim)`-DP against `𝒯`. -/
theorem TestDifferentiallyPrivate.of_indistinguishable {Adj : D → D → Prop} {P S : D → PMF V}
    {𝒯 : Set (V → Bool)} {ε : ℝ} {δ_dp δ_sim : ℝ≥0∞}
    (hS : TestDifferentiallyPrivate Adj S 𝒯 ε δ_dp)
    (hsim : ∀ x, ∀ T ∈ 𝒯, (Game.advantage ((P x).map T) ((S x).map T) : ℝ≥0∞) ≤ δ_sim) :
    TestDifferentiallyPrivate Adj P 𝒯 ε (δ_dp + (1 + ENNReal.ofReal (Real.exp ε)) * δ_sim) := by
  have hstep (p q : Game) : p true ≤ q true + (Game.advantage p q : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal (p.apply_ne_top true), ← ENNReal.coe_toNNReal (q.apply_ne_top true),
      ← ENNReal.coe_add, ENNReal.coe_le_coe, Game.advantage, NNReal.nnDist_eq]
    exact tsub_le_iff_left.mp (le_max_left _ _)
  intro x y hxy T hT
  have h1 : (P x).toOuterMeasure {v | T v = true} ≤
      (S x).toOuterMeasure {v | T v = true} + δ_sim := by
    rw [toOuterMeasure_test_eq_map_true, toOuterMeasure_test_eq_map_true]
    exact (hstep _ _).trans (add_le_add_right (hsim x T hT) _)
  have h2 : (S x).toOuterMeasure {v | T v = true} ≤
      ENNReal.ofReal (Real.exp ε) * (S y).toOuterMeasure {v | T v = true} + δ_dp :=
    hS hxy T hT
  have h3 : (S y).toOuterMeasure {v | T v = true} ≤
      (P y).toOuterMeasure {v | T v = true} + δ_sim := by
    rw [toOuterMeasure_test_eq_map_true, toOuterMeasure_test_eq_map_true]
    have hcomm := Game.advantage_comm ((P y).map T) ((S y).map T)
    exact (hstep _ _).trans (add_le_add_right (hcomm ▸ hsim y T hT) _)
  calc (P x).toOuterMeasure {v | T v = true}
      ≤ (S x).toOuterMeasure {v | T v = true} + δ_sim := h1
    _ ≤ ENNReal.ofReal (Real.exp ε) * (S y).toOuterMeasure {v | T v = true} + δ_dp + δ_sim :=
        add_le_add_left h2 _
    _ ≤ ENNReal.ofReal (Real.exp ε) *
          ((P y).toOuterMeasure {v | T v = true} + δ_sim) + δ_dp + δ_sim := by
        gcongr
    _ = ENNReal.ofReal (Real.exp ε) * (P y).toOuterMeasure {v | T v = true} +
          (δ_dp + (1 + ENNReal.ofReal (Real.exp ε)) * δ_sim) := by
        ring

/-- **Randomized-simulator (coin-averaging) post-processing for `TestDifferentiallyPrivate`**:
if `M` is `(ε, δ)`-DP against `𝒯`, `μ : PMF Ω` is a simulator coin law, and for every test
`T ∈ 𝒯'` and every supported coin string `ω ∈ μ.support` the deterministic pullback
`r ↦ T (f ω r)` lies in `𝒯`, then `(M x).bind fun r => μ.map (f · r)` is `(ε, δ)`-DP against
`𝒯'`. -/
theorem TestDifferentiallyPrivate.bind_map {Adj : D → D → Prop} {M : D → PMF R}
    {𝒯 : Set (R → Bool)} {𝒯' : Set (R' → Bool)} {ε : ℝ} {δ : ℝ≥0∞}
    (h : TestDifferentiallyPrivate Adj M 𝒯 ε δ) (μ : PMF Ω) (f : Ω → R → R')
    (hclosed : ∀ T ∈ 𝒯', ∀ ω ∈ μ.support, (fun r => T (f ω r)) ∈ 𝒯) :
    TestDifferentiallyPrivate Adj (fun x => (M x).bind fun r => μ.map (f · r)) 𝒯' ε δ := by
  intro x y hxy T hT
  dsimp only
  have hswap (z : D) : ((M z).bind fun r => μ.map (f · r)) = μ.bind fun ω => (M z).map (f ω) := by
    simp only [PMF.map]
    exact PMF.bind_comm (M z) μ (fun r ω => PMF.pure (f ω r))
  rw [hswap x, hswap y, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc ∑' ω, μ ω * ((M x).map (f ω)).toOuterMeasure {r' | T r' = true}
      ≤ ∑' ω, μ ω * (ENNReal.ofReal (Real.exp ε) *
          ((M y).map (f ω)).toOuterMeasure {r' | T r' = true} + δ) := by
        refine Summable.tsum_le_tsum (fun ω => ?_) CompleteLattice.summable CompleteLattice.summable
        by_cases hω : μ ω = 0
        · simp [hω]
        · gcongr
          rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
          exact h hxy (fun r => T (f ω r)) (hclosed T hT ω ((PMF.mem_support_iff μ ω).mpr hω))
    _ = ∑' ω, (ENNReal.ofReal (Real.exp ε) *
          (μ ω * ((M y).map (f ω)).toOuterMeasure {r' | T r' = true}) + μ ω * δ) := by
        refine tsum_congr fun ω => ?_
        ring
    _ = ENNReal.ofReal (Real.exp ε) *
          (∑' ω, μ ω * ((M y).map (f ω)).toOuterMeasure {r' | T r' = true}) +
          (∑' ω, μ ω) * δ := by
        rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
          ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = ENNReal.ofReal (Real.exp ε) *
          (∑' ω, μ ω * ((M y).map (f ω)).toOuterMeasure {r' | T r' = true}) + δ := by
        rw [PMF.tsum_coe, one_mul]

/-- **Circuit-size randomized post-processing**: if `M` is `(ε, δ)`-DP against size-`(s + sSim)`
De Morgan Boolean circuits and every supported coin string `ω ∈ μ.support` induces a De Morgan
circuit `f ω : BitString k → BitString v` of size at most `sSim`, then post-processing `M` by
`y ↦ μ.map (f · y)` is `(ε, δ)`-DP against size-`s` De Morgan Boolean circuits. -/
theorem TestDifferentiallyPrivate.bind_map_circuit {Adj : D → D → Prop} {k v s sSim : ℕ}
    {M : D → PMF (BitString k)} {ε : ℝ} {δ : ℝ≥0∞}
    (h : TestDifferentiallyPrivate Adj M (circuitTests k (s + sSim)) ε δ)
    (μ : PMF Ω) (f : Ω → BitString k → BitString v)
    (hcirc : ∀ ω ∈ μ.support, ∃ c : Circuit Boolean.signature k v,
      c.Computes Boolean.interpretation (f ω) ∧ c.size ≤ sSim) :
    TestDifferentiallyPrivate Adj (fun x => (M x).bind fun y => μ.map (f · y))
      (circuitTests v s) ε δ := by
  refine h.bind_map μ f fun T hT ω hω => ?_
  obtain ⟨cT, hcT, hsT⟩ := hT
  obtain ⟨cS, hcS, hsS⟩ := hcirc ω hω
  refine ⟨cT.comp cS, ?_, ?_⟩
  · intro y
    rw [Circuit.eval_comp, hcS y, hcT (f ω y)]
    rfl
  · rw [Circuit.size_comp]
    omega

end AbstractHybrid

/-! ### Section 2: Multiparty computational DP and general semi-honest MPC reduction -/

section MultipartyCDP

/-- **Multiparty computational differential privacy** ([Vadhan2016, §10.2, pp. 78–79], combining
Definition 9.1 and Definition 10.1): a family of `m n`-party passive-adversary view distributions
`viewLaw n k : (Fin (m n) → In n) → PMF (BitString (viewLen n))` (where `k : Fin (m n)` is the
protected party and the passive adversary controls all other parties `P_{-k}`) is computationally
`ε`-multiparty differentially private relative to per-party adjacency `PartyAdj` when there exist
a single superpolynomial circuit-size bound `s` and a single negligible slack `δ` such that for
every `n` and every protected party `k : Fin (m n)`, `viewLaw n k` is `(ε, δ n)`-DP under
`PartyAdjacent (PartyAdj n) k` against De Morgan Boolean circuits of size at most `s n`. -/
@[expose] def MultipartyCompDP {m : ℕ → ℕ} {In : ℕ → Type*} {viewLen : ℕ → ℕ}
    (PartyAdj : ∀ n, In n → In n → Prop)
    (viewLaw : ∀ n, Fin (m n) → (Fin (m n) → In n) → PMF (BitString (viewLen n)))
    (ε : ℝ) : Prop :=
  ∃ (s : ℕ → ℕ) (δ : ℕ → ℝ≥0),
    SuperPolynomial s ∧ Crypto.Negligible δ ∧
      ∀ n (k : Fin (m n)),
        TestDifferentiallyPrivate (PartyAdjacent (PartyAdj n) k) (viewLaw n k)
          (circuitTests (viewLen n) (s n)) ε (δ n : ℝ≥0∞)

/-- For fixed party count `m`, `MultipartyCompDP` implies `ComputationallyDifferentiallyPrivate`
for every individual protected party `k : Fin m`. -/
theorem MultipartyCompDP.toComputationallyDifferentiallyPrivate {m : ℕ} {In : ℕ → Type*}
    {viewLen : ℕ → ℕ} {PartyAdj : ∀ n, In n → In n → Prop}
    {viewLaw : ∀ n, Fin m → (Fin m → In n) → PMF (BitString (viewLen n))} {ε : ℝ}
    (h : MultipartyCompDP (m := fun _ => m) PartyAdj viewLaw ε) (k : Fin m) :
    ComputationallyDifferentiallyPrivate (fun n => PartyAdjacent (PartyAdj n) k)
      (fun n => viewLaw n k) ε := by
  obtain ⟨s, δ, hs, hδ, hdp⟩ := h
  exact ⟨s, δ, hs, hδ, fun n => hdp n k⟩

/-- Subtracting a polynomially bounded function from a superpolynomial function remains
superpolynomial. -/
private theorem superPolynomial_tsub {s p : ℕ → ℕ} (hs : SuperPolynomial s)
    (hp : PolynomiallyBounded p) : SuperPolynomial (fun n => s n - p n) := by
  intro d
  obtain ⟨k, hk⟩ := hp
  let e : ℕ := max d k + 1
  filter_upwards [hs e, hk, Filter.eventually_ge_atTop 2] with n hse hnk hn2
  have h1 : n ^ d ≤ n ^ max d k := Nat.pow_le_pow_right (by omega) (le_max_left d k)
  have h2 : n ^ k ≤ n ^ max d k := Nat.pow_le_pow_right (by omega) (le_max_right d k)
  have h3 : n ^ max d k + n ^ max d k ≤ n ^ e := by
    have : 2 * n ^ max d k ≤ n * n ^ max d k := Nat.mul_le_mul_right _ hn2
    simpa [e, Nat.pow_succ, two_mul, Nat.mul_comm] using this
  omega

/-- Pointwise minimum of two superpolynomial functions is superpolynomial. -/
private theorem superPolynomial_min {s₁ s₂ : ℕ → ℕ} (h₁ : SuperPolynomial s₁)
    (h₂ : SuperPolynomial s₂) : SuperPolynomial (fun n => min (s₁ n) (s₂ n)) := fun d =>
  ((h₁ d).and (h₂ d)).mono fun _ ⟨ha, hb⟩ => le_min ha hb

/-- **Non-asymptotic Theorem 10.2 hybrid for a single `MPC.Protocol`** ([Vadhan2016, §10.2,
p. 79]): suppose an `m`-party protocol `proto` in oracle world `W` approximates the broadcast
functionality `f` of a centralized mechanism `M : (Fin m → In) → PMF (BitString outLen)` against a
passive coalition `I` excluding target party `k` (`k ∉ I`), with coalition simulator `S` and view
encoding `encView`. If:
1. `M` is `(ε, δ_dp)`-DP under `PartyAdjacent PartyAdj k` against size-`(s + sSim)` circuits,
2. for every coalition input `xI`, the encoded simulator `(ProbComp.eval (S xI (fun _ => ·))).map
   encView` is realized by a coin distribution `μ xI` and size-`≤ sSim` De Morgan circuits, and
3. for every input `x` and every size-`≤ s` view test `T`, `MPC.semiHonestAdvantage` of `proto`
   against `T ∘ encView ∘ Prod.fst` is at most `δ_sim`,
then the encoded coalition view `(proto.realJoint W I x).map (encView ∘ Prod.fst)` is
`(ε, δ_dp + (1 + exp ε) · δ_sim)`-DP under `PartyAdjacent PartyAdj k` against size-`≤ s`
circuits. -/
theorem testDifferentiallyPrivate_mpc_realView {m : ℕ} {spec : MPC.MultiOracleSpec}
    {sc : MPC.Schedule m spec} {In : Type} {Coins : Fin m → Type} {outLen viewLen s sSim : ℕ}
    {PartyAdj : In → In → Prop}
    (proto : MPC.Protocol m spec sc (fun _ => In) Coins (fun _ => BitString outLen))
    (W : MPC.MultiOracleWorld spec)
    (f : MPC.Functionality m (fun _ => In) (fun _ => BitString outLen))
    (M : (Fin m → In) → PMF (BitString outLen))
    (hf : ∀ x, ProbComp.eval (f x) = (M x).map (fun y _ => y))
    (k : Fin m) (I : Finset (Fin m)) (hk : k ∉ I)
    (S : MPC.CoalitionSimulator sc (fun _ => In) Coins (fun _ => BitString outLen) I)
    (encView : ((i : I) → MPC.PartyView (fun _ => In) Coins sc i.val) → BitString viewLen)
    {ε : ℝ} {δ_dp δ_sim : ℝ≥0∞}
    (hM : TestDifferentiallyPrivate (PartyAdjacent PartyAdj k) M
      (circuitTests outLen (s + sSim)) ε δ_dp)
    {Ω : Type*} (μ : ((i : I) → In) → PMF Ω)
    (simDet : ((i : I) → In) → Ω → BitString outLen → BitString viewLen)
    (hSimLaw : ∀ xI y,
      (ProbComp.eval (S xI (fun _ => y))).map encView = (μ xI).map (simDet xI · y))
    (hSimCirc : ∀ xI, ∀ ω ∈ (μ xI).support, ∃ c : Circuit Boolean.signature outLen viewLen,
      c.Computes Boolean.interpretation (simDet xI ω) ∧ c.size ≤ sSim)
    (hInd : ∀ x, ∀ T ∈ circuitTests viewLen s,
      (MPC.semiHonestAdvantage proto W f I S x (fun r => pure (T (encView r.1))) : ℝ≥0∞) ≤
        δ_sim) :
    TestDifferentiallyPrivate (PartyAdjacent PartyAdj k)
      (fun x => (proto.realJoint W I x).map (encView ∘ Prod.fst))
      (circuitTests viewLen s) ε (δ_dp + (1 + ENNReal.ofReal (Real.exp ε)) * δ_sim) := by
  let idealView : (Fin m → In) → PMF (BitString viewLen) :=
    fun x => (ProbComp.eval (MPC.idealJoint f I S x)).map (encView ∘ Prod.fst)
  have hideal_eq (x : Fin m → In) :
      idealView x = (M x).bind fun y => (μ (I.restrict x)).map (simDet (I.restrict x) · y) := by
    simp only [idealView, MPC.eval_idealJoint, hf x, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    refine congrArg (M x).bind (funext fun y => ?_)
    exact hSimLaw (I.restrict x) y
  have hS_dp : TestDifferentiallyPrivate (PartyAdjacent PartyAdj k) idealView
      (circuitTests viewLen s) ε δ_dp := by
    intro x x' hxx' T hT
    have hrestrict : I.restrict x = I.restrict x' :=
      funext fun ⟨j, hj⟩ => hxx'.2 j fun hjk => hk (hjk ▸ hj)
    rw [hideal_eq x, hideal_eq x', ← hrestrict]
    exact (hM.bind_map_circuit (μ (I.restrict x)) (simDet (I.restrict x))
      (hSimCirc (I.restrict x))) hxx' T hT
  refine hS_dp.of_indistinguishable fun x T hT => ?_
  have hadv :
      Game.advantage (((proto.realJoint W I x).map (encView ∘ Prod.fst)).map T)
        ((idealView x).map T) =
      MPC.semiHonestAdvantage proto W f I S x (fun r => pure (T (encView r.1))) := by
    rw [Game.advantage_comm]
    simp only [MPC.semiHonestAdvantage, idealView, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_comp, Function.comp_def]
    rfl
  rw [hadv]
  exact hInd x T hT

/-- **General asymptotic Theorem 10.2** ([Vadhan2016, §10.2, pp. 78–79]): for any party-count
schedule `m : ℕ → ℕ` and any centralized mechanism family `M` that is computationally `ε`-DP under
single-party changes `∃ k, PartyAdjacent (PartyAdj n) k`, if a family of `m n`-party `MPC.Protocol`
instances `P n` realizes the broadcast functionality `f n` of `M n` against every maximal passive
coalition `Finset.univ.erase k` with polynomial-size randomized simulators and negligible
distinguishing advantage against superpolynomial-size circuits, then the encoded coalition view
family of `P` is computationally `ε`-multiparty differentially private (`MultipartyCompDP`). -/
theorem multipartyCompDP_of_semiHonestMPC {m : ℕ → ℕ} {spec : ℕ → MPC.MultiOracleSpec}
    {sc : ∀ n, MPC.Schedule (m n) (spec n)} {In : ℕ → Type} {Coins : ∀ n, Fin (m n) → Type}
    {outLen viewLen : ℕ → ℕ} {PartyAdj : ∀ n, In n → In n → Prop}
    (P : ∀ n, MPC.Protocol (m n) (spec n) (sc n) (fun _ => In n) (Coins n)
      (fun _ => BitString (outLen n)))
    (W : ∀ n, MPC.MultiOracleWorld (spec n))
    (f : ∀ n, MPC.Functionality (m n) (fun _ => In n) (fun _ => BitString (outLen n)))
    (M : ∀ n, (Fin (m n) → In n) → PMF (BitString (outLen n)))
    (hf : ∀ n x, ProbComp.eval (f n x) = (M n x).map (fun y _ => y))
    (S : ∀ n (k : Fin (m n)), MPC.CoalitionSimulator (sc n) (fun _ => In n) (Coins n)
      (fun _ => BitString (outLen n)) (Finset.univ.erase k))
    (encView : ∀ n (k : Fin (m n)),
      ((i : Finset.univ.erase k) → MPC.PartyView (fun _ => In n) (Coins n) (sc n) i.val) →
        BitString (viewLen n))
    {ε : ℝ}
    (hM : ComputationallyDifferentiallyPrivate
      (fun n x x' => ∃ k : Fin (m n), PartyAdjacent (PartyAdj n) k x x') M ε)
    {Ω : ℕ → Type*} (μ : ∀ n (k : Fin (m n)), ((i : Finset.univ.erase k) → In n) → PMF (Ω n))
    (simDet : ∀ n (k : Fin (m n)), ((i : Finset.univ.erase k) → In n) →
      Ω n → BitString (outLen n) → BitString (viewLen n))
    (hSimLaw : ∀ n (k : Fin (m n)) xI y,
      (ProbComp.eval (S n k xI (fun _ => y))).map (encView n k) =
        (μ n k xI).map (simDet n k xI · y))
    {simSize : ℕ → ℕ} (hSimSize : PolynomiallyBounded simSize)
    (hSimCirc : ∀ n (k : Fin (m n)) xI, ∀ ω ∈ (μ n k xI).support,
      ∃ c : Circuit Boolean.signature (outLen n) (viewLen n),
        c.Computes Boolean.interpretation (simDet n k xI ω) ∧ c.size ≤ simSize n)
    {sSim : ℕ → ℕ} {δSim : ℕ → ℝ≥0} (hsSim : SuperPolynomial sSim) (hδSim : Crypto.Negligible δSim)
    (hInd : ∀ n (k : Fin (m n)) x, ∀ T ∈ circuitTests (viewLen n) (sSim n),
      MPC.semiHonestAdvantage (P n) (W n) (f n) (Finset.univ.erase k) (S n k) x
        (fun r => pure (T (encView n k r.1))) ≤ δSim n) :
    MultipartyCompDP PartyAdj
      (fun n k x => ((P n).realJoint (W n) (Finset.univ.erase k) x).map (encView n k ∘ Prod.fst))
      ε := by
  obtain ⟨sDP, δDP, hsDP, hδDP, hMdp⟩ := hM
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (superPolynomial_iff_forall_polynomiallyBounded.mp hsDP simSize hSimSize)
  let s : ℕ → ℕ := fun n => min (sDP n - simSize n) (sSim n)
  let cExp : ℝ≥0 := 1 + Real.toNNReal (Real.exp ε)
  let δ : ℕ → ℝ≥0 := fun n => if n < n₀ then 1 else δDP n + cExp * δSim n
  have hδ_neg : Crypto.Negligible (fun n => δDP n + cExp * δSim n) := by negligible
  refine ⟨s, δ, superPolynomial_min (superPolynomial_tsub hsDP hSimSize) hsSim, ?_, fun n k => ?_⟩
  · refine hδ_neg.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    simp [δ, not_lt.mpr hn]
  · by_cases hn : n < n₀
    · intro x y _ T _
      simp only [δ, hn, ↓reduceIte, ENNReal.coe_one]
      exact (Probability.PMF.toOuterMeasure_le_one _ _).trans le_add_self
    · have hge : n₀ ≤ n := not_lt.mp hn
      have hsle : s n + simSize n ≤ sDP n := by
        have h1 : s n ≤ sDP n - simSize n := min_le_left _ _
        have h2 : simSize n ≤ sDP n := hn₀ n hge
        omega
      have hMk : TestDifferentiallyPrivate (PartyAdjacent (PartyAdj n) k) (M n)
          (circuitTests (outLen n) (s n + simSize n)) ε (δDP n : ℝ≥0∞) :=
        ((hMdp n).mono_adj fun _ _ h => ⟨k, h⟩).mono (circuitTests_mono hsle) le_rfl le_rfl
      have hbound := testDifferentiallyPrivate_mpc_realView (P n) (W n) (f n) (M n) (hf n) k
        (Finset.univ.erase k) (Finset.notMem_erase k Finset.univ) (S n k) (encView n k)
        hMk (μ n k) (simDet n k) (hSimLaw n k) (hSimCirc n k)
        (fun x T hT => ENNReal.coe_le_coe.mpr
          (hInd n k x T (circuitTests_mono (min_le_right _ _) hT)))
      have hδeq : (δDP n : ℝ≥0∞) + (1 + ENNReal.ofReal (Real.exp ε)) * (δSim n : ℝ≥0∞) =
          (δ n : ℝ≥0∞) := by
        simp [δ, hn, cExp, ENNReal.ofReal]
      rwa [hδeq] at hbound

end MultipartyCDP

/-! ### Section 3: PPT simulator compilation and end-to-end GMW-from-OT instantiation -/

section GMWInstantiation

/-- Fixed-width delimited bit-string embedding for `List Bool` words of length at most `L`:
stores `Cslib.Encoding.delimit w` (length `2 * w.length + 1 ≤ 2 * L + 1`) padded on the right
with `false`. -/
@[expose] def padDelimited (L : ℕ) (w : List Bool) : BitString (2 * L + 1) :=
  BitString.ofList (2 * L + 1) (Cslib.Encoding.delimit w)

/-- `padDelimited L` is injective on words of length at most `L`. -/
theorem padDelimited_injective_of_length_le {L : ℕ} {w₁ w₂ : List Bool}
    (h₁ : w₁.length ≤ L) (h₂ : w₂.length ≤ L) (heq : padDelimited L w₁ = padDelimited L w₂) :
    w₁ = w₂ := by
  have hlist (w : List Bool) (hw : w.length ≤ L) :
      List.ofFn (padDelimited L w) =
        Cslib.Encoding.delimit w ++ List.replicate (2 * L + 1 - (2 * w.length + 1)) false := by
    rw [padDelimited, BitString.ofFn_ofList_eq_take, List.take_append,
      List.take_of_length_le (by
        rw [Cslib.Encoding.length_delimit]
        omega),
      Cslib.Encoding.length_delimit, List.take_replicate, Nat.min_eq_left (by omega)]
  have hcat := (hlist w₁ h₁).symm.trans ((congrArg List.ofFn heq).trans (hlist w₂ h₂))
  exact (Cslib.Encoding.delimit_append_inj hcat).1

/-- Zero-pad a `k`-bit string to a `k'`-bit string using a 1-gate De Morgan circuit. -/
private def padZeroCircuit (k k' : ℕ) : Circuit Boolean.signature k k' :=
  ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩,
    fun j => if hj : j.val < k then Wire.input ⟨j.val, hj⟩ else Wire.gate 0⟩

private theorem eval_padZeroCircuit (k k' : ℕ) (x : BitString k) (j : Fin k') :
    (padZeroCircuit k k').eval Boolean.interpretation x j =
      if hj : j.val < k then x ⟨j.val, hj⟩ else false := by
  simp only [padZeroCircuit, Circuit.eval, Function.comp_apply]
  split_ifs with hj
  · rfl
  · rfl

private theorem padZeroCircuit_padDelimited {L L' : ℕ} (_h : L ≤ L') {w : List Bool}
    (hw : w.length ≤ L) :
    (padZeroCircuit (2 * L + 1) (2 * L' + 1)).eval Boolean.interpretation
      (padDelimited L w) = padDelimited L' w := by
  funext j
  rw [eval_padZeroCircuit]
  have hlen : (Cslib.Encoding.delimit w).length = 2 * w.length + 1 :=
    Cslib.Encoding.length_delimit w
  by_cases hj : j.val < 2 * L + 1
  · simp [hj, padDelimited, BitString.ofList]
  · simp only [hj, ↓reduceDIte, padDelimited, BitString.ofList, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- Expand an `outLen`-bit word `y` into `m` zero-padded/broadcast blocks matching
`MPC.extendCoalitionBits I (fun _ => y)`. -/
private def expandCoalitionOutput (m : ℕ) (I : Finset (Fin m)) (outLen : ℕ) (y : List Bool) :
    List Bool :=
  ((List.finRange m).map fun i =>
    if i ∈ I then y.take outLen ++ List.replicate (outLen - y.length) false
    else List.replicate outLen false).flatten

private theorem expandCoalitionOutput_ofFn (m : ℕ) (I : Finset (Fin m)) {outLen : ℕ}
    (y : BitString outLen) :
    expandCoalitionOutput m I outLen (List.ofFn y) =
      MPC.extendCoalitionBits I (fun _ : I => y) := by
  rw [expandCoalitionOutput, MPC.extendCoalitionBits, BitString.ofFn_blocksEquiv_symm]
  congr 1
  conv_rhs => rw [List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  by_cases hi : i ∈ I
  · simp [hi, MPC.GMWCircuit.extendByZero]
  · simp only [hi, ↓reduceIte, MPC.GMWCircuit.extendByZero, ↓reduceDIte]
    exact (List.ofFn_const _ false).symm

private theorem computableInPolyTime_expandCoalitionOutput (m : ℕ) (I : Finset (Fin m))
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => expandCoalitionOutput m I (outLen p.1) p.2)
      (encProd encUnary encBits) encBits := by
  suffices ∀ L : List (Fin m), ComputableInPolyTime (fun p : ℕ × List Bool => (L.map fun i =>
      if i ∈ I then p.2.take (outLen p.1) ++ List.replicate (outLen p.1 - p.2.length) false
      else List.replicate (outLen p.1) false).flatten) (encProd encUnary encBits) encBits from
    this (List.finRange m)
  intro L
  induction L with
  | nil => exact ComputableInPolyTime.const []
  | cons a _ ih =>
    by_cases ha : a ∈ I <;> simp only [List.map_cons, List.flatten_cons, ha, ↓reduceIte]
    · exact ComputableInPolyTime.bitsAppend (by polytime) ih
    · exact ComputableInPolyTime.bitsAppend (by polytime) ih

private theorem length_encFamilySimInput_eq {m : ℕ} {inLen outLen : ℕ → ℕ} (I : Finset (Fin m))
    (inp : MPC.FamilySimInput ℕ m inLen outLen I) :
    (MPC.encFamilySimInput encUnary m inLen outLen I inp).length =
      (2 * inp.index + 1) + (2 * (m * inLen inp.index) + 1) + m * outLen inp.index := by
  change (Cslib.Encoding.delimit (encUnary inp.index) ++
    (Cslib.Encoding.delimit (MPC.extendCoalitionBits I inp.inputs) ++
      MPC.extendCoalitionBits I inp.outputs)).length = _
  simp only [List.length_append, Cslib.Encoding.length_delimit, encUnary_apply,
    List.length_replicate, MPC.extendCoalitionBits, List.length_ofFn]
  omega

/-- **PPT coalition simulator to polynomial-size randomized De Morgan circuit**: any uniform
strict-PPT coalition simulator family `MPC.CoalitionSimulator.Family.IsPPT` (indexed by `n : ℕ` in
unary with polynomial-time unary input/output widths `inLen`, `outLen`) has a polynomially bounded
encoded view length `viewBound n`, a polynomially bounded circuit size `simSize n`, a coin
distribution `μ n`, and a deterministic evaluator `simDet` realizing `padDelimited (viewBound n)`
of the encoded simulated view via De Morgan circuits of size at most `simSize n`. -/
theorem exists_polySize_circuit_of_coalitionSimulator_isPPT {m : ℕ}
    {inLen outLen : ℕ → ℕ} {spec : MPC.MultiOracleSpec}
    {sc : ℕ → MPC.Schedule m spec} {Coins : ℕ → Fin m → Type}
    (I : Finset (Fin m))
    (encView : ∀ n (i : Fin m),
      MPC.PartyView (fun _ => BitString (inLen n)) (Coins n) (sc n) i → List Bool)
    (S : ∀ n, MPC.CoalitionSimulator (sc n) (fun _ => BitString (inLen n)) (Coins n)
      (fun _ => BitString (outLen n)) I)
    (hin : ComputableInPolyTime inLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hSim : MPC.CoalitionSimulator.Family.IsPPT encUnary m inLen outLen I encView S) :
    ∃ (viewBound simSize : ℕ → ℕ)
      (μ : ℕ → PMF (List Bool))
      (simDet : ∀ n, ((i : I) → BitString (inLen n)) → List Bool →
        BitString (outLen n) → BitString (2 * viewBound n + 1)),
      PolynomiallyBounded viewBound ∧
      PolynomiallyBounded simSize ∧
      (∀ n xI y w,
        w ∈ (ProbComp.eval
          (MPC.encodeCoalitionView (encView n) I <$> S n xI (fun _ => y))).support →
          w.length ≤ viewBound n) ∧
      (∀ n xI y,
        (ProbComp.eval (S n xI (fun _ => y))).map
          (fun v => padDelimited (viewBound n) (MPC.encodeCoalitionView (encView n) I v)) =
        (μ n).map (simDet n xI · y)) ∧
      (∀ n xI, ∀ r ∈ (μ n).support,
        ∃ c : Circuit Boolean.signature (outLen n) (2 * viewBound n + 1),
          c.Computes Boolean.interpretation (simDet n xI r) ∧ c.size ≤ simSize n) := by
  obtain ⟨cR, dR, rawEval, hraw, hlaw⟩ := hSim.exists_polyTime_coin_evaluator
  obtain ⟨cV, dV, hlenV⟩ := hSim.length_le
  let prefHdrLen (n : ℕ) : ℕ := (2 * n + 1) + (2 * (m * inLen n) + 1)
  let simInLen (n : ℕ) : ℕ := prefHdrLen n + m * outLen n
  let coinBudget (n : ℕ) : ℕ := cR * (simInLen n + 1) ^ dR
  let viewBound (n : ℕ) : ℕ := cV * (simInLen n + 1) ^ dV
  let prefLen (n : ℕ) : ℕ := coinBudget n + prefHdrLen n
  have hviewBound_pt : ComputableInPolyTime viewBound encUnary encUnary := by
    polytime [viewBound, simInLen, prefHdrLen]
  let G (p : ℕ × List Bool) : List Bool :=
    Cslib.Encoding.delimit (rawEval (p.2.take (coinBudget p.1))
      ((p.2.drop (coinBudget p.1)).take (prefHdrLen p.1) ++
        expandCoalitionOutput m I (outLen p.1) (p.2.drop (prefLen p.1))))
  obtain ⟨circuits, hcode, heval⟩ := Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
    (n := fun n => prefLen n + outLen n) (m := fun n => 2 * viewBound n + 1)
    (by polytime [prefLen, coinBudget, simInLen, prefHdrLen]) (by polytime)
    (ComputableInPolyTime.delimit.comp (hraw.comp (ComputableInPolyTime.prod
      (f := fun p : ℕ × List Bool => p.2.take (coinBudget p.1))
      (by polytime [coinBudget, simInLen, prefHdrLen]) (ComputableInPolyTime.bitsAppend
        (left := fun p : ℕ × List Bool => (p.2.drop (coinBudget p.1)).take (prefHdrLen p.1))
        (by polytime [coinBudget, simInLen, prefHdrLen])
        ((computableInPolyTime_expandCoalitionOutput m I hout).comp
          ((ComputableInPolyTime.fst encUnary encBits).prod
            (g := fun p : ℕ × List Bool => p.2.drop (prefLen p.1))
            (by polytime [prefLen, coinBudget, simInLen, prefHdrLen])))))))
  refine ⟨viewBound, fun n => 2 + (circuits n).size, fun n => BitString.uniformList (coinBudget n),
    fun n xI r y => padDelimited (viewBound n)
      (rawEval r (MPC.encFamilySimInput encUnary m inLen outLen I ⟨n, xI, fun _ => y⟩)),
    hviewBound_pt.polynomiallyBounded,
    (PolynomiallyBounded.const 2).add
      (((ComputableInPolyTime.length_list Boolean.encGate).comp hcode.fst').of_enc_eq
        fun n => congrArg encUnary (Circuit.length_code_fst (circuits n)).symm).polynomiallyBounded,
    fun n xI y w hw => by
      simpa only [encBits_apply, length_encFamilySimInput_eq, viewBound, simInLen, prefHdrLen]
        using hlenV ⟨n, xI, fun _ => y⟩ w hw,
    fun n xI y => by
      simpa only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, encBits_apply,
        length_encFamilySimInput_eq] using
        congrArg (PMF.map (padDelimited (viewBound n))) (hlaw ⟨n, xI, fun _ => y⟩), ?_⟩
  intro n xI r hr
  have hrLen : r.length = coinBudget n := BitString.length_of_mem_support_uniformList hr
  let hdr := Cslib.Encoding.delimit (encUnary n) ++
    Cslib.Encoding.delimit (MPC.extendCoalitionBits I xI)
  have hhdrLen : hdr.length = prefHdrLen n := by
    simp only [hdr, prefHdrLen, List.length_append, Cslib.Encoding.length_delimit,
      encUnary_apply, List.length_replicate, MPC.extendCoalitionBits, List.length_ofFn]
  have hprefLen : (r ++ hdr).length = prefLen n := by simp [prefLen, hrLen, hhdrLen]
  suffices ∀ (L : ℕ) (_ : (r ++ hdr).length = L) (c : Circuit _ (L + outLen n) _),
      (∀ x j, c.eval Boolean.interpretation x j = (G (n, List.ofFn x)).getD j.val false) →
      ∃ c' : Circuit _ (outLen n) _, c'.Computes Boolean.interpretation _ ∧
        c'.size ≤ 2 + c.size from this (prefLen n) hprefLen (circuits n) (heval n)
  rintro _ rfl c hc
  refine ⟨Boolean.prefixCircuit (r ++ hdr) c, fun y => funext fun j => ?_,
    (Boolean.size_prefixCircuit _ _).le⟩
  rw [Boolean.eval_prefixCircuit, hc, List.ofFn_fin_append, List.ofFn_getElem]
  simp only [G, ← hprefLen, List.drop_left, expandCoalitionOutput_ofFn, padDelimited]
  rw [List.append_assoc, List.take_left' hrLen, List.drop_left' hrLen, List.take_left' hhdrLen,
    List.append_assoc]
  rfl

/-- Broadcast a single `outLen p.1`-bit word evaluator `F` across all `m` parties so
`MPC.wordRandomizedFunctionality` delivers the identical output to every party. -/
@[expose] def broadcastWord (m : ℕ) (outLen : ℕ → ℕ) (F : ℕ × List Bool → List Bool)
    (p : ℕ × List Bool) : List Bool :=
  (List.replicate m
    ((F p).take (outLen p.1) ++ List.replicate (outLen p.1 - (F p).length) false)).flatten

/-- Single-output centralized randomized mechanism on `m`-party bit-string inputs induced by a word
evaluator `F : ℕ × List Bool → List Bool` with `coins n` fair random bits and `outLen n`-bit
outputs. -/
@[expose] noncomputable def wordMechanism (m : ℕ) (coins inLen outLen : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) (n : ℕ) (x : Fin m → BitString (inLen n)) :
    PMF (BitString (outLen n)) :=
  (Probability.PMF.uniformOfFintype (BitString (coins n))).map fun r j =>
    (F (n, MPC.encodeCoinsAndInputs m (coins n) (inLen n) r x)).getD j.val false

private theorem getD_broadcastWord (m : ℕ) (outLen : ℕ → ℕ) (F : ℕ × List Bool → List Bool)
    (p : ℕ × List Bool) (i : Fin m) (j : Fin (outLen p.1)) :
    (broadcastWord m outLen F p).getD (i.val * outLen p.1 + j.val) false =
      (F p).getD j.val false := by
  let y : List Bool := (F p).take (outLen p.1) ++ List.replicate (outLen p.1 - (F p).length) false
  have hylen : y.length = outLen p.1 := by
    simp only [y, List.length_append, List.length_take, List.length_replicate]
    omega
  rw [← BitString.getD_listRow j.isLt, broadcastWord,
    BitString.listRow_flatten (fun w hw => by
        rw [List.eq_of_mem_replicate hw]
        exact hylen) (by simp)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, i.isLt, ↓reduceIte,
    Option.getD_some, List.getElem?_append]
  by_cases hlt : j.val < (F p).length
  · simp [hlt]
  · simp only [List.length_take, lt_min_iff, j.isLt, true_and, hlt, ↓reduceIte,
      List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
    split_ifs <;> rfl

theorem eval_wordRandomizedFunctionality_broadcastWord (m : ℕ)
    (coins inLen outLen : ℕ → ℕ) (F : ℕ × List Bool → List Bool) (n : ℕ)
    (x : Fin m → BitString (inLen n)) :
    ProbComp.eval (MPC.wordRandomizedFunctionality m coins inLen outLen
        (broadcastWord m outLen F) n x) =
      (wordMechanism m coins inLen outLen F n x).map (fun y _ => y) := by
  simp only [MPC.wordRandomizedFunctionality, MPC.randomizedFunctionality, wordMechanism,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_comp,
    Function.comp_def]
  change (Probability.PMF.uniformOfFintype (BitString (coins n))).map _ =
    (Probability.PMF.uniformOfFintype (BitString (coins n))).map _
  refine congrArg (fun g => (Probability.PMF.uniformOfFintype (BitString (coins n))).map g)
    (funext fun r => funext fun i => funext fun j => ?_)
  exact getD_broadcastWord m outLen F (n, MPC.encodeCoinsAndInputs m (coins n) (inLen n) r x) i j

private theorem computableInPolyTime_broadcastWord (m : ℕ) {outLen : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool}
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ComputableInPolyTime (broadcastWord m outLen F) (encProd encUnary encBits) encBits := by
  have hy : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (F p).take (outLen p.1) ++ List.replicate (outLen p.1 - (F p).length) false)
      (encProd encUnary encBits) encBits := by
    polytime
  induction m with
  | zero => exact ComputableInPolyTime.const ([] : List Bool)
  | succ m ih =>
    exact (hy.bitsAppend ih).of_enc_eq fun p => by
      simp only [broadcastWord, List.replicate_succ, List.flatten_cons, encBits_apply]

private theorem polynomiallyBounded_finset_sup {m : ℕ} (g : Fin m → ℕ → ℕ)
    (hg : ∀ k, PolynomiallyBounded (g k)) :
    PolynomiallyBounded (fun n => Finset.univ.sup fun k : Fin m => g k n) := by
  have hsum : ∀ s : Finset (Fin m), PolynomiallyBounded (fun n => ∑ k ∈ s, g k n) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using PolynomiallyBounded.const 0
    | insert a s ha ih => simpa [Finset.sum_insert ha] using (hg a).add ih
  exact (hsum Finset.univ).mono_of_le fun n =>
    Finset.sup_le fun k hk =>
      Finset.single_le_sum (f := fun j => g j n) (fun _ _ => Nat.zero_le _) hk

private theorem map_snd_evalWith_of_perfectProper {m : ℕ} [NeZero m]
    {spec : MPC.MultiOracleSpec} {sc : MPC.Schedule m spec} {In Coins Out : Fin m → Type}
    {P : MPC.Protocol m spec sc In Coins Out} {W : MPC.MultiOracleWorld spec}
    {f : MPC.Functionality m In Out}
    {S : (I : Finset (Fin m)) → MPC.CoalitionSimulator sc In Coins Out I}
    (hPriv : MPC.PerfectSemiHonestPrivateProper P W f S) (x : (i : Fin m) → In i) :
    (P.evalWith W x).map Prod.snd = ProbComp.eval (f x) := by
  have hne : Finset.univ.erase (0 : Fin m) ≠ Finset.univ := fun h =>
    (Finset.notMem_erase (0 : Fin m) Finset.univ) (h.symm ▸ Finset.mem_univ 0)
  have h1 := congrArg (PMF.map Prod.snd) (hPriv (Finset.univ.erase 0) hne x)
  have hlhs : (ProbComp.eval (MPC.idealJoint f (Finset.univ.erase 0)
      (S (Finset.univ.erase 0)) x)).map Prod.snd = ProbComp.eval (f x) := by
    simp only [MPC.eval_idealJoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hconst (a : (i : Fin m) → Out i) :
        (ProbComp.eval (S (Finset.univ.erase 0) ((Finset.univ.erase 0).restrict x)
          ((Finset.univ.erase 0).restrict a))).map (fun _ => a) = PMF.pure a :=
      PMF.map_const _ _
    simp_rw [hconst, PMF.bind_pure]
  have hrhs : (P.realJoint W (Finset.univ.erase 0) x).map Prod.snd =
      (P.evalWith W x).map Prod.snd := by
    simp only [MPC.Protocol.realJoint, PMF.map_comp]
    rfl
  exact hrhs.symm.trans (h1.symm.trans hlhs)

/-- **End-to-end 3-item instantiation of [Vadhan2016, §10.2, Theorem 10.2, pp. 78–79] via
polynomial-time GMW in `ot14World`:** given any fixed party count `m ≥ 1` (`[NeZero m]`) and any
polynomial-time computable randomized mechanism `wordMechanism m coins inLen outLen F` that is
computationally `ε`-DP under single-party changes `∃ k, PartyAdjacent (PartyAdj n) k`, there exist
a uniform polynomial-time Boolean circuit family `C` and a polynomially bounded view-length bound
`viewBound` such that the explicit `m`-party $\text{OT}_1^4$-hybrid GMW protocol
`P n := MPC.gmwOT14RandomizedProtocol m (coins n) (inLen n) (outLen n) (C n)` satisfies all three
items of Theorem 10.2:
1. **Multiparty computational `ε`-DP:** the delimited fixed-width coalition view encoding
   `padDelimited (viewBound n) (MPC.encodeCoalitionView ...)` is `MultipartyCompDP` (with every
   supported encoded view having length at most `viewBound n`, so `padDelimited (viewBound n)` is
   injective on the support);
2. **Exact output distribution:** for every `n` and input `x`, the joint output distribution
   `((P n).evalWith MPC.ot14World x).map Prod.snd` equals
   `(wordMechanism ... n x).map (fun y _ => y)` (in particular every party `i : Fin m` receives
   the exact output law `wordMechanism ... n x`);
3. **Polynomial-time computability:** `C` is uniformly polynomial-time constructible and `P`
   satisfies `MPC.Protocol.Family.IsOraclePPT`. -/
theorem exists_multipartyCompDP_ot14_of_polyTime (m : ℕ) [NeZero m]
    {coins inLen outLen : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    {PartyAdj : ∀ n, BitString (inLen n) → BitString (inLen n) → Prop} {ε : ℝ}
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hin : ComputableInPolyTime inLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    (hM : ComputationallyDifferentiallyPrivate
      (fun n x x' => ∃ k : Fin m, PartyAdjacent (PartyAdj n) k x x')
      (wordMechanism m coins inLen outLen F) ε) :
    ∃ (C : (n : ℕ) → Circuit Boolean.signature (m * inLen n + coins n) (m * outLen n))
      (viewBound : ℕ → ℕ),
      ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode ∧
      PolynomiallyBounded viewBound ∧
      (∀ n (k : Fin m) x v,
        v ∈ (((MPC.gmwOT14RandomizedProtocol m (coins n) (inLen n) (outLen n) (C n)).realJoint
          MPC.ot14World (Finset.univ.erase k) x).map Prod.fst).support →
        (MPC.encodeCoalitionView
          (MPC.encGMWPartyView m (coins n) (inLen n) (outLen n) (C n))
          (Finset.univ.erase k) v).length ≤ viewBound n) ∧
      MultipartyCompDP (m := fun _ => m) PartyAdj
        (fun n k x =>
          ((MPC.gmwOT14RandomizedProtocol m (coins n) (inLen n) (outLen n) (C n)).realJoint
            MPC.ot14World (Finset.univ.erase k) x).map
            (fun r => padDelimited (viewBound n)
              (MPC.encodeCoalitionView
                (MPC.encGMWPartyView m (coins n) (inLen n) (outLen n) (C n))
                (Finset.univ.erase k) r.1))) ε ∧
      (∀ n x,
        ((MPC.gmwOT14RandomizedProtocol m (coins n) (inLen n) (outLen n) (C n)).evalWith
          MPC.ot14World x).map Prod.snd =
        (wordMechanism m coins inLen outLen F n x).map (fun y _ => y)) ∧
      MPC.Protocol.Family.IsOraclePPT encUnary m inLen
        (fun n => MPC.gmwOT14RandomizedProtocol m (coins n) (inLen n) (outLen n) (C n))
        (fun n => MPC.encGMWPartyView m (coins n) (inLen n) (outLen n) (C n))
        (fun _ _ y => List.ofFn y) := by
  classical
  obtain ⟨C, hC_code, _, hPriv, hProtoPPT, hSimPPT⟩ :=
    MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime m hcoins hin hout
      (computableInPolyTime_broadcastWord m hout hF)
  let P (n : ℕ) := MPC.gmwOT14RandomizedProtocol m (coins n) (inLen n) (outLen n) (C n)
  let encV (n : ℕ) := MPC.encGMWPartyView m (coins n) (inLen n) (outLen n) (C n)
  let S (n : ℕ) := MPC.gmwOT14RandomizedSim m (coins n) (inLen n) (outLen n) (C n)
  have hne (k : Fin m) : Finset.univ.erase k ≠ Finset.univ := fun h =>
    (Finset.notMem_erase k Finset.univ) (h.symm ▸ Finset.mem_univ k)
  choose vB sS μ simDet hvB_poly hsS_poly hvB_len hSimLaw hSimCirc using
    fun k : Fin m => exists_polySize_circuit_of_coalitionSimulator_isPPT (Finset.univ.erase k)
      encV (fun n => S n (Finset.univ.erase k)) hin hout (hSimPPT (Finset.univ.erase k) (hne k))
  let viewBound (n : ℕ) : ℕ := Finset.univ.sup fun k : Fin m => vB k n
  have hvB_le (k : Fin m) (n : ℕ) : vB k n ≤ viewBound n :=
    Finset.le_sup (f := fun j : Fin m => vB j n) (Finset.mem_univ k)
  let padMap (k : Fin m) (n : ℕ) : BitString (2 * vB k n + 1) → BitString (2 * viewBound n + 1) :=
    (padZeroCircuit (2 * vB k n + 1) (2 * viewBound n + 1)).eval Boolean.interpretation
  have hlen_sim (n : ℕ) (k : Fin m) xI y v
      (hv : v ∈ (ProbComp.eval (S n (Finset.univ.erase k) xI (fun _ => y))).support) :
      (MPC.encodeCoalitionView (encV n) (Finset.univ.erase k) v).length ≤ vB k n :=
    hvB_len k n xI y _ (by
      rw [ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨v, hv, rfl⟩)
  refine ⟨C, viewBound, hC_code, polynomiallyBounded_finset_sup vB hvB_poly, ?_,
    multipartyCompDP_of_semiHonestMPC (m := fun _ => m) P (fun _ => MPC.ot14World)
      (MPC.wordRandomizedFunctionality m coins inLen outLen (broadcastWord m outLen F))
      (wordMechanism m coins inLen outLen F)
      (eval_wordRandomizedFunctionality_broadcastWord m coins inLen outLen F)
      (fun n k => S n (Finset.univ.erase k))
      (fun n k v => padDelimited (viewBound n)
        (MPC.encodeCoalitionView (encV n) (Finset.univ.erase k) v))
      hM (fun n k _ => μ k n) (fun n k xI r y => padMap k n (simDet k n xI r y))
      (fun n k xI y => by
        have h1 := congrArg (PMF.map (padMap k n)) (hSimLaw k n xI y)
        rw [PMF.map_comp, PMF.map_comp] at h1
        exact (PMF.map_congr_on_support _ _ _ fun v hv =>
          (padZeroCircuit_padDelimited (hvB_le k n) (hlen_sim n k xI y v hv)).symm).trans h1)
      ((polynomiallyBounded_finset_sup sS hsS_poly).add (PolynomiallyBounded.const 1))
      (fun n k xI r hr => by
        obtain ⟨c, hc, hcs⟩ := hSimCirc k n xI r hr
        exact ⟨(padZeroCircuit (2 * vB k n + 1) (2 * viewBound n + 1)).comp c,
          fun y => by rw [Circuit.eval_comp, hc y],
          Nat.add_le_add_right (hcs.trans (Finset.le_sup (f := fun j : Fin m => sS j n)
            (Finset.mem_univ k))) 1⟩)
      superPolynomial_two_pow Crypto.negligible_zero
      (fun n k x _ _ => ((MPC.semiHonestAdvantage_eq_zero_iff _ _ _ _ _ _).mpr
        (hPriv n (Finset.univ.erase k) (hne k) x) _).le),
    fun n x => (map_snd_evalWith_of_perfectProper (hPriv n) x).trans
      (eval_wordRandomizedFunctionality_broadcastWord m coins inLen outLen F n x),
    hProtoPPT⟩
  intro n k x v hv
  rw [← hPriv n (Finset.univ.erase k) (hne k) x, MPC.eval_idealJoint,
    eval_wordRandomizedFunctionality_broadcastWord, PMF.map_bind, PMF.bind_map,
    PMF.mem_support_bind_iff] at hv
  obtain ⟨y, _, hv'⟩ := hv
  dsimp only [Function.comp_def] at hv'
  rw [PMF.map_comp, PMF.mem_support_map_iff] at hv'
  obtain ⟨v', hv'supp, rfl⟩ := hv'
  exact (hlen_sim n k _ y v' hv'supp).trans (hvB_le k n)

/-- **Reduction from $\text{OT}_1^4$-hybrid to 1-out-of-2 bit OT (`otWorld Bool`):** composing
`gmwOT14RandomizedProtocol` with `bcrOT1NProtocol 2 Bool` (`OT1N.lean`) realizes the exact
broadcast functionality of any polynomial-time randomized mechanism in `otWorld Bool` with exact
zero-error proper-coalition semi-honest privacy and identical output distribution. -/
theorem exists_perfectSemiHonestPrivate_ot12_broadcast (m : ℕ) [NeZero m]
    {coins inLen outLen : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hcoins : ComputableInPolyTime coins encUnary encUnary)
    (hin : ComputableInPolyTime inLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (n : ℕ) → Circuit Boolean.signature (m * inLen n + coins n) (m * outLen n),
      ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode ∧
      (∀ n, MPC.PerfectSemiHonestPrivateProper
        ((MPC.gmwOT14RandomizedProtocol m (coins n) (inLen n) (outLen n) (C n)).compose
          (fun _ => MPC.bcrOT1NProtocol 2 Bool))
        (MPC.otWorld Bool)
        (MPC.wordRandomizedFunctionality m coins inLen outLen (broadcastWord m outLen F) n)
        (fun I => MPC.composeSim
          (MPC.gmwOT14RandomizedProtocol m (coins n) (inLen n) (outLen n) (C n))
          (MPC.gmwOT14RandomizedSim m (coins n) (inLen n) (outLen n) (C n) I)
          (fun _ => MPC.bcrOT1NSim 2 Bool))) ∧
      (∀ n x,
        (((MPC.gmwOT14RandomizedProtocol m (coins n) (inLen n) (outLen n) (C n)).compose
          (fun _ => MPC.bcrOT1NProtocol 2 Bool)).evalWith (MPC.otWorld Bool) x).map Prod.snd =
        (wordMechanism m coins inLen outLen F n x).map (fun y _ => y)) := by
  obtain ⟨C, hC_code, _, hPriv, _, _⟩ :=
    MPC.exists_perfectSemiHonestPrivate_ot14_of_polyTime m hcoins hin hout
      (computableInPolyTime_broadcastWord m hout hF)
  have hPrivOT12 := fun n =>
    (hPriv n).compose (fun _ => MPC.perfectSemiHonestPrivate_bcrOT1N 2 Bool)
  exact ⟨C, hC_code, hPrivOT12, fun n x =>
    (map_snd_evalWith_of_perfectProper (hPrivOT12 n) x).trans
      (eval_wordRandomizedFunctionality_broadcastWord m coins inLen outLen F n x)⟩

end GMWInstantiation

/-! ### Section 4: `O(1 / (ε n))` accuracy corollary for counting queries and inner product -/

section AccuracyCorollary

/-- Clamp an integer to `{0, …, n}` as a natural number. -/
@[expose] def clampCount (n : ℕ) (z : ℤ) : ℕ :=
  min n z.toNat

/-- Encode a natural number into `BitString w` via `BitVec.ofNat`. -/
@[expose] def encodeCountBitString (w k : ℕ) : BitString w :=
  BitString.equivBitVec.symm (BitVec.ofNat w k)

/-- Decode a `BitString w` to its unsigned natural value. -/
@[expose] def decodeCountBitString {w : ℕ} (z : BitString w) : ℕ :=
  (BitString.equivBitVec z).toNat

theorem decodeCountBitString_encodeCountBitString {w k : ℕ} (hk : k < 2 ^ w) :
    decodeCountBitString (encodeCountBitString w k) = k := by
  simp [decodeCountBitString, encodeCountBitString, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem abs_clampCount_sub_le (n c : ℕ) (hc : c ≤ n) (z : ℤ) :
    |((clampCount n ((c : ℤ) + z) : ℕ) : ℝ) - (c : ℝ)| ≤ |(z : ℝ)| := by
  have hZ : |((clampCount n ((c : ℤ) + z) : ℕ) : ℤ) - (c : ℤ)| ≤ |z| := by
    simp only [clampCount]
    by_cases hneg : (c : ℤ) + z ≤ 0
    · rw [Int.toNat_of_nonpos hneg, Nat.min_zero, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg c), abs_of_nonpos (by omega)]
      omega
    · rw [Nat.cast_min, Int.toNat_of_nonneg (le_of_not_ge hneg), abs_le]
      rcases le_total z 0 with hz | hz
      · rw [abs_of_nonpos hz]
        constructor <;> omega
      · rw [abs_of_nonneg hz]
        constructor <;> omega
  exact_mod_cast hZ

/-- Integer-valued count `∑ i : Fin n, 1_{q (x i)}` on an `n`-row dataset. -/
@[expose] def countQueryInt {n : ℕ} {X : Type*} (q : X → Bool) (x : Fin n → X) : ℤ :=
  ∑ i : Fin n, if q (x i) then (1 : ℤ) else 0

private theorem sensitivity_countQueryInt {n : ℕ} {X : Type*} (q : X → Bool) :
    Sensitivity (HammingAdjacent (ι := Fin n) (X := X))
      (fun x => (countQueryInt q x : ℝ)) 1 := by
  intro x y hxy
  dsimp only
  by_cases heq : x = y
  · subst heq
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    have hdiff : countQueryInt q x - countQueryInt q y =
        (if q (x i) then (1 : ℤ) else 0) - (if q (y i) then (1 : ℤ) else 0) := by
      simp only [countQueryInt, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)
      rw [hxy.eq_of_ne hi hj, sub_self]
    have habs : |(countQueryInt q x - countQueryInt q y : ℤ)| ≤ 1 := by
      rw [hdiff]
      cases q (x i) <;> cases q (y i) <;> decide
    exact_mod_cast habs

/-- **Clamped discrete Laplace counting-query mechanism** releasing `min n (max 0 (count + Z))`
where `Z ← discreteLaplace (1 / ε)`, encoded into `Nat.clog 2 (n + 1)` bits. -/
@[expose] noncomputable def clampedDiscreteLaplaceCount {X : Type*} (q : X → Bool) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) (x : Fin n → X) : PMF (BitString (Nat.clog 2 (n + 1))) :=
  (addNoise (countQueryInt q) (discreteLaplace (1 / ε) (by positivity)) x).map
    (fun z => encodeCountBitString (Nat.clog 2 (n + 1)) (clampCount n z))

/-- `clampedDiscreteLaplaceCount` is information-theoretically `(ε, 0)`-differentially private
under `HammingAdjacent`. -/
theorem differentiallyPrivate_clampedDiscreteLaplaceCount {X : Type*} (q : X → Bool) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) :
    DifferentiallyPrivate (HammingAdjacent (ι := Fin n) (X := X))
      (clampedDiscreteLaplaceCount q hε n) ε 0 :=
  (differentiallyPrivate_addNoise_discreteLaplace one_pos (sensitivity_countQueryInt q) hε).map _

/-- `clampedDiscreteLaplaceCount` is computationally `ε`-differentially private under
single-party changes `∃ k, PartyAdjacent (fun _ _ => True) k`. -/
theorem computationallyDifferentiallyPrivate_clampedDiscreteLaplaceCount {X : Type*} (q : X → Bool)
    {ε : ℝ} (hε : 0 < ε) :
    ComputationallyDifferentiallyPrivate
      (fun n (x x' : Fin n → X) => ∃ k : Fin n, PartyAdjacent (fun _ _ => True) k x x')
      (clampedDiscreteLaplaceCount q hε) ε := by
  refine ComputationallyDifferentiallyPrivate.of_differentiallyPrivate Crypto.negligible_zero
    fun n => (differentiallyPrivate_clampedDiscreteLaplaceCount q hε n).mono_adj ?_
  rintro x x' ⟨k, _, hother⟩ i hi j hj
  have hik : i = k := by
    by_contra hne
    exact hi (hother i hne)
  have hjk : j = k := by
    by_contra hne
    exact hj (hother j hne)
  exact hik.trans hjk.symm

/-- **Exact `O(1 / (ε n))` accuracy bound for `clampedDiscreteLaplaceCount`** ([Vadhan2016, §10.2,
p. 79]): for every `n ≠ 0`, `ε > 0`, `β > 0`, and dataset `x : Fin n → X`, the decoded normalized
estimate exceeds error `Real.log (2 / β) / (ε * n)` with probability at most `β`. -/
theorem clampedDiscreteLaplaceCount_error_le {X : Type*} (q : X → Bool) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : n ≠ 0) {β : ℝ} (hβ : 0 < β) (x : Fin n → X) :
    (clampedDiscreteLaplaceCount q hε n x).toOuterMeasure
      {z | Real.log (2 / β) / (ε * n) <
        |(decodeCountBitString z : ℝ) / n - (countQueryInt q x : ℝ) / n|} ≤
      ENNReal.ofReal β := by
  by_cases hβ2 : 2 < β
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith))
  · have ha0 : 0 ≤ Real.log (2 / β) / ε :=
      div_nonneg (Real.log_nonneg ((one_le_div hβ).mpr (not_lt.mp hβ2))) hε.le
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcount_le : (Finset.univ.filter fun i : Fin n => q (x i) = true).card ≤ n :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hcount_eq : countQueryInt q x =
        ((Finset.univ.filter fun i : Fin n => q (x i) = true).card : ℤ) := by
      simp [countQueryInt, Finset.sum_boole]
    have hpow : n < 2 ^ Nat.clog 2 (n + 1) :=
      Nat.lt_of_succ_le (Nat.le_pow_clog Nat.one_lt_two (n + 1))
    rw [clampedDiscreteLaplaceCount, addNoise_eq_map, PMF.map_comp, PMF.toOuterMeasure_map_apply]
    have hsub :
        ((fun z => encodeCountBitString (Nat.clog 2 (n + 1))
          (clampCount n (countQueryInt q x + z))) ⁻¹'
          {z | Real.log (2 / β) / (ε * n) <
            |(decodeCountBitString z : ℝ) / n - (countQueryInt q x : ℝ) / n|}) ⊆
        {z : ℤ | Real.log (2 / β) / ε < |(z : ℝ)|} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
      rw [decodeCountBitString_encodeCountBitString
        (lt_of_le_of_lt (Nat.min_le_left _ _) hpow :
          clampCount n (countQueryInt q x + z) < 2 ^ Nat.clog 2 (n + 1))] at hz
      have hdiv : |((clampCount n (countQueryInt q x + z) : ℕ) : ℝ) / n -
          (countQueryInt q x : ℝ) / n| ≤ |(z : ℝ)| / n := by
        rw [← sub_div, abs_div, abs_of_pos hn_pos]
        exact div_le_div_of_nonneg_right
          (hcount_eq ▸ abs_clampCount_sub_le n _ hcount_le z) hn_pos.le
      have hlt : (Real.log (2 / β) / ε) / n < |(z : ℝ)| / n := by
        have hrew : (Real.log (2 / β) / ε) / n = Real.log (2 / β) / (ε * n) := by field_simp
        exact hrew.symm ▸ lt_of_lt_of_le hz hdiv
      exact (div_lt_div_iff_of_pos_right hn_pos).mp hlt
    refine (MeasureTheory.measure_mono hsub).trans
      ((discreteLaplace_toOuterMeasure_lt_abs_le (1 / ε) (by positivity) ha0).trans
        (ENNReal.ofReal_le_ofReal ?_))
    have hexp : -(Real.log (2 / β) / ε) / (1 / ε) = -Real.log (2 / β) := by field_simp
    rw [hexp, Real.exp_neg, Real.exp_log (div_pos two_pos hβ)]
    field_simp
    exact le_rfl

/-- **Multiparty CDP `O(1 / (ε n))` counting-query accuracy corollary** ([Vadhan2016, §10.2,
p. 79]): any `n`-party semi-honest MPC protocol realizing the broadcast functionality of
`clampedDiscreteLaplaceCount q hε` with polynomial-size randomized simulators and negligible
distinguishing advantage against superpolynomial-size circuits is computationally `ε`-multiparty DP
(`MultipartyCompDP` in the local-input `n`-party model) and, whenever its output distribution
matches `clampedDiscreteLaplaceCount q hε`, achieves error at most `Real.log (2 / β) / (ε * n)`
with probability at least `1 - β` for every `n ≠ 0`, `ε > 0`, and `β > 0`. -/
theorem multipartyCompDP_countingQuery_accuracy {X : Type} (q : X → Bool) {ε : ℝ} (hε : 0 < ε)
    {spec : ℕ → MPC.MultiOracleSpec} {sc : ∀ n, MPC.Schedule n (spec n)}
    {Coins : ∀ n, Fin n → Type} {viewLen : ℕ → ℕ}
    (P : ∀ n, MPC.Protocol n (spec n) (sc n) (fun _ => X) (Coins n)
      (fun _ => BitString (Nat.clog 2 (n + 1))))
    (W : ∀ n, MPC.MultiOracleWorld (spec n))
    (f : ∀ n, MPC.Functionality n (fun _ => X) (fun _ => BitString (Nat.clog 2 (n + 1))))
    (hf : ∀ n x, ProbComp.eval (f n x) =
      (clampedDiscreteLaplaceCount q hε n x).map (fun y _ => y))
    (S : ∀ n (k : Fin n), MPC.CoalitionSimulator (sc n) (fun _ => X) (Coins n)
      (fun _ => BitString (Nat.clog 2 (n + 1))) (Finset.univ.erase k))
    (encView : ∀ n (k : Fin n),
      ((i : Finset.univ.erase k) → MPC.PartyView (fun _ => X) (Coins n) (sc n) i.val) →
        BitString (viewLen n))
    {Ω : ℕ → Type*} (μ : ∀ n (k : Fin n), ((i : Finset.univ.erase k) → X) → PMF (Ω n))
    (simDet : ∀ n (k : Fin n), ((i : Finset.univ.erase k) → X) →
      Ω n → BitString (Nat.clog 2 (n + 1)) → BitString (viewLen n))
    (hSimLaw : ∀ n (k : Fin n) xI y,
      (ProbComp.eval (S n k xI (fun _ => y))).map (encView n k) =
        (μ n k xI).map (simDet n k xI · y))
    {simSize : ℕ → ℕ} (hSimSize : PolynomiallyBounded simSize)
    (hSimCirc : ∀ n (k : Fin n) xI, ∀ ω ∈ (μ n k xI).support,
      ∃ c : Circuit Boolean.signature (Nat.clog 2 (n + 1)) (viewLen n),
        c.Computes Boolean.interpretation (simDet n k xI ω) ∧ c.size ≤ simSize n)
    {sSim : ℕ → ℕ} {δSim : ℕ → ℝ≥0} (hsSim : SuperPolynomial sSim) (hδSim : Crypto.Negligible δSim)
    (hInd : ∀ n (k : Fin n) x, ∀ T ∈ circuitTests (viewLen n) (sSim n),
      MPC.semiHonestAdvantage (P n) (W n) (f n) (Finset.univ.erase k) (S n k) x
        (fun r => pure (T (encView n k r.1))) ≤ δSim n)
    (hOut : ∀ n (i : Fin n) x,
      ((P n).evalWith (W n) x).map (fun r => r.2 i) = clampedDiscreteLaplaceCount q hε n x) :
    MultipartyCompDP (m := id) (fun _ _ _ => True)
      (fun n k x => ((P n).realJoint (W n) (Finset.univ.erase k) x).map (encView n k ∘ Prod.fst))
      ε ∧
    ∀ {n : ℕ}, n ≠ 0 → ∀ (i : Fin n) {β : ℝ}, 0 < β → ∀ x : Fin n → X,
      (((P n).evalWith (W n) x).map (fun r => r.2 i)).toOuterMeasure
        {z | Real.log (2 / β) / (ε * n) <
          |(decodeCountBitString z : ℝ) / n - (countQueryInt q x : ℝ) / n|} ≤
        ENNReal.ofReal β := by
  refine ⟨multipartyCompDP_of_semiHonestMPC P W f (clampedDiscreteLaplaceCount q hε) hf S encView
    (computationallyDifferentiallyPrivate_clampedDiscreteLaplaceCount q hε) μ simDet hSimLaw
    hSimSize hSimCirc hsSim hδSim hInd, ?_⟩
  intro n hn i β hβ x
  rw [hOut n i x]
  exact clampedDiscreteLaplaceCount_error_le q hε hn hβ x

/-- Integer-valued inner product `∑ i : Fin n, 1_{x 0 i && x 1 i}` of two parties' `n`-bit
vectors. -/
@[expose] def innerProdCountInt {n : ℕ} (x : Fin 2 → Fin n → Bool) : ℤ :=
  countQueryInt (fun p : Bool × Bool => p.1 && p.2) (fun i => (x 0 i, x 1 i))

/-- **Clamped discrete Laplace two-party normalized inner-product mechanism**: party `0` holds
`x 0 : Fin n → Bool`, party `1` holds `x 1 : Fin n → Bool`, and the mechanism releases the clamped
noisy inner product in `BitString (Nat.clog 2 (n + 1))`. -/
@[expose] noncomputable def clampedDiscreteLaplaceInnerProduct {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (x : Fin 2 → Fin n → Bool) : PMF (BitString (Nat.clog 2 (n + 1))) :=
  clampedDiscreteLaplaceCount (fun p : Bool × Bool => p.1 && p.2) hε n (fun i => (x 0 i, x 1 i))

/-- `clampedDiscreteLaplaceInnerProduct` is computationally `ε`-DP under single-party
`HammingAdjacent` changes and achieves `Real.log (2 / β) / (ε * n)` error for every `n ≠ 0`,
`ε > 0`, and `β > 0` ([Vadhan2016, §10.2, p. 79]). -/
theorem clampedDiscreteLaplaceInnerProduct_cdp_and_error {ε : ℝ} (hε : 0 < ε) :
    ComputationallyDifferentiallyPrivate
      (fun n (x x' : Fin 2 → Fin n → Bool) =>
        ∃ k : Fin 2, PartyAdjacent HammingAdjacent k x x')
      (clampedDiscreteLaplaceInnerProduct hε) ε ∧
    ∀ {n : ℕ}, n ≠ 0 → ∀ {β : ℝ}, 0 < β → ∀ x : Fin 2 → Fin n → Bool,
      (clampedDiscreteLaplaceInnerProduct hε n x).toOuterMeasure
        {z | Real.log (2 / β) / (ε * n) <
          |(decodeCountBitString z : ℝ) / n - (innerProdCountInt x : ℝ) / n|} ≤
        ENNReal.ofReal β := by
  refine ⟨ComputationallyDifferentiallyPrivate.of_differentiallyPrivate Crypto.negligible_zero
    fun n => ?_, fun {_} hn {_} hβ x =>
      clampedDiscreteLaplaceCount_error_le (fun p : Bool × Bool => p.1 && p.2) hε hn hβ _⟩
  intro x x' hxx' S
  refine differentiallyPrivate_clampedDiscreteLaplaceCount
    (fun p : Bool × Bool => p.1 && p.2) hε n ?_ S
  obtain ⟨k, hk, hother⟩ := hxx'
  intro i hi j hj
  fin_cases k
  · have h1 : x 1 = x' 1 := hother 1 (by decide)
    have hne_i : x 0 i ≠ x' 0 i := fun h0 => hi (Prod.ext h0 (congrFun h1 i))
    have hne_j : x 0 j ≠ x' 0 j := fun h0 => hj (Prod.ext h0 (congrFun h1 j))
    exact hk hne_i hne_j
  · have h0 : x 0 = x' 0 := hother 0 (by decide)
    have hne_i : x 1 i ≠ x' 1 i := fun h1 => hi (Prod.ext (congrFun h0 i) h1)
    have hne_j : x 1 j ≠ x' 1 j := fun h1 => hj (Prod.ext (congrFun h0 j) h1)
    exact hk hne_i hne_j

end AccuracyCorollary

/-! ### Section 5: Non-vacuous positive and falsification witnesses -/

section Witnesses

-- Positive witness 1: end-to-end 3-item instantiation of `exists_multipartyCompDP_ot14_of_polyTime`
-- for a 2-party polynomial-time randomized XOR-with-randomized-response mechanism
-- (`Pr[out = x_0[0] ^^ x_1[0]] = 3 / 4`, `(Real.log 3, 0)`-DP).
private example :
    let F : ℕ × List Bool → List Bool := fun p =>
      let x0 := p.2.getD 0 false
      let x1 := p.2.getD 1 false
      let r0 := p.2.getD 2 false
      let r1 := p.2.getD 3 false
      let b := x0 ^^ x1
      [if r0 || r1 then b else !b]
    ∃ (C : (n : ℕ) → Circuit Boolean.signature (2 * 1 + 2) (2 * 1))
      (viewBound : ℕ → ℕ),
      ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode ∧
      PolynomiallyBounded viewBound ∧
      MultipartyCompDP (m := fun _ => 2) (fun _ (_ _ : BitString 1) => True)
        (fun n k x =>
          ((MPC.gmwOT14RandomizedProtocol 2 2 1 1 (C n)).realJoint
            MPC.ot14World (Finset.univ.erase k) x).map
            (fun r => padDelimited (viewBound n)
              (MPC.encodeCoalitionView
                (MPC.encGMWPartyView 2 2 1 1 (C n))
                (Finset.univ.erase k) r.1))) (Real.log 3) ∧
      (∀ n x,
        ((MPC.gmwOT14RandomizedProtocol 2 2 1 1 (C n)).evalWith
          MPC.ot14World x).map Prod.snd =
        (wordMechanism 2 (fun _ => 2) (fun _ => 1) (fun _ => 1) F n x).map (fun y _ => y)) ∧
      MPC.Protocol.Family.IsOraclePPT encUnary 2 (fun _ => 1)
        (fun n => MPC.gmwOT14RandomizedProtocol 2 2 1 1 (C n))
        (fun n => MPC.encGMWPartyView 2 2 1 1 (C n))
        (fun _ _ y => List.ofFn y) := by
  intro F
  have hF_pt : ComputableInPolyTime F (encProd encUnary encBits) encBits := by
    dsimp only [F]
    polytime
  have hdp : ∀ n, DifferentiallyPrivate
      (fun (x x' : Fin 2 → BitString 1) => ∃ k : Fin 2, PartyAdjacent (fun _ _ => True) k x x')
      (wordMechanism 2 (fun _ => 2) (fun _ => 1) (fun _ => 1) F n) (Real.log 3) 0 := by
    intro n
    refine DifferentiallyPrivate.of_apply_le fun x y _ z => ?_
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_ofNat]
    have hprob (u : Fin 2 → BitString 1) (b : Bool) :
        wordMechanism 2 (fun _ => 2) (fun _ => 1) (fun _ => 1) F n u (fun _ => b) =
          if b = (u 0 0 ^^ u 1 0) then (3 : ℝ≥0∞) / 4 else (1 : ℝ≥0∞) / 4 := by
      simp only [wordMechanism, PMF.map_apply, tsum_fintype,
        Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      have hstep (r : BitString 2) :
          (F (n, MPC.encodeCoinsAndInputs 2 2 1 r u)).getD 0 false =
            if r 0 || r 1 then (u 0 0 ^^ u 1 0) else !(u 0 0 ^^ u 1 0) := by
        simp only [F, MPC.encodeCoinsAndInputs, List.ofFn_succ, List.ofFn_zero,
          List.getD_cons_zero, List.getD_cons_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        rfl
      have heq (r : BitString 2) :
          ((fun _ : Fin 1 => b) =
            fun j : Fin 1 => (F (n, MPC.encodeCoinsAndInputs 2 2 1 r u)).getD j.val false) ↔
          (b = if r 0 || r 1 then (u 0 0 ^^ u 1 0) else !(u 0 0 ^^ u 1 0)) :=
        ⟨fun h => by simpa only [Fin.val_zero, hstep r] using congrFun h 0,
         fun h => funext fun j => by
           fin_cases j
           simpa only [Fin.val_zero, hstep r] using h⟩
      simp_rw [heq]
      have hfin : (Finset.univ : Finset (BitString 2)) =
          {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
      rw [hfin]
      cases b <;> cases u 0 0 <;> cases u 1 0 <;> simp [div_eq_mul_inv] <;> ring
    have hz : z = fun _ => z 0 := funext fun j => by
      fin_cases j
      rfl
    rw [hz, hprob x (z 0), hprob y (z 0)]
    split_ifs
    · exact le_mul_of_one_le_left zero_le (by norm_num)
    · rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
    · exact (ENNReal.div_le_div_right (by norm_num) 4).trans
        (le_mul_of_one_le_left zero_le (by norm_num))
    · exact le_mul_of_one_le_left zero_le (by norm_num)
  obtain ⟨C, viewBound, hC_code, hvB, _, hMCDP, hOut, hPPT⟩ :=
    exists_multipartyCompDP_ot14_of_polyTime 2 (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) hF_pt
      (ComputationallyDifferentiallyPrivate.of_differentiallyPrivate Crypto.negligible_zero hdp)
  exact ⟨C, viewBound, hC_code, hvB, hMCDP, hOut, hPPT⟩

-- Positive witness 2: `clampedDiscreteLaplaceCount` gives computational `1`-DP and concrete
-- quantitative accuracy at `n = 10`, `ε = 1`, `β = 1 / 4` on the all-`true` dataset.
private example :
    ComputationallyDifferentiallyPrivate
      (fun n (x x' : Fin n → Bool) => ∃ k : Fin n, PartyAdjacent (fun _ _ => True) k x x')
      (clampedDiscreteLaplaceCount id zero_lt_one) 1 ∧
    (clampedDiscreteLaplaceCount id zero_lt_one 10 (fun _ : Fin 10 => true)).toOuterMeasure
      {z | Real.log (2 / (1 / 4 : ℝ)) / (1 * (10 : ℕ)) <
        |(decodeCountBitString z : ℝ) / (10 : ℕ) -
          (countQueryInt id (fun _ : Fin 10 => true) : ℝ) / (10 : ℕ)|} ≤
      ENNReal.ofReal (1 / 4 : ℝ) :=
  ⟨computationallyDifferentiallyPrivate_clampedDiscreteLaplaceCount id zero_lt_one,
    clampedDiscreteLaplaceCount_error_le id zero_lt_one (by decide) (by norm_num) _⟩

-- Falsification witness: a 2-party protocol whose passive-adversary view for `k = 0` directly
-- exposes party `0`'s raw input bit fails `MultipartyCompDP` for every `ε : ℝ`, witnessed by a
-- 0-gate projection circuit.
private example (ε : ℝ) :
    ¬ MultipartyCompDP (m := fun _ => 2) (fun _ (_ _ : Bool) => True)
      (fun _ _ (x : Fin 2 → Bool) => PMF.pure (fun _ : Fin 1 => x 0)) ε := by
  rintro ⟨s, δ, _, hδ, hdp⟩
  have hconst : ∀ n, (1 : ℝ≥0) ≤ δ n := by
    intro n
    let x : Fin 2 → Bool := fun i => if i = 0 then true else false
    let y : Fin 2 → Bool := fun _ => false
    have hxy : PartyAdjacent (fun _ _ => True) (0 : Fin 2) x y :=
      ⟨trivial, fun j hj => by fin_cases j <;> simp [x, y] at hj ⊢⟩
    let c : Circuit Boolean.signature 1 1 := Circuit.wiring Boolean.signature (fun _ => 0)
    have hT : (fun z : BitString 1 => z 0) ∈ circuitTests 1 (s n) :=
      ⟨c, fun _ => funext fun _ => rfl, Nat.zero_le _⟩
    have hb := hdp n 0 hxy _ hT
    have hx : (PMF.pure (fun _ : Fin 1 => x 0)).toOuterMeasure {r : BitString 1 | r 0 = true} =
        1 := by
      rw [PMF.toOuterMeasure_pure_apply]
      simp [x]
    have hy : (PMF.pure (fun _ : Fin 1 => y 0)).toOuterMeasure {r : BitString 1 | r 0 = true} =
        0 := by
      rw [PMF.toOuterMeasure_pure_apply]
      simp [y]
    rw [hx, hy, mul_zero, zero_add] at hb
    exact_mod_cast hb
  exact Crypto.not_negligible_const one_ne_zero (Crypto.negligible_of_le hδ hconst)

end Witnesses

end Cslib.Privacy
