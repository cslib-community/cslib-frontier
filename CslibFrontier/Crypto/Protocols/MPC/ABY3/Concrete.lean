/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.ABY3.Conversions
public import CslibFrontier.Crypto.Protocols.MPC.ABY3.Truncation
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete-Security Bounds, Perturbation Stability, and Sharpness for ABY3

This module lifts the information-theoretic 3-party replicated secret-sharing (`RSS3`) protocols,
conversions, and probabilistic truncation guarantees of `CslibFrontier/Crypto/Protocols/MPC/ABY3/`
to concrete resource-indexed `Game.IndistinguishableWithin` and `Game.SuccWithin` bounds over
arbitrary `{Resource, Within}`, alongside `CloseTo` imperfect-randomness stability and explicit
advantage-`1` / boundary refutations.

## Scope

* **Static `t = 1` passive model without PPT simulator certificates (`#5293`):**
  All positive `jointIdealGame` vs. `jointRealGame` simulation bounds hold in `noOracleWorld` for
  static coalitions `|I| ≤ 1` using the unrestricted `noncomputable` `ProbComp` single-party
  simulators from `Reshare.lean` and `Conversions.lean`.
* **Local truncation and conversion views:**
  `trunc1WrapGame` / `trunc2WrapGame` and `trunc1ErrorGame` / `trunc2ErrorGame` isolate the
  probabilistic wrap-around and 1-bit precision error over `ZMod (2 ^ k)` (before end-to-end
  circuit composition); `a2bCarryViewRealGame` lifts `a2b_carryView_eq_uniform`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY3.a2bCarryViewRealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.a2bCarryViewIdealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2ViewRealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2ViewIdealGame`: concrete view-uniformity games for
  `A2B` carry gates and `Trunc2` masked openings.
* `Cslib.Crypto.Protocols.MPC.ABY3.trunc1WrapGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc1ErrorGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2WrapGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2ErrorGame`: concrete wrap-around and 1-bit precision
  failure games against arbitrary bounded input distributions.
* `Cslib.Crypto.Protocols.MPC.ABY3.trunc2ViewNoisyRealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2WrapNoisyGame`: imperfect-randomness variants bounded
  by `CloseTo` statistical distance.
* `Cslib.Crypto.Protocols.MPC.ABY3.trunc2TwoPartyRealGame`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2TwoPartyDist`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aCoalitionDist`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2ZeroMaskDist`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aZeroCoinsDist`: explicit distinguishers witnessing `2`-of-`3`
  coalition recovery and zero-mask / zero-coin single-party leakage.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY3.reshareProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.mulProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.dotProdProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.dotProdProtocol_inputIndistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aProtocol_inputIndistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2yProtocol_inputIndistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.a2bCarryView_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2View_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2View_inputIndistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` security across all `I.card ≤ 1` ABY3 components.
* `Cslib.Crypto.Protocols.MPC.ABY3.trunc1Wrap_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc1Error_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc1Wrap_slack_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2Wrap_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2Error_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2Error_slack_succWithin`: concrete `(B / 2 ^ k)` and
  exponential `(2 : ℝ≥0)⁻¹ ^ s` (`< 1`) truncation wrap-error bounds.
* `Cslib.Crypto.Protocols.MPC.ABY3.perturbedCoins_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.dotProdProtocol_perturbedCoins_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.b2aProtocol_perturbedCoins_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2View_noisy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2Wrap_noisy_succWithin`: `CloseTo` stability under
  perturbed per-party coin samplers and imperfect truncation masks.
* `Cslib.Crypto.Protocols.MPC.ABY3.not_trunc2TwoParty_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.not_b2a_indistinguishableWithin_of_two`,
  `Cslib.Crypto.Protocols.MPC.ABY3.not_trunc2ZeroMask_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.not_b2aZeroCoins_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY3.not_trunc1Wrap_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.MPC.ABY3.not_trunc1Wrap_succWithin_boundary`,
  `Cslib.Crypto.Protocols.MPC.ABY3.not_trunc2Wrap_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.MPC.ABY3.not_trunc2Wrap_succWithin_boundary`: sharp `t = 1` threshold,
  zero-mask, zero-coin, and `|x| = 2 ^ k` wrap-boundary refutations.

## References

* [P. Mohassel and P. Rindal, *ABY3: A Mixed Protocol Framework for Machine
  Learning*][MohasselRindal2018], Section 3.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY3

open Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Replicated3PC Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete `0`-error 1-privacy and input privacy (`Game.IndistinguishableWithin`) -/

private theorem idealJoint_eq_realJoint_indistinguishableWithin
    {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out} {I : Finset (Fin m)}
    {S : CoalitionSimulator sc In Coins Out I} {x : (i : Fin m) → In i}
    (heq : ProbComp.eval (idealJoint f I S x) = proto.realJoint W I x)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher sc In Coins Out I → Prop) :
    Game.IndistinguishableWithin (jointIdealGame f I S x) (jointRealGame proto W I x)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    dsimp only [jointIdealGame, jointRealGame]
    rw [ProbComp.eval_bind, heq]
    exact (Game.advantage_self _).le

private theorem inputIndistinguishableWithin_of_idealJoint_eq
    {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out} {I : Finset (Fin m)}
    {S : CoalitionSimulator sc In Coins Out I} {x₀ x₁ : (i : Fin m) → In i}
    (h₀ : ProbComp.eval (idealJoint f I S x₀) = proto.realJoint W I x₀)
    (h₁ : ProbComp.eval (idealJoint f I S x₁) = proto.realJoint W I x₁)
    (hx : I.restrict x₀ = I.restrict x₁) (hf : ProbComp.eval (f x₀) = ProbComp.eval (f x₁))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher sc In Coins Out I → Prop) :
    Game.IndistinguishableWithin (jointRealGame proto W I x₀) (jointRealGame proto W I x₁)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    have hreal : proto.realJoint W I x₀ = proto.realJoint W I x₁ := by
      rw [← h₀, ← h₁, eval_idealJoint, eval_idealJoint, hx, hf]
    dsimp only [jointRealGame]
    rw [hreal]
    exact (Game.advantage_self _).le

/-- **Concrete `0`-error 1-privacy of `reshareProtocol`:** for every static coalition `I` with
`I.card ≤ 1` and every additive group `R`, `jointIdealGame` against `rss3ViewFunctionality` and
`jointRealGame` in `noOracleWorld` are `0`-indistinguishable (`#5293`). -/
theorem reshareProtocol_indistinguishableWithin {R : Type} [AddCommGroup R] [Fintype R]
    {In : Fin 3 → Type} (loc : (i : Fin 3) → In i → R)
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) (x : (i : Fin 3) → In i)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (reshareSchedule R) In (fun _ => R)
      (fun _ => R × R) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun y => loc 0 (y 0) + loc 1 (y 1) + loc 2 (y 2))
        I (singlePartySim (fun _ => R) (reshareSimView loc) I) x)
      (jointRealGame (reshareProtocol loc) noOracleWorld I x) Within (fun _ _ => 0) :=
  idealJoint_eq_realJoint_indistinguishableWithin
    (reshareProtocol_one_private loc I hI x) Within

/-- **Concrete `0`-error 1-privacy of `mulProtocol`:** for every static coalition `I` with
`I.card ≤ 1` and ring `R` (including `ZMod (2 ^ k)`), `jointIdealGame` and `jointRealGame` are
`0`-indistinguishable (`#5293`). -/
theorem mulProtocol_indistinguishableWithin (R : Type) [Ring R] [Fintype R]
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) (x : Fin 3 → (R × R) × (R × R))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (reshareSchedule R)
      (fun _ => (R × R) × (R × R)) (fun _ => R) (fun _ => R × R) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun inp =>
        rss3MulLocalOfHold (inp 0).fst (inp 0).snd 0 +
        rss3MulLocalOfHold (inp 1).fst (inp 1).snd 0 +
        rss3MulLocalOfHold (inp 2).fst (inp 2).snd 0)
        I (singlePartySim (fun _ => R)
          (reshareSimView fun _ p => rss3MulLocalOfHold p.fst p.snd 0) I) x)
      (jointRealGame (mulProtocol R) noOracleWorld I x) Within (fun _ _ => 0) :=
  idealJoint_eq_realJoint_indistinguishableWithin
    (mulProtocol_one_private R I hI x) Within

/-- **Concrete `0`-error 1-privacy of `dotProdProtocol`:** independent of vector length `m`,
`jointIdealGame` and `jointRealGame` are `0`-indistinguishable for every `I.card ≤ 1` (`#5293`). -/
theorem dotProdProtocol_indistinguishableWithin (m : ℕ) (R : Type) [Ring R] [Fintype R]
    (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    (x : Fin 3 → (Fin m → R × R) × (Fin m → R × R))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (reshareSchedule R)
      (fun _ => (Fin m → R × R) × (Fin m → R × R)) (fun _ => R) (fun _ => R × R) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun inp =>
        dotProdLocal (inp 0).fst (inp 0).snd +
        dotProdLocal (inp 1).fst (inp 1).snd +
        dotProdLocal (inp 2).fst (inp 2).snd)
        I (singlePartySim (fun _ => R)
          (reshareSimView fun _ p => dotProdLocal p.fst p.snd) I) x)
      (jointRealGame (dotProdProtocol m R) noOracleWorld I x) Within (fun _ _ => 0) :=
  idealJoint_eq_realJoint_indistinguishableWithin
    (dotProdProtocol_one_private m R I hI x) Within

/-- **Concrete `0`-error real-vs-real input privacy of `dotProdProtocol`:** for `I.card ≤ 1`,
consistent vector sharings `(x₀, y₀)` and `(x₁, y₁)` whose coalition shares and dot-product sums
agree have `0`-indistinguishable real executions even when uncorrupted shares differ (`#5293`). -/
theorem dotProdProtocol_inputIndistinguishableWithin {m : ℕ} {R : Type} [CommRing R] [Fintype R]
    (I : Finset (Fin 3)) (hI : I.card ≤ 1) (x₀ y₀ x₁ y₁ : Fin m → RSS3Share R)
    (hres : I.restrict (fun i => (fun j => partyHold (x₀ j) i, fun j => partyHold (y₀ j) i)) =
      I.restrict (fun i => (fun j => partyHold (x₁ j) i, fun j => partyHold (y₁ j) i)))
    (hdot : ∑ j : Fin m, reconstruct (x₀ j) * reconstruct (y₀ j) =
      ∑ j : Fin m, reconstruct (x₁ j) * reconstruct (y₁ j))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (reshareSchedule R)
      (fun _ => (Fin m → R × R) × (Fin m → R × R)) (fun _ => R) (fun _ => R × R) I → Prop) :
    Game.IndistinguishableWithin
      (jointRealGame (dotProdProtocol m R) noOracleWorld I
        (fun i => (fun j => partyHold (x₀ j) i, fun j => partyHold (y₀ j) i)))
      (jointRealGame (dotProdProtocol m R) noOracleWorld I
        (fun i => (fun j => partyHold (x₁ j) i, fun j => partyHold (y₁ j) i)))
      Within (fun _ _ => 0) := by
  have hsum : ∀ x y : Fin m → RSS3Share R,
      dotProdLocal (fun j => partyHold (x j) 0) (fun j => partyHold (y j) 0) +
      dotProdLocal (fun j => partyHold (x j) 1) (fun j => partyHold (y j) 1) +
      dotProdLocal (fun j => partyHold (x j) 2) (fun j => partyHold (y j) 2) =
      ∑ j : Fin m, reconstruct (x j) * reconstruct (y j) := fun x y => by
    simpa only [reconstruct, dotProdShare, Pi.zero_apply, add_zero] using
      reconstruct_dotProdShare x y 0 (by simp [reconstruct])
  refine inputIndistinguishableWithin_of_idealJoint_eq
    (dotProdProtocol_one_private m R I hI _) (dotProdProtocol_one_private m R I hI _) hres ?_ Within
  simp only [rss3ViewFunctionality, hsum, hdot]

/-- **Concrete `0`-error 1-privacy of `b2aProtocol`:** on every consistent `RSS3Share (BitString k)`
sharing `b` and `I.card ≤ 1`, `jointIdealGame` and `jointRealGame` are `0`-indistinguishable
(`#5293`). -/
theorem b2aProtocol_indistinguishableWithin (k : ℕ) (b : RSS3Share (BitString k))
    (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2aSchedule k)
      (fun _ => BitString k × BitString k) (B2ACoins k)
      (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame
        (rss3ViewFunctionality fun x : Fin 3 → BitString k × BitString k =>
          bitsToZMod (2 ^ k) (reconstruct fun j => (x j).fst))
        I (singlePartySim (fun _ => (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) (b2aSimView k) I)
        (fun i => partyHold b i))
      (jointRealGame (b2aProtocol k) noOracleWorld I (fun i => partyHold b i))
      Within (fun _ _ => 0) :=
  idealJoint_eq_realJoint_indistinguishableWithin (b2aProtocol_one_private k b I hI) Within

/-- **Concrete `0`-error real-vs-real input privacy of `b2aProtocol`:** for `I.card ≤ 1`,
consistent sharings `b₀, b₁` sharing the same bitstring and agreeing on `I`'s held share pairs
have `0`-indistinguishable real executions (`#5293`). -/
theorem b2aProtocol_inputIndistinguishableWithin (k : ℕ) (b₀ b₁ : RSS3Share (BitString k))
    (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    (hres : I.restrict (fun i => partyHold b₀ i) = I.restrict (fun i => partyHold b₁ i))
    (hsec : reconstruct b₀ = reconstruct b₁)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2aSchedule k)
      (fun _ => BitString k × BitString k) (B2ACoins k)
      (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) I → Prop) :
    Game.IndistinguishableWithin
      (jointRealGame (b2aProtocol k) noOracleWorld I (fun i => partyHold b₀ i))
      (jointRealGame (b2aProtocol k) noOracleWorld I (fun i => partyHold b₁ i))
      Within (fun _ _ => 0) := by
  refine inputIndistinguishableWithin_of_idealJoint_eq
    (b2aProtocol_one_private k b₀ I hI) (b2aProtocol_one_private k b₁ I hI) hres ?_ Within
  have hf : (fun j : Fin 3 => (partyHold b₀ j).fst) = b₀ := funext fun _ => rfl
  have hg : (fun j : Fin 3 => (partyHold b₁ j).fst) = b₁ := funext fun _ => rfl
  simp only [rss3ViewFunctionality, hf, hg, hsec]

/-- **Concrete `0`-error 1-privacy of `b2yProtocol`:** on every consistent
`RSS3Share (BitString k)`, garbled label table `lbl`, permutation mask `perm`, and `I.card ≤ 1`,
`jointIdealGame` and `jointRealGame` are `0`-indistinguishable (`#5293`). -/
theorem b2yProtocol_indistinguishableWithin {k : ℕ} {L : Type} [AddCommGroup L]
    [Fintype L] (b : RSS3Share (BitString k)) (lbl : Fin k → Bool → L) (perm : BitString k)
    (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2ySchedule k L) (B2YIn k L) (B2YCoins k L)
      (B2YOut k L) I → Prop) :
    let inp : (i : Fin 3) → B2YIn k L i := fun i => match i with
      | 0 => (partyHold b 0, (lbl, perm)) | 1 => partyHold b 1 | 2 => partyHold b 2
    Game.IndistinguishableWithin
      (jointIdealGame (Functionality.ofDeterministic (b2yIdealOut k L))
        I (singlePartySim (fun _ => Fin k → Bool → L × Bool) (b2ySimView k L) I) inp)
      (jointRealGame (b2yProtocol k L) noOracleWorld I inp) Within (fun _ _ => 0) :=
  idealJoint_eq_realJoint_indistinguishableWithin (b2yProtocol_one_private b lbl perm I hI) Within

/-- **Concrete `0`-error real-vs-real input privacy of `b2yProtocol`:** for `I.card ≤ 1`,
consistent sharings `b₀, b₁` sharing the same bitstring and agreeing on `I`'s protocol inputs have
`0`-indistinguishable real `B2Y` executions (`#5293`). -/
theorem b2yProtocol_inputIndistinguishableWithin {k : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (b₀ b₁ : RSS3Share (BitString k)) (lbl : Fin k → Bool → L) (perm : BitString k)
    (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    (hres :
      I.restrict ((fun i => match i with
        | 0 => (partyHold b₀ 0, (lbl, perm))
        | 1 => partyHold b₀ 1
        | 2 => partyHold b₀ 2) : (i : Fin 3) → B2YIn k L i) =
      I.restrict ((fun i => match i with
        | 0 => (partyHold b₁ 0, (lbl, perm))
        | 1 => partyHold b₁ 1
        | 2 => partyHold b₁ 2) : (i : Fin 3) → B2YIn k L i))
    (hsec : reconstruct b₀ = reconstruct b₁)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2ySchedule k L) (B2YIn k L) (B2YCoins k L)
      (B2YOut k L) I → Prop) :
    let inp₀ : (i : Fin 3) → B2YIn k L i := fun i => match i with
      | 0 => (partyHold b₀ 0, (lbl, perm)) | 1 => partyHold b₀ 1 | 2 => partyHold b₀ 2
    let inp₁ : (i : Fin 3) → B2YIn k L i := fun i => match i with
      | 0 => (partyHold b₁ 0, (lbl, perm)) | 1 => partyHold b₁ 1 | 2 => partyHold b₁ 2
    Game.IndistinguishableWithin (jointRealGame (b2yProtocol k L) noOracleWorld I inp₀)
      (jointRealGame (b2yProtocol k L) noOracleWorld I inp₁) Within (fun _ _ => 0) := by
  refine inputIndistinguishableWithin_of_idealJoint_eq
    (b2yProtocol_one_private b₀ lbl perm I hI) (b2yProtocol_one_private b₁ lbl perm I hI) hres
    ?_ Within
  dsimp only [Functionality.ofDeterministic]
  rw [ProbComp.eval_pure, ProbComp.eval_pure]
  congr 1
  ext i
  fin_cases i
  · rfl
  · rfl
  · funext j
    simp only [b2yIdealOut, partyHold, Fin.reduceAdd]
    have hj : b₀ 0 j + b₀ 1 j + b₀ 2 j = b₁ 0 j + b₁ 1 j + b₁ 2 j := congrFun hsec j
    rw [show b₀ 1 j + (b₀ 0 j + b₀ 2 j) = b₀ 0 j + b₀ 1 j + b₀ 2 j by abel,
      show b₁ 1 j + (b₁ 0 j + b₁ 2 j) = b₁ 0 j + b₁ 1 j + b₁ 2 j by abel, hj]

/-- Concrete real game exposing party `i`'s `A2B` mask, carry-gate triples, own refresh coin,
and the output sharing `a2bShare x m α β`. -/
@[expose] noncomputable def a2bCarryViewRealGame (k : ℕ) (x : RSS3Share (ZMod (2 ^ k)))
    (i : Fin 3)
    (D : (BitString k × (Fin k → Bool × Bool × Bool) × BitString k) ×
      RSS3Share (BitString k) → ProbComp Bool)
    (_n : ℕ) : Game :=
  let Aof (m : BitString k) : RSS3Share (BitString k) := fun p => match p with
    | 0 => m | 1 => zmodToBits (x 0 + x 1) + m | 2 => 0
  let B : RSS3Share (BitString k) := fun p => match p with
    | 0 => 0 | 1 => 0 | 2 => zmodToBits (x 2)
  let mVis : BitString k → BitString k := fun m => match i with
    | 0 => m | 1 => zmodToBits (x 0 + x 1) + m | 2 => m
  ((PMF.uniformOfFintype (BitString k × (Fin 3 → BitString k) × (Fin 3 → BitString k))).map
      fun ⟨m, c, d⟩ =>
        ((mVis m, rippleCarryView (Aof m) B i c, d i),
          a2bShare x m (fun j p => c p j + c (p + 1) j) (fun p => d p + d (p + 1)))).bind
    fun r => ProbComp.eval (D r)

/-- Ideal game sampling uniform `A2B` view components independently paired with a fresh
`shareOfPair` of `zmodToBits (reconstruct x)`. -/
@[expose] noncomputable def a2bCarryViewIdealGame (k : ℕ) (x : RSS3Share (ZMod (2 ^ k)))
    (D : (BitString k × (Fin k → Bool × Bool × Bool) × BitString k) ×
      RSS3Share (BitString k) → ProbComp Bool)
    (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (BitString k × (Fin k → Bool × Bool × Bool) × BitString k ×
      (BitString k × BitString k))).map
      fun ⟨mv, t, di, op⟩ => ((mv, t, di), shareOfPair (zmodToBits (reconstruct x)) op)).bind
    fun r => ProbComp.eval (D r)

/-- **Concrete `0`-error `A2B` carry-view simulation:** party `i`'s `A2B` mask, carry-gate triples,
refresh coin `d i`, and output sharing are `0`-indistinguishable from uniform coins paired with an
independent `RSS3Share` of `zmodToBits (reconstruct x)`. -/
theorem a2bCarryView_indistinguishableWithin (k : ℕ) (x : RSS3Share (ZMod (2 ^ k))) (i : Fin 3)
    {Resource : Type*}
    (Within : ℕ → Resource → ((BitString k × (Fin k → Bool × Bool × Bool) × BitString k) ×
      RSS3Share (BitString k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (a2bCarryViewRealGame k x i) (a2bCarryViewIdealGame k x)
      Within (fun _ _ => 0) :=
  fun _ _ D _ =>
    have hunif := congrArg (PMF.bind · fun r => ProbComp.eval (D r)) (a2b_carryView_eq_uniform x i)
    le_of_eq ((congrArg (fun g => Game.advantage g _) hunif).trans (Game.advantage_self _))

/-- Concrete real game exposing party `i`'s held share pair of `rShare` together with the opened
masked value `reconstruct x + reconstruct rShare` in `Trunc2`. -/
@[expose] noncomputable def trunc2ViewRealGame {R : Type} [AddCommGroup R] [Fintype R]
    (x : RSS3Share R) (i : Fin 3) (D : (R × R) × R → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (RSS3Share R)).map fun rShare =>
    (partyHold rShare i, reconstruct x + reconstruct rShare)).bind fun v => ProbComp.eval (D v)

/-- Ideal uniform game for a single party's `Trunc2` view `(R × R) × R`. -/
@[expose] noncomputable def trunc2ViewIdealGame (R : Type) [AddCommGroup R] [Fintype R]
    (D : (R × R) × R → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype ((R × R) × R)).bind fun v => ProbComp.eval (D v)

/-- **Concrete `0`-error 1-privacy of `Trunc2` opening:** any single party `i`'s held pair of the
mask sharing `rShare` and the opened value `reconstruct x + reconstruct rShare` are jointly
`0`-indistinguishable from uniform `(R × R) × R`. -/
theorem trunc2View_indistinguishableWithin {R : Type} [AddCommGroup R] [Fintype R]
    (x : RSS3Share R) (i : Fin 3) {Resource : Type*}
    (Within : ℕ → Resource → ((R × R) × R → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (trunc2ViewRealGame x i) (trunc2ViewIdealGame R)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    dsimp only [trunc2ViewRealGame, trunc2ViewIdealGame]
    rw [eval_trunc2View_uniform x i]
    exact (Game.advantage_self _).le

/-- **Concrete `0`-error input privacy of `Trunc2` opening:** for any two secret sharings
`x₀, x₁ : RSS3Share R`, party `i`'s `Trunc2` views are `0`-indistinguishable unconditionally. -/
theorem trunc2View_inputIndistinguishableWithin {R : Type} [AddCommGroup R] [Fintype R]
    (x₀ x₁ : RSS3Share R) (i : Fin 3) {Resource : Type*}
    (Within : ℕ → Resource → ((R × R) × R → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (trunc2ViewRealGame x₀ i) (trunc2ViewRealGame x₁ i)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    dsimp only [trunc2ViewRealGame]
    rw [eval_trunc2View_uniform x₀ i, eval_trunc2View_uniform x₁ i]
    exact (Game.advantage_self _).le

/-! ### 2. Concrete truncation wrap-around error (`Game.SuccWithin`) and `< 1` slack regimes -/

/-- Concrete `Trunc1` wrap-around failure game: an adversary chooses an integer distribution
`adv ()`, a uniform ring mask `u : ZMod (2 ^ k n)` is sampled, and success is `¬ Trunc1NoWrap`. -/
@[expose] noncomputable def trunc1WrapGame (k : ℕ → ℕ) (adv : Unit → ProbComp ℤ)
    (n : ℕ) : Game :=
  ProbComp.eval (adv () >>= fun x =>
    (fun u => decide (¬ Trunc1NoWrap (k n) x u)) <$> ProbComp.uniform (ZMod (2 ^ k n)))

/-- Concrete `Trunc1` 1-bit precision failure game: tests whether deterministic pair-wise
truncation on `(u, x - u)` violates `|trunc1 (k n) (d n) u (x - u) - x / 2 ^ d n| ≤ 1`. -/
@[expose] noncomputable def trunc1ErrorGame (k d : ℕ → ℕ) (adv : Unit → ProbComp ℤ)
    (n : ℕ) : Game :=
  ProbComp.eval (adv () >>= fun x =>
    (fun u => decide (1 < |trunc1 (k n) (d n) u ((x : ZMod (2 ^ k n)) - u) -
      x / (2 ^ d n : ℤ)|)) <$> ProbComp.uniform (ZMod (2 ^ k n)))

/-- Concrete `Trunc2` wrap-around failure game: an adversary chooses an integer distribution
`adv ()`, a uniform ring mask `r : ZMod (2 ^ k n)` is sampled, and success is `¬ Trunc2NoWrap`. -/
@[expose] noncomputable def trunc2WrapGame (k : ℕ → ℕ) (adv : Unit → ProbComp ℤ)
    (n : ℕ) : Game :=
  ProbComp.eval (adv () >>= fun x =>
    (fun r => decide (¬ Trunc2NoWrap (k n) x r)) <$> ProbComp.uniform (ZMod (2 ^ k n)))

/-- Concrete `Trunc2` 1-bit precision failure game: tests whether `trunc2 (k n) (d n) (x + r) r`
violates `|trunc2 - x / 2 ^ d n| ≤ 1`. -/
@[expose] noncomputable def trunc2ErrorGame (k d : ℕ → ℕ) (adv : Unit → ProbComp ℤ)
    (n : ℕ) : Game :=
  ProbComp.eval (adv () >>= fun x =>
    (fun r => decide (1 < |trunc2 (k n) (d n) ((x : ZMod (2 ^ k n)) + r) r -
      x / (2 ^ d n : ℤ)|)) <$> ProbComp.uniform (ZMod (2 ^ k n)))

private theorem toNNReal_toReal_eq {x : ℝ≥0∞} {c : ℝ≥0} (h : x.toReal = (c : ℝ)) :
    x.toNNReal = c :=
  NNReal.coe_injective h

private theorem succProb_trunc1Wrap_of_le (k : ℕ) {x : ℤ} (hx : |x| ≤ (2 ^ k : ℤ)) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod (2 ^ k))).map
      fun u => decide (¬ Trunc1NoWrap k x u)) = (Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k := by
  have hreal : trunc1WrapProb k x = (((Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ) := by
    rw [trunc1WrapProb_eq hx, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp only [Int.cast_natCast, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_ofNat]
  exact toNNReal_toReal_eq hreal

private theorem succProb_trunc2Wrap_of_le (k : ℕ) {x : ℤ} (hx : |x| ≤ (2 ^ k : ℤ)) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod (2 ^ k))).map
      fun r => decide (¬ Trunc2NoWrap k x r)) = (Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k := by
  have hreal : trunc2WrapProb k x = (((Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k : ℝ≥0) : ℝ) := by
    rw [trunc2WrapProb_eq hx, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp only [Int.cast_natCast, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_ofNat]
  exact toNNReal_toReal_eq hreal

private theorem div_pow_le_of_abs_le {k B : ℕ} {x : ℤ} (hx : |x| ≤ (B : ℤ)) :
    (Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k ≤ (B : ℝ≥0) / (2 : ℝ≥0) ^ k := by
  have hnat : Int.natAbs x ≤ B := Int.ofNat_le.mp (Int.abs_eq_natAbs x ▸ hx)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)

private theorem div_pow_slack_le {B b s : ℕ} (hB : B ≤ 2 ^ b) :
    (B : ℝ≥0) / (2 : ℝ≥0) ^ (b + s) ≤ (2 : ℝ≥0)⁻¹ ^ s := by
  have hB' : (B : ℝ≥0) ≤ (2 : ℝ≥0) ^ b := by exact_mod_cast hB
  calc
    (B : ℝ≥0) / (2 : ℝ≥0) ^ (b + s) ≤ (2 : ℝ≥0) ^ b / ((2 : ℝ≥0) ^ b * (2 : ℝ≥0) ^ s) := by
      rw [pow_add]
      exact div_le_div_of_nonneg_right hB' (by positivity)
    _ = (2 : ℝ≥0)⁻¹ ^ s := by
      rw [inv_pow]
      field_simp

/-- **Concrete `Trunc1` wrap-probability bound (`Game.SuccWithin`):** if every input emitted by
an admissible `Within`-adversary satisfies `|x| ≤ B n ≤ 2 ^ k n`, wrap-around fails with
probability at most `B n / 2 ^ k n`. -/
theorem trunc1Wrap_succWithin (k B : ℕ → ℕ) (hBk : ∀ n, B n ≤ 2 ^ k n)
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc1WrapGame k) Within (fun n _ => (B n : ℝ≥0) / (2 : ℝ≥0) ^ k n) :=
  fun n r adv hw => by
    simp only [trunc1WrapGame, ProbComp.eval_bind]
    refine Game.succProbability_bind_le_of_support _ _ fun x hx => ?_
    have hxb : |x| ≤ (B n : ℤ) := hW n r adv hw x hx
    have hxk : |x| ≤ (2 ^ k n : ℤ) := hxb.trans (by exact_mod_cast hBk n)
    rw [ProbComp.eval_map, ProbComp.eval_uniform, succProb_trunc1Wrap_of_le (k n) hxk]
    exact div_pow_le_of_abs_le hxb

/-- **Concrete `Trunc1` 1-bit precision failure bound:** whenever `|x| ≤ B n ≤ 2 ^ k n`,
`1 < |trunc1 (k n) (d n) u (x - u) - x / 2 ^ d n|` occurs with probability at most
`B n / 2 ^ k n`. -/
theorem trunc1Error_succWithin (k d B : ℕ → ℕ) (hBk : ∀ n, B n ≤ 2 ^ k n)
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc1ErrorGame k d) Within (fun n _ => (B n : ℝ≥0) / (2 : ℝ≥0) ^ k n) :=
  fun n r adv hw => by
    refine le_trans ?_ (trunc1Wrap_succWithin k B hBk Within hW n r adv hw)
    simp only [trunc1ErrorGame, trunc1WrapGame, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_uniform]
    refine Game.succProbability_bind_mono_on_support _ fun x _ => ?_
    rw [Game.succProbability_map_eq_toOuterMeasure, Game.succProbability_map_eq_toOuterMeasure]
    refine ENNReal.toNNReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      ((PMF.uniformOfFintype (ZMod (2 ^ k n))).toOuterMeasure.mono fun u hu => ?_)
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hu ⊢
    intro hno
    have hle := trunc1_error_le_one_of_noWrap (d := d n)
      (by ring : u + ((x : ZMod (2 ^ k n)) - u) = _) hno
    omega

/-- **Concrete `< 1` slack regime for `Trunc1`:** when `|x| ≤ B n ≤ 2 ^ b n` and ring bitwidth
`k n = b n + s n`, both wrap-around and 1-bit precision failure occur with probability at most
`(2 : ℝ≥0)⁻¹ ^ s n` (`< 1` for `0 < s n`). -/
theorem trunc1Wrap_slack_succWithin (b s B : ℕ → ℕ) (hB : ∀ n, B n ≤ 2 ^ b n)
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc1WrapGame fun n => b n + s n) Within
      (fun n _ => (2 : ℝ≥0)⁻¹ ^ s n) :=
  (trunc1Wrap_succWithin _ B (fun n => (hB n).trans (Nat.pow_le_pow_right (by norm_num)
    (Nat.le_add_right _ _))) Within hW).mono fun n _ => div_pow_slack_le (hB n)

/-- **Concrete `Trunc2` wrap-probability bound (`Game.SuccWithin`):** if every input emitted by
an admissible `Within`-adversary satisfies `|x| ≤ B n ≤ 2 ^ k n`, `Trunc2` wraps with probability
at most `B n / 2 ^ k n`. -/
theorem trunc2Wrap_succWithin (k B : ℕ → ℕ) (hBk : ∀ n, B n ≤ 2 ^ k n)
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc2WrapGame k) Within (fun n _ => (B n : ℝ≥0) / (2 : ℝ≥0) ^ k n) :=
  fun n r adv hw => by
    simp only [trunc2WrapGame, ProbComp.eval_bind]
    refine Game.succProbability_bind_le_of_support _ _ fun x hx => ?_
    have hxb : |x| ≤ (B n : ℤ) := hW n r adv hw x hx
    have hxk : |x| ≤ (2 ^ k n : ℤ) := hxb.trans (by exact_mod_cast hBk n)
    rw [ProbComp.eval_map, ProbComp.eval_uniform, succProb_trunc2Wrap_of_le (k n) hxk]
    exact div_pow_le_of_abs_le hxb

/-- **Concrete `Trunc2` 1-bit precision failure bound:** whenever `|x| ≤ B n ≤ 2 ^ k n`,
`1 < |trunc2 (k n) (d n) (x + r) r - x / 2 ^ d n|` occurs with probability at most
`B n / 2 ^ k n`. -/
theorem trunc2Error_succWithin (k d B : ℕ → ℕ) (hBk : ∀ n, B n ≤ 2 ^ k n)
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc2ErrorGame k d) Within (fun n _ => (B n : ℝ≥0) / (2 : ℝ≥0) ^ k n) :=
  fun n r adv hw => by
    refine le_trans ?_ (trunc2Wrap_succWithin k B hBk Within hW n r adv hw)
    simp only [trunc2ErrorGame, trunc2WrapGame, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_uniform]
    refine Game.succProbability_bind_mono_on_support _ fun x _ => ?_
    rw [Game.succProbability_map_eq_toOuterMeasure, Game.succProbability_map_eq_toOuterMeasure]
    refine ENNReal.toNNReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      ((PMF.uniformOfFintype (ZMod (2 ^ k n))).toOuterMeasure.mono fun r hr => ?_)
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hr ⊢
    intro hno
    have hle := trunc2_error_le_one_of_noWrap (d := d n) hno
    omega

/-- **Concrete `< 1` slack regime for `Trunc2`:** when `|x| ≤ B n ≤ 2 ^ b n` and ring bitwidth
`k n = b n + s n`, 1-bit precision failure occurs with probability at most `(2 : ℝ≥0)⁻¹ ^ s n`
(`< 1` for `0 < s n`). -/
theorem trunc2Error_slack_succWithin (b d s B : ℕ → ℕ) (hB : ∀ n, B n ≤ 2 ^ b n)
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc2ErrorGame (fun n => b n + s n) d) Within
      (fun n _ => (2 : ℝ≥0)⁻¹ ^ s n) :=
  (trunc2Error_succWithin _ d B (fun n => (hB n).trans (Nat.pow_le_pow_right (by norm_num)
    (Nat.le_add_right _ _))) Within hW).mono fun n _ => div_pow_slack_le (hB n)

/-! ### 3. Concrete `CloseTo` imperfect-randomness and world-perturbation stability -/

private theorem eval_pi_closeTo :
    ∀ {m : ℕ} {α : Fin m → Type} (p q : (i : Fin m) → ProbComp (α i)) (ε : Fin m → ℝ≥0),
      (∀ i, CloseTo (ProbComp.eval (p i)) (ProbComp.eval (q i)) (ε i : ℝ≥0∞)) →
      CloseTo (ProbComp.eval (OracleComp.pi p)) (ProbComp.eval (OracleComp.pi q))
        (∑ i : Fin m, (ε i : ℝ≥0∞))
  | 0, _, _, _, _, _ => by
    simp only [OracleComp.pi_zero, ProbComp.eval_pure, Finset.univ_eq_empty, Finset.sum_empty]
    exact CloseTo.refl _
  | _ + 1, _, p, q, ε, h => by
    rw [OracleComp.pi_succ, OracleComp.pi_succ, ProbComp.eval_bind, ProbComp.eval_bind,
      Fin.sum_univ_succ]
    refine CloseTo.bind (h 0) fun a _ => ?_
    simp only [ProbComp.eval_map]
    exact CloseTo.map (eval_pi_closeTo (fun i => p i.succ) (fun i => q i.succ)
      (fun i => ε i.succ) fun i => h i.succ) (Fin.cons a)

private theorem realJoint_closeTo_of_sampleCoins_closeTo
    {sc : Schedule 3 noOracleSpec} {In Coins Out : Fin 3 → Type}
    (proto : Protocol 3 noOracleSpec sc In Coins Out)
    (sampleCoins' : (i : Fin 3) → ProbComp (Coins i))
    (I : Finset (Fin 3)) (x : (i : Fin 3) → In i) {ε : Fin 3 → ℝ≥0}
    (hclose : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i)) (ProbComp.eval (proto.sampleCoins i))
      (ε i : ℝ≥0∞)) :
    CloseTo ({ proto with sampleCoins := sampleCoins' }.realJoint noOracleWorld I x)
      (proto.realJoint noOracleWorld I x) (∑ i : Fin 3, (ε i : ℝ≥0∞)) := by
  have hpi := eval_pi_closeTo sampleCoins' proto.sampleCoins ε hclose
  let cont : ((i : Fin 3) → Coins i) →
      PMF (((i : Fin 3) → PartyView In Coins sc i) × ((i : Fin 3) → Out i)) :=
    fun r => (proto.steps.evalWith noOracleWorld fun i => (x i, r i)).map fun recv =>
      let views : (i : Fin 3) → PartyView In Coins sc i := fun i => ⟨x i, r i, recv i⟩
      (views, fun i => proto.outputOfView i (views i))
  have hcont := (CloseTo.bind_left hpi cont).map (Prod.map I.restrict id)
  rw [Protocol.realJoint, Protocol.realJoint, Protocol.evalWith_eq, Protocol.evalWith_eq]
  exact hcont

/-- **Imperfect-randomness transfer for any 3-party `noOracleSpec` protocol:** if each party `i`'s
local coin sampler `sampleCoins' i` is within `CloseTo` distance `ε i` of `proto.sampleCoins i`,
then ideal-vs-real simulation advantage degrades by at most `ε 0 + ε 1 + ε 2`. -/
theorem perturbedCoins_indistinguishableWithin
    {sc : Schedule 3 noOracleSpec} {In Coins Out : Fin 3 → Type}
    {proto : Protocol 3 noOracleSpec sc In Coins Out}
    {f : Functionality 3 In Out} {I : Finset (Fin 3)}
    {S : CoalitionSimulator sc In Coins Out I} {x : (i : Fin 3) → In i}
    (heq : ProbComp.eval (idealJoint f I S x) = proto.realJoint noOracleWorld I x)
    (sampleCoins' : (i : Fin 3) → ProbComp (Coins i)) (ε : Fin 3 → ℝ≥0)
    (hclose : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i)) (ProbComp.eval (proto.sampleCoins i))
      (ε i : ℝ≥0∞))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher sc In Coins Out I → Prop) :
    Game.IndistinguishableWithin (jointIdealGame f I S x)
      (jointRealGame { proto with sampleCoins := sampleCoins' } noOracleWorld I x)
      Within (fun _ _ => ε 0 + ε 1 + ε 2) :=
  fun _ _ D _ => by
    have hreal := realJoint_closeTo_of_sampleCoins_closeTo proto sampleCoins' I x hclose
    have hε : (∑ i : Fin 3, (ε i : ℝ≥0∞)) = ((ε 0 + ε 1 + ε 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [Fin.sum_univ_three]
      push_cast
      rfl
    rw [hε] at hreal
    dsimp only [jointIdealGame, jointRealGame]
    rw [ProbComp.eval_bind, heq]
    exact (Game.advantage_bind_le_of_closeTo hreal.symm fun r => ProbComp.eval (D r))

/-- **Concrete imperfect-randomness stability of `dotProdProtocol`:** perturbing each party's
resharing coin sampler by `CloseTo` error `ε i` keeps `1`-privacy within `ε 0 + ε 1 + ε 2`. -/
theorem dotProdProtocol_perturbedCoins_indistinguishableWithin
    (m : ℕ) (R : Type) [Ring R] [Fintype R] (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    (x : Fin 3 → (Fin m → R × R) × (Fin m → R × R))
    (sampleCoins' : Fin 3 → ProbComp R) (ε : Fin 3 → ℝ≥0)
    (hclose : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i))
      (ProbComp.eval ((dotProdProtocol m R).sampleCoins i)) (ε i : ℝ≥0∞))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (reshareSchedule R)
      (fun _ => (Fin m → R × R) × (Fin m → R × R)) (fun _ => R) (fun _ => R × R) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame (rss3ViewFunctionality fun inp =>
        dotProdLocal (inp 0).fst (inp 0).snd +
        dotProdLocal (inp 1).fst (inp 1).snd +
        dotProdLocal (inp 2).fst (inp 2).snd)
        I (singlePartySim (fun _ => R)
          (reshareSimView fun _ p => dotProdLocal p.fst p.snd) I) x)
      (jointRealGame { dotProdProtocol m R with sampleCoins := sampleCoins' } noOracleWorld I x)
      Within (fun _ _ => ε 0 + ε 1 + ε 2) :=
  perturbedCoins_indistinguishableWithin (dotProdProtocol_one_private m R I hI x)
    sampleCoins' ε hclose Within

/-- **Concrete imperfect-randomness stability of `b2aProtocol`:** perturbing each party's
`B2ACoins` sampler by `CloseTo` error `ε i` keeps `1`-privacy within `ε 0 + ε 1 + ε 2`. -/
theorem b2aProtocol_perturbedCoins_indistinguishableWithin
    (k : ℕ) (b : RSS3Share (BitString k)) (I : Finset (Fin 3)) (hI : I.card ≤ 1)
    (sampleCoins' : (i : Fin 3) → ProbComp (B2ACoins k i)) (ε : Fin 3 → ℝ≥0)
    (hclose : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i))
      (ProbComp.eval ((b2aProtocol k).sampleCoins i)) (ε i : ℝ≥0∞))
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2aSchedule k)
      (fun _ => BitString k × BitString k) (B2ACoins k)
      (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) I → Prop) :
    Game.IndistinguishableWithin
      (jointIdealGame
        (rss3ViewFunctionality fun x : Fin 3 → BitString k × BitString k =>
          bitsToZMod (2 ^ k) (reconstruct fun j => (x j).fst))
        I (singlePartySim (fun _ => (Fin k → ZMod (2 ^ k)) × ZMod (2 ^ k)) (b2aSimView k) I)
        (fun i => partyHold b i))
      (jointRealGame { b2aProtocol k with sampleCoins := sampleCoins' } noOracleWorld I
        (fun i => partyHold b i))
      Within (fun _ _ => ε 0 + ε 1 + ε 2) :=
  perturbedCoins_indistinguishableWithin (b2aProtocol_one_private k b I hI)
    sampleCoins' ε hclose Within

/-- Concrete `Trunc2` view game under an arbitrary correlated mask distribution `μ`. -/
@[expose] noncomputable def trunc2ViewNoisyRealGame {R : Type} [AddCommGroup R]
    (x : RSS3Share R) (i : Fin 3) (μ : PMF (RSS3Share R))
    (D : (R × R) × R → ProbComp Bool) (_n : ℕ) : Game :=
  (μ.map fun rShare => (partyHold rShare i, reconstruct x + reconstruct rShare)).bind
    fun v => ProbComp.eval (D v)

/-- **Concrete `Trunc2` view stability under imperfect mask generation:** if `μ` is `δ`-close in
`CloseTo` to `PMF.uniformOfFintype (RSS3Share R)`, then party `i`'s `Trunc2` view is `δ`-close
to uniform. -/
theorem trunc2View_noisy_indistinguishableWithin {R : Type} [AddCommGroup R] [Fintype R]
    (x : RSS3Share R) (i : Fin 3) (μ : PMF (RSS3Share R)) {δ : ℝ≥0}
    (hclose : CloseTo μ (PMF.uniformOfFintype (RSS3Share R)) (δ : ℝ≥0∞))
    {Resource : Type*} (Within : ℕ → Resource → ((R × R) × R → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (trunc2ViewNoisyRealGame x i μ) (trunc2ViewIdealGame R)
      Within (fun _ _ => δ) :=
  fun _ _ D _ => by
    dsimp only [trunc2ViewNoisyRealGame, trunc2ViewIdealGame]
    have hmap := hclose.map fun rShare => (partyHold rShare i, reconstruct x + reconstruct rShare)
    rw [eval_trunc2View_uniform x i] at hmap
    exact Game.advantage_bind_le_of_closeTo hmap fun v => ProbComp.eval (D v)

/-- Concrete `Trunc2` wrap-around game under an imperfect ring mask distribution `ν n`. -/
@[expose] noncomputable def trunc2WrapNoisyGame (k : ℕ → ℕ)
    (ν : ∀ n, PMF (ZMod (2 ^ k n))) (adv : Unit → ProbComp ℤ) (n : ℕ) : Game :=
  ((adv ()).eval.bind fun x =>
    (ν n).map fun r => decide (¬ Trunc2NoWrap (k n) x r))

/-- **Concrete `Trunc2` wrap bound under imperfect randomness:** if `ν n` is within statistical
distance `δ n` of `PMF.uniformOfFintype (ZMod (2 ^ k n))` and every adversary input obeys
`|x| ≤ B n ≤ 2 ^ k n`, wrap-around occurs with probability at most `B n / 2 ^ k n + δ n`. -/
theorem trunc2Wrap_noisy_succWithin (k B : ℕ → ℕ) (hBk : ∀ n, B n ≤ 2 ^ k n)
    (ν : ∀ n, PMF (ZMod (2 ^ k n))) (δ : ℕ → ℝ≥0)
    (hclose : ∀ n, CloseTo (ν n) (PMF.uniformOfFintype (ZMod (2 ^ k n))) (δ n : ℝ≥0∞))
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop)
    (hW : ∀ n r adv, Within n r adv → ∀ x ∈ (adv ()).eval.support, |x| ≤ (B n : ℤ)) :
    Game.SuccWithin (trunc2WrapNoisyGame k ν) Within
      (fun n _ => (B n : ℝ≥0) / (2 : ℝ≥0) ^ k n + δ n) :=
  fun n r adv hw => by
    dsimp only [trunc2WrapNoisyGame]
    refine Game.succProbability_bind_le_of_support _ _ fun x hx => ?_
    have hxb : |x| ≤ (B n : ℤ) := hW n r adv hw x hx
    have hxk : |x| ≤ (2 ^ k n : ℤ) := hxb.trans (by exact_mod_cast hBk n)
    have hmap := (hclose n).map fun t : ZMod (2 ^ k n) => decide (¬ Trunc2NoWrap (k n) x t)
    have hle := hmap {true}
    simp only [PMF.toOuterMeasure_apply_singleton, ← Game.coe_succProbability_ennreal] at hle
    have hnn : Game.succProbability ((ν n).map fun t => decide (¬ Trunc2NoWrap (k n) x t)) ≤
        Game.succProbability ((PMF.uniformOfFintype (ZMod (2 ^ k n))).map
          fun t => decide (¬ Trunc2NoWrap (k n) x t)) + δ n := by
      exact_mod_cast hle
    refine hnn.trans (add_le_add ?_ le_rfl)
    rw [succProb_trunc2Wrap_of_le (k n) hxk]
    exact div_pow_le_of_abs_le hxb

/-! ### 4. Concrete `t = 1` sharpness, degenerate masking, and wrap-boundary refutations -/

/-- Two-party `Trunc2` joint game exposing `(partyHold r i, partyHold r j, reconstruct x + r)`. -/
@[expose] noncomputable def trunc2TwoPartyRealGame {R : Type} [AddCommGroup R] [Fintype R]
    (x : RSS3Share R) (i j : Fin 3) (D : ((R × R) × (R × R)) × R → ProbComp Bool)
    (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (RSS3Share R)).map fun rShare =>
    ((partyHold rShare i, partyHold rShare j), reconstruct x + reconstruct rShare)).bind
    fun v => ProbComp.eval (D v)

/-- Explicit `2`-of-`3` `Trunc2` distinguisher reconstructing `r` via `reconstructTwo i j` and
checking whether `(x + r) - r = target`. -/
@[expose] def trunc2TwoPartyDist (R : Type) [AddCommGroup R] [DecidableEq R] (i j : Fin 3)
    (target : R) : ((R × R) × (R × R)) × R → ProbComp Bool :=
  fun ((sᵢ, sⱼ), z) => pure (decide (z - reconstructTwo i j sᵢ sⱼ = target))

/-- **Exact advantage-`1` recovery for `2`-of-`3` `Trunc2`:** pooling any two distinct parties'
`r`-share pairs with `reconstruct x + reconstruct r` distinguishes `reconstruct x₀ ≠ reconstruct x₁`
with exact advantage `1`. -/
theorem advantage_trunc2TwoParty_eq_one {R : Type} [AddCommGroup R] [Fintype R] [DecidableEq R]
    {i j : Fin 3} (hij : i ≠ j) (x₀ x₁ : RSS3Share R)
    (hne : reconstruct x₀ ≠ reconstruct x₁) :
    Game.advantage
      (trunc2TwoPartyRealGame x₀ i j (trunc2TwoPartyDist R i j (reconstruct x₀)) 0)
      (trunc2TwoPartyRealGame x₁ i j (trunc2TwoPartyDist R i j (reconstruct x₀)) 0) = 1 := by
  have hev : ∀ (n : ℕ) (x : RSS3Share R),
      trunc2TwoPartyRealGame x i j (trunc2TwoPartyDist R i j (reconstruct x₀)) n =
        PMF.pure (decide (reconstruct x = reconstruct x₀)) := fun _ x => by
    simp only [trunc2TwoPartyRealGame, trunc2TwoPartyDist, PMF.bind_map, Function.comp_def,
      ProbComp.eval_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    rw [reconstructTwo_partyHold r hij, add_sub_cancel_right]
  rw [hev 0 x₀, hev 0 x₁, decide_eq_true rfl, decide_eq_false hne.symm]
  exact Game.advantage_pure_of_ne (by decide)

/-- **Concrete `2`-of-`3` privacy refutation for `Trunc2`:** over arbitrary `{Resource, Within, ε}`,
no error `ε n₀ r₀ < 1` holds once two distinct parties pool their `Trunc2` shares. -/
theorem not_trunc2TwoParty_indistinguishableWithin {Resource : Type*} {R : Type}
    [AddCommGroup R] [Fintype R] [DecidableEq R] {i j : Fin 3} (hij : i ≠ j)
    (x₀ x₁ : RSS3Share R) (hne : reconstruct x₀ ≠ reconstruct x₁)
    (Within : ℕ → Resource → (((R × R) × (R × R)) × R → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource)
    (hD : Within n₀ r₀ (trunc2TwoPartyDist R i j (reconstruct x₀))) (hε : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (trunc2TwoPartyRealGame x₀ i j)
      (trunc2TwoPartyRealGame x₁ i j) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n₀ r₀ _ hD
    (by
      change ε n₀ r₀ < Game.advantage
        (trunc2TwoPartyRealGame x₀ i j (trunc2TwoPartyDist R i j (reconstruct x₀)) 0)
        (trunc2TwoPartyRealGame x₁ i j (trunc2TwoPartyDist R i j (reconstruct x₀)) 0)
      simpa only [advantage_trunc2TwoParty_eq_one hij x₀ x₁ hne] using hε)

/-- Explicit `2`-of-`3` `B2A` distinguisher reconstructing `reconstruct b` from parties `i, j`'s
replicated `BitString k` input pairs. -/
@[expose] def b2aCoalitionDist (k : ℕ) {I : Finset (Fin 3)} (i j : Fin 3)
    (hi : i ∈ I) (hj : j ∈ I) (target : BitString k) :
    JointDistinguisher (b2aSchedule k) (fun _ => BitString k × BitString k) (B2ACoins k)
      (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) I :=
  fun r => pure (decide (reconstructTwo i j (r.1 ⟨i, hi⟩).input (r.1 ⟨j, hj⟩).input = target))

/-- **Concrete `2`-of-`3` `B2A` privacy refutation (`t = 1` threshold sharpness):** whenever `i ≠ j`
both lie in `I` and `reconstruct b₀ ≠ reconstruct b₁`, `b2aCoalitionDist` achieves exact
advantage `1`, refuting `Game.IndistinguishableWithin` for any `ε n₀ r₀ < 1`. -/
theorem not_b2a_indistinguishableWithin_of_two {Resource : Type*} (k : ℕ)
    {I : Finset (Fin 3)} {i j : Fin 3} (hij : i ≠ j) (hi : i ∈ I) (hj : j ∈ I)
    (b₀ b₁ : RSS3Share (BitString k)) (hne : reconstruct b₀ ≠ reconstruct b₁)
    (Within : ℕ → Resource → JointDistinguisher (b2aSchedule k)
      (fun _ => BitString k × BitString k) (B2ACoins k)
      (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) I → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource)
    (hD : Within n₀ r₀ (b2aCoalitionDist k i j hi hj (reconstruct b₀))) (hε : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (jointRealGame (b2aProtocol k) noOracleWorld I (fun p => partyHold b₀ p))
      (jointRealGame (b2aProtocol k) noOracleWorld I (fun p => partyHold b₁ p))
      Within ε := by
  have hev : ∀ (n : ℕ) (b : RSS3Share (BitString k)),
      jointRealGame (b2aProtocol k) noOracleWorld I (fun p => partyHold b p)
        (b2aCoalitionDist k i j hi hj (reconstruct b₀)) n =
        PMF.pure (decide (reconstruct b = reconstruct b₀)) := fun _ b => by
    dsimp only [jointRealGame]
    rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.bind_map, PMF.bind_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c _ => ?_
    rw [stepsEvalWith_noOracle_eq_pure, PMF.pure_map, PMF.pure_bind]
    simp only [b2aCoalitionDist, Function.comp_def, Prod.map_apply, id_eq, Finset.restrict_def,
      ProbComp.eval_pure, reconstructTwo_partyHold b hij]
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ _ hD ?_
  rw [hev n₀ b₀, hev n₀ b₁, decide_eq_true rfl, decide_eq_false hne.symm,
    Game.advantage_pure_of_ne (by decide)]
  exact hε

/-- Distinguisher for degenerate zero-mask `Trunc2` (`rShare = 0`), reading the opened secret
directly against `target`. -/
@[expose] def trunc2ZeroMaskDist (R : Type) [DecidableEq R] (target : R) :
    (R × R) × R → ProbComp Bool :=
  fun v => pure (decide (v.2 = target))

/-- **Concrete `Trunc2` zero-masking break:** if `rShare` is deterministically `0`, single-party
`Trunc2` views distinguish `reconstruct x₀ ≠ reconstruct x₁` with exact advantage `1` over
arbitrary `{Resource, Within, ε}`. -/
theorem not_trunc2ZeroMask_indistinguishableWithin {Resource : Type*} {R : Type}
    [AddCommGroup R] [DecidableEq R] (x₀ x₁ : RSS3Share R) (i : Fin 3)
    (hne : reconstruct x₀ ≠ reconstruct x₁)
    (Within : ℕ → Resource → ((R × R) × R → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource)
    (hD : Within n₀ r₀ (trunc2ZeroMaskDist R (reconstruct x₀))) (hε : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (trunc2ViewNoisyRealGame x₀ i (PMF.pure 0))
      (trunc2ViewNoisyRealGame x₁ i (PMF.pure 0)) Within ε := by
  have hev : ∀ (n : ℕ) (x : RSS3Share R),
      trunc2ViewNoisyRealGame x i (PMF.pure 0) (trunc2ZeroMaskDist R (reconstruct x₀)) n =
        PMF.pure (decide (reconstruct x = reconstruct x₀)) := fun _ x => by
    simp only [trunc2ViewNoisyRealGame, trunc2ZeroMaskDist, PMF.pure_map, PMF.pure_bind,
      ProbComp.eval_pure, reconstruct, Pi.zero_apply, add_zero]
    rfl
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ _ hD ?_
  rw [hev n₀ x₀, hev n₀ x₁, decide_eq_true rfl, decide_eq_false hne.symm,
    Game.advantage_pure_of_ne (by decide)]
  exact hε

/-- Explicit single-party (`P₂`) distinguisher for `b2aProtocol` with deterministic zero coins,
checking whether the incoming arithmetic share received from `P₀` equals `target`. -/
@[expose] def b2aZeroCoinsDist (k : ℕ) (target : ZMod (2 ^ k)) :
    JointDistinguisher (b2aSchedule k) (fun _ => BitString k × BitString k) (B2ACoins k)
      (fun _ => ZMod (2 ^ k) × ZMod (2 ^ k)) ({2} : Finset (Fin 3)) :=
  fun r => pure (decide ((r.2 2).2 = target))

/-- **Concrete single-party `B2A` leak under deterministic zero coins:** when `b2aProtocol (k + 1)`
draws zero coins (`(0, 0), 0, 0`), corrupted party `P₂` alone (`|I| = 1`) distinguishes `b₀ = 0`
from `b₁` flipping only `P₁`'s bit `0` with exact advantage `1` even though `P₂` holds identical
shares `(0, 0)` in both executions. -/
theorem not_b2aZeroCoins_indistinguishableWithin {Resource : Type*} (k : ℕ)
    (Within : ℕ → Resource → JointDistinguisher (b2aSchedule (k + 1))
      (fun _ => BitString (k + 1) × BitString (k + 1)) (B2ACoins (k + 1))
      (fun _ => ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) ({2} : Finset (Fin 3)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n₀ : ℕ) (r₀ : Resource)
    (hD : Within n₀ r₀ (b2aZeroCoinsDist (k + 1) 1)) (hε : ε n₀ r₀ < 1) :
    let zeroCoins : (i : Fin 3) → ProbComp (B2ACoins (k + 1) i) := fun i => match i with
      | 0 => pure (0, 0) | 1 => pure 0 | 2 => pure 0
    let bZero : RSS3Share (BitString (k + 1)) := 0
    let bFlip : RSS3Share (BitString (k + 1)) :=
      fun p j => if p = 1 ∧ j.val = 0 then true else false
    ¬ Game.IndistinguishableWithin
      (jointRealGame { b2aProtocol (k + 1) with sampleCoins := zeroCoins } noOracleWorld
        ({2} : Finset (Fin 3)) (fun p => partyHold bZero p))
      (jointRealGame { b2aProtocol (k + 1) with sampleCoins := zeroCoins } noOracleWorld
        ({2} : Finset (Fin 3)) (fun p => partyHold bFlip p)) Within ε := by
  intro zeroCoins bZero bFlip
  let c0 : (i : Fin 3) → B2ACoins (k + 1) i :=
    fun i => match i with | 0 => (0, 0) | 1 => 0 | 2 => 0
  have hpi : ProbComp.eval (OracleComp.pi zeroCoins) = PMF.pure c0 := by
    have hz : zeroCoins = fun i => pure (c0 i) := by ext i; fin_cases i <;> rfl
    rw [hz]
    exact ProbComp.eval_pi_pure c0
  have hev : ∀ (n : ℕ) (b : RSS3Share (BitString (k + 1))),
      jointRealGame { b2aProtocol (k + 1) with sampleCoins := zeroCoins } noOracleWorld
        ({2} : Finset (Fin 3)) (fun p => partyHold b p) (b2aZeroCoinsDist (k + 1) 1) n =
        PMF.pure (decide (b2aLocal (k + 1) 0 (partyHold b 0) 0 = 1)) := fun _ b => by
    dsimp only [jointRealGame]
    rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.bind_map, hpi, PMF.pure_bind,
      stepsEvalWith_noOracle_eq_pure, PMF.pure_map, PMF.pure_bind]
    simp [b2aZeroCoinsDist, b2aProtocol, stepsExecDet, Protocol.outputOfView, Steps.outputAt,
      Round.deliverMessage_apply, c0]
  have hloc₀ : b2aLocal (k + 1) 0 (partyHold bZero 0) 0 = 0 := by
    simp [b2aLocal, bZero, partyHold, bitVal]
  have hloc₁ : b2aLocal (k + 1) 0 (partyHold bFlip 0) 0 = 1 := by
    have hb : (false + false : Bool) = false := rfl
    simp [b2aLocal, bFlip, partyHold, Fin.sum_univ_succ, bitVal, hb]
  have h01 : (0 : ZMod (2 ^ (k + 1))) ≠ 1 := by
    have : Fact (1 < 2 ^ (k + 1)) := ⟨by
      simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k) |>
        lt_of_lt_of_le (by norm_num)⟩
    exact zero_ne_one
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ _ hD ?_
  rw [hev n₀ bZero, hev n₀ bFlip, hloc₀, hloc₁, decide_eq_false h01, decide_eq_true rfl,
    Game.advantage_pure_of_ne (by decide)]
  exact hε

/-- **Exact `Trunc1` wrap-probability sharpness:** for `|x| ≤ 2 ^ k n`, a constant adversary
picking `x` causes `trunc1WrapGame` to fail with exact probability `(Int.natAbs x : ℝ≥0) / 2 ^ k n`,
refuting every bound `ε n₀ r₀` strictly below it. -/
theorem not_trunc1Wrap_succWithin_of_lt {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (x : ℤ) (hx : |x| ≤ (2 ^ k n₀ : ℤ))
    (hW : Within n₀ r₀ (fun _ => pure x))
    (hlt : ε n₀ r₀ < (Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k n₀) :
    ¬ Game.SuccWithin (trunc1WrapGame k) Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r₀ _ hW ?_
  simp only [trunc1WrapGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_map, ProbComp.eval_uniform, succProb_trunc1Wrap_of_le (k n₀) hx]
  exact hlt

/-- **Sharp `|x| = 2 ^ k` wrap boundary for `Trunc1`:** at `x = (2 ^ k n₀ : ℤ)`, `Trunc1` wraps
with exact probability `1`, refuting every `< 1` bound. -/
theorem not_trunc1Wrap_succWithin_boundary {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (hW : Within n₀ r₀ (fun _ => pure (2 ^ k n₀ : ℤ)))
    (hlt : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (trunc1WrapGame k) Within ε := by
  have hx : |(2 ^ k n₀ : ℤ)| ≤ (2 ^ k n₀ : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
  have hdiv : ((Int.natAbs (2 ^ k n₀ : ℤ) : ℝ≥0) / (2 : ℝ≥0) ^ k n₀) = 1 := by
    have hpow : Int.natAbs (2 ^ k n₀ : ℤ) = 2 ^ k n₀ := by exact_mod_cast Int.natAbs_pow 2 (k n₀)
    rw [hpow]
    push_cast
    exact div_self (by positivity)
  exact not_trunc1Wrap_succWithin_of_lt k Within ε n₀ r₀ _ hx hW (hdiv ▸ hlt)

/-- **Exact `Trunc2` wrap-probability sharpness:** for `|x| ≤ 2 ^ k n`, a constant adversary
picking `x` causes `trunc2WrapGame` to fail with exact probability `(Int.natAbs x : ℝ≥0) / 2 ^ k n`,
refuting every bound `ε n₀ r₀` strictly below it. -/
theorem not_trunc2Wrap_succWithin_of_lt {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (x : ℤ) (hx : |x| ≤ (2 ^ k n₀ : ℤ))
    (hW : Within n₀ r₀ (fun _ => pure x))
    (hlt : ε n₀ r₀ < (Int.natAbs x : ℝ≥0) / (2 : ℝ≥0) ^ k n₀) :
    ¬ Game.SuccWithin (trunc2WrapGame k) Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r₀ _ hW ?_
  simp only [trunc2WrapGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_map, ProbComp.eval_uniform, succProb_trunc2Wrap_of_le (k n₀) hx]
  exact hlt

/-- **Sharp `|x| = 2 ^ k` wrap boundary for `Trunc2`:** at `x = (2 ^ k n₀ : ℤ)`, `Trunc2` wraps
with exact probability `1`, refuting every `< 1` bound. -/
theorem not_trunc2Wrap_succWithin_boundary {Resource : Type*} (k : ℕ → ℕ)
    (Within : ℕ → Resource → (Unit → ProbComp ℤ) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r₀ : Resource) (hW : Within n₀ r₀ (fun _ => pure (2 ^ k n₀ : ℤ)))
    (hlt : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (trunc2WrapGame k) Within ε := by
  have hx : |(2 ^ k n₀ : ℤ)| ≤ (2 ^ k n₀ : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
  have hdiv : ((Int.natAbs (2 ^ k n₀ : ℤ) : ℝ≥0) / (2 : ℝ≥0) ^ k n₀) = 1 := by
    have hpow : Int.natAbs (2 ^ k n₀ : ℤ) = 2 ^ k n₀ := by exact_mod_cast Int.natAbs_pow 2 (k n₀)
    rw [hpow]
    push_cast
    exact div_self (by positivity)
  exact not_trunc2Wrap_succWithin_of_lt k Within ε n₀ r₀ _ hx hW (hdiv ▸ hlt)

end Cslib.Crypto.Protocols.MPC.ABY3
