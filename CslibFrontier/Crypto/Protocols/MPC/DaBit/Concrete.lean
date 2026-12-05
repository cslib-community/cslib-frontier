/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.DaBit
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.ClosedForm

/-!
# Concrete security and small-slack attacks for `daBit` and `edaBit`

This module lifts the `daBit` and `edaBit` security, share-uniformity, and masking theorems from
`CslibFrontier/Crypto/Protocols/MPC/DaBit.lean` into concrete `Game.IndistinguishableWithin` and
`Game.SuccWithin` statements.

* **`B2A` concrete privacy and correctness:** `b2aProtocol` achieves `0`-error
  `Game.IndistinguishableWithin` against every proper static coalition `I ≠ Finset.univ` between
  `b2aJointIdealGame` and `b2aJointRealGame`, `0`-error real-vs-real input privacy when coalition
  inputs and shared sum agree, and `0`-error sum-correctness `Game.SuccWithin`; `b2aAuthShare`
  likewise preserves SPDZ MAC validity with `0` failure probability.
* **Share uniformity and exact power-of-two masking:** for proper coalitions `I ≠ Finset.univ`,
  corrupted `daBit` and `edaBit` shares are `0`-indistinguishable from uniform; in `ZMod (2 ^ k)`,
  additive `BitString k` masking is `0`-indistinguishable from uniform.
* **Concrete `2⁻ˢ` statistical hiding and tight range attack:** `edaBitMaskRealGame q (k + s) x`
  and `edaBitMaskZeroGame q (k + s)` are `Game.IndistinguishableWithin` up to
  `(x : ℝ≥0) / 2 ^ (k + s)` (and `≤ (2 : ℝ≥0)⁻¹ ^ s` when `x < 2 ^ k`). Conversely, the explicit
  deterministic `floodRangeDistinguisher q len` achieves exact advantage `(x : ℝ≥0) / 2 ^ len`
  when `x + 2 ^ len ≤ q` and `x ≤ 2 ^ len`, and exact advantage `1` when `2 ^ len ≤ x` and
  `x + 2 ^ len ≤ q` (e.g., `s = 0` slack with `x = 2 ^ k`), refuting tighter bounds over any
  admitting `Within`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.b2aJointIdealGame`,
  `Cslib.Crypto.Protocols.MPC.b2aJointRealGame`,
  `Cslib.Crypto.Protocols.MPC.b2aWrongSumGame`: concrete `B2A` privacy and output-correctness
  experiments.
* `Cslib.Crypto.Protocols.MPC.daBitSharesRealGame`,
  `Cslib.Crypto.Protocols.MPC.daBitSharesIdealGame`,
  `Cslib.Crypto.Protocols.MPC.edaBitSharesRealGame`,
  `Cslib.Crypto.Protocols.MPC.edaBitSharesIdealGame`: proper-coalition share-uniformity games.
* `Cslib.Crypto.Protocols.MPC.edaBitMaskPowTwoRealGame`,
  `Cslib.Crypto.Protocols.MPC.edaBitMaskPowTwoIdealGame`,
  `Cslib.Crypto.Protocols.MPC.edaBitMaskRealGame`,
  `Cslib.Crypto.Protocols.MPC.edaBitMaskZeroGame`,
  `Cslib.Crypto.Protocols.MPC.floodRangeDistinguisher`: concrete masking games and range
  distinguisher.

## Main results

* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_b2aProtocol`: `0`-error proper-coalition
  privacy of `b2aProtocol`.
* `Cslib.Crypto.Protocols.MPC.succWithin_b2aWrongSumGame`: `0`-error output-sum invariant for
  `b2aProtocol`.
* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_edaBitMask_inv_pow`: concrete
  `(2 : ℝ≥0)⁻¹ ^ s` statistical hiding bound when `x < 2 ^ k`.
* `Cslib.Crypto.Protocols.MPC.not_edaBitMask_indistinguishableWithin_noSlack`,
  `Cslib.Crypto.Protocols.MPC.not_edaBitMask_indistinguishableWithin_tight`: concrete small-slack
  and tight range-attack separations over arbitrary `Within`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### Exact total-variation to distinguishing-advantage bridge -/

private theorem game_advantage_bind_le_dist {α : Type} [Fintype α] (p q : PMF α)
    (D : α → ProbComp Bool) :
    (Game.advantage (p.bind fun a => ProbComp.eval (D a))
      (q.bind fun a => ProbComp.eval (D a)) : ℝ) ≤ dist p q := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  have hbind (r : PMF α) :
      ((r.bind fun a => ProbComp.eval (D a)) true).toReal =
        ∑ a : α, (r a).toReal * ((ProbComp.eval (D a)) true).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_mul]
  rw [hbind p, hbind q]
  let score : α → ℝ := fun a => ((ProbComp.eval (D a)) true).toReal - 1 / 2
  have hscore : ∀ a, |score a| ≤ 1 / 2 := fun a => by
    have h0 : 0 ≤ ((ProbComp.eval (D a)) true).toReal := ENNReal.toReal_nonneg
    have h1 : ((ProbComp.eval (D a)) true).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    dsimp only [score]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : (∑ a : α, (p a).toReal * ((ProbComp.eval (D a)) true).toReal) -
      (∑ a : α, (q a).toReal * ((ProbComp.eval (D a)) true).toReal) =
      (∑ a : α, (p a).toReal * score a) - ∑ a : α, (q a).toReal * score a := by
    have hsum (r : PMF α) :
        ∑ a : α, (r a).toReal * score a =
          (∑ a : α, (r a).toReal * ((ProbComp.eval (D a)) true).toReal) - 1 / 2 := by
      simp only [score, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal,
        one_mul]
    rw [hsum p, hsum q]
    ring
  rw [hdiff]
  calc
    |(∑ a : α, (p a).toReal * score a) - ∑ a : α, (q a).toReal * score a|
      ≤ 2 * (1 / 2 : ℝ) * dist p q := PMF.abs_sum_mul_sub_le p q score hscore
    _ = dist p q := by ring

private theorem indistinguishableWithin_of_pmf_eq {α Resource : Type*} (p q : PMF α)
    (hpq : p = q) (Within : ℕ → Resource → (α → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (fun D _ => p.bind fun a => ProbComp.eval (D a))
      (fun D _ => q.bind fun a => ProbComp.eval (D a)) Within (fun _ _ => 0) := by
  intro _ _ D _
  rw [hpq, Game.advantage_self]

/-! ### Concrete `B2A` privacy, input privacy, and correctness -/

/-- Joint view-and-output distinguisher for an `m`-party protocol and static coalition `I`. -/
abbrev B2AJointDistinguisher (q m : ℕ) (I : Finset (Fin m)) :=
  (((i : I) → PartyView (fun _ => ZMod 2) (fun _ => Unit) (b2aSchedule q m) i) ×
    ((i : Fin m) → ZMod q)) → ProbComp Bool

/-- Ideal joint view-and-output game for `b2aFunctionality q m` and simulator `b2aSim q m`. -/
noncomputable def b2aJointIdealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (x : Fin m → ZMod 2) (D : B2AJointDistinguisher q m I) (_n : ℕ) : Game :=
  ProbComp.eval (idealJoint (b2aFunctionality q m) I (b2aSim q m I) x >>= D)

/-- Real joint view-and-output game for `b2aProtocol q m` in `daBitWorld q m`. -/
noncomputable def b2aJointRealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (x : Fin m → ZMod 2) (D : B2AJointDistinguisher q m I) (_n : ℕ) : Game :=
  ((b2aProtocol q m).realJoint (daBitWorld q m) I x).bind fun r => ProbComp.eval (D r)

/-- Against every proper static coalition `I ≠ Finset.univ`, `b2aProtocol` achieves `0`-error
`Game.IndistinguishableWithin`. -/
theorem indistinguishableWithin_b2aProtocol (q m : ℕ) [NeZero m] [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*} (Within : ℕ → Resource → B2AJointDistinguisher q m I → Prop)
    (x : Fin m → ZMod 2) :
    Game.IndistinguishableWithin (b2aJointIdealGame q m I x) (b2aJointRealGame q m I x)
      Within (fun _ _ => 0) := by
  intro _ _ D _
  exact le_of_eq ((semiHonestAdvantage_eq_zero_iff (b2aProtocol q m) (daBitWorld q m)
    (b2aFunctionality q m) I (b2aSim q m I) x).mpr
    (perfectSemiHonestPrivateProper_b2aProtocol q m I hI x) D)

/-- Against every proper static coalition `I ≠ Finset.univ`, real executions of `b2aProtocol` on
inputs `x₀` and `x₁` are `0`-indistinguishable whenever `I.restrict x₀ = I.restrict x₁` and
`b2aFunctionality q m x₀ = b2aFunctionality q m x₁`. -/
theorem inputIndistinguishableWithin_b2aProtocol (q m : ℕ) [NeZero m] [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*} (Within : ℕ → Resource → B2AJointDistinguisher q m I → Prop)
    {x₀ x₁ : Fin m → ZMod 2} (hres : I.restrict x₀ = I.restrict x₁)
    (hf : b2aFunctionality q m x₀ = b2aFunctionality q m x₁) :
    Game.IndistinguishableWithin (b2aJointRealGame q m I x₀) (b2aJointRealGame q m I x₁)
      Within (fun _ _ => 0) := by
  have hideal : ∀ D n, b2aJointIdealGame q m I x₀ D n = b2aJointIdealGame q m I x₁ D n := by
    intro D _
    simp only [b2aJointIdealGame, idealJoint, hres, hf]
  have h₀ := (indistinguishableWithin_b2aProtocol q m I hI Within x₀).symm
  have h₁ := indistinguishableWithin_b2aProtocol q m I hI Within x₁
  have hmid : Game.IndistinguishableWithin (b2aJointIdealGame q m I x₀)
      (b2aJointRealGame q m I x₁) Within (fun _ _ => 0) := by
    intro n r D hD
    rw [hideal D n]
    exact h₁ n r D hD
  simpa using h₀.trans hmid

/-- Bad-output game returning `true` iff `b2aProtocol q m` outputs arithmetic shares whose sum
differs from `((bitEquiv (∑ i, x i)).toNat : ZMod q)`. -/
noncomputable def b2aWrongSumGame (q m : ℕ) [NeZero q] (x : Fin m → ZMod 2)
    (_A : Unit) (_n : ℕ) : Game :=
  ((b2aProtocol q m).evalWith (daBitWorld q m) x).map fun res =>
    decide ((∑ i : Fin m, res.snd i) ≠ ((bitEquiv (∑ i : Fin m, x i)).toNat : ZMod q))

/-- `b2aProtocol` fails the arithmetic sum-preservation invariant with probability `0`. -/
theorem succWithin_b2aWrongSumGame (q m : ℕ) [NeZero m] [NeZero q] (x : Fin m → ZMod 2)
    {Resource : Type*} (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (b2aWrongSumGame q m x) Within (fun _ _ => 0) := by
  intro _ _ _ _
  have hzero : (b2aWrongSumGame q m x () 0 true) = 0 := by
    rw [b2aWrongSumGame, PMF.map_apply, tsum_eq_zero_iff]
    intro res
    by_cases hmem : res ∈ ((b2aProtocol q m).evalWith (daBitWorld q m) x).support
    · have hsum := sum_output_b2aProtocol x hmem
      simp [hsum]
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]
  change (b2aWrongSumGame q m x () 0 true).toNNReal ≤ 0
  rw [hzero]
  simp

/-- Bad-MAC/secret game returning `true` if `b2aAuthShare (xor x b) sb` either violates
`AuthShare.Valid alpha` or recovers the wrong secret when `sb.Valid alpha` and
`sb.secret = (b.toNat : ZMod q)`. -/
noncomputable def b2aAuthShareBadGame (q m : ℕ) (alpha : ZMod q) (x b : Bool)
    (sb : AuthShare q m) (_A : Unit) (_n : ℕ) : Game :=
  open Classical in
  PMF.pure (decide ¬ ((b2aAuthShare (xor x b) sb).Valid alpha ∧
    (b2aAuthShare (xor x b) sb).secret = (x.toNat : ZMod q)))

/-- Under honest `sb.Valid alpha` and `sb.secret = (b.toNat : ZMod q)`, `b2aAuthShare` fails
validity or secret recovery with probability `0`. -/
theorem succWithin_b2aAuthShareBadGame {q m : ℕ} [NeZero m] {alpha : ZMod q} (x b : Bool)
    {sb : AuthShare q m} (hvalid : sb.Valid alpha) (hsb : sb.secret = (b.toNat : ZMod q))
    {Resource : Type*} (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (b2aAuthShareBadGame q m alpha x b sb) Within (fun _ _ => 0) := by
  intro _ _ _ _
  have hok : (b2aAuthShare (xor x b) sb).Valid alpha ∧
      (b2aAuthShare (xor x b) sb).secret = (x.toNat : ZMod q) :=
    ⟨valid_b2aAuthShare (xor x b) hvalid, secret_b2aAuthShare_eq x b hsb⟩
  simp [b2aAuthShareBadGame, hok, Game.succProbability]

/-! ### Proper-coalition `daBit` and `edaBit` share uniformity -/

/-- Corrupted-coalition `daBit` share-sampling game. -/
noncomputable def daBitSharesRealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((I → ZMod q) × (I → ZMod 2)) → ProbComp Bool) (_n : ℕ) : Game :=
  ((ProbComp.eval (sampleDaBit q m)).map
      fun d => (I.restrict d.arithShares, I.restrict d.boolShares)).bind
    fun sh => ProbComp.eval (D sh)

/-- Ideal uniform corrupted-coalition `daBit` share game. -/
noncomputable def daBitSharesIdealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((I → ZMod q) × (I → ZMod 2)) → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype ((I → ZMod q) × (I → ZMod 2))).bind fun sh => ProbComp.eval (D sh)

/-- Corrupted `daBit` shares for any proper coalition `I ≠ Finset.univ` are `0`-indistinguishable
from uniform. -/
theorem indistinguishableWithin_daBitShares (q m : ℕ) [NeZero m] [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*}
    (Within : ℕ → Resource → (((I → ZMod q) × (I → ZMod 2)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (daBitSharesRealGame q m I) (daBitSharesIdealGame q m I)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_of_pmf_eq _ _ (eval_restrict_sampleDaBit I hI) Within

/-- Corrupted-coalition `edaBit` share-sampling game. -/
noncomputable def edaBitSharesRealGame (q k m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((I → ZMod q) × (Fin k → (I → ZMod 2))) → ProbComp Bool) (_n : ℕ) : Game :=
  ((ProbComp.eval (sampleEdaBit q k m)).map
      fun e => (I.restrict e.arithShares, fun j => I.restrict (e.bitShares j))).bind
    fun sh => ProbComp.eval (D sh)

/-- Ideal uniform corrupted-coalition `edaBit` share game. -/
noncomputable def edaBitSharesIdealGame (q k m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((I → ZMod q) × (Fin k → (I → ZMod 2))) → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype ((I → ZMod q) × (Fin k → (I → ZMod 2)))).bind
    fun sh => ProbComp.eval (D sh)

/-- Corrupted `edaBit` shares for any proper coalition `I ≠ Finset.univ` are `0`-indistinguishable
from uniform. -/
theorem indistinguishableWithin_edaBitShares (q k m : ℕ) [NeZero m] [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*} (Within : ℕ → Resource →
      (((I → ZMod q) × (Fin k → (I → ZMod 2))) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (edaBitSharesRealGame q k m I) (edaBitSharesIdealGame q k m I)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_of_pmf_eq _ _ (eval_restrict_sampleEdaBit I hI) Within

/-! ### Exact power-of-two masking, `2⁻ˢ` statistical hiding, and range attack -/

/-- Masked-opening experiment over `ZMod (2 ^ k)` adding a secret `x` to `bitsToZMod (2 ^ k) r`. -/
noncomputable def edaBitMaskPowTwoRealGame (k : ℕ) (x : ZMod (2 ^ k))
    (D : ZMod (2 ^ k) → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (BitString k)).map fun r => x + bitsToZMod (2 ^ k) r).bind
    fun c => ProbComp.eval (D c)

/-- Ideal uniform masked-opening experiment over `ZMod (2 ^ k)`. -/
noncomputable def edaBitMaskPowTwoIdealGame (k : ℕ)
    (D : ZMod (2 ^ k) → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (2 ^ k))).bind fun c => ProbComp.eval (D c)

/-- In `ZMod (2 ^ k)`, masking any secret `x` with a `k`-bit `edaBit` is `0`-indistinguishable
from uniform. -/
theorem indistinguishableWithin_edaBitMaskPowTwo (k : ℕ) (x : ZMod (2 ^ k))
    {Resource : Type*} (Within : ℕ → Resource → (ZMod (2 ^ k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (edaBitMaskPowTwoRealGame k x) (edaBitMaskPowTwoIdealGame k)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_of_pmf_eq _ _ (eval_map_add_bitsToZMod_pow_two k x) Within

/-- Masked-opening experiment over `ZMod q` adding `(x : ZMod q)` to a `len`-bit mask. -/
noncomputable def edaBitMaskRealGame (q len x : ℕ)
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (BitString len)).map fun r => (x : ZMod q) + bitsToZMod q r).bind
    fun c => ProbComp.eval (D c)

/-- Zero-secret masked-opening experiment over `ZMod q` with a `len`-bit mask. -/
noncomputable def edaBitMaskZeroGame (q len : ℕ)
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (BitString len)).map fun r => bitsToZMod q r).bind
    fun c => ProbComp.eval (D c)

private theorem indistinguishableWithin_edaBitMask_of_dist_le {q len x : ℕ} [NeZero q]
    {Resource : Type*} (Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop) (ε : ℝ≥0)
    (hdist : dist ((PMF.uniformOfFintype (BitString len)).map
        fun r => (x : ZMod q) + bitsToZMod q r)
      ((PMF.uniformOfFintype (BitString len)).map fun r => bitsToZMod q r) ≤ ε) :
    Game.IndistinguishableWithin (edaBitMaskRealGame q len x) (edaBitMaskZeroGame q len)
      Within (fun _ _ => ε) := by
  intro _ _ D _
  exact NNReal.coe_le_coe.mp ((game_advantage_bind_le_dist _ _ D).trans hdist)

/-- General concrete statistical hiding bound for `(k + s)`-bit `edaBit` masking over `ZMod q`:
any distinguisher has advantage at most `(x : ℝ≥0) / (2 : ℝ≥0) ^ (k + s)`. -/
theorem indistinguishableWithin_edaBitMask_div {q k s x : ℕ} [NeZero q]
    {Resource : Type*} (Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (edaBitMaskRealGame q (k + s) x) (edaBitMaskZeroGame q (k + s))
      Within (fun _ _ => (x : ℝ≥0) / (2 : ℝ≥0) ^ (k + s)) :=
  indistinguishableWithin_edaBitMask_of_dist_le Within _
    (dist_add_bitsToZMod_le.trans (by norm_num))

/-- Concrete `2⁻ˢ` statistical hiding bound: when `x < 2 ^ k`, adding `s` flooding bits hides `x`
over `ZMod q` within advantage `(2 : ℝ≥0)⁻¹ ^ s`. -/
theorem indistinguishableWithin_edaBitMask_inv_pow {q k s x : ℕ} [NeZero q] (hx : x < 2 ^ k)
    {Resource : Type*} (Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (edaBitMaskRealGame q (k + s) x) (edaBitMaskZeroGame q (k + s))
      Within (fun _ _ => (2 : ℝ≥0)⁻¹ ^ s) :=
  indistinguishableWithin_edaBitMask_of_dist_le Within _
    ((le_of_lt (dist_add_bitsToZMod_lt_inv_pow hx)).trans (by push_cast; rw [inv_pow]))

/-- Deterministic range distinguisher checking whether `c.val < 2 ^ len`. -/
def floodRangeDistinguisher (q len : ℕ) (c : ZMod q) : ProbComp Bool :=
  pure (decide (c.val < 2 ^ len))

private theorem succProbability_edaBitMaskZero_floodRange {q len : ℕ}
    (hq : 2 ^ len ≤ q) (n : ℕ) :
    Game.succProbability (edaBitMaskZeroGame q len (floodRangeDistinguisher q len) n) = 1 := by
  have htrue : edaBitMaskZeroGame q len (floodRangeDistinguisher q len) n = PMF.pure true := by
    rw [edaBitMaskZeroGame, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hpt : ∀ r : BitString len, (bitsToZMod q r).val < 2 ^ len := fun r => by
      have hr : (BitString.equivFin len r : ℕ) < 2 ^ len := (BitString.equivFin len r).isLt
      rw [bitsToZMod, ZMod.val_natCast_of_lt (lt_of_lt_of_le hr hq)]
      exact hr
    have heq : (PMF.uniformOfFintype (BitString len)).bind
        (fun r => ProbComp.eval (floodRangeDistinguisher q len (bitsToZMod q r))) =
        (PMF.uniformOfFintype (BitString len)).bind (fun _ => PMF.pure true) :=
      PMF.bind_congr_on_support _ _ _ fun r _ => by
        simp [floodRangeDistinguisher, ProbComp.eval_pure, hpt r]
    rw [heq, PMF.bind_const]
  rw [htrue]
  simp [Game.succProbability, PMF.pure_apply]

/-- When `2 ^ len ≤ x` and `x + 2 ^ len ≤ q` (no slack or overflowing secret),
`floodRangeDistinguisher q len` distinguishes `x` from `0` with probability `1`. -/
theorem advantage_floodRange_noSlack {q len x : ℕ}
    (hle : 2 ^ len ≤ x) (hq : x + 2 ^ len ≤ q) (n : ℕ) :
    Game.advantage (edaBitMaskRealGame q len x (floodRangeDistinguisher q len) n)
      (edaBitMaskZeroGame q len (floodRangeDistinguisher q len) n) = 1 := by
  have hreal0 :
      Game.succProbability (edaBitMaskRealGame q len x (floodRangeDistinguisher q len) n) = 0 := by
    have hfalse :
        edaBitMaskRealGame q len x (floodRangeDistinguisher q len) n = PMF.pure false := by
      rw [edaBitMaskRealGame, PMF.bind_map]
      dsimp only [Function.comp_def]
      have hge : ∀ r : BitString len, ¬ ((x : ZMod q) + bitsToZMod q r).val < 2 ^ len := fun r => by
        have hr : (BitString.equivFin len r : ℕ) < 2 ^ len := (BitString.equivFin len r).isLt
        have hlt : x + (BitString.equivFin len r : ℕ) < q := by omega
        rw [bitsToZMod, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
        omega
      have heq : (PMF.uniformOfFintype (BitString len)).bind
          (fun r => ProbComp.eval
            (floodRangeDistinguisher q len ((x : ZMod q) + bitsToZMod q r))) =
          (PMF.uniformOfFintype (BitString len)).bind (fun _ => PMF.pure false) :=
        PMF.bind_congr_on_support _ _ _ fun r _ => by
          simp [floodRangeDistinguisher, ProbComp.eval_pure, hge r]
      rw [heq, PMF.bind_const]
    rw [hfalse]
    simp [Game.succProbability, PMF.pure_apply]
  rw [Game.advantage, hreal0, succProbability_edaBitMaskZero_floodRange (by omega) n]
  simp

private theorem succProbability_edaBitMaskReal_floodRange {q len x : ℕ}
    (hle : x ≤ 2 ^ len) (hq : x + 2 ^ len ≤ q) (n : ℕ) :
    Game.succProbability (edaBitMaskRealGame q len x (floodRangeDistinguisher q len) n) =
      ((2 ^ len - x : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ len := by
  rw [Game.succProbability, edaBitMaskRealGame, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  dsimp only [Function.comp_def]
  have hpt : ∀ r : BitString len,
      (((x : ZMod q) + bitsToZMod q r).val < 2 ^ len) ↔
        (BitString.equivFin len r : ℕ) < 2 ^ len - x := fun r => by
    have hr : (BitString.equivFin len r : ℕ) < 2 ^ len := (BitString.equivFin len r).isLt
    have hlt : x + (BitString.equivFin len r : ℕ) < q := by omega
    rw [bitsToZMod, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt]
    omega
  have hcard : (Finset.univ.filter fun r : BitString len =>
      (BitString.equivFin len r : ℕ) < 2 ^ len - x).card = 2 ^ len - x := by
    have hbij := Finset.card_bij
      (s := Finset.univ.filter fun r : BitString len =>
        (BitString.equivFin len r : ℕ) < 2 ^ len - x)
      (t := (Finset.univ : Finset (Fin (2 ^ len - x))))
      (fun r hr => ⟨(BitString.equivFin len r : ℕ), by simpa using hr⟩)
      (fun r hr => Finset.mem_univ _)
      (fun a _ b _ hab =>
        (BitString.equivFin len).injective (Fin.ext (by simpa using congrArg Fin.val hab)))
      (fun i _ => ⟨(BitString.equivFin len).symm ⟨i.val, by omega⟩, by simp, by ext; simp⟩)
    simpa [Finset.card_univ, Fintype.card_fin] using hbij
  have hsum :
      (∑ r : BitString len, (PMF.uniformOfFintype (BitString len) r) *
          (ProbComp.eval (floodRangeDistinguisher q len ((x : ZMod q) + bitsToZMod q r)) true)) =
        ((2 ^ len - x : ℕ) : ℝ≥0∞) * ((2 ^ len : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [floodRangeDistinguisher, ProbComp.eval_pure, PMF.pure_apply,
      PMF.uniformOfFintype_apply, Fintype.card_bool, BitString, Fintype.card_fun,
      Fintype.card_fin]
    refine (Finset.sum_congr rfl fun r _ => (by
      by_cases hr : (BitString.equivFin len r : ℕ) < 2 ^ len - x
      · have h1 : ((x : ZMod q) + bitsToZMod q r).val < 2 ^ len := (hpt r).mpr hr
        simp [hr, h1]
      · have h1 : ¬ ((x : ZMod q) + bitsToZMod q r).val < 2 ^ len := by rwa [hpt r]
        simp [hr, h1] :
      ((2 ^ len : ℕ) : ℝ≥0∞)⁻¹ * _ =
        if (BitString.equivFin len r : ℕ) < 2 ^ len - x then
          ((2 ^ len : ℕ) : ℝ≥0∞)⁻¹ else 0)).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hsum, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast,
    ENNReal.toNNReal_natCast, ← div_eq_mul_inv]
  push_cast
  rfl

/-- When `x ≤ 2 ^ len` and `x + 2 ^ len ≤ q`, `floodRangeDistinguisher q len` achieves advantage
exactly `(x : ℝ≥0) / (2 : ℝ≥0) ^ len`, matching `indistinguishableWithin_edaBitMask_div` tightly. -/
theorem advantage_floodRange_tight {q len x : ℕ}
    (hle : x ≤ 2 ^ len) (hq : x + 2 ^ len ≤ q) (n : ℕ) :
    Game.advantage (edaBitMaskRealGame q len x (floodRangeDistinguisher q len) n)
      (edaBitMaskZeroGame q len (floodRangeDistinguisher q len) n) =
      (x : ℝ≥0) / (2 : ℝ≥0) ^ len := by
  rw [Game.advantage, succProbability_edaBitMaskReal_floodRange hle hq n,
    succProbability_edaBitMaskZero_floodRange (by omega) n]
  apply NNReal.eq
  have h1 : ((2 ^ len - x : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ len ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le (2 ^ len) x
  rw [coe_nndist, NNReal.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h1))]
  rw [NNReal.coe_div, NNReal.coe_natCast, Nat.cast_sub hle]
  push_cast
  have hpos : (2 : ℝ) ^ len ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- No resource predicate `Within` admitting `floodRangeDistinguisher q len` can certify
`Game.IndistinguishableWithin` below `1` when `2 ^ len ≤ x` and `x + 2 ^ len ≤ q`. -/
theorem not_edaBitMask_indistinguishableWithin_noSlack {q len x : ℕ}
    (hle : 2 ^ len ≤ x) (hq : x + 2 ^ len ≤ q) {Resource : Type*}
    {Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hD : Within n r (floodRangeDistinguisher q len)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (edaBitMaskRealGame q len x) (edaBitMaskZeroGame q len)
      Within ε := by
  intro hsec
  have hle' := hsec n r (floodRangeDistinguisher q len) hD
  rw [advantage_floodRange_noSlack hle hq n] at hle'
  exact not_lt_of_ge hle' hε

/-- No resource predicate `Within` admitting `floodRangeDistinguisher q len` can certify
`Game.IndistinguishableWithin` below `(x : ℝ≥0) / 2 ^ len` when `x ≤ 2 ^ len` and
`x + 2 ^ len ≤ q`. -/
theorem not_edaBitMask_indistinguishableWithin_tight {q len x : ℕ}
    (hle : x ≤ 2 ^ len) (hq : x + 2 ^ len ≤ q) {Resource : Type*}
    {Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hD : Within n r (floodRangeDistinguisher q len))
    (hε : ε n r < (x : ℝ≥0) / (2 : ℝ≥0) ^ len) :
    ¬ Game.IndistinguishableWithin (edaBitMaskRealGame q len x) (edaBitMaskZeroGame q len)
      Within ε := by
  intro hsec
  have hle' := hsec n r (floodRangeDistinguisher q len) hD
  rw [advantage_floodRange_tight hle hq n] at hle'
  exact not_lt_of_ge hle' hε

end Cslib.Crypto.Protocols.MPC
