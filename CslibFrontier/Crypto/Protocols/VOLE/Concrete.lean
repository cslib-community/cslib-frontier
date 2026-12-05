/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.VOLE.AdaptiveMulCheck
public import CslibFrontier.Crypto.Protocols.VOLE.BatchMulCheck
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeSoundness
public import CslibFrontier.Crypto.Protocols.VOLE.MulCheck
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Card

/-!
# Concrete-Security Bounds for Field VOLE Multiplication Checks and Adaptive Simulation

This module lifts the exact `PMF` soundness and full-view simulation theorems of
`CslibFrontier.Crypto.Protocols.VOLE.MulCheck`,
`CslibFrontier.Crypto.Protocols.VOLE.BatchMulCheck`,
`CslibFrontier.Crypto.Protocols.VOLE.AdaptiveMulCheck`, and
`CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeSoundness` into canonical `Game.SuccWithin` and
`Game.IndistinguishableWithin` statements over arbitrary adversary classes and resource
predicates `Within`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.VOLEMulAdv`: bundled randomized sender cheating strategy for the
  unbatched VOLE multiplication check.
* `Cslib.Crypto.Protocols.VOLE.voleMulCheckGame`: Boolean soundness game for a single VOLE
  multiplication check.
* `Cslib.Crypto.Protocols.VOLE.VOLEBatchMulAdv`,
  `Cslib.Crypto.Protocols.VOLE.voleBatchMulCheckGame`: bundled adaptive sender strategy and
  soundness game for independent-weight batched multiplication checks.
* `Cslib.Crypto.Protocols.VOLE.voleMultiCheckGame`: sequential `k`-check soundness game testing
  whether at least one of `k` independent `voleMulCheckGame` instances succeeds.
* `Cslib.Crypto.Protocols.VOLE.QSScalarBatchAdv`,
  `Cslib.Crypto.Protocols.VOLE.qsScalarBatchCheckGame`: bundled strategy and soundness game for
  arbitrary-degree scalar-power batched QuickSilver checks.
* `Cslib.Crypto.Protocols.VOLE.voleTwoRootAdv`: explicit non-vacuity witness achieving exact
  success probability `2 / |F|` in `voleMulCheckGame`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.succProbability_voleMulCheckGame_le`,
  `Cslib.Crypto.Protocols.VOLE.voleMulCheck_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.voleMulCheck_indistinguishableWithin`: concrete `2 / |F|` bounds for
  single multiplication checks.
* `Cslib.Crypto.Protocols.VOLE.succProbability_voleBatchMulCheckGame_le_mixture`,
  `Cslib.Crypto.Protocols.VOLE.succProbability_voleBatchMulCheckGame_le`,
  `Cslib.Crypto.Protocols.VOLE.voleBatchMulCheck_succWithin_mixture`,
  `Cslib.Crypto.Protocols.VOLE.voleBatchMulCheck_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.voleBatchMulCheck_indistinguishableWithin`: concrete
  `1 / |F| + (1 - 1 / |F|) * (2 / |F|)` and `3 / |F|` bounds for batched multiplication checks.
* `Cslib.Crypto.Protocols.VOLE.eval_voleMultiCheckGame_le`,
  `Cslib.Crypto.Protocols.VOLE.voleMultiCheck_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.voleMultiCheck_indistinguishableWithin`: concrete
  `k κ * (2 / |F κ|)` union-bound multi-check generalizations.
* `Cslib.Crypto.Protocols.VOLE.maskedMulCheck_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` adaptive receiver simulation in `voleWorld`.
* `Cslib.Crypto.Protocols.VOLE.qsScalarBatchCheck_succWithin`: concrete
  `t / |F| + d_zk / |C_qs|` soundness bound for scalar-power batched QuickSilver checks.
* `Cslib.Crypto.Protocols.VOLE.succProbability_voleMulCheckGame_twoRoot_eq`,
  `Cslib.Crypto.Protocols.VOLE.not_voleMulCheck_succWithin_lt`: non-vacuity lower bound refuting
  every `voleMulCheckGame` bound strictly below `2 / |F|`.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib.Crypto Cslib.Crypto.FAEST Cslib.Interactive Cslib.Interactive.Spec Cslib.Probability
open scoped ENNReal NNReal

private theorem succProbability_le_of_ennreal (g : Game) (c : ℝ≥0)
    (h : g.toOuterMeasure {true} ≤ (c : ℝ≥0∞)) :
    Game.succProbability g ≤ c := by
  rw [PMF.toOuterMeasure_apply_singleton] at h
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top h).trans_eq (ENNReal.toNNReal_coe c)

/-! ### Single multiplication check (`2 / |F|`) -/

/-- Randomized sender strategy fixing values, masks, and affine reply coefficients before seeing
the receiver's secret VOLE key `Δ`. -/
structure VOLEMulAdv (F S : Type) where
  /-- Sender internal state distribution. -/
  sender : PMF S
  /-- Left input wire value chosen by state `s`. -/
  x : S → F
  /-- Right input wire value chosen by state `s`. -/
  y : S → F
  /-- Claimed product wire value chosen by state `s`. -/
  z : S → F
  /-- Mask on the left wire chosen by state `s`. -/
  vX : S → F
  /-- Mask on the right wire chosen by state `s`. -/
  vY : S → F
  /-- Mask on the product wire chosen by state `s`. -/
  vZ : S → F
  /-- Linear coefficient `a` in the multiplication check reply. -/
  a : S → F
  /-- Constant coefficient `b` in the multiplication check reply. -/
  b : S → F

/-- Soundness experiment for a single `VOLEMulAdv` claim: returns `true` iff a false product
`x * y ≠ z` passes the receiver's affine check under an independent uniform key `Δ`. -/
@[expose] noncomputable def voleMulCheckGame {F S : Type} [Field F] [Fintype F] [DecidableEq F]
    (c : VOLEMulAdv F S) : Game := do
  let s ← c.sender
  let delta ← PMF.uniformOfFintype F
  return decide (c.x s * c.y s ≠ c.z s ∧
    (c.x s * delta + c.vX s) * (c.y s * delta + c.vY s) -
      (c.z s * delta + c.vZ s) * delta = c.a s * delta + c.b s)

/-- Exact `2 / |F|` success-probability bound on `voleMulCheckGame`. -/
theorem succProbability_voleMulCheckGame_le {F S : Type} [Field F] [Fintype F] [DecidableEq F]
    (c : VOLEMulAdv F S) :
    Game.succProbability (voleMulCheckGame c) ≤ 2 / (Fintype.card F : ℝ≥0) := by
  have h := toOuterMeasure_voleMulCheck_bind_le c.sender c.x c.y c.z c.vX c.vY c.vZ c.a c.b
  refine succProbability_le_of_ennreal _ _ ?_
  have hmap : voleMulCheckGame c =
      (do let s ← c.sender; let delta ← PMF.uniformOfFintype F; return (s, delta)).map
        fun r : S × F => decide (c.x r.1 * c.y r.1 ≠ c.z r.1 ∧
          (c.x r.1 * r.2 + c.vX r.1) * (c.y r.1 * r.2 + c.vY r.1) -
            (c.z r.1 * r.2 + c.vZ r.1) * r.2 = c.a r.1 * r.2 + c.b r.1) := by
    simp only [voleMulCheckGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [hmap, PMF.toOuterMeasure_map_apply]
  have hcoe : (2 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) =
      (((2 : ℝ≥0) / (Fintype.card F : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_ofNat,
      ENNReal.coe_natCast]
  rw [← hcoe]
  exact (MeasureTheory.measure_mono fun sd hsd => of_decide_eq_true hsd).trans h

/-- **Concrete `2 / |F|` `Game.SuccWithin` soundness of `voleMulCheckGame`:** for arbitrary field
family `F : ℕ → Type`, state type family `S : ℕ → Type`, adversary strategy schedule, and
admissibility predicate `Within`. -/
theorem voleMulCheck_succWithin {Adversary Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {S : ℕ → Type} (strategy : Adversary → ∀ κ, VOLEMulAdv (F κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => voleMulCheckGame (strategy A κ))
      Within (fun κ _ => 2 / (Fintype.card (F κ) : ℝ≥0)) :=
  fun κ _ A _ => succProbability_voleMulCheckGame_le (strategy A κ)

/-- **Concrete `2 / |F|` `Game.IndistinguishableWithin` soundness of `voleMulCheckGame`** against
certain failure `PMF.pure false`. -/
theorem voleMulCheck_indistinguishableWithin {Adversary Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {S : ℕ → Type} (strategy : Adversary → ∀ κ, VOLEMulAdv (F κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin
      (fun A κ => voleMulCheckGame (strategy A κ))
      (fun _ _ => PMF.pure false)
      Within (fun κ _ => 2 / (Fintype.card (F κ) : ℝ≥0)) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (voleMulCheck_succWithin strategy Within)

/-! ### Independent-weight batch multiplication check (`1/|F| + (1 - 1/|F|)*(2/|F|) ≤ 3/|F|`) -/

/-- Adaptive randomized sender strategy fixing wire values and masks before the receiver's public
weight vector `r : ι → F`, then producing a randomized affine reply `(a, b)` depending on `(s, r)`
before seeing `Δ`. -/
structure VOLEBatchMulAdv (F ι S : Type) where
  /-- Sender internal state distribution. -/
  sender : PMF S
  /-- Left input wire vector chosen by state `s`. -/
  x : S → ι → F
  /-- Right input wire vector chosen by state `s`. -/
  y : S → ι → F
  /-- Claimed product vector chosen by state `s`. -/
  z : S → ι → F
  /-- Left wire masks chosen by state `s`. -/
  vX : S → ι → F
  /-- Right wire masks chosen by state `s`. -/
  vY : S → ι → F
  /-- Product wire masks chosen by state `s`. -/
  vZ : S → ι → F
  /-- Adaptive randomized affine reply given sender state and public weights. -/
  reply : S → (ι → F) → PMF (F × F)

/-- Soundness experiment for an adaptive batched VOLE multiplication check. -/
@[expose] noncomputable def voleBatchMulCheckGame {F ι S : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (c : VOLEBatchMulAdv F ι S) : Game := do
  let s ← c.sender
  let r ← PMF.uniformOfFintype (ι → F)
  let ab ← c.reply s r
  let delta ← PMF.uniformOfFintype F
  return decide ((∃ i, c.x s i * c.y s i ≠ c.z s i) ∧
    ∑ i, r i * ((c.x s i * delta + c.vX s i) * (c.y s i * delta + c.vY s i) -
      (c.z s i * delta + c.vZ s i) * delta) = ab.1 * delta + ab.2)

/-- Exact mixture bound `(Fintype.card F : ℝ≥0)⁻¹ + (1 - (Fintype.card F : ℝ≥0)⁻¹) * (2 / card F)`
for `voleBatchMulCheckGame`. -/
theorem succProbability_voleBatchMulCheckGame_le_mixture {F ι S : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (c : VOLEBatchMulAdv F ι S) :
    Game.succProbability (voleBatchMulCheckGame c) ≤
      (Fintype.card F : ℝ≥0)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0)⁻¹) * (2 / (Fintype.card F : ℝ≥0)) := by
  have h := toOuterMeasure_voleMulCheck_batch_bind_le
    c.sender c.x c.y c.z c.vX c.vY c.vZ c.reply
  refine succProbability_le_of_ennreal _ _ ?_
  have hcoe : (Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (2 / (Fintype.card F : ℝ≥0∞)) =
      (((Fintype.card F : ℝ≥0)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0)⁻¹) * (2 / (Fintype.card F : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_sub, ENNReal.coe_one,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_ofNat, ENNReal.coe_natCast]
  simpa only [voleBatchMulCheckGame, ← hcoe] using h

/-- Simpler `3 / |F|` soundness bound for `voleBatchMulCheckGame`. -/
theorem succProbability_voleBatchMulCheckGame_le {F ι S : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (c : VOLEBatchMulAdv F ι S) :
    Game.succProbability (voleBatchMulCheckGame c) ≤ 3 / (Fintype.card F : ℝ≥0) := by
  refine succProbability_le_of_ennreal _ _ ?_
  have h := toOuterMeasure_voleMulCheck_batch_bind_le_three_div
    c.sender c.x c.y c.z c.vX c.vY c.vZ c.reply
  have hcoe : (3 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) =
      (((3 : ℝ≥0) / (Fintype.card F : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_ofNat,
      ENNReal.coe_natCast]
  simpa only [voleBatchMulCheckGame, ← hcoe] using h

/-- **Concrete mixture `Game.SuccWithin` bound for batched multiplication checks.** -/
theorem voleBatchMulCheck_succWithin_mixture {Adversary Resource : Type*}
    {F ι S : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    [∀ κ, Fintype (ι κ)] [∀ κ, DecidableEq (ι κ)]
    (strategy : Adversary → ∀ κ, VOLEBatchMulAdv (F κ) (ι κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => voleBatchMulCheckGame (strategy A κ)) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹ +
        (1 - (Fintype.card (F κ) : ℝ≥0)⁻¹) * (2 / (Fintype.card (F κ) : ℝ≥0))) :=
  fun κ _ A _ => succProbability_voleBatchMulCheckGame_le_mixture (strategy A κ)

/-- **Concrete `3 / |F|` `Game.SuccWithin` bound for batched multiplication checks.** -/
theorem voleBatchMulCheck_succWithin {Adversary Resource : Type*}
    {F ι S : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    [∀ κ, Fintype (ι κ)] [∀ κ, DecidableEq (ι κ)]
    (strategy : Adversary → ∀ κ, VOLEBatchMulAdv (F κ) (ι κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => voleBatchMulCheckGame (strategy A κ)) Within
      (fun κ _ => 3 / (Fintype.card (F κ) : ℝ≥0)) :=
  fun κ _ A _ => succProbability_voleBatchMulCheckGame_le (strategy A κ)

/-- **Concrete `3 / |F|` `Game.IndistinguishableWithin` bound for batched multiplication
checks.** -/
theorem voleBatchMulCheck_indistinguishableWithin {Adversary Resource : Type*}
    {F ι S : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    [∀ κ, Fintype (ι κ)] [∀ κ, DecidableEq (ι κ)]
    (strategy : Adversary → ∀ κ, VOLEBatchMulAdv (F κ) (ι κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin
      (fun A κ => voleBatchMulCheckGame (strategy A κ))
      (fun _ _ => PMF.pure false) Within
      (fun κ _ => 3 / (Fintype.card (F κ) : ℝ≥0)) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (voleBatchMulCheck_succWithin strategy Within)

/-! ### Sequential multi-check union bounds (`k * (2 / |F|)`) -/

/-- Sequential `k`-check soundness game returning `true` iff at least one of `k` independent
`voleMulCheckGame` instances succeeds. -/
@[expose] noncomputable def voleMultiCheckGame {F S : Type} [Field F] [Fintype F] [DecidableEq F] :
    (k : ℕ) → (Fin k → VOLEMulAdv F S) → Game
  | 0, _ => PMF.pure false
  | k + 1, cs => do
    let b₁ ← voleMulCheckGame (cs 0)
    let b₂ ← voleMultiCheckGame k (fun i => cs i.succ)
    return b₁ || b₂

private theorem eval_or_bind_le (g₁ g₂ : Game) :
    Game.succProbability (do let b₁ ← g₁; let b₂ ← g₂; return b₁ || b₂) ≤
      Game.succProbability g₁ + Game.succProbability g₂ := by
  have hg2 : g₂ false + g₂ true = 1 := by rw [← tsum_bool, g₂.tsum_coe]
  have h1 : (do let b₁ ← g₁; let b₂ ← g₂; return b₁ || b₂) true =
      g₁ true + g₁ false * g₂ true := by
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply, tsum_bool,
      PMF.pure_apply, Bool.false_or, Bool.true_or, Bool.true_eq_false, ↓reduceIte, mul_one,
      mul_zero, zero_add]
    rw [hg2, mul_one, add_comm]
  have h2 : g₁ true + g₁ false * g₂ true ≤ g₁ true + g₂ true :=
    add_le_add le_rfl (mul_le_of_le_one_left bot_le (PMF.coe_le_one g₁ false))
  have hle : (do let b₁ ← g₁; let b₂ ← g₂; return b₁ || b₂) true ≤
      ((Game.succProbability g₁ + Game.succProbability g₂ : ℝ≥0) : ℝ≥0∞) := by
    rw [h1]
    refine h2.trans_eq ?_
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (g₁.apply_ne_top true),
      ENNReal.coe_toNNReal (g₂.apply_ne_top true)]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)

/-- Sequential union bound across `k` independent `voleMulCheckGame` runs (`k * (2 / |F|)`). -/
theorem eval_voleMultiCheckGame_le {F S : Type} [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) (cs : Fin k → VOLEMulAdv F S) :
    Game.succProbability (voleMultiCheckGame k cs) ≤
      (k : ℝ≥0) * (2 / (Fintype.card F : ℝ≥0)) := by
  induction k with
  | zero => simp [voleMultiCheckGame, Game.succProbability]
  | succ k ih =>
    unfold voleMultiCheckGame
    refine (eval_or_bind_le _ _).trans ?_
    have h1 := succProbability_voleMulCheckGame_le (cs 0)
    have h2 := ih (fun i => cs i.succ)
    calc Game.succProbability (voleMulCheckGame (cs 0)) +
          Game.succProbability (voleMultiCheckGame k fun i => cs i.succ)
        ≤ 2 / (Fintype.card F : ℝ≥0) + (k : ℝ≥0) * (2 / (Fintype.card F : ℝ≥0)) :=
          add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ≥0) * (2 / (Fintype.card F : ℝ≥0)) := by
          push_cast; ring

/-- **Concrete `k κ * (2 / |F κ|)` `Game.SuccWithin` bound for `k` sequential checks.** -/
theorem voleMultiCheck_succWithin {Adversary Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {S : ℕ → Type} (k : ℕ → ℕ)
    (strats : Adversary → ∀ κ, Fin (k κ) → VOLEMulAdv (F κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => voleMultiCheckGame (k κ) (strats A κ))
      Within (fun κ _ => (k κ : ℝ≥0) * (2 / (Fintype.card (F κ) : ℝ≥0))) :=
  fun κ _ A _ => eval_voleMultiCheckGame_le (k κ) (strats A κ)

/-- **Concrete `k κ * (2 / |F κ|)` `Game.IndistinguishableWithin` bound for `k` sequential
checks.** -/
theorem voleMultiCheck_indistinguishableWithin {Adversary Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {S : ℕ → Type} (k : ℕ → ℕ)
    (strats : Adversary → ∀ κ, Fin (k κ) → VOLEMulAdv (F κ) (S κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin
      (fun A κ => voleMultiCheckGame (k κ) (strats A κ))
      (fun _ _ => PMF.pure false)
      Within (fun κ _ => (k κ : ℝ≥0) * (2 / (Fintype.card (F κ) : ℝ≥0))) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (voleMultiCheck_succWithin k strats Within)

/-! ### Adaptive masked multiplication view privacy & QuickSilver scalar-power batch soundness -/

/-- **Concrete `0`-error `Game.IndistinguishableWithin` adaptive receiver simulation** for
`maskedMulCheckReceiverView` in `voleWorld` against arbitrary distinguishers `Within`. -/
theorem maskedMulCheck_indistinguishableWithin {Resource : Type*} {Aux View : Type}
    {F ι : ℕ → Type} [∀ κ, CommRing (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    [∀ κ, Fintype (ι κ)] [∀ κ, DecidableEq (ι κ)]
    {n : ℕ → ℕ}
    (left right output : ∀ κ, ι κ → Fin (n κ))
    (V : ∀ κ, Aux → ProbOracleComp (voleReceiverSpec (F κ) (n κ + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec (F κ) (n κ + 1)))
        (maskedMulCheckSpec (F κ) (ι κ) (n κ)) View))
    (w : ∀ κ, Fin (n κ) → F κ) (z : Aux)
    (hw : ∀ κ i, w κ (left κ i) * w κ (right κ i) = w κ (output κ i))
    (Within : ℕ → Resource →
      (∀ κ, (F κ × (Fin (n κ + 1) → F κ)) ×
        Transcript (maskedMulCheckSpec (F κ) (ι κ) (n κ)) × View → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (maskedMulCheckReceiverView (left κ) (right κ) (output κ) (V κ) (w κ) z).bind
        fun v => ProbComp.eval (D κ v))
      (fun D κ => ProbComp.eval (maskedMulCheckReceiverSimulate (left κ) (right κ) (output κ)
        (V κ) z >>= D κ))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [maskedMulCheckReceiverView_eq_simulate (left κ) (right κ) (output κ) (V κ) (w κ) z (hw κ),
      ← ProbComp.eval_bind]
    exact (Game.advantage_self _).le

/-- Bundled prover commitment `(stmt, rows, dCorr, preMsg)` for `qsScalarBatchCheckRel`. -/
structure QSScalarBatchAdv (F Stmt : Type) (d rowLen d_zk t : ℕ) where
  /-- Public statement claimed by the prover. -/
  stmt : Stmt
  /-- Prover's expanded commitment matrix rows before challenge selection. -/
  rows : Fin (2 ^ d) → BitString rowLen
  /-- Prover's witness correction vector. -/
  dCorr : BitString rowLen
  /-- Prover's pre-challenge lower-degree coefficient matrix. -/
  preMsg : Fin t → Fin d_zk → F

/-- Soundness experiment for `qsScalarBatchCheckRel` against a `QSScalarBatchAdv` commitment
over a uniform challenge pair `(c, χ) : C_qs × F`. -/
@[expose] noncomputable def qsScalarBatchCheckGame {F C_qs Stmt : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype C_qs] [Nonempty C_qs]
    {d rowLen n wBits t : ℕ} (d_zk : ℕ)
    (idxOfC : C_qs → Fin (2 ^ d)) (beta : Fin d → F) (betaW : Fin wBits → F)
    (wirePos : Fin n → Fin wBits → Fin rowLen)
    (constraints : Stmt → Fin t → MvPolynomial (Fin n) F)
    (adv : QSScalarBatchAdv F Stmt d rowLen d_zk t) : Game :=
  (PMF.uniformOfFintype (C_qs × F)).map fun delta =>
    qsScalarBatchCheckRel d_zk idxOfC beta betaW wirePos constraints adv.stmt
      (convertExpandedRows d (verifierRows adv.rows (idxOfC delta.1))).columns
      adv.dCorr adv.preMsg delta

/-- **Concrete `t / |F| + d_zk / |C_qs|` `Game.SuccWithin` bound** for single-round scalar-power
batched QuickSilver checks (`HigherDegreeSoundness`). -/
theorem qsScalarBatchCheck_succWithin {Adversary Resource : Type*} {Stmt Wit : Type}
    {F C_qs : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    [∀ κ, CharP (F κ) 2] [∀ κ, Fintype (C_qs κ)] [∀ κ, Nonempty (C_qs κ)]
    {d rowLen n wBits t : ℕ → ℕ} (d_zk : ℕ → ℕ)
    (decWit : ∀ κ, BitString (rowLen κ) → Wit) (Rel : Stmt → Wit → Bool)
    (idxOfC : ∀ κ, C_qs κ → Fin (2 ^ d κ)) (beta : ∀ κ, Fin (d κ) → F κ)
    (hinj : ∀ κ, Function.Injective (fun c : C_qs κ => faestChallengeF (beta κ) (idxOfC κ c)))
    (betaW : ∀ κ, Fin (wBits κ) → F κ)
    (wirePos : ∀ κ, Fin (n κ) → Fin (wBits κ) → Fin (rowLen κ))
    (constraints : ∀ κ, Stmt → Fin (t κ) → MvPolynomial (Fin (n κ)) (F κ))
    (hdeg : ∀ κ stmt j, (constraints κ stmt j).totalDegree ≤ d_zk κ)
    (hEncode : ∀ κ stmt raw, Rel stmt (decWit κ raw) = false →
      ∃ j : Fin (t κ),
        MvPolynomial.eval (liftBitBlocks (betaW κ) (wirePos κ) raw) (constraints κ stmt j) ≠ 0)
    (strategy : Adversary → ∀ κ, QSScalarBatchAdv (F κ) Stmt (d κ) (rowLen κ) (d_zk κ) (t κ))
    (hfalse : ∀ A κ,
      Rel (strategy A κ).stmt
        (decWit κ ((strategy A κ).dCorr + (convertExpandedRows (d κ) (strategy A κ).rows).u)) =
        false)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => qsScalarBatchCheckGame (d_zk κ) (idxOfC κ) (beta κ) (betaW κ)
        (wirePos κ) (constraints κ) (strategy A κ))
      Within
      (fun κ _ => (t κ : ℝ≥0) / (Fintype.card (F κ) : ℝ≥0) +
        (d_zk κ : ℝ≥0) / (Fintype.card (C_qs κ) : ℝ≥0)) := by
  intro κ _ A _
  have hsound := qsScalarBatchCheckRel_voleithSoundnessError (d_zk κ) (decWit κ) Rel
    (idxOfC κ) (beta κ) (hinj κ) (betaW κ) (wirePos κ) (constraints κ) (hdeg κ) (hEncode κ)
    (strategy A κ).stmt (strategy A κ).rows (strategy A κ).dCorr (strategy A κ).preMsg
    (hfalse A κ)
  refine succProbability_le_of_ennreal _ _ ?_
  unfold qsScalarBatchCheckGame
  rw [PMF.toOuterMeasure_map_apply]
  have hcast :
      (((t κ : ℝ≥0) / (Fintype.card (F κ) : ℝ≥0) +
        (d_zk κ : ℝ≥0) / (Fintype.card (C_qs κ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
      ((t κ : ℝ≥0∞) / (Fintype.card (F κ) : ℝ≥0∞) +
        (d_zk κ : ℝ≥0∞) / (Fintype.card (C_qs κ) : ℝ≥0∞)) := by
    rw [ENNReal.coe_add, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
      ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_natCast]
  simpa only [hcast, Set.preimage, Set.mem_singleton_iff] using hsound

/-! ### Non-vacuity: `2 / |F|` tightness and strict lower-bound refutation -/

/-- Explicit cheating strategy claiming `1 * 1 = 0` with zero masks and reply `(1, 0)`: accepts
iff `Δ ^ 2 = Δ`, i.e. at `Δ ∈ {0, 1}`, achieving exact probability `2 / |F|` over any finite
field `F`. -/
@[expose] noncomputable def voleTwoRootAdv (F : Type) [Field F] : VOLEMulAdv F Unit where
  sender := PMF.pure ()
  x _ := 1
  y _ := 1
  z _ := 0
  vX _ := 0
  vY _ := 0
  vZ _ := 0
  a _ := 1
  b _ := 0

/-- Exact acceptance probability of `voleTwoRootAdv F`: `Game.succProbability` equals
`2 / |F|` over any finite field `F` (establishing tightness of `succProbability_voleMulCheckGame_le`
and non-vacuity of `voleMulCheck_succWithin`). -/
theorem succProbability_voleMulCheckGame_twoRoot_eq (F : Type) [Field F] [Fintype F]
    [DecidableEq F] :
    Game.succProbability (voleMulCheckGame (voleTwoRootAdv F)) =
      2 / (Fintype.card F : ℝ≥0) := by
  have hev : (voleMulCheckGame (voleTwoRootAdv F)) =
      (PMF.uniformOfFintype F).map (fun delta : F => decide (delta = 0 ∨ delta = 1)) := by
    simp only [voleMulCheckGame, voleTwoRootAdv, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, one_ne_zero, ne_eq, not_false_eq_true, one_mul, add_zero, zero_mul, sub_zero,
      true_and, PMF.map]
    congr 1 with delta
    congr 2
    rw [decide_eq_decide]
    constructor
    · intro h
      have hfac : delta * (delta - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · rintro (rfl | rfl) <;> simp
  have houter : (voleMulCheckGame (voleTwoRootAdv F)).toOuterMeasure {true} =
      (2 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    classical
    rw [hev, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype]
    have hset : (Finset.univ.filter fun delta : F =>
        delta ∈ (fun d : F => decide (d = 0 ∨ d = 1)) ⁻¹' {true}) = {0, 1} := by
      ext delta; simp
    rw [hset, Finset.card_pair zero_ne_one, Nat.cast_ofNat, div_eq_mul_inv]
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  have hnn : Game.succProbability (voleMulCheckGame (voleTwoRootAdv F)) =
      ((2 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)).toNNReal := by
    simpa [Game.succProbability] using congrArg ENNReal.toNNReal houter
  rw [hnn, ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat, ENNReal.toNNReal_natCast]

/-- **Non-vacuity refutation:** over any finite field `F`, no `Game.SuccWithin` bound strictly
below `2 / |F|` (in particular `1 / |F|` or `0`) can hold for `voleMulCheckGame`, even when
restricted to `voleTwoRootAdv F`. -/
theorem not_voleMulCheck_succWithin_lt (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : ℝ≥0} (hε : ε < 2 / (Fintype.card F : ℝ≥0)) :
    ¬ Game.SuccWithin
      (fun (_ : Unit) (_ : ℕ) => voleMulCheckGame (voleTwoRootAdv F))
      (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  intro h
  have hle := h 0 () () trivial
  rw [succProbability_voleMulCheckGame_twoRoot_eq F] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.VOLE
