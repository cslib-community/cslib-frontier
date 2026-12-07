/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ

/-!
# Concrete-Security Bounds for SPDZ Standalone `MACCheck` and Multi-Check Soundness

This module lifts the standalone `2 / p` `MACCheck` cheating-equation soundness bounds of
`CslibFrontier.Crypto.Protocols.MPC.SPDZ` into canonical `Game.SuccWithin` statements over
arbitrary adversary classes and resource predicates `Within`, and provides both an independent-key
multi-check union bound and a matching `(2 * p - 1) / p ^ 2` non-vacuity refutation directly on
`macCheckSoundnessAdvGame`.

## Scope and gaps

* **Prime field `ZMod p`:** Statements cover prime fields `ZMod p` rather than general extension
  fields `𝔽_{p^k}` (`#5829`).
* **Standalone cheating-equation game under static shifts (`#5829`, `#5293`):**
  `macCheckSoundnessAdvGame` models the algebraic cheating equation given an independent uniform key
  share `alpha : ZMod p` (representing an honest party's unknown key share, with corrupt key shares
  absorbed into `deltaShift`) and public weights `e : Fin T → ZMod p`, for a prior computation `adv`
  with no polynomial-time or resource-bounded complexity certificate (`#5293`). It does not model
  an execution of `macCheckProtocol`, computational commitment binding, weight coin-flipping / PRG
  expansion, adaptive online tampering, or UC emulation (`#5829`).
* **Independent-key non-adaptive multi-check model:** `spdzMultiCheckGame` samples `k`
  fresh independent uniform MAC keys `alpha` across `k` independent `macCheckSoundnessAdvGame`
  instances executed against a fixed non-adaptive tuple `strats : Fin k → SPDZMacAdv p T` (not
  sequential checks sharing a single global SPDZ MAC key).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.SPDZMacAdv`: bundled randomized prior cheating strategy for
  standalone `macCheckSoundnessAdvGame`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.constSPDZMacAdv`: explicit deterministic witness strategy fixing
  a nonzero opening error `err` and zero residual shift `0`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMultiCheckGame`: independent-key `k`-check game testing
  whether at least one of `k` independent `macCheckSoundnessAdvGame` instances succeeds.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.succProbability_macCheckSoundnessAdvGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMacCheck_succWithin`: concrete `2 / p`
  `Game.SuccWithin` soundness bound for standalone `macCheckSoundnessAdvGame`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_spdzMultiCheckGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMultiCheck_succWithin`: concrete `k κ * (2 / p κ)`
  `Game.SuccWithin` union bound for `k` independent `MACCheck` trials.
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_macCheckSoundnessGame_zeroShift_eq`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.succProbability_macCheckSoundnessAdvGame_const`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.not_spdzMacCheck_succWithin_lt`: exact
  `(2 * p - 1) / p ^ 2` cheating probability for any batch length `T` and nonzero opening error
  `err ≠ 0` under zero residual shift, refuting any `Game.SuccWithin` bound strictly below
  `(2 * p κ₀ - 1) / p κ₀ ^ 2` directly on `macCheckSoundnessAdvGame`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Standalone `MACCheck` concrete `Game.SuccWithin` bounds -/

/-- Bundled prior randomized cheating strategy for `macCheckSoundnessAdvGame p T`. -/
structure SPDZMacAdv (p T : ℕ) where
  /-- State space produced by the prior adversary computation. -/
  State : Type
  /-- Prior adversary computation generating state `s`. -/
  adv : ProbComp State
  /-- Opening error vector selected from `s`. -/
  err : State → Fin T → ZMod p
  /-- Adaptive residual shift as a function of `s` and random linear-combination weights. -/
  deltaShift : State → (Fin T → ZMod p) → ZMod p

/-- Explicit deterministic witness strategy for `macCheckSoundnessAdvGame p T` fixing opening error
`err` and zero residual shift `0`. -/
@[expose] def constSPDZMacAdv {p T : ℕ} (err : Fin T → ZMod p) : SPDZMacAdv p T where
  State := Unit
  adv := pure ()
  err _ := err
  deltaShift _ _ := 0

/-- Real-valued `ℝ≥0` `2 / p` `Game.succProbability` bound for `macCheckSoundnessAdvGame`. -/
theorem succProbability_macCheckSoundnessAdvGame_le {p T : ℕ} [Fact (Nat.Prime p)] {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod p)
    (deltaShift : S → (Fin T → ZMod p) → ZMod p) :
    Game.succProbability (ProbComp.eval (macCheckSoundnessAdvGame p T adv err deltaShift)) ≤
      (2 : ℝ≥0) / p := by
  have hne : (2 : ℝ≥0∞) / (p : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofNat_ne_top
      (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  have hnn := ENNReal.toNNReal_mono hne (eval_macCheckSoundnessAdvGame_le adv err deltaShift)
  simpa only [Game.succProbability, ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat,
    ENNReal.toNNReal_natCast] using hnn

/-- **Concrete `2 / p` `Game.SuccWithin` soundness of standalone `MACCheck`:** for any prime family
`p : ℕ → ℕ`, batch length family `T : ℕ → ℕ`, and arbitrary admissibility predicate `Within`, every
prior cheating strategy achieves cheating probability at most `2 / p κ` in the standalone
`macCheckSoundnessAdvGame` (`#5829`, `#5293`). -/
theorem spdzMacCheck_succWithin {Adversary Resource : Type*} {p T : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))]
    (strategy : Adversary → ∀ κ, SPDZMacAdv (p κ) (T κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (macCheckSoundnessAdvGame (p κ) (T κ)
          (strategy A κ).adv (strategy A κ).err (strategy A κ).deltaShift))
      Within (fun κ _ => (2 : ℝ≥0) / p κ) :=
  fun κ _ A _ =>
    succProbability_macCheckSoundnessAdvGame_le
      (strategy A κ).adv (strategy A κ).err (strategy A κ).deltaShift

/-! ### Independent-key multi-check union bound (`k * (2 / p)`) -/

/-- Independent-key `k`-check `MACCheck` game: samples `k` fresh independent uniform MAC keys
`alpha` across `k` independent `macCheckSoundnessAdvGame` executions of the non-adaptive tuple
`strats`, returning `true` iff at least one succeeds. -/
@[expose] noncomputable def spdzMultiCheckGame (p T : ℕ) [NeZero p] :
    (k : ℕ) → (Fin k → SPDZMacAdv p T) → ProbComp Bool
  | 0, _ => pure false
  | k + 1, strats => do
    let head ← macCheckSoundnessAdvGame p T (strats 0).adv (strats 0).err (strats 0).deltaShift
    let tail ← spdzMultiCheckGame p T k (fun j => strats j.succ)
    return head || tail

private theorem eval_or_bind_le (μ ν : Game) :
    (μ.bind fun h => ν.bind fun t => PMF.pure (h || t)) true ≤ μ true + ν true := by
  rw [PMF.bind_apply, tsum_bool]
  have hF : (ν.bind fun t => PMF.pure (false || t)) true = ν true := by
    simp only [Bool.false_or, PMF.bind_pure]
  have hT : (ν.bind fun t => PMF.pure (true || t)) true = 1 := by
    simp only [Bool.true_or, PMF.bind_const, PMF.pure_apply, ↓reduceIte]
  rw [hF, hT, mul_one, add_comm]
  exact add_le_add le_rfl (mul_le_of_le_one_left' (PMF.coe_le_one μ false))

/-- Pointwise `ENNReal` union bound `(k : ℝ≥0∞) * (2 / p)` for `spdzMultiCheckGame`. -/
theorem eval_spdzMultiCheckGame_le {p T : ℕ} [Fact (Nat.Prime p)] :
    ∀ (k : ℕ) (strats : Fin k → SPDZMacAdv p T),
      (ProbComp.eval (spdzMultiCheckGame p T k strats)) true ≤
        (k : ℝ≥0∞) * (2 / (p : ℝ≥0∞))
  | 0, _ => by simp [spdzMultiCheckGame]
  | k + 1, strats => by
    simp only [spdzMultiCheckGame, ProbComp.eval_bind, ProbComp.eval_pure, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm (k : ℝ≥0∞) 1]
    refine (eval_or_bind_le _ _).trans (add_le_add ?_ (eval_spdzMultiCheckGame_le k _))
    exact eval_macCheckSoundnessAdvGame_le _ _ _

/-- **Concrete `k * (2 / p)` `Game.SuccWithin` multi-check soundness** for `spdzMultiCheckGame`
(for `k κ` independent MAC keys and non-adaptive strategy tuples `strats`; `#5829`, `#5293`). -/
theorem spdzMultiCheck_succWithin {Adversary Resource : Type*} {p T k : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))]
    (strats : Adversary → ∀ κ, Fin (k κ) → SPDZMacAdv (p κ) (T κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ProbComp.eval (spdzMultiCheckGame (p κ) (T κ) (k κ) (strats A κ)))
      Within (fun κ _ => (k κ : ℝ≥0) * ((2 : ℝ≥0) / p κ)) := fun κ _ A _ => by
  have hp0 : (p κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime (p κ)).ne_zero
  have hne : (k κ : ℝ≥0∞) * (2 / (p κ : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.div_ne_top ENNReal.ofNat_ne_top hp0)
  have hnn := ENNReal.toNNReal_mono hne (eval_spdzMultiCheckGame_le (k κ) (strats A κ))
  simpa only [Game.succProbability, ENNReal.toNNReal_mul, ENNReal.toNNReal_div,
    ENNReal.toNNReal_natCast, ENNReal.toNNReal_ofNat] using hnn

/-! ### Non-vacuity lower bound directly on `macCheckSoundnessAdvGame` -/

private theorem tsum_indicator_linearCombZero_eq {p T : ℕ} [Fact (Nat.Prime p)]
    {err : Fin T → ZMod p} (herr : err ≠ 0) :
    (∑' e, ({e | linearCombAddHom err e = 0} : Set (Fin T → ZMod p)).indicator
        (PMF.uniformOfFintype (Fin T → ZMod p)) e) =
      (p : ℝ≥0∞)⁻¹ := by
  have heq :
      (∑' e, ({e | linearCombAddHom err e = 0} : Set (Fin T → ZMod p)).indicator
          (PMF.uniformOfFintype (Fin T → ZMod p)) e) =
        (ProbComp.eval (linearCombZeroGame p T err)) true := by
    simp only [linearCombZeroGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_apply]
    refine tsum_congr fun e => ?_
    by_cases he : linearCombAddHom err e = 0
    · rw [Set.indicator_of_mem he]
      simp only [he, decide_true, PMF.pure_apply, ↓reduceIte, mul_one]
    · rw [Set.indicator_of_notMem he]
      simp only [he, decide_false, Bool.true_eq_false, ↓reduceIte, PMF.pure_apply, mul_zero]
  exact heq.trans (eval_linearCombZeroGame_eq herr)

/-- Exact cheating probability `(2 * p - 1) / p ^ 2` in `macCheckSoundnessGame` for any batch
length `T`, any nonzero opening error vector `err ≠ 0`, and zero residual shift `deltaShift = 0`:
the adversary succeeds iff `linearCombAddHom err e = 0` or `alpha = 0`. -/
theorem eval_macCheckSoundnessGame_zeroShift_eq {p T : ℕ} [Fact (Nat.Prime p)]
    {err : Fin T → ZMod p} (herr : err ≠ 0) :
    (ProbComp.eval (macCheckSoundnessGame p T err (fun _ => 0))) true =
      ((2 * p - 1 : ℕ) : ℝ≥0∞) / ((p * p : ℕ) : ℝ≥0∞) := by
  have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have hp1 : 1 ≤ p := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp0)
  have hp_pos : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  simp only [macCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.bind_comm, PMF.bind_apply]
  let μ := PMF.uniformOfFintype (Fin T → ZMod p)
  let S : Set (Fin T → ZMod p) := {e | linearCombAddHom err e = 0}
  have hrow (e : Fin T → ZMod p) :
      μ e * ((PMF.uniformOfFintype (ZMod p)).bind fun alpha =>
        PMF.pure (decide (alpha * linearCombAddHom err e = 0))) true =
      S.indicator μ e + Sᶜ.indicator μ e * (p : ℝ≥0∞)⁻¹ := by
    by_cases hL : linearCombAddHom err e = 0
    · rw [Set.indicator_of_mem hL, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hL),
        zero_mul, add_zero]
      simp [hL]
    · rw [Set.indicator_of_notMem hL, Set.indicator_of_mem (Set.mem_compl hL), zero_add]
      have hguess := eval_macKey_guess_eq hL (0 : ZMod p)
      rw [PMF.map] at hguess
      exact congrArg (μ e * ·) hguess
  have hS : (∑' e, S.indicator μ e) = (p : ℝ≥0∞)⁻¹ := tsum_indicator_linearCombZero_eq herr
  have hsum_compl : (∑' e, S.indicator μ e) + (∑' e, Sᶜ.indicator μ e) = 1 := by
    rw [← tsum_add]
    refine (tsum_congr fun e => ?_).trans μ.tsum_coe
    by_cases he : e ∈ S <;> simp [he]
  have hp_sum : ((p - 1 : ℕ) : ℝ≥0∞) + 1 = p := by norm_cast; omega
  have h1 : (p : ℝ≥0∞)⁻¹ + ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ = 1 := by
    calc (p : ℝ≥0∞)⁻¹ + ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹
        = (1 + ((p - 1 : ℕ) : ℝ≥0∞)) * (p : ℝ≥0∞)⁻¹ := by ring
      _ = (p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by rw [add_comm, hp_sum]
      _ = 1 := ENNReal.mul_inv_cancel hp_pos hp_top
  have hSc : (∑' e, Sᶜ.indicator μ e) = ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    apply (ENNReal.add_right_inj (ENNReal.inv_ne_top.mpr hp_pos)).mp
    calc (p : ℝ≥0∞)⁻¹ + ∑' e, Sᶜ.indicator μ e
        = (∑' e, S.indicator μ e) + ∑' e, Sᶜ.indicator μ e := by rw [hS]
      _ = 1 := hsum_compl
      _ = (p : ℝ≥0∞)⁻¹ + ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := h1.symm
  have hnat : ((2 * p - 1 : ℕ) : ℝ≥0∞) = (p : ℝ≥0∞) + (p - 1 : ℕ) := by norm_cast; omega
  calc ∑' e, μ e * ((PMF.uniformOfFintype (ZMod p)).bind fun alpha =>
          PMF.pure (decide (alpha * linearCombAddHom err e = 0))) true
      = ∑' e, (S.indicator μ e + Sᶜ.indicator μ e * (p : ℝ≥0∞)⁻¹) := tsum_congr hrow
    _ = (∑' e, S.indicator μ e) + (∑' e, Sᶜ.indicator μ e) * (p : ℝ≥0∞)⁻¹ := by
        rw [tsum_add, ENNReal.tsum_mul_right]
    _ = (p : ℝ≥0∞)⁻¹ + ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹ := by rw [hS, hSc]
    _ = ((p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹) * (p : ℝ≥0∞)⁻¹ +
          ((p - 1 : ℕ) : ℝ≥0∞) * ((p : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hp_pos hp_top, one_mul, mul_assoc]
    _ = ((2 * p - 1 : ℕ) : ℝ≥0∞) / ((p * p : ℕ) : ℝ≥0∞) := by
        rw [mul_assoc (p : ℝ≥0∞), ← add_mul, hnat, Nat.cast_mul, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl hp_pos) (Or.inl hp_top)]

/-- Exact cheating probability `((2 * p - 1 : ℕ) : ℝ≥0) / (p * p)` of `constSPDZMacAdv err` in
`macCheckSoundnessAdvGame` for any prime `p`, batch length `T`, and nonzero opening error
`err ≠ 0`. -/
theorem succProbability_macCheckSoundnessAdvGame_const {p T : ℕ} [Fact (Nat.Prime p)]
    {err : Fin T → ZMod p} (herr : err ≠ 0) :
    Game.succProbability (ProbComp.eval (macCheckSoundnessAdvGame p T
      (constSPDZMacAdv err).adv (constSPDZMacAdv err).err
      (constSPDZMacAdv err).deltaShift)) =
      ((2 * p - 1 : ℕ) : ℝ≥0) / (p * p) := by
  have heval :
      (ProbComp.eval (macCheckSoundnessAdvGame p T (constSPDZMacAdv err).adv
        (constSPDZMacAdv err).err (constSPDZMacAdv err).deltaShift)) true =
      ((2 * p - 1 : ℕ) : ℝ≥0∞) / ((p * p : ℕ) : ℝ≥0∞) := by
    simp only [constSPDZMacAdv, eval_macCheckSoundnessAdvGame_eq_bind, ProbComp.eval_pure,
      PMF.pure_bind, herr, ↓reduceIte]
    exact eval_macCheckSoundnessGame_zeroShift_eq herr
  have hnn := congrArg ENNReal.toNNReal heval
  simpa only [Game.succProbability, ENNReal.toNNReal_div, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_natCast, Nat.cast_mul] using hnn

/-- **Sharpness / non-vacuity refutation directly on `macCheckSoundnessAdvGame`:** for arbitrary
`{Adversary Resource}`, strategy mapping `strategy`, admissibility predicate `Within`, and concrete
error surface `ε`, if `Within κ₀ r₀ A₀` admits `constSPDZMacAdv err₀` with `err₀ ≠ 0` and
`ε κ₀ r₀ < ((2 * p κ₀ - 1 : ℕ) : ℝ≥0) / (p κ₀ * p κ₀)`, no `Game.SuccWithin` bound `ε` holds
on `macCheckSoundnessAdvGame`. -/
theorem not_spdzMacCheck_succWithin_lt {Adversary Resource : Type*} {p T : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))]
    (strategy : Adversary → ∀ κ, SPDZMacAdv (p κ) (T κ))
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (κ₀ : ℕ) (r₀ : Resource) (A₀ : Adversary) (hw : Within κ₀ r₀ A₀)
    {err₀ : Fin (T κ₀) → ZMod (p κ₀)} (herr₀ : err₀ ≠ 0)
    (hstrat : strategy A₀ κ₀ = constSPDZMacAdv err₀)
    (hε : ε κ₀ r₀ < ((2 * p κ₀ - 1 : ℕ) : ℝ≥0) / (p κ₀ * p κ₀)) :
    ¬ Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (macCheckSoundnessAdvGame (p κ) (T κ)
          (strategy A κ).adv (strategy A κ).err (strategy A κ).deltaShift))
      Within ε := by
  intro hsucc
  have hle := hsucc κ₀ r₀ A₀ hw
  dsimp only at hle
  rw [hstrat, succProbability_macCheckSoundnessAdvGame_const herr₀] at hle
  exact not_le_of_gt hε hle

end Cslib.Crypto.Protocols.MPC.SPDZ
