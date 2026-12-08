/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.InputConsistency
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Security for Arithmetic-MPC Input Consistency

Resource-indexed `Game.IndistinguishableWithin`, `Game.SuccWithin`, and sharp counterexample
separations for `CslibFrontier/Crypto/Protocols/MPC/InputConsistency.lean`:

* **Unauthenticated bit-check vulnerability (`naiveBitCheckIdealLR_indistinguishableWithin`,
  `advantage_naiveBitCheckRealConcreteGame_shiftOne`, `naiveBitCheckIdealGuess_succWithin`,
  `succProbability_naiveBitCheckRealGuess_shiftOne`):** In the ideal bit-check world,
  every distinguisher has `0` advantage and every predictor succeeds with probability at most
  `1 / 2`. Under an active `δ = 1` additive share shift in `ZMod (q n)` (`2 < q n`),
  `shiftOneConcreteDistinguisher` achieves advantage `1` and `naiveBitCheckRealGuessConcreteGame`
  achieves recovery probability `1`.
* **Random linear-combination vector authentication (`vecLinearCombCheckAdvGame`,
  `vecLinearCombCheck_succWithin`, `succProbability_vecLinearCombCheckAdvGame_const`):** Any
  adversary producing a nonzero tampering vector `δ ≠ 0` passes `vecLinearCombCheckGame` with
  probability at most `(q n : ℝ≥0)⁻¹` over arbitrary `{Within}`. Constant tampering
  `vecLinearCombConstCheatAdv` attains `(q n : ℝ≥0)⁻¹` exactly when `0 < k n`.
* **Batched SPDZ scalar-MAC check (`vecBatchMacCheckAdvGame`, `vecBatchMacCheck_succWithin`,
  `succProbability_vecBatchMacCheckAdvGame_const`):** Any adversary choosing `δ_x ≠ 0` passes
  `vecBatchMacCheckAdvGame` with probability at most `(2 : ℝ≥0) / q n` over arbitrary `{Within}`.
  Coordinate-zero tampering `vecBatchConstCheatAdv` passes `vecBatchMacCheckAdvGame` whenever
  `α = 0` or `r 0 = 0`, attaining exact probability `((2 * q n - 1 : ℕ) : ℝ≥0) / (q n) ^ 2`
  (which exceeds `(q n : ℝ≥0)⁻¹` when `1 < q n`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.InputConsistency.naiveBitCheckIdealConcreteGame`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.naiveBitCheckRealConcreteGame`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.shiftOneConcreteDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.naiveBitCheckIdealGuessConcreteGame`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.naiveBitCheckRealGuessConcreteGame`: concrete real
  and ideal bit-check distinguishing/guessing games and the `δ = 1` shift adversary.
* `Cslib.Crypto.Protocols.MPC.InputConsistency.vecLinearCombCheckAdvGame`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.vecLinearCombConstCheatAdv`: vector
  linear-combination MAC tampering game and constant adversary.
* `Cslib.Crypto.Protocols.MPC.InputConsistency.vecBatchMacCheckAdvGame`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.vecBatchConstCheatAdv`: batched SPDZ scalar-MAC
  tampering game and coordinate-zero constant adversary.

## Main results

* `Cslib.Crypto.Protocols.MPC.InputConsistency.naiveBitCheckIdealLR_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.advantage_naiveBitCheckRealConcreteGame_shiftOne`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.naiveBitCheckIdealGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.succProbability_naiveBitCheckRealGuess_shiftOne`:
  exact `0`-error ideal bit-check privacy and `1`-advantage / `1`-recovery active shift attacks.
* `Cslib.Crypto.Protocols.MPC.InputConsistency.vecLinearCombCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.succProbability_vecLinearCombCheckAdvGame_const`:
  `(q n)⁻¹` linear-combination MAC soundness and sharpness.
* `Cslib.Crypto.Protocols.MPC.InputConsistency.vecBatchMacCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.InputConsistency.succProbability_vecBatchMacCheckAdvGame_const`:
  `(2 / q n)` batched SPDZ scalar-MAC soundness and exact `((2 * q n - 1) / (q n) ^ 2)`
  coordinate-zero sharpness on `vecBatchMacCheckAdvGame`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.InputConsistency

open Cslib.Probability Cslib.Crypto Cslib.ProbComp
open scoped ENNReal NNReal

/-! ### 1. Unauthenticated bit-check: ideal security vs. active `δ = 1` shift attack -/

/-- Concrete ideal left-right bit-check game for bit `b : Bool`. -/
noncomputable def naiveBitCheckIdealConcreteGame (q : ℕ → ℕ) (b : Bool)
    (D : ∀ n, ZMod (q n) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (naiveBitCheckIdealLRGame (q n) (D n) b)

/-- Concrete real left-right bit-check game with corrupt additive shift `δ = 1`. -/
noncomputable def naiveBitCheckRealConcreteGame (q : ℕ → ℕ) [∀ n, NeZero (q n)] (b : Bool)
    (D : ∀ n, ZMod (q n) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (naiveBitCheckRealLRGame (q n) 1 (D n) b)

/-- Concrete `0`-error ideal left-right indistinguishability over arbitrary `{Within}`. -/
theorem naiveBitCheckIdealLR_indistinguishableWithin {Resource : Type*}
    (q : ℕ → ℕ) (Within : ℕ → Resource → (∀ n, ZMod (q n) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (naiveBitCheckIdealConcreteGame q false)
      (naiveBitCheckIdealConcreteGame q true) Within (fun _ _ => 0) := by
  intro n _ D _
  exact (advantage_naiveBitCheckIdealLRGame (q n) (D n)).le

/-- Deterministic shift-one bit distinguisher `fun _ z => pure (shiftOneDistinguisher z)`. -/
@[expose] def shiftOneConcreteDistinguisher (q : ℕ → ℕ) : ∀ n, ZMod (q n) → ProbComp Bool :=
  fun _ z => pure (shiftOneDistinguisher z)

/-- When `2 < q n` is prime, `shiftOneConcreteDistinguisher` achieves advantage `1` on
`naiveBitCheckRealConcreteGame`. -/
theorem advantage_naiveBitCheckRealConcreteGame_shiftOne {q : ℕ → ℕ}
    [∀ n, Fact (Nat.Prime (q n))] {n : ℕ} (hq : 2 < q n) :
    Game.advantage (naiveBitCheckRealConcreteGame q false (shiftOneConcreteDistinguisher q) n)
      (naiveBitCheckRealConcreteGame q true (shiftOneConcreteDistinguisher q) n) = 1 :=
  advantage_naiveBitCheckRealLRGame_shiftOne (q := q n) hq

/-- Concrete ideal hidden-bit recovery game. -/
noncomputable def naiveBitCheckIdealGuessConcreteGame (q : ℕ → ℕ)
    (A : ∀ n, ZMod (q n) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (naiveBitCheckIdealGuessGame (q n) (A n))

/-- Every ideal observer recovers the uniform hidden bit with probability at most `1 / 2` over
arbitrary `{Within}`. -/
theorem naiveBitCheckIdealGuess_succWithin {Resource : Type*}
    (q : ℕ → ℕ) (Within : ℕ → Resource → (∀ n, ZMod (q n) → ProbComp Bool) → Prop) :
    Game.SuccWithin (naiveBitCheckIdealGuessConcreteGame q) Within (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro n _ A _
  apply le_of_eq
  apply NNReal.eq
  rw [Game.coe_succProbability, naiveBitCheckIdealGuessConcreteGame,
    probability_naiveBitCheckIdealGuessGame (q n) (A n)]
  norm_num

/-- Concrete real hidden-bit recovery game: samples a uniform secret bit `b ← $ᵗ Bool`, runs
`naiveBitCheckRealExp (q n) 1 b`, and checks whether `A n z = b`. -/
noncomputable def naiveBitCheckRealGuessConcreteGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (A : ∀ n, ZMod (q n) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let b ← $ᵗ Bool
    let z ← naiveBitCheckRealExp (q n) 1 b
    let b' ← A n z
    return decide (b' = b)

/-- Under the `δ = 1` shift attack when `2 < q n` is prime, `shiftOneConcreteDistinguisher`
recovers the hidden bit in `naiveBitCheckRealGuessConcreteGame` with probability `1`. -/
theorem succProbability_naiveBitCheckRealGuess_shiftOne {q : ℕ → ℕ}
    [∀ n, Fact (Nat.Prime (q n))] {n : ℕ} (hq : 2 < q n) :
    Game.succProbability
        (naiveBitCheckRealGuessConcreteGame q (shiftOneConcreteDistinguisher q) n) = 1 := by
  have heq : naiveBitCheckRealGuessConcreteGame q (shiftOneConcreteDistinguisher q) n =
      ProbComp.eval (naiveBitCheckRealGuessGame (q n)) := by
    simp only [naiveBitCheckRealGuessConcreteGame, shiftOneConcreteDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
      ← eval_naiveBitCheckRealGuessGame]
  apply NNReal.eq
  rw [Game.coe_succProbability, heq]
  exact probability_naiveBitCheckRealGuessGame hq

/-! ### 2. Random linear-combination vector authentication (`Game.SuccWithin` and sharpness) -/

/-- Concrete tampering game for `vecLinearCombCheckGame`: adversary `A n` produces `(δ, δ_t)`,
and succeeds iff `δ ≠ 0` and the linear-combination MAC check passes. -/
noncomputable def vecLinearCombCheckAdvGame (q k : ℕ → ℕ) [∀ n, NeZero (q n)]
    (x : ∀ n, Fin (k n) → ZMod (q n))
    (A : ∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × ZMod (q n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let pair ← A n
    if pair.1 = 0 then return false
    else vecLinearCombCheckGame (q n) (k n) (x n) pair.1 pair.2

/-- Exact `(q n : ℝ≥0)⁻¹` soundness bound for `vecLinearCombCheckAdvGame` over arbitrary `{Within}`.
-/
theorem vecLinearCombCheck_succWithin {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (x : ∀ n, Fin (k n) → ZMod (q n))
    (Within : ℕ → Resource →
      (∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × ZMod (q n))) → Prop) :
    Game.SuccWithin (vecLinearCombCheckAdvGame q k x) Within (fun n _ => (q n : ℝ≥0)⁻¹) := by
  intro n _ A _
  have hle : (vecLinearCombCheckAdvGame q k x A n) true ≤ (q n : ℝ≥0∞)⁻¹ := by
    simp only [vecLinearCombCheckAdvGame, ProbComp.eval_bind]
    apply Cslib.Probability.PMF.bind_apply_le_on_support
    intro pair _
    by_cases h0 : pair.1 = 0
    · simp only [h0, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, zero_le]
    · simp only [h0, ↓reduceIte]
      exact (eval_vecLinearCombCheckGame_eq (x n) h0 pair.2).le
  have htop : (q n : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime (q n)).ne_zero)
  simpa only [Game.succProbability, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using
    ENNReal.toNNReal_mono htop hle

/-- Constant vector-tampering adversary setting `δ j = 1` at `j.val = 0` (`δ_t = 0`). -/
@[expose] def vecLinearCombConstCheatAdv (q k : ℕ → ℕ) :
    ∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × ZMod (q n)) :=
  fun _ => pure (fun j => if j.val = 0 then 1 else 0, 0)

/-- When `0 < k n` and `q n` is prime, `vecLinearCombConstCheatAdv` passes with exact probability
`(q n : ℝ≥0)⁻¹`. -/
theorem succProbability_vecLinearCombCheckAdvGame_const (q k : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (x : ∀ n, Fin (k n) → ZMod (q n))
    {n : ℕ} (hk : 0 < k n) :
    Game.succProbability
      (vecLinearCombCheckAdvGame q k x (vecLinearCombConstCheatAdv q k) n) = (q n : ℝ≥0)⁻¹ := by
  have hne : (fun j : Fin (k n) => if j.val = 0 then (1 : ZMod (q n)) else 0) ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, hk⟩
    simp only [Pi.zero_apply, ↓reduceIte, one_ne_zero] at hval
  have heval : (vecLinearCombCheckAdvGame q k x (vecLinearCombConstCheatAdv q k) n) true =
      (q n : ℝ≥0∞)⁻¹ := by
    simp only [vecLinearCombCheckAdvGame, vecLinearCombConstCheatAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, hne, ↓reduceIte]
    exact eval_vecLinearCombCheckGame_eq (x n) hne 0
  rw [Game.succProbability, heval, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-! ### 3. Batched SPDZ scalar-MAC check (`Game.SuccWithin` and two-factor sharpness) -/

/-- Concrete tampering game for `vecBatchMacCheckGame`: adversary `A n` produces `(δ_x, δ_t)`,
and succeeds iff `δ_x ≠ 0` and `vecBatchMacCheckGame` passes. -/
noncomputable def vecBatchMacCheckAdvGame (q k : ℕ → ℕ) [∀ n, NeZero (q n)]
    (x : ∀ n, Fin (k n) → ZMod (q n))
    (A : ∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)))) (n : ℕ) : Game :=
  ProbComp.eval do
    let pair ← A n
    if pair.1 = 0 then return false
    else vecBatchMacCheckGame (q n) (k n) (x n) pair.1 pair.2

/-- Concrete `(2 : ℝ≥0) / q n` soundness bound for `vecBatchMacCheckAdvGame` over arbitrary
`{Within}`. -/
theorem vecBatchMacCheck_succWithin {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (x : ∀ n, Fin (k n) → ZMod (q n))
    (Within : ℕ → Resource →
      (∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)))) → Prop) :
    Game.SuccWithin (vecBatchMacCheckAdvGame q k x) Within (fun n _ => (2 : ℝ≥0) / q n) := by
  intro n _ A _
  have hle : (vecBatchMacCheckAdvGame q k x A n) true ≤ 2 / (q n : ℝ≥0∞) := by
    simp only [vecBatchMacCheckAdvGame, ProbComp.eval_bind]
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun pair _ => ?_
    by_cases h0 : pair.1 = 0
    · simp only [h0, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, zero_le]
    · simp only [h0, ↓reduceIte, eval_vecBatchMacCheckGame]
      exact SPDZ.eval_macCheckSoundnessGame_le h0 _
  have htop : (2 : ℝ≥0∞) / (q n : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofNat_ne_top
      (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime (q n)).ne_zero)
  simpa only [Game.succProbability, ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat,
    ENNReal.toNNReal_natCast] using ENNReal.toNNReal_mono htop hle

private theorem eval_macCheckSoundness_coordZero {q k : ℕ} [Fact (Nat.Prime q)] (hk : 0 < k) :
    (ProbComp.eval (SPDZ.macCheckSoundnessGame q k
      (fun j => if j.val = 0 then 1 else 0) (fun _ => 0))) true =
      (q : ℝ≥0∞)⁻¹ + ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
  let e0 : Fin k → ZMod q := fun j => if j.val = 0 then 1 else 0
  change (ProbComp.eval (SPDZ.macCheckSoundnessGame q k e0 (fun _ => 0))) true = _
  simp only [SPDZ.macCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  rw [PMF.bind_apply, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have h0 : ((PMF.uniformOfFintype (Fin k → ZMod q)).bind fun r =>
      PMF.pure (decide ((0 : ZMod q) * linearCombAddHom e0 r = 0))) true = 1 := by
    simp only [zero_mul, decide_true, PMF.bind_const, PMF.pure_apply, ↓reduceIte]
  have hne_a : ∀ alpha ∈ Finset.univ.erase (0 : ZMod q),
      ((PMF.uniformOfFintype (Fin k → ZMod q)).bind fun r =>
        PMF.pure (decide (alpha * linearCombAddHom e0 r = 0))) true = (q : ℝ≥0∞)⁻¹ := by
    intro alpha ha
    have ha0 : alpha ≠ 0 := (Finset.mem_erase.mp ha).1
    have hmap : ((PMF.uniformOfFintype (Fin k → ZMod q)).bind fun r =>
        PMF.pure (decide (alpha * linearCombAddHom e0 r = 0))) =
        (PMF.uniformOfFintype (Fin k → ZMod q)).map
          fun r => decide (alpha * linearCombAddHom e0 r = 0) := rfl
    rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hpre : (fun r : Fin k → ZMod q => decide (alpha * linearCombAddHom e0 r = 0)) ⁻¹' {true} =
        {r | ∑ l, r l * (alpha • e0) l = 0} := Set.ext fun r => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq,
        linearCombAddHom_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun l _ => by ring))
    have hl0 : (alpha • e0) ⟨0, hk⟩ ≠ 0 := by simp [e0, ha0]
    rw [hpre, toOuterMeasure_uniform_linearComb_eq_zero hl0, ZMod.card, one_div]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, h0, mul_one]
  rw [Finset.sum_congr rfl (fun alpha ha => congrArg ((q : ℝ≥0∞)⁻¹ * ·) (hne_a alpha ha)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    nsmul_eq_mul]

/-- Coordinate-zero vector tampering adversary `(fun j => if j.val = 0 then 1 else 0, 0)`. -/
@[expose] def vecBatchConstCheatAdv (q k : ℕ → ℕ) :
    ∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n))) :=
  fun _ => pure (fun j => if j.val = 0 then 1 else 0, 0)

/-- When `0 < k n` and `q n` is prime, `vecBatchConstCheatAdv` passes `vecBatchMacCheckAdvGame`
whenever `α = 0` or `r 0 = 0`, attaining exact probability `((2 * q n - 1 : ℕ) : ℝ≥0) / (q n) ^ 2`.
-/
theorem succProbability_vecBatchMacCheckAdvGame_const (q k : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (x : ∀ n, Fin (k n) → ZMod (q n))
    {n : ℕ} (hk : 0 < k n) :
    Game.succProbability (vecBatchMacCheckAdvGame q k x (vecBatchConstCheatAdv q k) n) =
      ((2 * q n - 1 : ℕ) : ℝ≥0) / (q n) ^ 2 := by
  have hne : (fun j : Fin (k n) => if j.val = 0 then (1 : ZMod (q n)) else 0) ≠ 0 := fun h0 => by
    have hval := congrFun h0 ⟨0, hk⟩
    simp only [Pi.zero_apply, ↓reduceIte, one_ne_zero] at hval
  have heval_base : (vecBatchMacCheckAdvGame q k x (vecBatchConstCheatAdv q k) n) true =
      (ProbComp.eval (SPDZ.macCheckSoundnessGame (q n) (k n)
        (fun j => if j.val = 0 then 1 else 0) (fun _ => 0))) true := by
    simp only [vecBatchMacCheckAdvGame, vecBatchConstCheatAdv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, hne, ↓reduceIte, eval_vecBatchMacCheckGame,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [Game.succProbability, heval_base, eval_macCheckSoundness_coordZero hk]
  apply NNReal.eq
  have hqpos : 1 ≤ q n := (Fact.out : Nat.Prime (q n)).pos
  have hq2 : 1 ≤ 2 * q n := by omega
  rw [ENNReal.toNNReal_add (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega)))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega)))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega)))))]
  rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast,
    ENNReal.toNNReal_natCast]
  simp only [NNReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_pow]
  rw [Nat.cast_sub hqpos, Nat.cast_sub hq2]
  have hqr : (q n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hqr]
  ring

end Cslib.Crypto.Protocols.MPC.InputConsistency
