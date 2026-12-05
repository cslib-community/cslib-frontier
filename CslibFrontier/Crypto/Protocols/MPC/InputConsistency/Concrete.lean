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
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Security for Arithmetic-MPC Input Consistency

Resource-indexed `Game.IndistinguishableWithin`, `Game.SuccWithin`, and sharp counterexample
refutations for `CslibFrontier/Crypto/Protocols/MPC/InputConsistency.lean`:

* **Unauthenticated bit-check vulnerability (`naiveBitCheckIdealLR_indistinguishableWithin`,
  `not_naiveBitCheckRealLR_indistinguishableWithin_lt`, `naiveBitCheckIdealGuess_succWithin`,
  `not_naiveBitCheckRealGuess_succWithin_lt`):** In the ideal bit-check world, every distinguisher
  has `0` advantage and every predictor succeeds with probability at most `1 / 2`. Under an active
  `δ = 1` additive share shift in `ZMod (q n)` (`2 < q n`), `shiftOneConcreteDistinguisher`
  achieves advantage `1` and `naiveBitCheckRealGuessConcreteGame` achieves recovery probability `1`,
  refuting concrete security over arbitrary `{Within}`.
* **Random linear-combination vector authentication (`vecLinearCombCheckAdvGame`,
  `vecLinearCombCheck_succWithin`, `not_vecLinearCombCheck_succWithin_lt`):** Any adversary
  producing a nonzero tampering vector `δ ≠ 0` passes `vecLinearCombCheckGame` with probability
  at most `(q n : ℝ≥0)⁻¹` over arbitrary `{Within}`. Constant tampering
  `vecLinearCombConstCheatAdv` achieves `(q n : ℝ≥0)⁻¹` exactly when `0 < k n`, refuting any
  strictly smaller bound.
* **Batched SPDZ scalar-MAC check (`vecBatchMacCheckAdvGame`, `vecBatchMacCheck_succWithin`,
  `spdzBatchMacTamperGame`, `not_spdzBatchMacTamper_succWithin_lt`):** Any adversary choosing
  `δ_x ≠ 0` passes `vecBatchMacCheckGame` (and `spdzBatchMacTamperGame`) with probability at most
  `(2 : ℝ≥0) / q n` over arbitrary `{Within}`. Coordinate-zero tampering `vecBatchConstCheatAdv`
  passes `spdzBatchMacTamperGame` whenever `α = 0` or `r 0 = 0`, attaining exact probability
  `((2 * q n - 1 : ℕ) : ℝ≥0) / (q n) ^ 2` (which exceeds `(q n : ℝ≥0)⁻¹` when `1 < q n`),
  refuting any bound strictly below `((2 * q n - 1 : ℕ) : ℝ≥0) / (q n) ^ 2`.
-/

@[expose] public section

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
def shiftOneConcreteDistinguisher (q : ℕ → ℕ) : ∀ n, ZMod (q n) → ProbComp Bool :=
  fun _ z => pure (shiftOneDistinguisher z)

/-- Refutes any real-world left-right bound `< 1` for `naiveBitCheckRealConcreteGame` when
`2 < q n` is prime over arbitrary `{Within}` admitting `shiftOneConcreteDistinguisher`. -/
theorem not_naiveBitCheckRealLR_indistinguishableWithin_lt {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    {Within : ℕ → Resource → (∀ n, ZMod (q n) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (hq : 2 < q n)
    (hw : Within n r (shiftOneConcreteDistinguisher q)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (naiveBitCheckRealConcreteGame q false)
      (naiveBitCheckRealConcreteGame q true) Within ε := by
  intro hsec
  have h1 := advantage_naiveBitCheckRealLRGame_shiftOne (q := q n) hq
  exact absurd (h1.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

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

/-- Refutes any real-world hidden-bit recovery bound `< 1` under the `δ = 1` shift attack when
`2 < q n` is prime over arbitrary `{Within}` admitting `shiftOneConcreteDistinguisher`. -/
theorem not_naiveBitCheckRealGuess_succWithin_lt {Resource : Type*}
    (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    {Within : ℕ → Resource → (∀ n, ZMod (q n) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (hq : 2 < q n)
    (hw : Within n r (shiftOneConcreteDistinguisher q)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (naiveBitCheckRealGuessConcreteGame q) Within ε := by
  intro hsec
  have h1 : Game.succProbability
      (naiveBitCheckRealGuessConcreteGame q (shiftOneConcreteDistinguisher q) n) = 1 := by
    have heval :
        naiveBitCheckRealGuessConcreteGame q (shiftOneConcreteDistinguisher q) n =
          PMF.pure true := by
      simp only [naiveBitCheckRealGuessConcreteGame, shiftOneConcreteDistinguisher,
        ProbComp.eval_bind, ProbComp.eval_uniform, eval_naiveBitCheckRealExp,
        ProbComp.eval_pure, PMF.pure_bind]
      have hfun : (fun b : Bool => PMF.pure (decide (shiftOneDistinguisher
          (bitCheckPoly ((if b then (1 : ZMod (q n)) else 0) + 1)) = b))) =
          fun _ : Bool => PMF.pure true := by
        ext b
        cases b
        · have hne : bitCheckPoly (1 : ZMod (q n)) ≠ 2 := fun h2 =>
            zero_ne_one ((bitCheckPoly_add_one_eq_two_iff (q := q n) hq (x := 0) (by simp)).mp
              (by simpa using h2))
          simp [shiftOneDistinguisher, hne]
        · simp [shiftOneDistinguisher,
            (bitCheckPoly_add_one_eq_two_iff (q := q n) hq (x := 1) (by simp)).mpr rfl]
      rw [hfun]
      exact PMF.bind_const _ (PMF.pure true)
    simp [Game.succProbability, heval]
  exact absurd (h1.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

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
def vecLinearCombConstCheatAdv (q k : ℕ → ℕ) :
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

/-- Sharpness refutation for `vecLinearCombCheckAdvGame`: refutes any bound `< (q n : ℝ≥0)⁻¹`
over arbitrary `{Within}` when `0 < k n`. -/
theorem not_vecLinearCombCheck_succWithin_lt {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (x : ∀ n, Fin (k n) → ZMod (q n))
    {Within : ℕ → Resource →
      (∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × ZMod (q n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (hk : 0 < k n)
    (hw : Within n r (vecLinearCombConstCheatAdv q k)) (hε : ε n r < (q n : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (vecLinearCombCheckAdvGame q k x) Within ε := by
  intro hsec
  have h1 := succProbability_vecLinearCombCheckAdvGame_const q k x hk
  exact absurd (h1.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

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

private theorem succProbability_bind_ite_zero_le {α β : Type*} [Finite α] [Finite β]
    [Zero α] [DecidableEq α] (μ : PMF (α × β)) (g : α → β → Game) (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ a b, a ≠ 0 → ((g a b) true).toReal ≤ c) :
    ((μ.bind fun pair => if pair.1 = 0 then PMF.pure false else g pair.1 pair.2) true).toReal ≤
      c := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have hreal :
      ((μ.bind fun pair => if pair.1 = 0 then PMF.pure false else g pair.1 pair.2) true).toReal =
        ∑ pair : α × β, (μ pair).toReal *
          ((if pair.1 = 0 then PMF.pure false else g pair.1 pair.2) true).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun pair _ => ?_
    rw [ENNReal.toReal_mul]
  have hterm : ∀ pair : α × β, (μ pair).toReal *
      ((if pair.1 = 0 then PMF.pure false else g pair.1 pair.2) true).toReal ≤
      (μ pair).toReal * c := by
    intro pair
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases h0 : pair.1 = 0
    · simp only [h0, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, ENNReal.toReal_zero, hc]
    · simp only [h0, ↓reduceIte]
      exact hg pair.1 pair.2 h0
  rw [hreal]
  have hμ : (∑ pair : α × β, (μ pair).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      ← tsum_fintype (L := SummationFilter.unconditional _) (fun pair : α × β => μ pair),
      μ.tsum_coe, ENNReal.toReal_one]
  calc ∑ pair : α × β, (μ pair).toReal *
        ((if pair.1 = 0 then PMF.pure false else g pair.1 pair.2) true).toReal
      ≤ ∑ pair : α × β, (μ pair).toReal * c := Finset.sum_le_sum fun pair _ => hterm pair
    _ = (∑ pair : α × β, (μ pair).toReal) * c := (Finset.sum_mul ..).symm
    _ = 1 * c := by rw [hμ]
    _ = c := one_mul c

/-- Concrete `(2 : ℝ≥0) / q n` soundness bound for `vecBatchMacCheckAdvGame` over arbitrary
`{Within}`. -/
theorem vecBatchMacCheck_succWithin {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (x : ∀ n, Fin (k n) → ZMod (q n))
    (Within : ℕ → Resource →
      (∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)))) → Prop) :
    Game.SuccWithin (vecBatchMacCheckAdvGame q k x) Within (fun n _ => (2 : ℝ≥0) / q n) := by
  intro n _ A _
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_succProbability]
  have hprob : vecBatchMacCheckAdvGame q k x A n = (ProbComp.eval (A n)).bind fun pair =>
      if pair.1 = 0 then PMF.pure false
      else ProbComp.eval (vecBatchMacCheckGame (q n) (k n) (x n) pair.1 pair.2) := by
    simp only [vecBatchMacCheckAdvGame, ProbComp.eval_bind]
    refine congrArg _ (funext fun pair => ?_)
    by_cases h0 : pair.1 = 0
    · simp only [h0, ↓reduceIte, ProbComp.eval_pure]
    · simp only [h0, ↓reduceIte]
  rw [hprob]
  refine (succProbability_bind_ite_zero_le (ProbComp.eval (A n))
    (fun dx dt => ProbComp.eval (vecBatchMacCheckGame (q n) (k n) (x n) dx dt))
    (2 / (q n : ℝ)) (by positivity) fun dx dt h0 =>
      probability_vecBatchMacCheckGame_le (x n) h0 dt).trans_eq ?_
  simp only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast]

/-- Exposed batched SPDZ scalar-MAC tampering game (identical distribution to
`vecBatchMacCheckAdvGame` while keeping `batchMacCheckPasses` unfolded for sharpness). -/
noncomputable def spdzBatchMacTamperGame (q k : ℕ → ℕ) [∀ n, NeZero (q n)]
    (x : ∀ n, Fin (k n) → ZMod (q n))
    (A : ∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)))) (n : ℕ) : Game :=
  ProbComp.eval do
    let pair ← A n
    if pair.1 = 0 then return false
    else
      let alpha ← $ᵗ ZMod (q n)
      let r ← $ᵗ (Fin (k n) → ZMod (q n))
      let x0 ← $ᵗ (Fin (k n) → ZMod (q n))
      let t0 ← $ᵗ (Fin (k n) → ZMod (q n))
      return decide (batchMacCheckPasses alpha r fun j =>
        (mkAuthShare2 alpha (x n j) (x0 j) (t0 j)).tamperParty 1 (pair.1 j) (pair.2 j))

/-- Concrete `(2 : ℝ≥0) / q n` soundness bound for `spdzBatchMacTamperGame` over arbitrary
`{Within}`. -/
theorem spdzBatchMacTamper_succWithin {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (x : ∀ n, Fin (k n) → ZMod (q n))
    (Within : ℕ → Resource →
      (∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)))) → Prop) :
    Game.SuccWithin (spdzBatchMacTamperGame q k x) Within (fun n _ => (2 : ℝ≥0) / q n) := by
  intro n _ A _
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_succProbability]
  let g : (Fin (k n) → ZMod (q n)) → (Fin (k n) → ZMod (q n)) → Game := fun dx dt =>
    ProbComp.eval (SPDZ.macCheckSoundnessGame (q n) (k n) dx fun r => ∑ j, r j * dt j)
  have hprob : spdzBatchMacTamperGame q k x A n = (ProbComp.eval (A n)).bind fun pair =>
      if pair.1 = 0 then PMF.pure false else g pair.1 pair.2 := by
    simp only [spdzBatchMacTamperGame, ProbComp.eval_bind]
    refine congrArg _ (funext fun pair => ?_)
    by_cases h0 : pair.1 = 0
    · simp only [h0, ↓reduceIte, ProbComp.eval_pure]
    · simp only [h0, ↓reduceIte, g, SPDZ.macCheckSoundnessGame, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure]
      have hbody (alpha : ZMod (q n)) (r x0 t0 : Fin (k n) → ZMod (q n)) :
          decide (batchMacCheckPasses alpha r fun j =>
              (mkAuthShare2 alpha (x n j) (x0 j) (t0 j)).tamperParty 1 (pair.1 j) (pair.2 j)) =
            decide (alpha * linearCombAddHom pair.1 r = ∑ j, r j * pair.2 j) := by
        rw [linearCombAddHom_apply]
        exact decide_eq_decide.mpr
          (batchMacCheckPasses_tamperParty_iff (fun j => valid_mkAuthShare2 ..) 1 r pair.1 pair.2)
      simp_rw [hbody]
      simp only [PMF.bind_const]
  rw [hprob]
  refine (succProbability_bind_ite_zero_le (ProbComp.eval (A n)) g (2 / (q n : ℝ))
    (by positivity) fun dx dt h0 => SPDZ.probability_macCheckSoundnessGame_le h0 _).trans_eq ?_
  simp only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast]

private theorem uniform_eval_zero_eq_inv {q k : ℕ} [Fact (Nat.Prime q)] (hk : 0 < k) :
    ((PMF.uniformOfFintype (Fin k → ZMod q)).bind fun r : Fin k → ZMod q =>
      PMF.pure (decide (r ⟨0, hk⟩ = 0))) true = (q : ℝ≥0∞)⁻¹ := by
  have hcount : ((Finset.univ.filter fun r : Fin k → ZMod q =>
      r ⟨0, hk⟩ = 0).card : ℝ≥0∞) = (q ^ (k - 1) : ℕ) := by
    let e : {r : Fin k → ZMod q // r ⟨0, hk⟩ = 0} ≃ (Fin (k - 1) → ZMod q) :=
      { toFun := fun r j => r.val ⟨j.val + 1, by omega⟩
        invFun := fun f => ⟨fun j => if h : j.val = 0 then 0 else f ⟨j.val - 1, by omega⟩, rfl⟩
        left_inv := fun r => by
          ext j
          by_cases h0 : j.val = 0
          · have hj0 : j = ⟨0, hk⟩ := Fin.ext h0
            simp only [hj0, ↓reduceDIte, r.property]
          · simp only [h0, ↓reduceDIte, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
        right_inv := fun f => by
          ext j
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, Nat.cast_pow]
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm (a := true), decide_eq_true_eq]
  have hsum : (∑ x : Fin k → ZMod q, if x ⟨0, hk⟩ = 0
      then ((q ^ k : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ((Finset.univ.filter fun r : Fin k → ZMod q => r ⟨0, hk⟩ = 0).card : ℝ≥0∞) *
        ((q ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_filter (p := fun x : Fin k → ZMod q => x ⟨0, hk⟩ = 0),
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hcount]
  have hpowN : q ^ k = q * q ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, pow_one, mul_comm]
  have hpow : ((q ^ k : ℕ) : ℝ≥0∞) = (q : ℝ≥0∞) * (q : ℝ≥0∞) ^ (k - 1) := by
    rw [hpowN, Nat.cast_mul, Nat.cast_pow]
  rw [hpow, Nat.cast_pow]
  have hne_q : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  have htop_q : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow_ne : (q : ℝ≥0∞) ^ (k - 1) ≠ 0 := pow_ne_zero _ hne_q
  have hpow_top : (q : ℝ≥0∞) ^ (k - 1) ≠ ⊤ := ENNReal.pow_ne_top htop_q
  rw [ENNReal.mul_inv (Or.inl hne_q) (Or.inl htop_q), ← mul_assoc,
    mul_comm ((q : ℝ≥0∞) ^ (k - 1)) ((q : ℝ≥0∞)⁻¹), mul_assoc,
    ENNReal.mul_inv_cancel hpow_ne hpow_top, mul_one]

private theorem eval_macCheckSoundness_coordZero {q k : ℕ} [Fact (Nat.Prime q)] (hk : 0 < k) :
    (ProbComp.eval (SPDZ.macCheckSoundnessGame q k
      (fun j => if j.val = 0 then 1 else 0) (fun _ => 0))) true =
      (q : ℝ≥0∞)⁻¹ + ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
  have heq_sum (r : Fin k → ZMod q) :
      linearCombAddHom (fun j : Fin k => if j.val = 0 then (1 : ZMod q) else 0) r =
        r ⟨0, hk⟩ := by
    rw [linearCombAddHom_apply]
    refine (Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [hj0, ↓reduceIte, mul_zero]
    · simp only [↓reduceIte, mul_one]
  simp only [SPDZ.macCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, heq_sum]
  rw [PMF.bind_apply, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have h0 : ((PMF.uniformOfFintype (Fin k → ZMod q)).bind fun r =>
      PMF.pure (decide ((0 : ZMod q) * r ⟨0, hk⟩ = 0))) true = 1 := by
    simp only [zero_mul, decide_true, PMF.bind_const, PMF.pure_apply, ↓reduceIte]
  have hne_a : ∀ alpha ∈ Finset.univ.erase (0 : ZMod q),
      ((PMF.uniformOfFintype (Fin k → ZMod q)).bind fun r =>
        PMF.pure (decide (alpha * r ⟨0, hk⟩ = 0))) true = (q : ℝ≥0∞)⁻¹ := by
    intro alpha ha
    have ha0 : alpha ≠ 0 := (Finset.mem_erase.mp ha).1
    have heq_dec (r : Fin k → ZMod q) :
        decide (alpha * r ⟨0, hk⟩ = 0) = decide (r ⟨0, hk⟩ = 0) :=
      decide_eq_decide.mpr (by rw [mul_eq_zero, or_iff_right ha0])
    simp_rw [heq_dec]
    exact uniform_eval_zero_eq_inv hk
  simp only [PMF.uniformOfFintype_apply, ZMod.card, h0, mul_one]
  rw [Finset.sum_congr rfl (fun alpha ha => by rw [hne_a alpha ha])]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card, nsmul_eq_mul]

/-- Coordinate-zero vector tampering adversary `(fun j => if j.val = 0 then 1 else 0, 0)`. -/
def vecBatchConstCheatAdv (q k : ℕ → ℕ) :
    ∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n))) :=
  fun _ => pure (fun j => if j.val = 0 then 1 else 0, 0)

/-- When `0 < k n` and `q n` is prime, `vecBatchConstCheatAdv` passes `spdzBatchMacTamperGame`
whenever `α = 0` or `r 0 = 0`, attaining exact probability `((2 * q n - 1 : ℕ) : ℝ≥0) / (q n) ^ 2`.
-/
theorem succProbability_spdzBatchMacTamperGame_const (q k : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (x : ∀ n, Fin (k n) → ZMod (q n))
    {n : ℕ} (hk : 0 < k n) :
    Game.succProbability (spdzBatchMacTamperGame q k x (vecBatchConstCheatAdv q k) n) =
      ((2 * q n - 1 : ℕ) : ℝ≥0) / (q n) ^ 2 := by
  have hne : (fun j : Fin (k n) => if j.val = 0 then (1 : ZMod (q n)) else 0) ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, hk⟩
    simp only [Pi.zero_apply, ↓reduceIte, one_ne_zero] at hval
  have hbody (alpha : ZMod (q n)) (r x0 t0 : Fin (k n) → ZMod (q n)) :
      decide (batchMacCheckPasses alpha r fun j =>
          (mkAuthShare2 alpha (x n j) (x0 j) (t0 j)).tamperParty 1
            (if j.val = 0 then 1 else 0) 0) =
        decide (alpha * linearCombAddHom (fun j => if j.val = 0 then (1 : ZMod (q n)) else 0) r =
          0) := by
    rw [linearCombAddHom_apply]
    refine decide_eq_decide.mpr ?_
    simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] using
      batchMacCheckPasses_tamperParty_iff (fun j => valid_mkAuthShare2 alpha (x n j) (x0 j) (t0 j))
        1 r (fun j => if j.val = 0 then 1 else 0) 0
  have heval_base : (spdzBatchMacTamperGame q k x (vecBatchConstCheatAdv q k) n) true =
      (ProbComp.eval (SPDZ.macCheckSoundnessGame (q n) (k n)
        (fun j => if j.val = 0 then 1 else 0) (fun _ => 0))) true := by
    simp only [spdzBatchMacTamperGame, vecBatchConstCheatAdv, SPDZ.macCheckSoundnessGame,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, hne,
      ↓reduceIte, Pi.zero_apply]
    simp_rw [hbody]
    simp only [PMF.bind_const]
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

/-- Sharpness refutation for `spdzBatchMacTamperGame`: refutes any bound strictly below
`((2 * q n - 1 : ℕ) : ℝ≥0) / (q n) ^ 2` over arbitrary `{Within}` when `0 < k n`. -/
theorem not_spdzBatchMacTamper_succWithin_lt {Resource : Type*}
    (q k : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] (x : ∀ n, Fin (k n) → ZMod (q n))
    {Within : ℕ → Resource →
      (∀ n, ProbComp ((Fin (k n) → ZMod (q n)) × (Fin (k n) → ZMod (q n)))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (hk : 0 < k n)
    (hw : Within n r (vecBatchConstCheatAdv q k))
    (hε : ε n r < ((2 * q n - 1 : ℕ) : ℝ≥0) / (q n) ^ 2) :
    ¬ Game.SuccWithin (spdzBatchMacTamperGame q k x) Within ε := by
  intro hsec
  have h1 := succProbability_spdzBatchMacTamperGame_const q k x hk
  exact absurd (h1.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

end Cslib.Crypto.Protocols.MPC.InputConsistency
