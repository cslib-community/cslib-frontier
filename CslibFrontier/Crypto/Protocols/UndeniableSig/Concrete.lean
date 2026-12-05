/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UndeniableSig
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Module

/-!
# Confirmation soundness and challenge hiding for undeniable signatures

Game-level `Game.SuccWithin` confirmation soundness bounds and perfect (`ε = 0`)
`Game.IndistinguishableWithin` challenge hiding for the Chaum–van Antwerpen undeniable signature
protocol (`Cslib.Crypto.Protocols.UndeniableSig`; Chaum–van Antwerpen CRYPTO 1989, Chaum
CRYPTO 1990).

For prime-order groups `q n`, a cheating signer attempting to confirm a forgery
`z n ≠ sign (x n) (μ n • g n)` succeeds against one challenge-response exchange (`D : G n → G n`)
with probability at most `(q n : ℝ≥0)⁻¹` (`undeniableCheat_succWithin`), and across `k n` parallel
challenges against any correlated cheating strategy
`D : (Fin (k n) → G n) → Fin (k n) → G n` with probability at most `((q n : ℝ≥0)⁻¹) ^ (k n)`
(`undeniableParallelCheat_succWithin`), matched exactly by honest `sign` responses
(`undeniableParallelCheat_succProbability_honest`). When `z n = sign (x n) (μ n • g n)`, honest
`sign` succeeds with probability `1` (`not_undeniableCheat_succWithin_honest`). For any nonzero
modulus `q n`, `undeniableChallenge_indistinguishableWithin` lifts `map_challenge` to a perfect
(`ε = 0`) adaptive game-level challenge-hiding equivalence (`undeniableChallengeRealGame_eq_sim`).

## Main definitions

* `Cslib.Crypto.Protocols.UndeniableSig.undeniableCheatGame`: one-round cheating-signer
  confirmation experiment against strategy `D n : G n → G n`.
* `Cslib.Crypto.Protocols.UndeniableSig.undeniableParallelCheatGame`: `k n`-round parallel
  confirmation experiment against arbitrary cheating strategy
  `D n : (Fin (k n) → G n) → Fin (k n) → G n`.
* `Cslib.Crypto.Protocols.UndeniableSig.undeniableChallengeRealGame`,
  `Cslib.Crypto.Protocols.UndeniableSig.undeniableChallengeSimGame`: adaptive challenge-hiding
  oracle games comparing `challenge (g n) (μ n • g n) a b` against uniform `b • g n`.

## Main results

* `Cslib.Crypto.Protocols.UndeniableSig.undeniableCheat_succWithin`: one-round confirmation
  soundness bounded by `(q n : ℝ≥0)⁻¹` over arbitrary `{Resource, Within}`.
* `Cslib.Crypto.Protocols.UndeniableSig.undeniableParallelCheat_succWithin`: `k n`-round parallel
  confirmation soundness against arbitrary cheating strategies bounded by `((q n : ℝ≥0)⁻¹) ^ (k n)`.
* `Cslib.Crypto.Protocols.UndeniableSig.undeniableParallelCheat_succProbability_honest`: tightness
  witness showing honest `sign` responses match a forgery with exact probability
  `((q n : ℝ≥0)⁻¹) ^ (k n)`.
* `Cslib.Crypto.Protocols.UndeniableSig.not_undeniableCheat_succWithin_honest`: necessity of the
  forgery hypothesis `z n ≠ sign (x n) (μ n • g n)`.
* `Cslib.Crypto.Protocols.UndeniableSig.undeniableChallengeRealGame_eq_sim`,
  `Cslib.Crypto.Protocols.UndeniableSig.undeniableChallenge_indistinguishableWithin`: perfect
  (`ε = 0`) game-level adaptive challenge-hiding lift of `map_challenge`.
-/

public section

namespace Cslib.Crypto.Protocols.UndeniableSig

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section Soundness

variable {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] {G : ℕ → Type}
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
  (g : ∀ n, G n) (μ x : ∀ n, ZMod (q n)) (z : ∀ n, G n)

/-- One-round Chaum–van Antwerpen challenge-response experiment: the verifier samples uniform
`a, b : ZMod (q n)` and accepts if signer strategy `D n` outputs
`challenge (x n • g n) (z n) a b` on input `challenge (g n) (μ n • g n) a b`. -/
@[expose] noncomputable def undeniableCheatGame (D : ∀ n, G n → G n) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (q n))).map fun b =>
      decide (D n (challenge (g n) (μ n • g n) a b) = challenge (x n • g n) (z n) a b)

/-- **One-round confirmation soundness**: for any forgery `z n ≠ sign (x n) (μ n • g n)`, every
deterministic signer strategy succeeds with probability at most `(q n : ℝ≥0)⁻¹`, under arbitrary
`{Resource, Within}`. -/
theorem undeniableCheat_succWithin {Resource : Type*}
    (hz : ∀ n, z n ≠ sign (x n) (μ n • g n))
    (Within : ℕ → Resource → (∀ n, G n → G n) → Prop) :
    Game.SuccWithin (undeniableCheatGame g μ x z) Within (fun n _ => (q n : ℝ≥0)⁻¹) := by
  intro n _ D _
  have hle := bind_map_decide_challenge_le (g n) (μ n) (x n) (hz n) (D n)
  have hne0 : (q n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : (q n).Prime).ne_zero
  have htop : ((q n : ℝ≥0∞)⁻¹) ≠ ∞ := ENNReal.inv_ne_top.mpr hne0
  have hnn : (((q n : ℝ≥0∞)⁻¹).toNNReal) = (q n : ℝ≥0)⁻¹ := by
    simp [ENNReal.toNNReal_inv]
  exact (ENNReal.toNNReal_mono htop hle).trans_eq hnn

/-- Necessity of the forgery hypothesis: when `z n = sign (x n) (μ n • g n)` (an honest signature,
not a forgery), `sign (x n)` succeeds with probability `1`, refuting any `SuccWithin` bound
strictly below `1`. -/
theorem not_undeniableCheat_succWithin_honest {Resource : Type*}
    (Within : ℕ → Resource → (∀ n, G n → G n) → Prop)
    (r : Resource) (n : ℕ) (hadm : Within n r (fun k => sign (x k)))
    {ε : ℕ → Resource → ℝ≥0} (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (undeniableCheatGame g μ x (fun k => sign (x k) (μ k • g k))) Within ε := by
  intro hsucc
  have hbound := hsucc n r (fun k => sign (x k)) hadm
  have htrue : undeniableCheatGame g μ x (fun k => sign (x k) (μ k • g k))
      (fun k => sign (x k)) n true = 1 := by
    simp only [undeniableCheatGame, sign_challenge_eq_iff, or_true, decide_true]
    rw [PMF.bind_apply]
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card]
    simp [tsum_fintype, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr (Fact.out : (q n).Prime).ne_zero) (ENNReal.natCast_ne_top _)]
  have h1 : (1 : ℝ≥0) ≤ ε n r := by
    simpa [Game.succProbability, htrue] using hbound
  exact hlt.not_ge h1

/-- `k n`-round parallel confirmation experiment against an arbitrary cheating signer strategy
`D n : (Fin (k n) → G n) → Fin (k n) → G n` receiving `k n` independent challenges
`fun i => challenge (g n) (μ n • g n) (a i) (b i)`. -/
@[expose] noncomputable def undeniableParallelCheatGame (k : ℕ → ℕ)
    (D : ∀ n, (Fin (k n) → G n) → Fin (k n) → G n) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (k n) → ZMod (q n))).bind fun a =>
    (PMF.uniformOfFintype (Fin (k n) → ZMod (q n))).map fun b =>
      decide (D n (fun i => challenge (g n) (μ n • g n) (a i) (b i)) =
        fun i => challenge (x n • g n) (z n) (a i) (b i))

private theorem bind_map_decide_parallel_challenge_le {n : ℕ} (k : ℕ)
    (hz : z n ≠ sign (x n) (μ n • g n)) (D : (Fin k → G n) → Fin k → G n) :
    ((PMF.uniformOfFintype (Fin k → ZMod (q n))).bind fun a =>
        (PMF.uniformOfFintype (Fin k → ZMod (q n))).map fun b =>
          decide (D (fun i => challenge (g n) (μ n • g n) (a i) (b i)) =
            fun i => challenge (x n • g n) (z n) (a i) (b i))) true ≤
      ((q n : ℝ≥0∞)⁻¹) ^ k := by
  have hδ : z n - sign (x n) (μ n • g n) ≠ 0 := sub_ne_zero.mpr hz
  have hmask (a : Fin k → ZMod (q n)) :
      ((PMF.uniformOfFintype (Fin k → ZMod (q n))).map fun b =>
          decide (D (fun i => challenge (g n) (μ n • g n) (a i) (b i)) =
            fun i => challenge (x n • g n) (z n) (a i) (b i))) =
        (PMF.uniformOfFintype (Fin k → ZMod (q n))).bind fun b =>
          PMF.pure (decide (D (fun i => b i • g n) =
            fun i => a i • (z n - sign (x n) (μ n • g n)) + b i • x n • g n)) := by
    conv_rhs => rw [← PMF.uniformOfFintype_map_add_left (fun i => a i * μ n), PMF.bind_map]
    rw [← PMF.bind_pure_comp]
    refine congrArg _ (funext fun b => congrArg PMF.pure (decide_eq_decide.mpr ?_))
    have h₁ : (fun i => challenge (g n) (μ n • g n) (a i) (b i)) =
        fun i => (a i * μ n + b i) • g n := funext fun i => by
      simp only [challenge]; module
    have h₂ : (fun i => challenge (x n • g n) (z n) (a i) (b i)) =
        fun i => a i • (z n - sign (x n) (μ n • g n)) + (a i * μ n + b i) • x n • g n :=
      funext fun i => by simp only [challenge, sign]; module
    rw [h₁, h₂]; rfl
  rw [funext hmask, PMF.bind_comm]
  refine PMF.bind_apply_le_on_support _ fun b _ => ?_
  have h := PMF.uniformOfFintype_bind_pure_apply_true_le
    (E := fun a => decide (D (fun i => b i • g n) =
      fun i => a i • (z n - sign (x n) (μ n • g n)) + b i • x n • g n))
    fun a ha a' ha' => funext fun i => smul_left_injective (ZMod (q n)) hδ <| by
      have heq := congrFun ((of_decide_eq_true ha).symm.trans (of_decide_eq_true ha')) i
      exact add_right_cancel heq
  simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, ENNReal.inv_pow] using h

/-- **`k`-round parallel confirmation soundness**: for any forgery `z n ≠ sign (x n) (μ n • g n)`,
every parallel cheating strategy `D n : (Fin (k n) → G n) → Fin (k n) → G n` succeeds across `k n`
rounds with probability at most `((q n : ℝ≥0)⁻¹) ^ (k n)`, under arbitrary `{Resource, Within}`. -/
theorem undeniableParallelCheat_succWithin {Resource : Type*} (k : ℕ → ℕ)
    (hz : ∀ n, z n ≠ sign (x n) (μ n • g n))
    (Within : ℕ → Resource → (∀ n, (Fin (k n) → G n) → Fin (k n) → G n) → Prop) :
    Game.SuccWithin (undeniableParallelCheatGame g μ x z k) Within
      (fun n _ => ((q n : ℝ≥0)⁻¹) ^ k n) := by
  intro n _ D _
  have hle := bind_map_decide_parallel_challenge_le g μ x z (k n) (hz n) (D n)
  have hcoe : (((q n : ℝ≥0)⁻¹) ^ k n : ℝ≥0) = (((q n : ℝ≥0∞)⁻¹) ^ k n).toNNReal := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr
      (Fact.out : (q n).Prime).ne_zero), ← ENNReal.coe_pow, ENNReal.toNNReal_coe]
  have htop : (((q n : ℝ≥0∞)⁻¹) ^ k n) ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr
      (Nat.cast_ne_zero.mpr (Fact.out : (q n).Prime).ne_zero))
  exact (ENNReal.toNNReal_mono htop hle).trans_eq hcoe.symm

/-- Exactness of `undeniableParallelCheat_succWithin`: responding with honest `sign (x n)` on
every challenge matches a forgery `z n ≠ sign (x n) (μ n • g n)` with probability exactly
`((q n : ℝ≥0)⁻¹) ^ (k n)`. -/
theorem undeniableParallelCheat_succProbability_honest (k : ℕ → ℕ) {n : ℕ}
    (hz : z n ≠ sign (x n) (μ n • g n)) :
    Game.succProbability
        (undeniableParallelCheatGame g μ x z k (fun n cs i => sign (x n) (cs i)) n) =
      ((q n : ℝ≥0)⁻¹) ^ k n := by
  have heq :
      undeniableParallelCheatGame g μ x z k (fun n cs i => sign (x n) (cs i)) n true =
        ((q n : ℝ≥0∞)⁻¹) ^ k n := by
    rw [undeniableParallelCheatGame]
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm, PMF.bind_apply]
    have hinner : ∀ b : Fin (k n) → ZMod (q n),
        ((PMF.uniformOfFintype (Fin (k n) → ZMod (q n))).bind fun a =>
            PMF.pure (decide ((fun i => sign (x n) (challenge (g n) (μ n • g n) (a i) (b i))) =
              fun i => challenge (x n • g n) (z n) (a i) (b i)))) true =
          ((q n : ℝ≥0∞)⁻¹) ^ k n := fun b => by
      have hfun : (fun a : Fin (k n) → ZMod (q n) => decide ((fun i =>
          sign (x n) (challenge (g n) (μ n • g n) (a i) (b i))) =
            fun i => challenge (x n • g n) (z n) (a i) (b i))) =
          fun a : Fin (k n) → ZMod (q n) =>
            decide (∀ i, sign (x n) (challenge (g n) (μ n • g n) (a i) (b i)) =
              challenge (x n • g n) (z n) (a i) (b i)) :=
        funext fun a => decide_eq_decide.mpr funext_iff
      rw [← Function.comp_def PMF.pure, PMF.bind_pure_comp, hfun]
      exact map_decide_forall_sign_challenge_eq (g n) (μ n • g n) (x n) hz (k n) b
    simp only [Function.comp_def, hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hcoe : (((q n : ℝ≥0)⁻¹) ^ k n : ℝ≥0) = (((q n : ℝ≥0∞)⁻¹) ^ k n).toNNReal := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr
      (Fact.out : (q n).Prime).ne_zero), ← ENNReal.coe_pow, ENNReal.toNNReal_coe]
  simpa [Game.succProbability] using congrArg ENNReal.toNNReal heq |>.trans hcoe.symm

end Soundness

section ChallengeHiding

variable {q : ℕ → ℕ} [∀ n, NeZero (q n)] {G : ℕ → Type}
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
  (g : ∀ n, G n) (μ : ∀ n, ZMod (q n))

/-- Adaptive challenge-hiding real oracle: given verifier mask `a : ZMod (q n)`, samples uniform
`b` and returns `challenge (g n) (μ n • g n) a b`. -/
@[expose] noncomputable def undeniableChallengeRealGame
    (A : ∀ n, ProbOracleComp (fun _ : ZMod (q n) => G n) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      fun a => (PMF.uniformOfFintype (ZMod (q n))).map fun b => challenge (g n) (μ n • g n) a b)
    (A n)

/-- Adaptive challenge-hiding simulated oracle: ignores `a` and returns uniform `b • g n`. -/
@[expose] noncomputable def undeniableChallengeSimGame
    (A : ∀ n, ProbOracleComp (fun _ : ZMod (q n) => G n) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      fun _ => (PMF.uniformOfFintype (ZMod (q n))).map fun b => b • g n)
    (A n)

/-- Exact game equality lifting `map_challenge` to adaptive challenge-hiding oracle games. -/
theorem undeniableChallengeRealGame_eq_sim :
    undeniableChallengeRealGame g μ = undeniableChallengeSimGame g := by
  funext A n
  have horacle :
      (fun a : ZMod (q n) =>
        (PMF.uniformOfFintype (ZMod (q n))).map fun b => challenge (g n) (μ n • g n) a b) =
        fun _ => (PMF.uniformOfFintype (ZMod (q n))).map fun b => b • g n :=
    funext fun a => map_challenge (g n) (μ n) a
  simp [undeniableChallengeRealGame, undeniableChallengeSimGame, horacle]

/-- **Perfect (`ε = 0`) game-level adaptive challenge hiding**: lift of `map_challenge` showing
`undeniableChallengeRealGame` and `undeniableChallengeSimGame` are indistinguishable with
advantage `0` under arbitrary `{Resource, Within}`. -/
theorem undeniableChallenge_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ n, ProbOracleComp (fun _ : ZMod (q n) => G n) Bool) → Prop) :
    Game.IndistinguishableWithin
      (undeniableChallengeRealGame g μ)
      (undeniableChallengeSimGame g)
      Within (fun _ _ => 0) := by
  intro n _ A _
  simp [undeniableChallengeRealGame_eq_sim]

end ChallengeHiding

end Cslib.Crypto.Protocols.UndeniableSig
