/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
public import CslibFrontier.Crypto.Quantum.QROM.MeasureReprogram
public import CslibFrontier.Crypto.Quantum.QROM.O2H
public import CslibFrontier.Probability.ApproxEq
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical-Style Game-Playing Interface for the Quantum Random Oracle Model (QROM)

This module provides a unified `ℝ≥0` / `ℝ` game-playing layer over the sequential unitary Quantum
Random Oracle Model (QROM) modules
`CslibFrontier/Crypto/Quantum/QROM/QuantumOracle.lean`,
`CslibFrontier/Crypto/Quantum/QROM/O2HCore.lean`,
`CslibFrontier/Crypto/Quantum/QROM/O2H.lean`,
`CslibFrontier/Crypto/Quantum/QROM/CompressedOracle.lean`, and
`CslibFrontier/Crypto/Quantum/QROM/MeasureReprogram.lean`, bringing QROM security proofs to the
same `ℝ≥0` distinguishing-advantage and `≈[ε]` game-hopping interface as classical
`Cslib.Crypto.Game` proofs—without exposing `ℝ≥0∞` masses or `StateT.lift` wrappers.

A `QromGame` packages any QROM Boolean experiment's acceptance probability in `[0, 1]`. Concrete
constructors lower fixed-oracle runs (`fixedOracleGame`), joint-distribution oracle/advice
experiments (`jointQromGame`, `randOracleGame`), uniform random-oracle experiments
(`uniformROGameAt`, `uniformROGame`), salted random-oracle experiments (`saltedRORealGame`,
`saltedROIdealGame`), purified standard- and compressed-oracle executions (`stdOracleGame`,
`compJointGame`, `compOracleGame`, `compBadDBGame`), and Measure-and-Reprogram experiments
(`mrRealGame`, `mrSimGame`) into `QromGame`. Every `QromGame` bridges losslessly to
`Cslib.Crypto.Game` via `QromGame.toGame` (preserving success probability and distinguishing
advantage identically), so heterogeneous QROM hops compose directly with `qromAdvantage_triangle`,
`qromAdvantage_fin_le_sum`, `ApproxEq` (`≈[ε]`), and `Game.Indistinguishable`.

**Model scope:** This module is original library infrastructure unifying existing QROM proof
techniques under a `Game.advantage`-style interface. All quantum oracle games inherit the purely
unitary, sequential, single-query oracle model of `QuantumOracleAlg` (fixed query count `queries`,
table-independent step isometries `unitary`, subnormalized initial state `‖A.init‖ ≤ 1`, and a
single final computational-basis measurement `measureProb`; no intermediate measurements, parallel
query rounds, or quantum advice). Cited papers credit the underlying techniques formalized in the
imported modules (`[AHU2019]`, `[Zhandry2019]`, `[CFHL2021]`, `[DFMS2019]`, locators not verified).

## Main definitions

* `Cslib.Crypto.QROM.QromGame`, `Cslib.Crypto.QROM.qromSuccProb`,
  `Cslib.Crypto.QROM.qromAdvantage`: QROM Boolean experiment carrier, `ℝ≥0` success probability,
  and `ℝ≥0` distinguishing advantage.
* `Cslib.Crypto.QROM.QromGame.toGame`, `Cslib.Crypto.QROM.QromGame.ofGame`,
  `Cslib.Crypto.QROM.QromGame.ofReal`, `Cslib.Crypto.QROM.QromGame.fail`: lossless bridge between
  `QromGame` and `Cslib.Crypto.Game`.
* `Cslib.Crypto.QROM.stateQromGame`, `Cslib.Crypto.QROM.fixedOracleGame`,
  `Cslib.Crypto.QROM.jointQromGame`, `Cslib.Crypto.QROM.randOracleGame`,
  `Cslib.Crypto.QROM.uniformROGameAt`, `Cslib.Crypto.QROM.uniformROGame`,
  `Cslib.Crypto.QROM.saltedRORealGame`, `Cslib.Crypto.QROM.saltedROIdealGame`,
  `Cslib.Crypto.QROM.stdOracleGame`, `Cslib.Crypto.QROM.compJointGame`,
  `Cslib.Crypto.QROM.compOracleGame`, `Cslib.Crypto.QROM.compBadDBGame`,
  `Cslib.Crypto.QROM.mrRealGame`, `Cslib.Crypto.QROM.mrSimGame`: concrete QROM game constructors
  covering fixed-oracle, joint-distribution, uniform-RO, salted-RO, compressed-oracle, and
  Measure-and-Reprogram models.
* `Cslib.Crypto.QROM.qromExtractProb`, `Cslib.Crypto.QROM.qromJointExtractProb`,
  `Cslib.Crypto.QROM.qromFindProb`, `Cslib.Crypto.QROM.qromJointFindProb`: `ℝ≥0` O2H extraction
  and semi-classical find probabilities.

## Main results

* `Cslib.Crypto.QROM.succProbability_toGame`, `Cslib.Crypto.QROM.advantage_toGame`,
  `Cslib.Crypto.QROM.indistinguishable_toGame_iff`,
  `Cslib.Crypto.QROM.indistinguishable_toGame_pure_false_iff`: exact `Cslib.Crypto.Game` parity.
* `Cslib.Crypto.QROM.qromAdvantage_triangle`, `Cslib.Crypto.QROM.qromAdvantage_fin_le_sum`,
  `Cslib.Crypto.QROM.qromAdvantage_hybrid_le_sum`,
  `Cslib.Crypto.QROM.qromApproxEq_iff_coe_advantage_le`,
  `Cslib.Crypto.QROM.qromAdvantage_le_of_approxEq`: multi-hop game-playing algebra and `≈[ε]`
  `calc`-chain bridges.
* `Cslib.Crypto.QROM.qromAdvantage_stateQromGame_le_norm_sub`,
  `Cslib.Crypto.QROM.qromAdvantage_stateQromGame_pushState`,
  `Cslib.Crypto.QROM.qromAdvantage_stateQromGame_isometry`,
  `Cslib.Crypto.QROM.qromAdvantage_fixedOracle_eq_zero`,
  `Cslib.Crypto.QROM.qromAdvantage_jointQrom_eq_zero_of_support`,
  `Cslib.Crypto.QROM.qromAdvantage_uniformRO_randOracle_eq_zero`: exact and state-distance hops.
* `Cslib.Crypto.QROM.qromAdvantage_o2h_deterministic`,
  `Cslib.Crypto.QROM.qromAdvantage_o2h_standard`,
  `Cslib.Crypto.QROM.qromSqrtDist_o2h_standard`,
  `Cslib.Crypto.QROM.qromAdvantage_o2h_multi_target_hiding`,
  `Cslib.Crypto.QROM.qromAdvantage_o2h_single_target_hiding`,
  `Cslib.Crypto.QROM.qromAdvantage_o2h_salted_embedded_hiding`,
  `Cslib.Crypto.QROM.qromAdvantage_o2h_salted_ro_output_hiding`: standard, square-root, and
  target-hiding O2H game hops ([AHU2019], locator not verified).
* `Cslib.Crypto.QROM.qromAdvantage_o2h_semiclassical`,
  `Cslib.Crypto.QROM.coe_qromAdvantage_o2h_semiclassical`,
  `Cslib.Crypto.QROM.qromAdvantage_o2h_semiclassical_standard`,
  `Cslib.Crypto.QROM.coe_qromAdvantage_o2h_semiclassical_standard`,
  `Cslib.Crypto.QROM.qromSqrtDist_o2h_semiclassical_standard`: semi-classical O2H `√q` game hops
  ([AHU2019], locator not verified).
* `Cslib.Crypto.QROM.qromAdvantage_uniformRO_compOracle_eq_zero`,
  `Cslib.Crypto.QROM.qromAdvantage_uniformRO_stdOracle_eq_zero`,
  `Cslib.Crypto.QROM.qromSuccProb_compBadDBGame_le`,
  `Cslib.Crypto.QROM.qromAdvantage_compJoint_le_compBadDB`: compressed-oracle lazy-sampling
  exact hop, database bad-event bound, and identical-until-bad hop ([Zhandry2019], [CFHL2021],
  locators not verified).
* `Cslib.Crypto.QROM.qromSuccProb_measure_and_reprogram`,
  `Cslib.Crypto.QROM.qromSuccProb_fiat_shamir_soundness`: Measure-and-Reprogram and single-round
  non-adaptive Fiat–Shamir soundness hops ([DFMS2019], locator not verified).

## References

* [A. Ambainis, M. Hamburg, D. Unruh,
  *Quantum Security Proofs Using Semi-classical Oracles*][AHU2019],
  CRYPTO 2019 (`ePrint 2018/904`, locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.1.
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021
  (locator not verified).
* [J. Don, S. Fehr, C. Majenz, C. Schaffner,
  *Security of the Fiat–Shamir Transformation in the Quantum Random-Oracle Model*][DFMS2019],
  CRYPTO 2019 (locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability
open scoped BigOperators NNReal

/-! ### Core QROM Game Abstraction and `Cslib.Crypto.Game` Parity -/

/-- A Quantum Random Oracle Model (QROM) Boolean security experiment, represented by its
acceptance probability in `[0, 1]`. -/
@[ext]
structure QromGame where
  /-- Acceptance probability of the experiment in `ℝ≥0`. -/
  prob : ℝ≥0
  /-- Acceptance probability is at most `1`. -/
  prob_le_one : prob ≤ 1

/-- The acceptance probability of a `QromGame` in `ℝ≥0`. -/
def qromSuccProb (G : QromGame) : ℝ≥0 := G.prob

/-- Every `QromGame` accepts with probability at most `1`. -/
theorem qromSuccProb_le_one (G : QromGame) : qromSuccProb G ≤ 1 := by
  exact G.prob_le_one

scoped grind_pattern qromSuccProb_le_one => qromSuccProb G

/-- Real-valued upper bound `qromSuccProb G ≤ 1`. -/
theorem coe_qromSuccProb_le_one (G : QromGame) : (qromSuccProb G : ℝ) ≤ 1 :=
  NNReal.coe_le_one.mpr (qromSuccProb_le_one G)

/-- Construct a `QromGame` from a real acceptance probability `p ∈ [0, 1]`. -/
noncomputable def QromGame.ofReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : QromGame where
  prob := ⟨p, hp0⟩
  prob_le_one := NNReal.coe_le_coe.mp hp1

/-- The `ℝ≥0` success probability of `QromGame.ofReal p hp0 hp1` is `⟨p, hp0⟩`. -/
@[simp, scoped grind =]
theorem qromSuccProb_ofReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    qromSuccProb (QromGame.ofReal p hp0 hp1) = ⟨p, hp0⟩ := by
  rfl

/-- Real-valued success probability of `QromGame.ofReal p hp0 hp1`. -/
@[scoped grind =]
theorem coe_qromSuccProb_ofReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (qromSuccProb (QromGame.ofReal p hp0 hp1) : ℝ) = p := by
  rfl

/-- Lift any classical `Game` into `QromGame`, preserving its acceptance probability. -/
noncomputable def QromGame.ofGame (g : Game) : QromGame where
  prob := Game.succProbability g
  prob_le_one := Game.succProbability_le_one g

/-- The acceptance probability of `QromGame.ofGame g` equals `Game.succProbability g`. -/
@[simp, scoped grind =]
theorem qromSuccProb_ofGame (g : Game) :
    qromSuccProb (QromGame.ofGame g) = Game.succProbability g := by
  rfl

/-- The always-failing `QromGame` with acceptance probability `0` (counterpart of
`PMF.pure false`). -/
def QromGame.fail : QromGame where
  prob := 0
  prob_le_one := zero_le_one

/-- `QromGame.fail` has acceptance probability `0`. -/
@[simp, scoped grind =]
theorem qromSuccProb_fail : qromSuccProb QromGame.fail = 0 := by
  rfl

/-- Lower a `QromGame` to a classical `Game = PMF Bool` via a biased coin with success probability
`qromSuccProb G`. -/
noncomputable def QromGame.toGame (G : QromGame) : Game :=
  Cslib.Probability.PMF.coin
    ⟨(qromSuccProb G : ℝ), (qromSuccProb G).coe_nonneg, coe_qromSuccProb_le_one G⟩

/-- `QromGame.toGame` preserves `Game.succProbability` identically. -/
@[simp, scoped grind =]
theorem succProbability_toGame (G : QromGame) :
    Game.succProbability G.toGame = qromSuccProb G := by
  rw [QromGame.toGame, Game.succProbability, Cslib.Probability.PMF.coin_apply, ite_eq_left rfl,
    ENNReal.ofReal_coe_nnreal, ENNReal.toNNReal_coe]

/-- `QromGame.toGame` and `QromGame.ofGame` are left-inverses on `Game`. -/
@[simp, scoped grind =]
theorem toGame_ofGame (g : Game) : (QromGame.ofGame g).toGame = g := by
  ext b
  have htrue : (QromGame.ofGame g).toGame true = g true := by
    rw [← ENNReal.coe_toNNReal ((QromGame.ofGame g).toGame.apply_ne_top true),
      ← ENNReal.coe_toNNReal (g.apply_ne_top true)]
    exact congrArg (fun x : ℝ≥0 => (x : ENNReal)) (succProbability_toGame (QromGame.ofGame g))
  cases b
  · have hfail : Game.failProbability (QromGame.ofGame g).toGame = Game.failProbability g := by
      rw [Game.failProbability_eq, Game.failProbability_eq, succProbability_toGame,
        qromSuccProb_ofGame]
    rw [← ENNReal.coe_toNNReal ((QromGame.ofGame g).toGame.apply_ne_top false),
      ← ENNReal.coe_toNNReal (g.apply_ne_top false)]
    exact congrArg (fun x : ℝ≥0 => (x : ENNReal)) hfail
  · exact htrue

/-- `QromGame.ofGame` and `QromGame.toGame` are right-inverses on `QromGame`. -/
@[simp, scoped grind =]
theorem ofGame_toGame (G : QromGame) : QromGame.ofGame G.toGame = G := by
  apply QromGame.ext
  exact succProbability_toGame G

/-- `QromGame.fail` lowers to `PMF.pure false`. -/
@[simp, scoped grind =]
theorem toGame_fail : QromGame.fail.toGame = PMF.pure false := by
  have h : QromGame.fail = QromGame.ofGame (PMF.pure false) := by
    apply QromGame.ext
    simp [QromGame.fail, QromGame.ofGame, Game.succProbability]
  rw [h, toGame_ofGame]

/-- The distinguishing advantage between two QROM games is the `ℝ≥0` absolute difference of their
acceptance probabilities. -/
-- game-spelling: exempt[bespoke-advantage-def] (canonical QROM advantage bridged to Game)
def qromAdvantage (G₁ G₂ : QromGame) : ℝ≥0 :=
  nnDist (qromSuccProb G₁) (qromSuccProb G₂)

/-- As a real number, `qromAdvantage` is the absolute difference of acceptance probabilities. -/
@[scoped grind =]
theorem coe_qromAdvantage (G₁ G₂ : QromGame) :
    (qromAdvantage G₁ G₂ : ℝ) = |(qromSuccProb G₁ : ℝ) - (qromSuccProb G₂ : ℝ)| := by
  rw [qromAdvantage, coe_nnDist, NNReal.dist_eq]

/-- `QromGame.toGame` preserves distinguishing advantage identically. -/
@[simp, scoped grind =]
theorem advantage_toGame (G₁ G₂ : QromGame) :
    Game.advantage G₁.toGame G₂.toGame = qromAdvantage G₁ G₂ := by
  rw [Game.advantage, qromAdvantage, succProbability_toGame, succProbability_toGame]

/-- `QromGame.ofGame` preserves `Game.advantage` identically. -/
@[simp, scoped grind =]
theorem qromAdvantage_ofGame (g₁ g₂ : Game) :
    qromAdvantage (QromGame.ofGame g₁) (QromGame.ofGame g₂) = Game.advantage g₁ g₂ := by
  rfl

/-- Equal QROM games have zero distinguishing advantage. -/
@[simp, scoped grind =]
theorem qromAdvantage_self (G : QromGame) : qromAdvantage G G = 0 := by
  exact nnDist_self _

/-- Swapping two QROM games preserves their distinguishing advantage. -/
theorem qromAdvantage_comm (G₁ G₂ : QromGame) : qromAdvantage G₁ G₂ = qromAdvantage G₂ G₁ := by
  exact nnDist_comm _ _

/-- Distinguishing advantage between QROM games is at most `1`. -/
theorem qromAdvantage_le_one (G₁ G₂ : QromGame) : qromAdvantage G₁ G₂ ≤ 1 := by
  rw [← advantage_toGame]
  exact Game.advantage_le_one G₁.toGame G₂.toGame

scoped grind_pattern qromAdvantage_le_one => qromAdvantage G₁ G₂

/-- Comparing a QROM game with `QromGame.fail` measures its acceptance probability. -/
@[simp, scoped grind =]
theorem qromAdvantage_fail_right (G : QromGame) :
    qromAdvantage G QromGame.fail = qromSuccProb G := by
  rw [← advantage_toGame, toGame_fail, Game.advantage_pure_false, succProbability_toGame]

/-- Comparing `QromGame.fail` on the left with a QROM game measures its acceptance probability. -/
@[simp, scoped grind =]
theorem qromAdvantage_fail_left (G : QromGame) :
    qromAdvantage QromGame.fail G = qromSuccProb G :=
  (qromAdvantage_comm _ _).trans (qromAdvantage_fail_right G)

/-- **Elementary QROM game-hopping triangle inequality**. -/
theorem qromAdvantage_triangle (G₁ G₂ G₃ : QromGame) :
    qromAdvantage G₁ G₃ ≤ qromAdvantage G₁ G₂ + qromAdvantage G₂ G₃ := by
  exact nnDist_triangle _ _ _

/-- **Finite multi-hop telescoping bound** over `ℕ`-indexed QROM hybrids. -/
theorem qromAdvantage_hybrid_le_sum (G : ℕ → QromGame) (hops : ℕ) :
    qromAdvantage (G 0) (G hops) ≤ ∑ i ∈ range hops, qromAdvantage (G i) (G (i + 1)) := by
  induction hops with
  | zero => simp only [qromAdvantage_self, range_zero, sum_empty, le_rfl]
  | succ k ih =>
    rw [sum_range_succ]
    exact (qromAdvantage_triangle (G 0) (G k) (G (k + 1))).trans (add_le_add ih le_rfl)

/-- **Finite `Fin`-indexed multi-hop telescoping bound** for `n` QROM game hops. -/
theorem qromAdvantage_fin_le_sum {n : ℕ} (G : Fin (n + 1) → QromGame) :
    qromAdvantage (G 0) (G (Fin.last n)) ≤
      ∑ i : Fin n, qromAdvantage (G i.castSucc) (G i.succ) := by
  induction n with
  | zero =>
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast, qromAdvantage_self]
    exact zero_le
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j => G j.castSucc)
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    have hsucc : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    rw [h0] at hih
    rw [← hsucc]
    refine (qromAdvantage_triangle (G 0) (G (Fin.last k).castSucc) (G (Fin.last k).succ)).trans ?_
    exact add_le_add hih le_rfl

/-- **Exact hop**: equal `ℝ≥0` success probabilities give zero `qromAdvantage`. -/
theorem qromAdvantage_eq_zero_of_succProb_eq {G₁ G₂ : QromGame}
    (h : qromSuccProb G₁ = qromSuccProb G₂) : qromAdvantage G₁ G₂ = 0 := by
  rw [qromAdvantage, h, nnDist_self]

/-- **Exact hop (real-valued)**: equal real success probabilities give zero `qromAdvantage`. -/
theorem qromAdvantage_eq_zero_of_coe_succProb_eq {G₁ G₂ : QromGame}
    (h : (qromSuccProb G₁ : ℝ) = (qromSuccProb G₂ : ℝ)) : qromAdvantage G₁ G₂ = 0 :=
  qromAdvantage_eq_zero_of_succProb_eq (NNReal.coe_injective h)

/-- Left congruence of `qromAdvantage` along equal success probabilities. -/
theorem qromAdvantage_congr_left {G₁ G₁' G₂ : QromGame}
    (h : qromSuccProb G₁ = qromSuccProb G₁') : qromAdvantage G₁ G₂ = qromAdvantage G₁' G₂ := by
  rw [qromAdvantage, qromAdvantage, h]

/-- Right congruence of `qromAdvantage` along equal success probabilities. -/
theorem qromAdvantage_congr_right {G₁ G₂ G₂' : QromGame}
    (h : qromSuccProb G₂ = qromSuccProb G₂') : qromAdvantage G₁ G₂ = qromAdvantage G₁ G₂' := by
  rw [qromAdvantage, qromAdvantage, h]

/-- Real-valued characterization of a `qromAdvantage` upper bound in `ℝ≥0`. -/
theorem qromAdvantage_le_iff_abs_sub_le {G₁ G₂ : QromGame} {ε : ℝ≥0} :
    qromAdvantage G₁ G₂ ≤ ε ↔ |(qromSuccProb G₁ : ℝ) - (qromSuccProb G₂ : ℝ)| ≤ (ε : ℝ) := by
  rw [← NNReal.coe_le_coe, coe_qromAdvantage]

/-- Real-valued characterization of `(qromAdvantage G₁ G₂ : ℝ) ≤ ε`. -/
theorem coe_qromAdvantage_le_iff {G₁ G₂ : QromGame} {ε : ℝ} :
    (qromAdvantage G₁ G₂ : ℝ) ≤ ε ↔ |(qromSuccProb G₁ : ℝ) - (qromSuccProb G₂ : ℝ)| ≤ ε := by
  rw [coe_qromAdvantage]

/-- One-sided transfer of acceptance probability across a QROM game hop. -/
theorem qromSuccProb_le_add_qromAdvantage (G₁ G₂ : QromGame) :
    qromSuccProb G₁ ≤ qromSuccProb G₂ + qromAdvantage G₁ G₂ := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_qromAdvantage]
  exact sub_le_iff_le_add'.mp (le_abs_self _)

/-- A `≈[ε]` hop between real QROM success probabilities is equivalent to a real `qromAdvantage`
bound. -/
theorem qromApproxEq_iff_coe_advantage_le {G₁ G₂ : QromGame} {ε : ℝ} :
    (qromSuccProb G₁ : ℝ) ≈[ε] (qromSuccProb G₂ : ℝ) ↔ (qromAdvantage G₁ G₂ : ℝ) ≤ ε := by
  rw [ApproxEq, coe_qromAdvantage]

/-- Lift an `ℝ≥0` `qromAdvantage` bound to a `≈[ε]` hop for `calc` chains. -/
theorem qromApproxEq_of_advantage_le {G₁ G₂ : QromGame} {ε : ℝ≥0}
    (h : qromAdvantage G₁ G₂ ≤ ε) :
    (qromSuccProb G₁ : ℝ) ≈[ε] (qromSuccProb G₂ : ℝ) :=
  qromApproxEq_iff_coe_advantage_le.mpr (NNReal.coe_le_coe.mpr h)

/-- Close an `ℝ≥0` `qromAdvantage` bound from a `≈[δ]` `calc` chain. -/
theorem qromAdvantage_le_of_approxEq {G₁ G₂ : QromGame} {δ : ℝ} {ε : ℝ≥0}
    (h : (qromSuccProb G₁ : ℝ) ≈[δ] (qromSuccProb G₂ : ℝ))
    (hδ : δ ≤ ε := by exact_mod_cast le_rfl) :
    qromAdvantage G₁ G₂ ≤ ε :=
  NNReal.coe_le_coe.mp ((qromApproxEq_iff_coe_advantage_le.mp h).trans hδ)

/-- Asymptotic `Game.Indistinguishable` on lowered `QromGame`s is equivalent to negligible
`qromAdvantage`. -/
theorem indistinguishable_toGame_iff {Adversary : Type*}
    (G₁ G₂ : Adversary → ℕ → QromGame) (Admissible : Adversary → Prop) :
    Game.Indistinguishable (fun A n => (G₁ A n).toGame) (fun A n => (G₂ A n).toGame) Admissible ↔
      ∀ A, Admissible A → Negligible (fun n => qromAdvantage (G₁ A n) (G₂ A n)) := by
  simp only [Game.Indistinguishable, advantage_toGame]

/-- Asymptotic one-sided `Game.Indistinguishable` against `PMF.pure false` on a lowered
`QromGame` family is equivalent to negligible `qromSuccProb`. -/
theorem indistinguishable_toGame_pure_false_iff {Adversary : Type*}
    (G : Adversary → ℕ → QromGame) (Admissible : Adversary → Prop) :
    Game.Indistinguishable (fun A n => (G A n).toGame) (fun _ _ => PMF.pure false) Admissible ↔
      ∀ A, Admissible A → Negligible (fun n => qromSuccProb (G A n)) := by
  simp only [Game.indistinguishable_pure_false_iff, succProbability_toGame]

/-! ### Private Scaling and Normalization Helpers for Subnormalized States (`‖A.init‖ ≤ 1`) -/

private theorem measureProb_le_one_of_norm_le_one {κ : Type*} [Fintype κ]
    {ψ : EuclideanSpace ℂ κ} (hψ : ‖ψ‖ ≤ 1) (acc : Finset κ) :
    measureProb ψ acc ≤ 1 :=
  (measureProb_le_measureProb_univ ψ acc).trans (by
    rw [measureProb_univ]
    nlinarith [norm_nonneg ψ])

private theorem expect_measureProb_le_one {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (ψ : Ω → EuclideanSpace ℂ κ) (hψ : ∀ ω, ‖ψ ω‖ ≤ 1) (acc : Ω → Finset κ) :
    (𝔼 ω : Ω, measureProb (ψ ω) (acc ω)) ≤ 1 := by
  rcases isEmpty_or_nonempty Ω with _ | _
  · simp only [Finset.univ_eq_empty, expect_empty, zero_le_one]
  · exact (expect_le_expect fun ω _ => measureProb_le_one_of_norm_le_one (hψ ω) (acc ω)).trans_eq
      (Fintype.expect_const (1 : ℝ))

private def scaleAlg {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (c : ℂ) (A : QuantumOracleAlg ι V W) : QuantumOracleAlg ι V W where
  queries := A.queries
  init := c • A.init
  unitary := A.unitary

private theorem runValue_smul {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (c : ℂ) (init : ValueState ι V W) (H : ι → α) :
    ∀ t, runValue step U (c • init) H t = c • runValue step U init H t
  | 0 => map_smul (U 0) c init
  | t + 1 => by
    rw [runValue, runValue, runValue_smul step U c init H t, map_smul, map_smul]

private theorem scaleAlg_runAt {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (c : ℂ) (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) :
    (scaleAlg c A).runAt step H t = c • A.runAt step H t :=
  runValue_smul step A.unitary c A.init H t

private theorem scaleAlg_run {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (c : ℂ) (A : QuantumOracleAlg ι V W) (H : ι → α) :
    (scaleAlg c A).run step H = c • A.run step H :=
  scaleAlg_runAt step c A H A.queries

private theorem runPunctured_scaleAlg {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (c : ℂ) (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    ∀ t, runPunctured step (scaleAlg c A) H S t = c • runPunctured step A H S t
  | 0 => by
    dsimp only [runPunctured, scaleAlg]
    exact map_smul (A.unitary 0) c A.init
  | t + 1 => by
    rw [runPunctured, runPunctured, runPunctured_scaleAlg step c A H S t]
    dsimp only [scaleAlg]
    rw [map_smul, map_smul, map_smul]

private theorem extractProb_scaleAlg {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (c : ℂ) (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    extractProb step (scaleAlg c A) H S = ‖c‖ ^ 2 * extractProb step A H S := by
  unfold extractProb
  have hq : (scaleAlg c A).queries = A.queries := rfl
  rw [hq]
  split_ifs
  · simp only [mul_zero]
  · simp only [scaleAlg_runAt, map_smul, norm_smul, mul_pow, ← mul_sum]
    ring

private theorem semiClassicalFindProb_scaleAlg {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (c : ℂ) (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    semiClassicalFindProb step (scaleAlg c A) H S =
      ‖c‖ ^ 2 * semiClassicalFindProb step A H S := by
  unfold semiClassicalFindProb
  change (∑ t ∈ range A.queries, ‖setQueryProj S (runPunctured step (scaleAlg c A) H S t)‖ ^ 2) = _
  simp only [runPunctured_scaleAlg, map_smul, norm_smul, mul_pow, ← mul_sum]

private theorem norm_scaleAlg_inv {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (A : QuantumOracleAlg ι V W) (h0 : ‖A.init‖ ≠ 0) :
    ‖(scaleAlg (((‖A.init‖⁻¹ : ℝ) : ℂ)) A).init‖ = 1 := by
  simp only [scaleAlg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]

private theorem measureProb_run_eq_norm_sq_mul_normalized {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (h0 : ‖A.init‖ ≠ 0) (H : ι → α) (acc : Finset (ι × V × W)) :
    measureProb (A.run step H) acc =
      ‖A.init‖ ^ 2 * measureProb ((scaleAlg (((‖A.init‖⁻¹ : ℝ) : ℂ)) A).run step H) acc := by
  rw [scaleAlg_run, measureProb_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 h0), one_mul]

private theorem norm_stdJointRun {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) (t : ℕ) :
    ‖stdJointRun A t‖ = ‖A.init‖ := by
  classical
  rw [stdJointRun_eq_decompAll_compJointRun, decompAll.norm_map, norm_compJointRun]

/-! ### Concrete QROM Game Constructors and Exact Hops -/

section ConcreteGames

/-- QROM game measuring a subnormalized quantum state `ψ` (`‖ψ‖ ≤ 1`) against acceptance set
`acc`. -/
noncomputable def stateQromGame {κ : Type*} [Fintype κ]
    (ψ : EuclideanSpace ℂ κ) (hψ : ‖ψ‖ ≤ 1) (acc : Finset κ) : QromGame :=
  QromGame.ofReal (measureProb ψ acc) (measureProb_nonneg ψ acc)
    (measureProb_le_one_of_norm_le_one hψ acc)

/-- Real-valued acceptance probability of `stateQromGame`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_stateQromGame {κ : Type*} [Fintype κ]
    (ψ : EuclideanSpace ℂ κ) (hψ : ‖ψ‖ ≤ 1) (acc : Finset κ) :
    (qromSuccProb (stateQromGame ψ hψ acc) : ℝ) = measureProb ψ acc := by
  rfl

/-- **Exact state-equivalence hop**: states with identical amplitudes on `acc` have zero
`qromAdvantage`. -/
theorem qromAdvantage_stateQromGame_eq_zero {κ : Type*} [Fintype κ]
    {ψ₁ ψ₂ : EuclideanSpace ℂ κ} (h₁ : ‖ψ₁‖ ≤ 1) (h₂ : ‖ψ₂‖ ≤ 1) (acc : Finset κ)
    (heq : ∀ x ∈ acc, ‖ψ₁.ofLp x‖ = ‖ψ₂.ofLp x‖) :
    qromAdvantage (stateQromGame ψ₁ h₁ acc) (stateQromGame ψ₂ h₂ acc) = 0 := by
  refine qromAdvantage_eq_zero_of_coe_succProb_eq ?_
  simp only [coe_qromSuccProb_stateQromGame, measureProb]
  exact sum_congr rfl fun x hx => by rw [heq x hx]

/-- **State-distance game hop**: unit states `ψ₁, ψ₂` have `qromAdvantage` at most `‖ψ₁ - ψ₂‖`. -/
theorem qromAdvantage_stateQromGame_le_norm_sub {κ : Type*} [Fintype κ]
    {ψ₁ ψ₂ : EuclideanSpace ℂ κ} (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) (acc : Finset κ) :
    (qromAdvantage (stateQromGame ψ₁ h₁.le acc) (stateQromGame ψ₂ h₂.le acc) : ℝ) ≤
      ‖ψ₁ - ψ₂‖ := by
  rw [coe_qromAdvantage, coe_qromSuccProb_stateQromGame, coe_qromSuccProb_stateQromGame]
  exact abs_measureProb_sub_le_norm_sub h₁ h₂ acc

/-- **Exact basis-embedding pushforward hop**: pushing a state along an injection `f` via
`pushState` preserves acceptance probability identically. -/
theorem qromAdvantage_stateQromGame_pushState {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ ≤ 1)
    (P : β → Prop) [DecidablePred P] :
    qromAdvantage
      (stateQromGame (pushState f ψ) ((norm_pushState hf ψ).le.trans hψ) (univ.filter P))
      (stateQromGame ψ hψ (univ.filter fun a => P (f a))) = 0 := by
  refine qromAdvantage_eq_zero_of_coe_succProb_eq ?_
  simp only [coe_qromSuccProb_stateQromGame, measureProb_pushState hf ψ P]

/-- **Exact unitary/isometry equivalence hop**: any linear isometry `U` intertwining the acceptance
projectors `projOutcomes P₁` and `projOutcomes P₂` gives zero `qromAdvantage`. -/
theorem qromAdvantage_stateQromGame_isometry {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ ≤ 1)
    (P₁ : α → Prop) [DecidablePred P₁] (P₂ : β → Prop) [DecidablePred P₂]
    (hcomm : projOutcomes P₂ (U ψ) = U (projOutcomes P₁ ψ)) :
    qromAdvantage
      (stateQromGame (U ψ) ((U.norm_map ψ).le.trans hψ) (univ.filter P₂))
      (stateQromGame ψ hψ (univ.filter P₁)) = 0 := by
  refine qromAdvantage_eq_zero_of_coe_succProb_eq ?_
  simp only [coe_qromSuccProb_stateQromGame, ← norm_projOutcomes_sq, hcomm, U.norm_map]

/-- Fixed-oracle QROM game executing sequential unitary algorithm `A` (`‖A.init‖ ≤ 1`) against
fixed oracle table `H` and accepting on `acc`. -/
noncomputable def fixedOracleGame {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (acc : Finset (ι × V × W)) : QromGame :=
  stateQromGame (A.run step H) ((A.norm_run step H).le.trans hinit) acc

/-- Real-valued acceptance probability of `fixedOracleGame`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_fixedOracleGame {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (acc : Finset (ι × V × W)) :
    (qromSuccProb (fixedOracleGame step A hinit H acc) : ℝ) =
      measureProb (A.run step H) acc := by
  rfl

/-- **Exact fixed-oracle hop**: pointwise equal oracles have zero `qromAdvantage`. -/
theorem qromAdvantage_fixedOracle_eq_zero {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} (heq : ∀ i, G i = H i) (acc : Finset (ι × V × W)) :
    qromAdvantage (fixedOracleGame step A hinit G acc)
      (fixedOracleGame step A hinit H acc) = 0 := by
  have hGH : G = H := funext heq
  subst hGH
  exact qromAdvantage_self _

/-- Joint-distribution QROM game: sample `ω ← μ`, run `A (z ω)` against oracle `H ω`, and test
acceptance in `acc (z ω)`. -/
noncomputable def jointQromGame {Ω Z ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W))
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) : QromGame :=
  QromGame.ofReal
    (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))
    (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _))
    (Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ fun ω hmem =>
      measureProb_le_one_of_norm_le_one (((A (z ω)).norm_run step (H ω)).le.trans (hinit ω hmem)) _)

/-- Real-valued acceptance probability of `jointQromGame`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_jointQromGame {Ω Z ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W))
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) :
    (qromSuccProb (jointQromGame step μ H z A acc hinit) : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)) := by
  rfl

/-- **Exact joint-distribution hop**: oracles agreeing on `μ.support` give zero `qromAdvantage`. -/
theorem qromAdvantage_jointQrom_eq_zero_of_support {Ω Z ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) {G H : Ω → ι → α} (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W))
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (heq : ∀ ω ∈ μ.support, ∀ i, G ω i = H ω i) :
    qromAdvantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) = 0 := by
  refine qromAdvantage_eq_zero_of_coe_succProb_eq ?_
  simp only [coe_qromSuccProb_jointQromGame]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hmem : ω ∈ μ.support
  · rw [show G ω = H ω from funext (heq ω hmem)]
  · have h0 : μ ω = 0 := by
      rw [PMF.mem_support_iff, not_not] at hmem
      exact hmem
    simp only [h0, ENNReal.toReal_zero, zero_mul]

/-- Random-oracle QROM game: sample an oracle `G ω` from `ν : PMF Ω` independently of `A` and
`acc`, execute `A` against `G ω`, and accept on `acc`. -/
noncomputable abbrev randOracleGame {Ω ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (ν : PMF Ω) (G : Ω → ι → α) (acc : Finset (ι × V × W)) : QromGame :=
  jointQromGame step ν G (fun _ => ()) (fun _ => A) (fun _ => acc) (fun _ _ => hinit)

/-- Constant-oracle averaging equals the fixed-oracle game. -/
theorem qromSuccProb_randOracle_const {Ω ι V W α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (ν : PMF Ω) (H : ι → α) (acc : Finset (ι × V × W)) :
    qromSuccProb (randOracleGame step A hinit ν (fun _ => H) acc) =
      qromSuccProb (fixedOracleGame step A hinit H acc) := by
  apply NNReal.coe_injective
  rw [coe_qromSuccProb_jointQromGame, coe_qromSuccProb_fixedOracleGame,
    Cslib.Probability.PMF.sum_toReal_mul_const]

/-- Uniform QROM game executing `A` for `t` queries against a uniformly random oracle `H : ι → α`
and testing the (possibly oracle-dependent) acceptance set `acc H`. -/
noncomputable def uniformROGameAt {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (acc : (ι → α) → Finset (ι × V × W)) : QromGame :=
  QromGame.ofReal
    (𝔼 H : ι → α, measureProb (A.runAt step H t) (acc H))
    (expect_nonneg fun _ _ => measureProb_nonneg _ _)
    (expect_measureProb_le_one (fun H => A.runAt step H t)
      (fun H => (A.norm_runAt step H t).le.trans hinit) acc)

/-- Uniform QROM game executing `A` for all `A.queries` queries against a uniformly random oracle
`H : ι → α` and accepting on `acc H`. -/
noncomputable abbrev uniformROGame {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (acc : (ι → α) → Finset (ι × V × W)) : QromGame :=
  uniformROGameAt step A hinit A.queries acc

/-- Real-valued acceptance probability of `uniformROGameAt`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_uniformROGameAt {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (acc : (ι → α) → Finset (ι × V × W)) :
    (qromSuccProb (uniformROGameAt step A hinit t acc) : ℝ) =
      𝔼 H : ι → α, measureProb (A.runAt step H t) (acc H) := by
  rfl

/-- Exact equality between `uniformROGame` (for a fixed acceptance set `acc`) and `randOracleGame`
under `PMF.uniformOfFintype (ι → α)`. -/
theorem qromSuccProb_uniformRO_eq_randOracle {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1) (acc : Finset (ι × V × W)) :
    qromSuccProb (uniformROGame step A hinit (fun _ => acc)) =
      qromSuccProb (randOracleGame step A hinit (PMF.uniformOfFintype (ι → α)) id acc) := by
  apply NNReal.coe_injective
  simp only [coe_qromSuccProb_uniformROGameAt, coe_qromSuccProb_jointQromGame, id_eq,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum, QuantumOracleAlg.run]

/-- **Exact uniform-to-PMF hop**: switching between uniform expectation (`uniformROGame`) and
`PMF.uniformOfFintype` (`randOracleGame`) has zero `qromAdvantage`. -/
theorem qromAdvantage_uniformRO_randOracle_eq_zero {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α] [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1) (acc : Finset (ι × V × W)) :
    qromAdvantage
      (uniformROGame step A hinit (fun _ => acc))
      (randOracleGame step A hinit (PMF.uniformOfFintype (ι → α)) id acc) = 0 :=
  qromAdvantage_eq_zero_of_succProb_eq (qromSuccProb_uniformRO_eq_randOracle step A hinit acc)

/-- Real salted shared-RO game: sample uniform `H : ι → α` and uniform salts `s : Fin τ → ι₀`,
pass `y_j = H (emb (j, s j))` to `A`, and run `A y` against `H`. -/
noncomputable def saltedRORealGame {τ : ℕ} {ι₀ ι V W α : Type*}
    [Fintype ι₀] [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W))
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) : QromGame :=
  QromGame.ofReal
    (𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀,
      measureProb ((A (fun j => H (emb (j, s j)))).run step H)
        (acc (fun j => H (emb (j, s j)))))
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => measureProb_nonneg _ _)
    (by
      rcases isEmpty_or_nonempty (ι → α) with _ | _
      · simp only [Finset.univ_eq_empty, expect_empty, zero_le_one]
      · exact (expect_le_expect fun H _ =>
          expect_measureProb_le_one
            (fun s : Fin τ → ι₀ => (A (fun j => H (emb (j, s j)))).run step H)
            (fun s => ((A _).norm_run step H).le.trans (hinit _))
            (fun s => acc (fun j => H (emb (j, s j))))).trans_eq (Fintype.expect_const (1 : ℝ)))

/-- Real-valued acceptance probability of `saltedRORealGame`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_saltedRORealGame {τ : ℕ} {ι₀ ι V W α : Type*}
    [Fintype ι₀] [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W))
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) :
    (qromSuccProb (saltedRORealGame emb step A acc hinit) : ℝ) =
      𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀,
        measureProb ((A (fun j => H (emb (j, s j)))).run step H)
          (acc (fun j => H (emb (j, s j)))) := by
  rfl

/-- Ideal salted shared-RO game: sample uniform `H : ι → α` and fresh independent uniform outputs
`y : Fin τ → α`, and run `A y` against `H`. -/
noncomputable def saltedROIdealGame {τ : ℕ} {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W))
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) : QromGame :=
  QromGame.ofReal
    (𝔼 H : ι → α, 𝔼 y : Fin τ → α, measureProb ((A y).run step H) (acc y))
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => measureProb_nonneg _ _)
    (by
      rcases isEmpty_or_nonempty (ι → α) with _ | _
      · simp only [Finset.univ_eq_empty, expect_empty, zero_le_one]
      · exact (expect_le_expect fun H _ =>
          expect_measureProb_le_one
            (fun y : Fin τ → α => (A y).run step H)
            (fun y => ((A y).norm_run step H).le.trans (hinit y))
            acc).trans_eq (Fintype.expect_const (1 : ℝ)))

/-- Real-valued acceptance probability of `saltedROIdealGame`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_saltedROIdealGame {τ : ℕ} {ι V W α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [Fintype α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W))
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) :
    (qromSuccProb (saltedROIdealGame step A acc hinit) : ℝ) =
      𝔼 H : ι → α, 𝔼 y : Fin τ → α, measureProb ((A y).run step H) (acc y) := by
  rfl

end ConcreteGames

/-! ### Standard and Target-Hiding O2H Game Hops (`[AHU2019]`) -/

section O2HHops

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Nonnegative O2H extraction probability `P_guess ∈ ℝ≥0` of `o2hExtractor A t` hitting `S`
against `H`. -/
noncomputable def qromExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) : ℝ≥0 :=
  ⟨extractProb step A H S, extractProb_nonneg step A H S⟩

/-- Real coercion of `qromExtractProb`. -/
@[simp, scoped grind =]
theorem coe_qromExtractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    (qromExtractProb step A H S : ℝ) = extractProb step A H S := by
  rfl

/-- For subnormalized initial state `‖A.init‖ ≤ 1`, `qromExtractProb` is at most `1`. -/
theorem qromExtractProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1) (H : ι → α) (S : Finset ι) :
    qromExtractProb step A H S ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromExtractProb]
  unfold extractProb
  split_ifs with hq
  · exact zero_le_one
  · have hqpos : (0 : ℝ) < A.queries := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    calc (A.queries : ℝ)⁻¹ * ∑ t ∈ range A.queries, ‖setQueryProj S (A.runAt step H t)‖ ^ 2
        ≤ (A.queries : ℝ)⁻¹ * ∑ _t ∈ range A.queries, (1 : ℝ) := by
          gcongr with t _
          rw [norm_sq_setQueryProj_eq_measureProb]
          exact measureProb_le_one_of_norm_le_one ((A.norm_runAt step H t).le.trans hinit) _
      _ = 1 := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hqpos.ne']

/-- Nonnegative expected O2H extraction probability over a joint distribution `μ : PMF Ω`. -/
noncomputable def qromJointExtractProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) : ℝ≥0 :=
  ⟨∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (H ω) (S ω),
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (extractProb_nonneg ..)⟩

/-- Real coercion of `qromJointExtractProb`. -/
@[simp, scoped grind =]
theorem coe_qromJointExtractProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) :
    (qromJointExtractProb step μ H S z A : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (H ω) (S ω) := by
  rfl

/-- For subnormalized initial states on `μ.support`, `qromJointExtractProb` is at most `1`. -/
theorem qromJointExtractProb_le_one [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) :
    qromJointExtractProb step μ H S z A ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromJointExtractProb]
  exact Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ fun ω hmem =>
    NNReal.coe_le_one.mpr (qromExtractProb_le_one step (A (z ω)) (hinit ω hmem) (H ω) (S ω))

private theorem o2h_deterministic_prob_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) * Real.sqrt (extractProb step A H S) := by
  by_cases h0 : ‖A.init‖ = 0
  · have hrun (K : ι → α) : A.run step K = 0 := norm_eq_zero.mp ((A.norm_run step K).trans h0)
    simp only [hrun, measureProb, WithLp.ofLp_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      sum_const_zero, sub_self, abs_zero]
    positivity
  · let A' := scaleAlg (((‖A.init‖⁻¹ : ℝ) : ℂ)) A
    have hdet := o2h_deterministic_prob step A' (norm_scaleAlg_inv A h0) hagree acc
    have hex : extractProb step A' H S = ‖A.init‖⁻¹ ^ 2 * extractProb step A H S := by
      rw [extractProb_scaleAlg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hsqrt : Real.sqrt (extractProb step A' H S) =
        ‖A.init‖⁻¹ * Real.sqrt (extractProb step A H S) := by
      rw [hex, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg _))]
    rw [measureProb_run_eq_norm_sq_mul_normalized step A h0 G acc,
      measureProb_run_eq_norm_sq_mul_normalized step A h0 H acc,
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc ‖A.init‖ ^ 2 * |measureProb (A'.run step G) acc - measureProb (A'.run step H) acc|
        ≤ ‖A.init‖ ^ 2 * (2 * (A.queries : ℝ) * Real.sqrt (extractProb step A' H S)) :=
          mul_le_mul_of_nonneg_left hdet (sq_nonneg _)
      _ = ‖A.init‖ * (2 * (A.queries : ℝ) * Real.sqrt (extractProb step A H S)) := by
          rw [hsqrt, sq]
          field_simp [h0]
      _ ≤ 1 * (2 * (A.queries : ℝ) * Real.sqrt (extractProb step A H S)) :=
          mul_le_mul_of_nonneg_right hinit (by positivity)
      _ = 2 * (A.queries : ℝ) * Real.sqrt (extractProb step A H S) := one_mul _

/-- **Deterministic standard O2H game hop (`[AHU2019]`)**:
reprogramming `H` to `G` inside `S` shifts any subnormalized `q`-query algorithm by at most
`2 * q * √(qromExtractProb step A H S)` in `ℝ≥0`. -/
theorem qromAdvantage_o2h_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    qromAdvantage (fixedOracleGame step A hinit G acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * (A.queries : ℝ≥0) * NNReal.sqrt (qromExtractProb step A H S) := by
  rw [qromAdvantage_le_iff_abs_sub_le]
  simpa only [coe_qromSuccProb_fixedOracleGame, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast, Real.coe_sqrt, coe_qromExtractProb] using
    o2h_deterministic_prob_le_one step A hinit hagree acc

/-- **General probabilistic standard O2H game hop (`[AHU2019]`, linear form)**:
for any joint distribution `μ : PMF Ω` with `G ω = H ω` outside `S ω` and `(A (z ω)).queries ≤ q`,
`qromAdvantage G_G G_H ≤ 2 * q * √(qromJointExtractProb step μ H S z A)` in `ℝ≥0`. -/
theorem qromAdvantage_o2h_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    qromAdvantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      2 * (q : ℝ≥0) * NNReal.sqrt (qromJointExtractProb step μ H S z A) := by
  rw [qromAdvantage_le_iff_abs_sub_le]
  simp only [coe_qromSuccProb_jointQromGame, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    Real.coe_sqrt, coe_qromJointExtractProb]
  exact abs_sum_pmf_sub_le_mul_sqrt μ _ _ (fun ω => extractProb step (A (z ω)) (H ω) (S ω))
    (2 * (q : ℝ)) (by positivity) (fun _ => extractProb_nonneg ..) fun ω hmem => by
      have hdet := o2h_deterministic_prob_le_one step (A (z ω)) (hinit ω hmem)
        (hagree ω hmem) (acc (z ω))
      have hqR : ((A (z ω)).queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hq ω hmem)
      exact hdet.trans (by gcongr)

/-- **General probabilistic standard O2H game hop (`[AHU2019]`, outer square-root form)**:
`nnDist (√(qromSuccProb G_G)) (√(qromSuccProb G_H)) ≤ 2 * q * √(qromJointExtractProb ...)` in
`ℝ≥0`. -/
theorem qromSqrtDist_o2h_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    nnDist (NNReal.sqrt (qromSuccProb (jointQromGame step μ G z A acc hinit)))
      (NNReal.sqrt (qromSuccProb (jointQromGame step μ H z A acc hinit))) ≤
      2 * (q : ℝ≥0) * NNReal.sqrt (qromJointExtractProb step μ H S z A) := by
  rw [← NNReal.coe_le_coe, coe_nnDist, NNReal.dist_eq]
  simpa only [Real.coe_sqrt, coe_qromSuccProb_jointQromGame, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast, coe_qromJointExtractProb] using
    o2h_standard_sqrt step μ G H S z A acc q hq hagree

/-- **Multi-target O2H hiding game hop (`[AHU2019]`)**:
reprogramming fixed base oracle `H` on random target sets `S ω` (`ω ← ν`) with marginal hit
probability `≤ δ` shifts any subnormalized `q`-query algorithm by at most `2 * q * √δ` in `ℝ≥0`. -/
theorem qromAdvantage_o2h_multi_target_hiding [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (ν : PMF Ω) (G : Ω → ι → α) (S : Ω → Finset ι)
    (hagree : ∀ ω ∈ ν.support, ∀ i ∉ S ω, G ω i = H i)
    {δ : ℝ≥0}
    (hmarg : ∀ i : ι, (∑ ω : Ω, if i ∈ S ω then (ν ω).toReal else 0) ≤ (δ : ℝ))
    (acc : Finset (ι × V × W)) :
    qromAdvantage (randOracleGame step A hinit ν G acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * (A.queries : ℝ≥0) * NNReal.sqrt δ := by
  rw [qromAdvantage_le_iff_abs_sub_le]
  simp only [coe_qromSuccProb_jointQromGame, coe_qromSuccProb_fixedOracleGame,
    NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt]
  by_cases h0 : ‖A.init‖ = 0
  · have hrun (K : ι → α) : A.run step K = 0 := norm_eq_zero.mp ((A.norm_run step K).trans h0)
    simp only [hrun, measureProb, WithLp.ofLp_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      sum_const_zero, mul_zero, sub_self, abs_zero]
    positivity
  · let A' := scaleAlg (((‖A.init‖⁻¹ : ℝ) : ℂ)) A
    have hbound := o2h_multi_target_hiding step A' (norm_scaleAlg_inv A h0) H ν G S hagree hmarg acc
    have hsum :
        (∑ ω : Ω, (ν ω).toReal * measureProb (A.run step (G ω)) acc) -
            measureProb (A.run step H) acc =
          ‖A.init‖ ^ 2 * ((∑ ω : Ω, (ν ω).toReal * measureProb (A'.run step (G ω)) acc) -
            measureProb (A'.run step H) acc) := by
      simp_rw [measureProb_run_eq_norm_sq_mul_normalized step A h0 _ acc]
      rw [mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [hsum, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc ‖A.init‖ ^ 2 * |(∑ ω : Ω, (ν ω).toReal * measureProb (A'.run step (G ω)) acc) -
            measureProb (A'.run step H) acc|
        ≤ ‖A.init‖ ^ 2 * (2 * (A.queries : ℝ) * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ ≤ 1 * (2 * (A.queries : ℝ) * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg A.init]) (by positivity)
      _ = 2 * (A.queries : ℝ) * Real.sqrt δ := one_mul _

/-- **Single-target uniform O2H hiding game hop (`[AHU2019]`)**:
reprogramming `H` at a uniformly random point `x : ι` shifts any subnormalized `q`-query algorithm
by at most `2 * q / √|ι|` in `ℝ≥0`. -/
theorem qromAdvantage_o2h_single_target_hiding [Nonempty ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (v : ι → α) (acc : Finset (ι × V × W)) :
    qromAdvantage
      (randOracleGame step A hinit (PMF.uniformOfFintype ι)
        (fun x => Function.update H x (v x)) acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * (A.queries : ℝ≥0) / NNReal.sqrt (Fintype.card ι) := by
  have hmarg (i : ι) :
      (∑ x : ι, if i ∈ ({x} : Finset ι) then (PMF.uniformOfFintype ι x).toReal else 0) ≤
        ((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [sum_eq_single i
      (fun x _ hxi => by simp only [mem_singleton, Ne.symm hxi, ↓reduceIte])
      (fun h => absurd (mem_univ i) h)]
    simp only [mem_singleton, ↓reduceIte, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, NNReal.coe_inv, NNReal.coe_natCast, le_rfl]
  have h := qromAdvantage_o2h_multi_target_hiding step A hinit H (PMF.uniformOfFintype ι)
    (fun x => Function.update H x (v x)) (fun x => {x})
    (fun x _ i hi => Function.update_of_ne (fun h => hi (mem_singleton.mpr h)) _ _) hmarg acc
  exact h.trans_eq (by rw [NNReal.sqrt_inv, div_eq_mul_inv])

omit [DecidableEq ι] in
/-- **Salted multi-target O2H hiding game hop (`[AHU2019]`, zero `√τ` loss)**:
simultaneously reprogramming `H` at `τ` independent uniform secrets embedded via
`emb : Fin τ × ι₀ ↪ ι` shifts any static `q`-query algorithm by at most `2 * q / √|ι₀|` in
`ℝ≥0`. -/
theorem qromAdvantage_o2h_salted_embedded_hiding {τ : ℕ} {ι₀ : Type*} [Fintype ι₀] [Nonempty ι₀]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (G : (Fin τ → ι₀) → ι → α)
    (hagree : ∀ s : Fin τ → ι₀, ∀ i : ι, (∀ j : Fin τ, emb (j, s j) ≠ i) → G s i = H i)
    (acc : Finset (ι × V × W)) :
    qromAdvantage
      (randOracleGame step A hinit (PMF.uniformOfFintype (Fin τ → ι₀)) G acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * (A.queries : ℝ≥0) / NNReal.sqrt (Fintype.card ι₀) := by
  rw [qromAdvantage_le_iff_abs_sub_le]
  simp only [coe_qromSuccProb_jointQromGame, coe_qromSuccProb_fixedOracleGame,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt]
  by_cases h0 : ‖A.init‖ = 0
  · have hrun (K : ι → α) : A.run step K = 0 := norm_eq_zero.mp ((A.norm_run step K).trans h0)
    simp only [hrun, measureProb, WithLp.ofLp_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      sum_const_zero, mul_zero, sub_self, abs_zero]
    positivity
  · let A' := scaleAlg (((‖A.init‖⁻¹ : ℝ) : ℂ)) A
    have hbound := o2h_salted_embedded_hiding emb step A' (norm_scaleAlg_inv A h0) H G hagree acc
    have hsum :
        (∑ s : Fin τ → ι₀,
            ((Fintype.card (Fin τ → ι₀) : ℝ)⁻¹) * measureProb (A.run step (G s)) acc) -
            measureProb (A.run step H) acc =
          ‖A.init‖ ^ 2 * ((∑ s : Fin τ → ι₀,
            ((Fintype.card (Fin τ → ι₀) : ℝ)⁻¹) * measureProb (A'.run step (G s)) acc) -
            measureProb (A'.run step H) acc) := by
      simp_rw [measureProb_run_eq_norm_sq_mul_normalized step A h0 _ acc]
      rw [mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [hsum, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc ‖A.init‖ ^ 2 * |(∑ s : Fin τ → ι₀,
            ((Fintype.card (Fin τ → ι₀) : ℝ)⁻¹) * measureProb (A'.run step (G s)) acc) -
            measureProb (A'.run step H) acc|
        ≤ ‖A.init‖ ^ 2 * (2 * (A.queries : ℝ) / Real.sqrt (Fintype.card ι₀)) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ ≤ 1 * (2 * (A.queries : ℝ) / Real.sqrt (Fintype.card ι₀)) :=
          mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg A.init]) (by positivity)
      _ = 2 * (A.queries : ℝ) / Real.sqrt (Fintype.card ι₀) := one_mul _

/-- **Uniform shared-RO salted output-hiding game hop (`[AHU2019]`)**:
replacing `τ` salted random-oracle outputs `H (emb (j, s j))` by fresh independent uniform values
`y : Fin τ → α` shifts any static `q`-query quantum distinguisher by at most `2 * q / √|ι₀|` in
`ℝ≥0`. -/
theorem qromAdvantage_o2h_salted_ro_output_hiding {τ : ℕ} {ι₀ : Type*}
    [Fintype ι₀] [Nonempty ι₀] [Fintype α] [Nonempty α]
    (emb : Fin τ × ι₀ ↪ ι)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : (Fin τ → α) → QuantumOracleAlg ι V W)
    (acc : (Fin τ → α) → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ y : Fin τ → α, (A y).queries ≤ q)
    (hinit : ∀ y : Fin τ → α, ‖(A y).init‖ ≤ 1) :
    qromAdvantage
      (saltedRORealGame emb step A acc hinit)
      (saltedROIdealGame step A acc hinit) ≤
      2 * (q : ℝ≥0) / NNReal.sqrt (Fintype.card ι₀) := by
  classical
  rw [qromAdvantage_le_iff_abs_sub_le]
  simp only [coe_qromSuccProb_saltedRORealGame, coe_qromSuccProb_saltedROIdealGame,
    NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt]
  let reprog (s : Fin τ → ι₀) (H : ι → α) (y : Fin τ → α) : ι → α :=
    Function.extend (fun j : Fin τ => emb (j, s j)) y H
  have hreprog_at (s : Fin τ → ι₀) (H : ι → α) (y : Fin τ → α) (j : Fin τ) :
      reprog s H y (emb (j, s j)) = y j :=
    Function.Injective.extend_apply
      (fun _ _ h => congrArg Prod.fst (emb.injective h)) y H j
  have hreprog_ne (s : Fin τ → ι₀) (H : ι → α) (y : Fin τ → α) {i : ι}
      (hne : ∀ j : Fin τ, emb (j, s j) ≠ i) : reprog s H y i = H i :=
    Function.extend_apply' y H i (fun ⟨j, hj⟩ => hne j hj)
  have hinv (s : Fin τ → ι₀) :
      Function.Involutive (fun p : (ι → α) × (Fin τ → α) =>
        (reprog s p.1 p.2, fun j => p.1 (emb (j, s j)))) := fun ⟨H, y⟩ => by
    refine Prod.ext (funext fun i => ?_) (funext fun j => hreprog_at s H y j)
    dsimp only
    by_cases hex : ∃ j : Fin τ, emb (j, s j) = i
    · obtain ⟨j, rfl⟩ := hex
      exact hreprog_at s _ _ j
    · have hne : ∀ j : Fin τ, emb (j, s j) ≠ i := fun j hj => hex ⟨j, hj⟩
      rw [hreprog_ne s _ _ hne, hreprog_ne s _ _ hne]
  let evalAt (H : ι → α) (y : Fin τ → α) : ℝ := measureProb ((A y).run step H) (acc y)
  have hswap (s : Fin τ → ι₀) :
      (𝔼 H : ι → α, evalAt H (fun j => H (emb (j, s j)))) =
        𝔼 H : ι → α, 𝔼 y : Fin τ → α, evalAt (reprog s H y) y := by
    let e := Function.Involutive.toPerm _ (hinv s)
    calc (𝔼 H : ι → α, evalAt H (fun j => H (emb (j, s j))))
        = 𝔼 p : (ι → α) × (Fin τ → α), evalAt p.1 (fun j => p.1 (emb (j, s j))) :=
          (Fintype.expect_comp_fst _).symm
      _ = 𝔼 p : (ι → α) × (Fin τ → α), evalAt (reprog s p.1 p.2) p.2 := by
          refine (Fintype.expect_equiv e _ _ fun ⟨H, y⟩ => ?_).symm
          have hy : (fun j => reprog s H y (emb (j, s j))) = y := funext (hreprog_at s H y)
          change evalAt (reprog s H y) y =
            evalAt (reprog s H y) (fun j => reprog s H y (emb (j, s j)))
          rw [hy]
      _ = 𝔼 H : ι → α, 𝔼 y : Fin τ → α, evalAt (reprog s H y) y := Fintype.expect_prod_type _
  have hreal_eq :
      (𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀, evalAt H (fun j => H (emb (j, s j)))) =
        𝔼 H : ι → α, 𝔼 y : Fin τ → α, 𝔼 s : Fin τ → ι₀, evalAt (reprog s H y) y := by
    rw [Finset.expect_comm]
    simp_rw [hswap]
    rw [Finset.expect_comm]
    exact expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
  change |(𝔼 H : ι → α, 𝔼 s : Fin τ → ι₀, evalAt H (fun j => H (emb (j, s j)))) -
      (𝔼 H : ι → α, 𝔼 y : Fin τ → α, evalAt H y)| ≤ _
  rw [hreal_eq]
  refine abs_expect_sub_le _ _ fun H => abs_expect_sub_le _ _ fun y => ?_
  have hsub := qromAdvantage_o2h_salted_embedded_hiding emb step (A y) (hinit y) H
    (fun s => reprog s H y) (fun s i hne => hreprog_ne s H y hne) (acc y)
  rw [qromAdvantage_le_iff_abs_sub_le] at hsub
  simp only [coe_qromSuccProb_jointQromGame, coe_qromSuccProb_fixedOracleGame,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt] at hsub
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_sum]
  have hqR : ((A y).queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hq y)
  exact hsub.trans (by gcongr)

end O2HHops

/-! ### Semi-Classical O2H and Find-Event Game Hops (`[AHU2019]`) -/

section SemiClassicalHops

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Nonnegative semi-classical cumulative find probability `P_find ∈ ℝ≥0` of querying `S` across
the punctured execution of `A` against `H`. -/
noncomputable def qromFindProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) : ℝ≥0 :=
  ⟨semiClassicalFindProb step A H S, semiClassicalFindProb_nonneg step A H S⟩

/-- Real coercion of `qromFindProb`. -/
@[simp, scoped grind =]
theorem coe_qromFindProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    (qromFindProb step A H S : ℝ) = semiClassicalFindProb step A H S := by
  rfl

/-- For subnormalized initial state `‖A.init‖ ≤ 1`, `qromFindProb` is at most `1`. -/
theorem qromFindProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1) (H : ι → α) (S : Finset ι) :
    qromFindProb step A H S ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromFindProb]
  have h := norm_sq_runPunctured_add_findProb step A H S A.queries
  unfold semiClassicalFindProb
  nlinarith [norm_nonneg (runPunctured step A H S A.queries), norm_nonneg A.init]

/-- Oracles agreeing outside `S` induce identical `qromFindProb`. -/
theorem qromFindProb_eq_of_agree_compl
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) :
    qromFindProb step A G S = qromFindProb step A H S :=
  NNReal.coe_injective (semiClassicalFindProb_eq_of_agree_compl step A hagree)

/-- Nonnegative expected semi-classical find probability over a joint distribution `μ : PMF Ω`. -/
noncomputable def qromJointFindProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) : ℝ≥0 :=
  ⟨∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω),
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (semiClassicalFindProb_nonneg ..)⟩

/-- Real coercion of `qromJointFindProb`. -/
@[simp, scoped grind =]
theorem coe_qromJointFindProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) :
    (qromJointFindProb step μ H S z A : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω) := by
  rfl

/-- For subnormalized initial states on `μ.support`, `qromJointFindProb` is at most `1`. -/
theorem qromJointFindProb_le_one [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) :
    qromJointFindProb step μ H S z A ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromJointFindProb]
  exact Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ fun ω hmem =>
    NNReal.coe_le_one.mpr (qromFindProb_le_one step (A (z ω)) (hinit ω hmem) (H ω) (S ω))

private theorem o2h_semiclassical_prob_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) := by
  by_cases h0 : ‖A.init‖ = 0
  · have hrun (K : ι → α) : A.run step K = 0 := norm_eq_zero.mp ((A.norm_run step K).trans h0)
    simp only [hrun, measureProb, WithLp.ofLp_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      sum_const_zero, sub_self, abs_zero]
    positivity
  · let A' := scaleAlg (((‖A.init‖⁻¹ : ℝ) : ℂ)) A
    have hdet := o2h_semiclassical_prob step A' (norm_scaleAlg_inv A h0) hagree acc
    have hfp : semiClassicalFindProb step A' H S =
        ‖A.init‖⁻¹ ^ 2 * semiClassicalFindProb step A H S := by
      rw [semiClassicalFindProb_scaleAlg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hsqrt : Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A' H S) =
        ‖A.init‖⁻¹ * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) := by
      rw [hfp, show (A.queries : ℝ) * (‖A.init‖⁻¹ ^ 2 * semiClassicalFindProb step A H S) =
          ‖A.init‖⁻¹ ^ 2 * ((A.queries : ℝ) * semiClassicalFindProb step A H S) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg _))]
    rw [measureProb_run_eq_norm_sq_mul_normalized step A h0 G acc,
      measureProb_run_eq_norm_sq_mul_normalized step A h0 H acc,
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc ‖A.init‖ ^ 2 * |measureProb (A'.run step G) acc - measureProb (A'.run step H) acc|
        ≤ ‖A.init‖ ^ 2 * (2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A' H S)) :=
          mul_le_mul_of_nonneg_left hdet (sq_nonneg _)
      _ = ‖A.init‖ * (2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S)) := by
          rw [hsqrt, sq]
          field_simp [h0]
      _ ≤ 1 * (2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S)) :=
          mul_le_mul_of_nonneg_right hinit (by positivity)
      _ = 2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) := one_mul _

/-- **Deterministic semi-classical O2H game hop (`[AHU2019]`, `ℝ≥0` form)**:
`qromAdvantage G_G G_H ≤ 2 * √(q * qromFindProb step A H S)` with the quadratic `√q` saving. -/
theorem qromAdvantage_o2h_semiclassical
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    qromAdvantage (fixedOracleGame step A hinit G acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * NNReal.sqrt ((A.queries : ℝ≥0) * qromFindProb step A H S) := by
  rw [qromAdvantage_le_iff_abs_sub_le]
  simpa only [coe_qromSuccProb_fixedOracleGame, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt,
    NNReal.coe_natCast, coe_qromFindProb] using
    o2h_semiclassical_prob_le_one step A hinit hagree acc

/-- **Deterministic semi-classical O2H game hop (`[AHU2019]`, real-valued form)**. -/
theorem coe_qromAdvantage_o2h_semiclassical
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    (qromAdvantage (fixedOracleGame step A hinit G acc)
      (fixedOracleGame step A hinit H acc) : ℝ) ≤
      2 * Real.sqrt ((A.queries : ℝ) * qromFindProb step A H S) := by
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt, NNReal.coe_natCast] using
    NNReal.coe_le_coe.mpr (qromAdvantage_o2h_semiclassical step A hinit hagree acc)

/-- **Probabilistic semi-classical O2H game hop (`[AHU2019]`, `ℝ≥0` form)**:
`qromAdvantage G_G G_H ≤ 2 * √(q * qromJointFindProb step μ H S z A)`. -/
theorem qromAdvantage_o2h_semiclassical_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    qromAdvantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      2 * NNReal.sqrt ((q : ℝ≥0) * qromJointFindProb step μ H S z A) := by
  rw [qromAdvantage_le_iff_abs_sub_le]
  simp only [coe_qromSuccProb_jointQromGame, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt,
    NNReal.coe_natCast, coe_qromJointFindProb]
  have h := abs_sum_pmf_sub_le_mul_sqrt μ
    (fun ω => measureProb ((A (z ω)).run step (G ω)) (acc (z ω)))
    (fun ω => measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))
    (fun ω => (q : ℝ) * semiClassicalFindProb step (A (z ω)) (H ω) (S ω))
    2 (by positivity)
    (fun _ => mul_nonneg (Nat.cast_nonneg q) (semiClassicalFindProb_nonneg ..))
    fun ω hmem => by
      have hdet := o2h_semiclassical_prob_le_one step (A (z ω)) (hinit ω hmem)
        (hagree ω hmem) (acc (z ω))
      have hqR : ((A (z ω)).queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hq ω hmem)
      have hfp : 0 ≤ semiClassicalFindProb step (A (z ω)) (H ω) (S ω) :=
        semiClassicalFindProb_nonneg ..
      exact hdet.trans (by gcongr)
  refine h.trans_eq ?_
  congr 2
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- **Probabilistic semi-classical O2H game hop (`[AHU2019]`, real-valued form)**. -/
theorem coe_qromAdvantage_o2h_semiclassical_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    (qromAdvantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) : ℝ) ≤
      2 * Real.sqrt ((q : ℝ) * qromJointFindProb step μ H S z A) := by
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt, NNReal.coe_natCast] using
    NNReal.coe_le_coe.mpr
      (qromAdvantage_o2h_semiclassical_standard step μ G H S z A acc q hq hinit hagree)

/-- **Probabilistic semi-classical O2H game hop (`[AHU2019]`, outer square-root form)**:
`nnDist (√(qromSuccProb G_G)) (√(qromSuccProb G_H)) ≤ 2 * √(q * qromJointFindProb ...)` in
`ℝ≥0`. -/
theorem qromSqrtDist_o2h_semiclassical_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    nnDist (NNReal.sqrt (qromSuccProb (jointQromGame step μ G z A acc hinit)))
      (NNReal.sqrt (qromSuccProb (jointQromGame step μ H z A acc hinit))) ≤
      2 * NNReal.sqrt ((q : ℝ≥0) * qromJointFindProb step μ H S z A) := by
  rw [← NNReal.coe_le_coe, coe_nnDist, NNReal.dist_eq]
  simpa only [Real.coe_sqrt, coe_qromSuccProb_jointQromGame, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast, coe_qromJointFindProb] using
    o2h_semiclassical_standard_sqrt step μ G H S z A acc q hq hagree

end SemiClassicalHops

/-! ### Compressed-Oracle Lazy-Sampling and Bad-Event Game Hops (`[Zhandry2019]`, `[CFHL2021]`) -/

section CompressedOracleHops

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W] [AddCommGroup Y]

/-- Purified standard-QROM game executing `A` for `t` queries in `stdJointRun` and testing joint
adversary/oracle event `E`. -/
noncomputable def stdOracleGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (E : (ι × Y × W) → (ι → Y) → Prop)
    [DecidablePred fun p : (ι × Y × W) × OracleDB ι Y =>
      ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H] : QromGame :=
  stateQromGame (stdJointRun A t) ((norm_stdJointRun A t).le.trans hinit)
    (univ.filter fun p : (ι × Y × W) × OracleDB ι Y =>
      ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H)

/-- Real-valued acceptance probability of `stdOracleGame`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_stdOracleGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (E : (ι × Y × W) → (ι → Y) → Prop)
    [DecidablePred fun p : (ι × Y × W) × OracleDB ι Y =>
      ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H] :
    (qromSuccProb (stdOracleGame A hinit t E) : ℝ) =
      measureProb (stdJointRun A t)
        (univ.filter fun p : (ι × Y × W) × OracleDB ι Y =>
          ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H) := by
  rfl

/-- Exact acceptance-probability equality between standard uniform QROM and purified
`stdOracleGame`. -/
theorem qromSuccProb_uniformRO_eq_stdOracle (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (E : (ι × Y × W) → (ι → Y) → Prop)
    [∀ H, DecidablePred fun a => E a H]
    [DecidablePred fun p : (ι × Y × W) × OracleDB ι Y =>
      ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H] :
    qromSuccProb (uniformROGameAt addStep A hinit t fun H => univ.filter fun a => E a H) =
      qromSuccProb (stdOracleGame A hinit t E) := by
  apply NNReal.coe_injective
  rw [coe_qromSuccProb_uniformROGameAt, coe_qromSuccProb_stdOracleGame]
  have hstd := measureProb_stdJointRun_eq_expect A t E
  refine (expect_congr rfl fun H _ => congrArg (measureProb _)
    (Finset.ext fun _ => by simp only [mem_filter])).trans (hstd.symm.trans
    (congrArg (measureProb _) (Finset.ext fun _ => by simp only [mem_filter])))

/-- **Purified standard-oracle exact hop**: switching from a uniformly sampled oracle `H : ι → Y`
to the purified standard superposition `stdOracleGame` has zero `qromAdvantage`. -/
theorem qromAdvantage_uniformRO_stdOracle_eq_zero (A : QuantumOracleAlg ι Y W)
    (hinit : ‖A.init‖ ≤ 1) (t : ℕ) (E : (ι × Y × W) → (ι → Y) → Prop)
    [∀ H, DecidablePred fun a => E a H]
    [DecidablePred fun p : (ι × Y × W) × OracleDB ι Y =>
      ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H] :
    qromAdvantage
      (uniformROGameAt addStep A hinit t fun H => univ.filter fun a => E a H)
      (stdOracleGame A hinit t E) = 0 :=
  qromAdvantage_eq_zero_of_succProb_eq (qromSuccProb_uniformRO_eq_stdOracle A hinit t E)

variable [DecidableEq Y]

/-- Purified compressed-oracle QROM game executing `A` for `t` queries in Zhandry's compressed
standard oracle (`compJointRun`) and testing joint adversary/database predicate `E`. -/
noncomputable def compJointGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (E : (ι × Y × W) × OracleDB ι Y → Prop) [DecidablePred E] : QromGame :=
  stateQromGame (compJointRun A t) ((norm_compJointRun A t).le.trans hinit) (univ.filter E)

/-- Real-valued acceptance probability of `compJointGame`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_compJointGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (E : (ι × Y × W) × OracleDB ι Y → Prop) [DecidablePred E] :
    (qromSuccProb (compJointGame A hinit t E) : ℝ) =
      measureProb (compJointRun A t) (univ.filter E) := by
  rfl

/-- Purified compressed-oracle QROM game executing `A` for `t` queries in Zhandry's compressed
standard oracle (`compJointRun`) and testing adversary-register predicate `P`. -/
noncomputable def compOracleGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (P : ι × Y × W → Prop) [DecidablePred P] : QromGame :=
  compJointGame A hinit t fun p => P p.1

/-- Real-valued acceptance probability of `compOracleGame`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_compOracleGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (P : ι × Y × W → Prop) [DecidablePred P] :
    (qromSuccProb (compOracleGame A hinit t P) : ℝ) =
      measureProb (compJointRun A t) (univ.filter fun p => P p.1) := by
  rfl

/-- Compressed-oracle database bad-event game: execute `A` for `t` queries in Zhandry's compressed
standard oracle and test whether the recorded database satisfies `Bad`. -/
noncomputable def compBadDBGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (Bad : OracleDB ι Y → Prop) [DecidablePred Bad] : QromGame :=
  compJointGame A hinit t fun p => Bad p.2

/-- Real-valued acceptance probability of `compBadDBGame`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_compBadDBGame (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (Bad : OracleDB ι Y → Prop) [DecidablePred Bad] :
    (qromSuccProb (compBadDBGame A hinit t Bad) : ℝ) =
      measureProb (compJointRun A t) (univ.filter fun p => Bad p.2) := by
  rfl

/-- Exact acceptance-probability equality between standard uniform QROM and Zhandry's compressed
standard oracle for any adversary-register predicate `P`. -/
theorem qromSuccProb_uniformRO_eq_compOracle (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (P : ι × Y × W → Prop) [DecidablePred P] :
    qromSuccProb (uniformROGameAt addStep A hinit t fun _ => univ.filter P) =
      qromSuccProb (compOracleGame A hinit t P) := by
  apply NNReal.coe_injective
  rw [coe_qromSuccProb_uniformROGameAt, coe_qromSuccProb_compOracleGame,
    measureProb_compJointRun_adv_eq_expect]

/-- **Compressed-oracle lazy-sampling exact hop (`[Zhandry2019]`, `[CFHL2021]`)**:
for any adversary-register acceptance predicate `P`, standard uniform QROM execution has zero
distinguishing advantage against Zhandry's compressed standard oracle. -/
theorem qromAdvantage_uniformRO_compOracle_eq_zero (A : QuantumOracleAlg ι Y W)
    (hinit : ‖A.init‖ ≤ 1) (t : ℕ) (P : ι × Y × W → Prop) [DecidablePred P] :
    qromAdvantage
      (uniformROGameAt addStep A hinit t fun _ => univ.filter P)
      (compOracleGame A hinit t P) = 0 :=
  qromAdvantage_eq_zero_of_succProb_eq (qromSuccProb_uniformRO_eq_compOracle A hinit t P)

/-- **Compressed-oracle database bad-event bound (`[Zhandry2019]`, `[CFHL2021]`)**:
if `Bad` is false on the empty database and step `t` has single-slot stability budget `B t : ℝ≥0`
on databases of support size `≤ t`, then `compBadDBGame A hinit q Bad` succeeds with `ℝ≥0`
probability at most `(∑ t ∈ range q, √(6 * B t / |Y|))²`. -/
theorem qromSuccProb_compBadDBGame_le (R : QromRange Y)
    (Bad : OracleDB ι Y → Prop) [DecidablePred Bad]
    (hinit_notBad : ¬ Bad (fun _ => none)) (B : ℕ → ℝ≥0)
    (hstable : ∀ (t : ℕ) (x : ι) (D : OracleDB ι Y), (dbSupport D).card ≤ t →
      ∃ F : Finset Y, (F.card : ℝ≥0) ≤ B t ∧
        ((∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ Bad (Function.update D x d)) ∨
         (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → Bad (Function.update D x d))))
    (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1) (q : ℕ) :
    qromSuccProb (compBadDBGame A hinit q Bad) ≤
      (∑ t ∈ range q, NNReal.sqrt (6 * B t / (Fintype.card Y : ℝ≥0))) ^ 2 := by
  rw [← NNReal.coe_le_coe, coe_qromSuccProb_compBadDBGame, ← norm_projOutcomes_sq]
  have hnb := (norm_projDB_compJointRun_le R Bad hinit_notBad (fun t => (B t : ℝ))
    (fun t x D hc => by
      obtain ⟨F, hFc, hstab⟩ := hstable t x D hc
      exact ⟨F, by exact_mod_cast hFc, hstab⟩) A q).trans
    (mul_le_of_le_one_right (sum_nonneg fun _ _ => Real.sqrt_nonneg _) hinit)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnb 2
  simpa only [projDB, NNReal.coe_pow, NNReal.coe_sum, Real.coe_sqrt, NNReal.coe_div,
    NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] using hsq

/-- **Compressed-oracle identical-until-bad game hop**: if joint adversary/database predicates
`E₁` and `E₂` agree whenever the compressed database avoids `Bad`, then `qromAdvantage` between
the two compressed-oracle games is bounded by `qromSuccProb (compBadDBGame A hinit t Bad)`. -/
theorem qromAdvantage_compJoint_le_compBadDB (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (t : ℕ) (E₁ E₂ : (ι × Y × W) × OracleDB ι Y → Prop)
    [DecidablePred E₁] [DecidablePred E₂]
    (Bad : OracleDB ι Y → Prop) [DecidablePred Bad]
    (hagree : ∀ a D, ¬ Bad D → (E₁ (a, D) ↔ E₂ (a, D))) :
    qromAdvantage (compJointGame A hinit t E₁) (compJointGame A hinit t E₂) ≤
      qromSuccProb (compBadDBGame A hinit t Bad) := by
  classical
  rw [qromAdvantage_le_iff_abs_sub_le]
  simp only [coe_qromSuccProb_compJointGame, coe_qromSuccProb_compBadDBGame]
  have hdir (R₁ R₂ : (ι × Y × W) × OracleDB ι Y → Prop) [DecidablePred R₁] [DecidablePred R₂]
      (h : ∀ a D, ¬ Bad D → R₁ (a, D) → R₂ (a, D)) :
      measureProb (compJointRun A t) (univ.filter R₁) ≤
        measureProb (compJointRun A t) (univ.filter R₂) +
          measureProb (compJointRun A t) (univ.filter fun p => Bad p.2) := by
    have hsub : (univ.filter R₁) ⊆
        (univ.filter R₂) ∪ (univ.filter fun p : (ι × Y × W) × OracleDB ι Y => Bad p.2) := by
      rintro ⟨a, D⟩ hp
      rw [mem_union, mem_filter, mem_filter]
      by_cases hb : Bad D
      · exact Or.inr ⟨mem_univ _, hb⟩
      · exact Or.inl ⟨mem_univ _, h a D hb (mem_filter.mp hp).2⟩
    refine (measureProb_mono _ hsub).trans ?_
    simp only [measureProb]
    exact Finset.sum_union_le_of_nonneg (fun _ _ => sq_nonneg _)
  have h1 := hdir E₁ E₂ (fun a D hb => (hagree a D hb).mp)
  have h2 := hdir E₂ E₁ (fun a D hb => (hagree a D hb).mpr)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end CompressedOracleHops

/-! ### Measure-and-Reprogram Game-Playing Hops (`[DFMS2019]`) -/

section MeasureReprogramHops

variable {ι V W α Z : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype α] [DecidableEq ι]

/-- Real-QROM game for Measure-and-Reprogram: sample uniform `H : ι → α`, run `A` against `H`,
and accept when `pred (outX p) (H (outX p)) (outZ p) = true`. -/
noncomputable abbrev mrRealGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool) : QromGame :=
  uniformROGame step A hinit fun H =>
    univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true

omit [Fintype α] in
private theorem sum_mrSimProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool)
    (H : ι → α) (Θ : α) :
    ∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀ ≤ 1 := by
  have hrun : ∑ x₀ : ι, measureProb (A.run step H) (mrAcc outX outZ pred x₀ Θ) ≤ ‖A.init‖ ^ 2 := by
    calc ∑ x₀ : ι, measureProb (A.run step H) (mrAcc outX outZ pred x₀ Θ)
        ≤ ∑ x₀ : ι, measureProb (A.run step H) (univ.filter fun p => outX p = x₀) :=
          sum_le_sum fun x₀ _ => measureProb_mono _ fun p hp =>
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
      _ = measureProb (A.run step H) univ := by
          simp only [measureProb]
          exact Finset.sum_fiberwise univ outX _
      _ = ‖A.init‖ ^ 2 := by rw [measureProb_univ, A.norm_run]
  have hbr (f : ι → ℕ → ValueState ι V W)
      (hn : ∀ x₀ t, ‖f x₀ t‖ = ‖setQueryProj {x₀} (A.runAt step H t)‖) :
      ∑ x₀ : ι, ∑ t ∈ range A.queries, measureProb (f x₀ t) (mrAcc outX outZ pred x₀ Θ) ≤
        (A.queries : ℝ) * ‖A.init‖ ^ 2 := by
    calc ∑ x₀ : ι, ∑ t ∈ range A.queries, measureProb (f x₀ t) (mrAcc outX outZ pred x₀ Θ)
        ≤ ∑ x₀ : ι, ∑ t ∈ range A.queries, ‖setQueryProj {x₀} (A.runAt step H t)‖ ^ 2 :=
          sum_le_sum fun x₀ _ => sum_le_sum fun t _ =>
            (measureProb_le_measureProb_univ _ _).trans_eq (by rw [measureProb_univ, hn x₀ t])
      _ = ∑ t ∈ range A.queries, ∑ x₀ : ι, ‖querySlice x₀ (A.runAt step H t)‖ ^ 2 := by
          rw [sum_comm]
          refine sum_congr rfl fun t _ => sum_congr rfl fun x₀ _ => ?_
          rw [norm_sq_setQueryProj, sum_singleton]
      _ = (A.queries : ℝ) * ‖A.init‖ ^ 2 := by
          simp_rw [sum_sq_norm_querySlice, A.norm_runAt, sum_const, card_range, nsmul_eq_mul]
  have hbef := hbr (fun x₀ t => mrBranchBefore step A H x₀ Θ t) fun _ _ => by
    simp only [mrBranchBefore, norm_runFrom, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
  have haft := hbr (fun x₀ t => mrBranchAfter step A H x₀ Θ t) fun _ _ => by
    simp only [mrBranchAfter, norm_runFrom, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
  simp only [mrSimProb, ← mul_sum, sum_add_distrib]
  have hnorm_sq : ‖A.init‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A.init]
  have hsum :
      (∑ x₀ : ι, measureProb (A.run step H) (mrAcc outX outZ pred x₀ Θ)) +
        (∑ x₀ : ι, ∑ t ∈ range A.queries,
          measureProb (mrBranchBefore step A H x₀ Θ t) (mrAcc outX outZ pred x₀ Θ)) +
        (∑ x₀ : ι, ∑ t ∈ range A.queries,
          measureProb (mrBranchAfter step A H x₀ Θ t) (mrAcc outX outZ pred x₀ Θ)) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ) := by
    have hcast : ((2 * A.queries + 1 : ℕ) : ℝ) = 1 + (A.queries : ℝ) + (A.queries : ℝ) := by
      push_cast
      ring
    rw [hcast]
    nlinarith [Nat.cast_nonneg (α := ℝ) A.queries]
  calc ((2 * A.queries + 1 : ℕ) : ℝ)⁻¹ * _
      ≤ ((2 * A.queries + 1 : ℕ) : ℝ)⁻¹ * ((2 * A.queries + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- Algebraic Measure-and-Reprogram branch-average game: uniform expectation over `(H, Θ)` of
`∑ x₀ : ι, mrSimProb step A outX outZ pred H Θ x₀`. -/
noncomputable def mrSimGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool) : QromGame :=
  QromGame.ofReal
    (𝔼 hΘ : (ι → α) × α, ∑ x₀ : ι, mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀)
    (expect_nonneg fun _ _ => sum_nonneg fun _ _ => mrSimProb_nonneg ..)
    (by
      rcases isEmpty_or_nonempty ((ι → α) × α) with _ | _
      · simp only [Finset.univ_eq_empty, expect_empty, zero_le_one]
      · exact (expect_le_expect fun hΘ _ =>
          sum_mrSimProb_le_one step A hinit outX outZ pred hΘ.1 hΘ.2).trans_eq
          (Fintype.expect_const (1 : ℝ)))

/-- Real-valued acceptance probability of `mrSimGame`. -/
@[simp, scoped grind =]
theorem coe_qromSuccProb_mrSimGame
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool) :
    (qromSuccProb (mrSimGame step A hinit outX outZ pred) : ℝ) =
      𝔼 hΘ : (ι → α) × α, ∑ x₀ : ι, mrSimProb step A outX outZ pred hΘ.1 hΘ.2 x₀ := by
  rfl

/-- **Measure-and-Reprogram game-playing bound (`[DFMS2019]`, `ℝ≥0` form)**:
the real-QROM acceptance probability `qromSuccProb (mrRealGame ...)` is at most
`(2 * A.queries + 1)² * qromSuccProb (mrSimGame ...)`. -/
theorem qromSuccProb_measure_and_reprogram [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z) (pred : ι → α → Z → Bool) :
    qromSuccProb (mrRealGame step A hinit outX outZ pred) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 *
        qromSuccProb (mrSimGame step A hinit outX outZ pred) := by
  rw [← NNReal.coe_le_coe]
  simpa only [coe_qromSuccProb_uniformROGameAt, QuantumOracleAlg.run, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_natCast, coe_qromSuccProb_mrSimGame] using
    dfms19_measure_and_reprogram step A outX outZ pred

/-- **Single-round non-adaptive Fiat–Shamir QROM soundness game hop (`[DFMS2019]`, `ℝ≥0` form)**:
from statistical challenge soundness `∀ x₀, Pr_Θ[∃ z, pred x₀ Θ z = true] ≤ ε` (`ε : ℝ≥0`),
every subnormalized `q`-query algorithm satisfies
`qromSuccProb (mrRealGame ...) ≤ (2 * A.queries + 1)² * ε`. -/
theorem qromSuccProb_fiat_shamir_soundness [Nonempty α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × V × W → ι) (outZ : ι × V × W → Z)
    (pred : ι → α → Z → Bool) [∀ x₀ Θ, Decidable (∃ z : Z, pred x₀ Θ z = true)] {ε : ℝ≥0}
    (hsound : ∀ x₀ : ι,
      (𝔼 Θ : α, (if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0)) ≤ (ε : ℝ)) :
    qromSuccProb (mrRealGame step A hinit outX outZ pred) ≤
      ((2 * A.queries + 1 : ℕ) : ℝ≥0) ^ 2 * ε := by
  rw [← NNReal.coe_le_coe]
  simp only [coe_qromSuccProb_uniformROGameAt, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  change (𝔼 H : ι → α,
      measureProb (A.run step H)
        (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true)) ≤ _
  by_cases h0 : ‖A.init‖ = 0
  · have hrun (H : ι → α) : A.run step H = 0 := norm_eq_zero.mp ((A.norm_run step H).trans h0)
    simp only [hrun, measureProb, WithLp.ofLp_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      sum_const_zero, Fintype.expect_const]
    positivity
  · let A' := scaleAlg (((‖A.init‖⁻¹ : ℝ) : ℂ)) A
    have hsound' : ∀ x₀ : ι,
        (𝔼 Θ : α, (@ite ℝ (∃ z : Z, pred x₀ Θ z = true)
          (Classical.propDecidable _) 1 0)) ≤ (ε : ℝ) := fun x₀ => by
      have hite (Θ : α) :
          @ite ℝ (∃ z : Z, pred x₀ Θ z = true) (Classical.propDecidable _) 1 0 =
            if ∃ z : Z, pred x₀ Θ z = true then (1 : ℝ) else 0 := by
        split_ifs <;> rfl
      simpa only [hite] using hsound x₀
    have hbound := dfms19_fiat_shamir_soundness step A' (norm_scaleAlg_inv A h0)
      outX outZ pred hsound'
    simp_rw [measureProb_run_eq_norm_sq_mul_normalized step A h0 _ _, ← Finset.mul_expect]
    calc ‖A.init‖ ^ 2 * (𝔼 H : ι → α,
            measureProb (A'.run step H)
              (univ.filter fun p => pred (outX p) (H (outX p)) (outZ p) = true))
        ≤ ‖A.init‖ ^ 2 * (((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * ε) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ ≤ 1 * (((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * ε) :=
          mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg A.init]) (by positivity)
      _ = ((2 * A.queries + 1 : ℕ) : ℝ) ^ 2 * ε := one_mul _

end MeasureReprogramHops

end Cslib.Crypto.QROM
