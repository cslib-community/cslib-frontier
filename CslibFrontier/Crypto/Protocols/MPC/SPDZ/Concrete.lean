/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Sacrifice
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete-Security Bounds for SPDZ Arithmetic MPC, `MACCheck`, and Sacrificing

This module lifts the exact `PMF` soundness and online-phase privacy theorems of
`CslibFrontier.Crypto.Protocols.MPC.SPDZ`, `CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit`, and
`CslibFrontier.Crypto.Protocols.MPC.Sacrifice` into canonical `Game.SuccWithin` and
`Game.IndistinguishableWithin` statements over arbitrary adversary classes and resource
predicates `Within`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.SPDZMacAdv`: bundled randomized prior cheating strategy for
  standalone `macCheckSoundnessAdvGame`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMultiCheckGame`: sequential `k`-check game testing
  whether at least one of `k` independent `MACCheck` instances succeeds.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.succProbability_macCheckSoundnessAdvGame_le`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMacCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMacCheck_indistinguishableWithin`: concrete `2 / p`
  `Game.SuccWithin` and `Game.IndistinguishableWithin` soundness bounds for `MACCheck`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzCircuit_macCheck_succWithin`: circuit-level `2 / q`
  `Game.SuccWithin` bound independent of circuit size when any opened output disagrees with
  `C.eval`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMultiCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzMultiCheck_indistinguishableWithin`: concrete
  `k κ * (2 / p κ)` sequential multi-check bounds.
* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnline_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnline_openedMasks_indistinguishableWithin`: exact
  `0`-error `Game.IndistinguishableWithin` passive online transcript privacy for any proper
  coalition `I ≠ Finset.univ`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.sacrificeCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.sacrificeBatchCheck_succWithin`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.sacrificeTranscript_indistinguishableWithin`: concrete
  `1 / q`, `(1 / q) ^ k`, and `0`-error sacrificing bounds.
* `Cslib.Crypto.Protocols.MPC.SPDZ.not_spdzMacCheck_succWithin_lt`: non-vacuity lower bound
  refuting every `MACCheck` bound below `(2 * p - 1) / p ^ 2` (in particular `< 1 / p` or `0`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open Cslib.Crypto Cslib.Circuits Cslib.Probability
open scoped NNReal ENNReal

private theorem succProbability_le_div_of_ennreal (g : Game) (a b : ℕ) (hb : b ≠ 0)
    (h : g true ≤ (a : ℝ≥0∞) / (b : ℝ≥0∞)) :
    Game.succProbability g ≤ (a : ℝ≥0) / b := by
  have hne : (a : ℝ≥0∞) / (b : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top a) (Nat.cast_ne_zero.mpr hb)
  have hnn := ENNReal.toNNReal_mono hne h
  simpa only [Game.succProbability, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast] using hnn

private theorem succProbability_le_inv_pow_of_ennreal (g : Game) (q k : ℕ) (hq : q ≠ 0)
    (h : g true ≤ ((q : ℝ≥0∞)⁻¹) ^ k) :
    Game.succProbability g ≤ ((1 : ℝ≥0) / q) ^ k := by
  have hne : ((q : ℝ≥0∞)⁻¹) ^ k ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hq))
  have hnn := ENNReal.toNNReal_mono hne h
  simpa only [Game.succProbability, ENNReal.toNNReal_pow, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast, one_div] using hnn

/-! ### Standalone and circuit-level `MACCheck` concrete `Game.SuccWithin` bounds -/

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

/-- Real-valued `ℝ≥0` `2 / p` `Game.succProbability` bound for `macCheckSoundnessAdvGame`. -/
theorem succProbability_macCheckSoundnessAdvGame_le {p T : ℕ} [Fact (Nat.Prime p)] {S : Type}
    (adv : ProbComp S) (err : S → Fin T → ZMod p)
    (deltaShift : S → (Fin T → ZMod p) → ZMod p) :
    Game.succProbability (ProbComp.eval (macCheckSoundnessAdvGame p T adv err deltaShift)) ≤
      (2 : ℝ≥0) / p :=
  succProbability_le_div_of_ennreal _ 2 p (Fact.out : Nat.Prime p).ne_zero
    (eval_macCheckSoundnessAdvGame_le adv err deltaShift)

/-- **Concrete `2 / p` `Game.SuccWithin` soundness of `MACCheck`:** for any prime family
`p : ℕ → ℕ`, batch length family `T : ℕ → ℕ`, and arbitrary resource-admissibility predicate
`Within`, every adversary strategy achieves cheating probability at most `2 / p κ`. -/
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

/-- Indistinguishability form (`Game.IndistinguishableWithin ... (fun _ _ => PMF.pure false)`)
of concrete `MACCheck` soundness. -/
theorem spdzMacCheck_indistinguishableWithin {Adversary Resource : Type*} {p T : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))]
    (strategy : Adversary → ∀ κ, SPDZMacAdv (p κ) (T κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin
      (fun A κ =>
        ProbComp.eval (macCheckSoundnessAdvGame (p κ) (T κ)
          (strategy A κ).adv (strategy A κ).err (strategy A κ).deltaShift))
      (fun _ _ => PMF.pure false)
      Within (fun κ _ => (2 : ℝ≥0) / p κ) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (spdzMacCheck_succWithin strategy Within)

/-- **Circuit-level `2 / q` `Game.SuccWithin` soundness:** for an entire arithmetic circuit `C`
over prime field `ZMod q` with valid triples (`c_g = a_g * b_g`), any adversary producing static
opening shifts `(mulShifts, outShifts)` whose opened output disagrees with `C.eval` succeeds in
`MACCheck` with probability at most `2 / q`, independent of the circuit size. -/
theorem spdzCircuit_macCheck_succWithin {Adversary Resource : Type*} {q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))] {m : ℕ} [NeZero m] {inCount outCount : ℕ}
    (C : ∀ κ, Circuit (arithSignature (ZMod (q κ))) inCount outCount)
    (inputs : ∀ κ, Fin inCount → AuthShare (q κ) m)
    (triples : ∀ κ, ProgramMulGate (C κ).program → AuthTriple (q κ) m)
    (htriples : ∀ κ g, (triples κ g).c.secret = (triples κ g).a.secret * (triples κ g).b.secret)
    (mulShifts : Adversary → ∀ κ, ProgramMulGate (C κ).program → ZMod (q κ) × ZMod (q κ))
    (outShifts : Adversary → ∀ κ, Fin outCount → ZMod (q κ))
    (deltaShift : Adversary → ∀ κ, (Fin (circuitBatchLen (C κ)) → ZMod (q κ)) → ZMod (q κ))
    (hne : ∀ κ A, ∃ j,
      (evalAuthCircuitWith (C κ) (inputs κ) (triples κ) (mulShifts A κ)
        (outShifts A κ)).openedOutputs j ≠
        (C κ).eval (arithInterpretation (ZMod (q κ))) (fun i => (inputs κ i).secret) j)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ =>
        ProbComp.eval (macCheckSoundnessGame (q κ) (circuitBatchLen (C κ))
          (circuitBatchError (evalAuthCircuitWith (C κ) (inputs κ) (triples κ)
            (mulShifts A κ) (outShifts A κ)))
          (deltaShift A κ)))
      Within (fun κ _ => (2 : ℝ≥0) / q κ) :=
  fun κ _ A _ =>
    succProbability_le_div_of_ennreal _ 2 (q κ) (Fact.out : Nat.Prime (q κ)).ne_zero
      (eval_macCheckSoundness_circuit_le (C κ) (inputs κ) (triples κ) (mulShifts A κ)
        (outShifts A κ) (htriples κ) (hne κ A) (deltaShift A κ))

/-! ### Multi-check union bound (`k * (2 / p)`) -/

/-- Sequential `k`-check `MACCheck` game: returns `true` iff at least one of `k` independent
`MACCheck` instances succeeds. -/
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

/-- **Concrete `k * (2 / p)` `Game.SuccWithin` multi-check soundness** for `spdzMultiCheckGame`. -/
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

/-- Indistinguishability form of `spdzMultiCheck_succWithin`. -/
theorem spdzMultiCheck_indistinguishableWithin {Adversary Resource : Type*} {p T k : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (p κ))]
    (strats : Adversary → ∀ κ, Fin (k κ) → SPDZMacAdv (p κ) (T κ))
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin
      (fun A κ => ProbComp.eval (spdzMultiCheckGame (p κ) (T κ) (k κ) (strats A κ)))
      (fun _ _ => PMF.pure false)
      Within (fun κ _ => (k κ : ℝ≥0) * ((2 : ℝ≥0) / p κ)) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (spdzMultiCheck_succWithin strats Within)

/-! ### Passive online-phase `0`-error concrete privacy (`SPDZCircuit`) -/

/-- **Concrete `0`-error passive online transcript privacy:** for any arithmetic circuit family
`C`, proper coalition `I ≠ Finset.univ` (`[NeZero m]`), global MAC key `alpha`, and any resource
predicate `Within`, the real online joint distribution `spdzOnlineReal` is concretely
`0`-indistinguishable from `spdzOnlineSim`. -/
theorem spdzOnline_indistinguishableWithin {Resource : Type*} {q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {m : ℕ} [NeZero m] {inCount outCount : ℕ}
    (C : ∀ κ, Circuit (arithSignature (ZMod (q κ))) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    (alpha : ∀ κ, ZMod (q κ)) (inputs : ∀ κ, Fin inCount → AuthShare (q κ) m)
    (Within : ℕ → Resource → (∀ κ, AuthCircuitOnlineView (C κ) I → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (spdzOnlineReal (C κ) I (alpha κ) (inputs κ) >>= D κ))
      (fun D κ => ProbComp.eval (spdzOnlineSim (C κ) I
        (fun i => CorruptAuthShare.ofAuthShare I (inputs κ i))
        ((C κ).eval (arithInterpretation (ZMod (q κ))) (fun i => (inputs κ i).secret)) >>= D κ))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  rw [ProbComp.eval_bind, ProbComp.eval_bind, eval_spdzOnlineReal_eq_sim (C κ) I hI]
  exact (Game.advantage_self _).le

/-- **Concrete `0`-error uniformity of opened Beaver masks:** distinguishing the vector of all
`k` opened mask pairs `(d_g, e_g)` in `evalAuthCircuit` from fresh uniform
`ZMod (q κ) × ZMod (q κ)` tuples has exact advantage `0` against any distinguisher. -/
theorem spdzOnline_openedMasks_indistinguishableWithin {Resource : Type*} {q : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] {m : ℕ} [NeZero m] {inCount outCount : ℕ}
    (C : ∀ κ, Circuit (arithSignature (ZMod (q κ))) inCount outCount)
    (alpha : ∀ κ, ZMod (q κ)) (inputs : ∀ κ, Fin inCount → AuthShare (q κ) m)
    (Within : ℕ → Resource →
      (∀ κ, (ProgramMulGate (C κ).program → ZMod (q κ) × ZMod (q κ)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (do
        let triples ← sampleCircuitTriples (q κ) m (C κ) (alpha κ)
        D κ (evalAuthCircuit (C κ) (inputs κ) triples).openedMasks))
      (fun D κ => ProbComp.eval (do
        let masks ← ProbComp.uniform (ProgramMulGate (C κ).program → ZMod (q κ) × ZMod (q κ))
        D κ masks))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  have hbind :
      ProbComp.eval (do
        let triples ← sampleCircuitTriples (q κ) m (C κ) (alpha κ)
        D κ (evalAuthCircuit (C κ) (inputs κ) triples).openedMasks) =
      (ProbComp.eval (do
        let triples ← sampleCircuitTriples (q κ) m (C κ) (alpha κ)
        return (evalAuthCircuit (C κ) (inputs κ) triples).openedMasks)).bind
          fun masks => ProbComp.eval (D κ masks) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [hbind, eval_openedMasks_eq_uniform (C κ) (alpha κ) (inputs κ), ProbComp.eval_bind,
    ProbComp.eval_uniform]
  exact (Game.advantage_self _).le

/-! ### Triple sacrificing concrete `Game.SuccWithin` and `0`-error transcript privacy -/

/-- **Concrete `1 / q` `Game.SuccWithin` soundness of single sacrificing (`Sacrifice`):**
whenever the target triple is invalid (`c ≠ a * b`), the sacrifice check passes with probability
at most `1 / q κ`. -/
theorem sacrificeCheck_succWithin {Adversary Resource : Type*} {q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (a b c f g h : Adversary → ∀ κ, ZMod (q κ))
    (habc : ∀ A κ, a A κ * b A κ ≠ c A κ)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ProbComp.eval (Sacrifice.sacrificeCheckGame (q κ) (a A κ) (b A κ) (c A κ)
        (f A κ) (g A κ) (h A κ)))
      Within (fun κ _ => (1 : ℝ≥0) / q κ) := fun κ _ A _ => by
  dsimp only
  simpa only [Nat.cast_one] using succProbability_le_div_of_ennreal _ 1 (q κ)
    (Fact.out : Nat.Prime (q κ)).ne_zero
    (by
      rw [Nat.cast_one, one_div]
      exact (Sacrifice.eval_sacrificeCheckGame_true_eq_inv_of_invalid
        (habc A κ) (f A κ) (g A κ) (h A κ)).le)

/-- **Concrete `(1 / q) ^ k` `Game.SuccWithin` soundness of `k`-fold parallel sacrificing.** -/
theorem sacrificeBatchCheck_succWithin {Adversary Resource : Type*} {q k : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (a b c : Adversary → ∀ κ, ZMod (q κ))
    (f g h : Adversary → ∀ κ, Fin (k κ) → ZMod (q κ))
    (habc : ∀ A κ, a A κ * b A κ ≠ c A κ)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => ProbComp.eval (Sacrifice.sacrificeBatchCheckGame (q κ) (k κ)
        (a A κ) (b A κ) (c A κ) (f A κ) (g A κ) (h A κ)))
      Within (fun κ _ => ((1 : ℝ≥0) / q κ) ^ k κ) := fun κ _ A _ => by
  dsimp only
  exact succProbability_le_inv_pow_of_ennreal _ (q κ) (k κ) (Fact.out : Nat.Prime (q κ)).ne_zero
    (Sacrifice.eval_sacrificeBatchCheckGame_true_eq_inv_pow_of_invalid
      (habc A κ) (f A κ) (g A κ) (h A κ)).le

/-- **Concrete `0`-error transcript simulation for triple sacrificing.** -/
theorem sacrificeTranscript_indistinguishableWithin {Resource : Type*} {q : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] (a b c t : ∀ κ, ZMod (q κ)) (hc : ∀ κ, c κ = a κ * b κ)
    (Within : ℕ → Resource → (∀ κ, ((ZMod (q κ) × ZMod (q κ)) × ZMod (q κ)) → ProbComp Bool) →
      Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval
        (Sacrifice.sacrificeTranscriptGame (q κ) (a κ) (b κ) (c κ) (t κ) >>= D κ))
      (fun D κ => ProbComp.eval (Sacrifice.sacrificeTranscriptSim (q κ) >>= D κ))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  rw [ProbComp.eval_bind, ProbComp.eval_bind,
    Sacrifice.eval_sacrificeTranscriptGame_eq_sim (hc κ) (t κ)]
  exact (Game.advantage_self _).le

/-! ### Non-vacuity lower bound for `MACCheck` -/

private theorem eval_macCheck_trivial_row {p : ℕ} [Fact (Nat.Prime p)] (alpha : ZMod p) :
    ((PMF.uniformOfFintype (Fin 1 → ZMod p)).bind fun e =>
      ProbComp.eval (pure (decide (alpha * linearCombAddHom (fun _ => 1) e = 0)))) true =
    if alpha = 0 then (1 : ℝ≥0∞) else (p : ℝ≥0∞)⁻¹ := by
  by_cases ha : alpha = 0
  · simp only [ha, ↓reduceIte, zero_mul, decide_true, ProbComp.eval_pure, PMF.bind_const,
      PMF.pure_apply]
  · simp only [ha, ↓reduceIte, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply]
    rw [tsum_eq_single (0 : Fin 1 → ZMod p)]
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, pow_one,
        ZMod.card, map_zero, mul_zero, decide_true, ↓reduceIte, mul_one]
    · intro e he
      have he0 : e 0 ≠ 0 := fun h0 => he (funext fun i => by fin_cases i; exact h0)
      have hmul : alpha * linearCombAddHom (fun _ => 1) e ≠ 0 := by
        rw [linearCombAddHom_apply]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          mul_one]
        exact mul_ne_zero ha he0
      simp only [hmul, decide_false, Bool.true_eq_false, ↓reduceIte, mul_zero]

/-- Exact cheating probability `(2 * p - 1) / p ^ 2` for the `1`-element trivial shift
`err = ![1]`, `deltaShift = 0`: the adversary wins iff `alpha = 0` or `e 0 = 0`, refuting any
soundness bound strictly below `(2 * p - 1) / p ^ 2` (in particular `< 1 / p` or `0`). -/
theorem eval_macCheckSoundnessGame_trivial_eq {p : ℕ} [Fact (Nat.Prime p)] :
    (ProbComp.eval (macCheckSoundnessGame p 1 (fun _ => 1) (fun _ => 0))) true =
      ((2 * p - 1 : ℕ) : ℝ≥0∞) / ((p * p : ℕ) : ℝ≥0∞) := by
  have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have hp1 : 1 ≤ p := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp0)
  rw [macCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
  have hterm : ∀ alpha : ZMod p,
      (ProbComp.eval (do
        let e ← ProbComp.uniform (Fin 1 → ZMod p)
        pure (decide (alpha * linearCombAddHom (fun _ => 1) e = 0)))) true =
      if alpha = 0 then (1 : ℝ≥0∞) else (p : ℝ≥0∞)⁻¹ := fun alpha => by
    simpa only [ProbComp.eval_bind, ProbComp.eval_uniform] using eval_macCheck_trivial_row alpha
  simp_rw [hterm]
  rw [tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, ↓reduceIte, mul_one]
  have hrest :
      (∑ a ∈ Finset.univ.erase (0 : ZMod p),
        (p : ℝ≥0∞)⁻¹ * if a = 0 then (1 : ℝ≥0∞) else (p : ℝ≥0∞)⁻¹) =
      ((p - 1 : ℕ) : ℝ≥0∞) * ((p : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹) := by
    have heq : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
        (p : ℝ≥0∞)⁻¹ * (if a = 0 then (1 : ℝ≥0∞) else (p : ℝ≥0∞)⁻¹) =
          (p : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹ := fun a ha => by
      simp only [(Finset.mem_erase.mp ha).1, ↓reduceIte]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hrest]
  have hp_pos : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hnat : ((2 * p - 1 : ℕ) : ℝ≥0∞) = (p : ℝ≥0∞) + (p - 1 : ℕ) := by norm_cast; omega
  calc (p : ℝ≥0∞)⁻¹ + ((p - 1 : ℕ) : ℝ≥0∞) * ((p : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹)
      = ((p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹) * (p : ℝ≥0∞)⁻¹ +
          ((p - 1 : ℕ) : ℝ≥0∞) * ((p : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hp_pos hp_top, one_mul]
    _ = ((p : ℝ≥0∞) + (p - 1 : ℕ)) * ((p : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹) := by ring
    _ = ((2 * p - 1 : ℕ) : ℝ≥0∞) / ((p * p : ℕ) : ℝ≥0∞) := by
        rw [hnat, Nat.cast_mul, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hp_pos) (Or.inl hp_top)]

/-- **Non-vacuity refutation for `MACCheck`:** no `SuccWithin` bound strictly below
`(2 * p - 1) / p ^ 2` holds on `macCheckSoundnessGame p 1`. -/
theorem not_spdzMacCheck_succWithin_lt {p : ℕ} [Fact (Nat.Prime p)] {ε : ℝ≥0}
    (hε : ε < ((2 * p - 1 : ℕ) : ℝ≥0) / (p * p)) :
    ¬ Game.SuccWithin
      (fun (f : Fin 1 → ZMod p) _ => ProbComp.eval (macCheckSoundnessGame p 1 f (fun _ => 0)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  intro h
  have hle := h 0 () (fun _ => 1) trivial
  have hsucc : Game.succProbability
      (ProbComp.eval (macCheckSoundnessGame p 1 (fun _ => 1) (fun _ => 0))) =
      ((2 * p - 1 : ℕ) : ℝ≥0) / (p * p) := by
    have hnn := congrArg ENNReal.toNNReal (@eval_macCheckSoundnessGame_trivial_eq p _)
    simpa only [Game.succProbability, ENNReal.toNNReal_div, ENNReal.toNNReal_mul,
      ENNReal.toNNReal_natCast, Nat.cast_mul] using hnn
  exact absurd (hle.trans_lt (hsucc ▸ hε)) (lt_irrefl _)

end Cslib.Crypto.Protocols.MPC.SPDZ
