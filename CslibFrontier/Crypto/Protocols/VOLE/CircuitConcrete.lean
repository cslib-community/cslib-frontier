/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.VOLE.CircuitPrivacy
public import CslibFrontier.Crypto.Protocols.VOLE.CircuitSound
public import CslibFrontier.Crypto.Protocols.VOLE.NativePPT
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Card

/-!
# Concrete-Security Bounds for Arithmetic-Circuit VOLE-ZK and Native Simulation

This module lifts the circuit-level VOLE soundness theorem (`circuitCheck_sound`), full-view
receiver simulation (`circuitReceiverView_eq_simulate`), and list-level native simulation
(`Native.receiverView_eq_eval_simulate`, `Native.isPPTOn_simulate`) into canonical
`Game.SuccWithin` and `Game.IndistinguishableWithin` statements, together with an explicit
two-root cheating prover achieving probability `≥ 2 / |F|` against a false `1 * 1 = 0` circuit
statement.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.VOLECircuitAdv`: bundled public circuit statement and role-local
  prover strategy for `circuitCheck C`.
* `Cslib.Crypto.Protocols.VOLE.voleCircuitCheckGame`: Boolean verifier acceptance game in
  `voleWorld`.
* `Cslib.Crypto.Protocols.VOLE.voleCircuitSquare`,
  `Cslib.Crypto.Protocols.VOLE.voleCircuitSquareGate`,
  `Cslib.Crypto.Protocols.VOLE.voleCircuitCheatAdv`: explicit false `1 * 1 = 0` circuit statement
  and cheating prover accepting on both `Δ = 0` and `Δ = 1`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.succProbability_voleCircuitCheckGame_le_mixture`,
  `Cslib.Crypto.Protocols.VOLE.succProbability_voleCircuitCheckGame_le`,
  `Cslib.Crypto.Protocols.VOLE.voleCircuit_succWithin_mixture`,
  `Cslib.Crypto.Protocols.VOLE.voleCircuit_succWithin`,
  `Cslib.Crypto.Protocols.VOLE.voleCircuit_indistinguishableWithin`: circuit-size-independent
  `1 / |F| + (1 - 1 / |F|) * (2 / |F|)` and `3 / |F|` concrete soundness bounds.
* `Cslib.Crypto.Protocols.VOLE.circuitReceiver_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` full-view receiver simulation for satisfying circuit traces.
* `Cslib.Crypto.Protocols.VOLE.nativeVOLE_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.VOLE.nativeVOLE_isPPTOn`: concrete `0`-error
  `Game.IndistinguishableWithin` native simulation and uniform strict-PPT certificate.
* `Cslib.Crypto.Protocols.VOLE.two_div_le_succProbability_voleCircuitCheat`,
  `Cslib.Crypto.Protocols.VOLE.not_voleCircuit_succWithin_lt`: non-vacuity lower bound refuting
  every false-circuit `Game.SuccWithin` bound strictly below `2 / |F|`.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib.Circuits Cslib.Crypto Cslib.Interactive Cslib.Interactive.Spec Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal Matrix

/-! ### Circuit soundness (`1/|F| + (1 - 1/|F|)*(2/|F|) ≤ 3/|F|`) -/

/-- Bundled public statement `(inputs, outputs)` and role-local sender strategy for
`circuitCheck`. -/
structure VOLECircuitAdv (F : Type) [CommRing F] {p k m : ℕ}
    (C : Circuit (arithSignature F) (p + k) m) (α : Type) where
  /-- Claimed public input and public output tuple. -/
  statement : (Fin p → F) × (Fin m → F)
  /-- Role-local prover strategy in `voleSenderSpec`. -/
  prover : ProbOracleComp (voleSenderSpec F (((p + k) + C.size) + 1))
    (ProverStrategy (ProbOracleComp (voleSenderSpec F (((p + k) + C.size) + 1)))
      (circuitCheckSpec C) α)

/-- Boolean soundness game for `circuitCheck C` in `voleWorld`: returns `true` iff the verifier
accepts (`verOut = some ()`). -/
@[expose] noncomputable def voleCircuitCheckGame {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    {p k m : ℕ} (C : Circuit (arithSignature F) (p + k) m) {α : Type}
    (adv : VOLECircuitAdv F C α) : Game :=
  ((voleWorld F (((p + k) + C.size) + 1)).eval
    ((circuitCheck C).verifier.execute adv.statement adv.prover)).map
      fun (_, verOut, _) => decide (verOut = some ())

/-- Exact mixture bound `1 / |F| + (1 - 1 / |F|) * (2 / |F|)` for `voleCircuitCheckGame` on any
unsatisfiable circuit statement. -/
theorem succProbability_voleCircuitCheckGame_le_mixture {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {p k m : ℕ} (C : Circuit (arithSignature F) (p + k) m) {α : Type}
    (adv : VOLECircuitAdv F C α)
    (hfalse : ¬ ∃ w, C.eval (arithInterpretation F) (Fin.append adv.statement.1 w) =
      adv.statement.2) :
    Game.succProbability (voleCircuitCheckGame C adv) ≤
      (Fintype.card F : ℝ≥0)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0)⁻¹) * (2 / (Fintype.card F : ℝ≥0)) := by
  have hsound := circuitCheck_sound C adv.statement hfalse α adv.prover
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
  rw [← PMF.toOuterMeasure_apply_singleton, voleCircuitCheckGame, PMF.toOuterMeasure_map_apply]
  have hcoe : (Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (2 / (Fintype.card F : ℝ≥0∞)) =
      (((Fintype.card F : ℝ≥0)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0)⁻¹) * (2 / (Fintype.card F : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_sub, ENNReal.coe_one,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_ofNat, ENNReal.coe_natCast]
  rw [← hcoe]
  refine le_trans (MeasureTheory.measure_mono ?_) hsound
  rintro ⟨_, verOut, _⟩ hr
  simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hr
  simpa using (⟨(), hr⟩ : ∃ x' : Unit, verOut = some x')

/-- Simpler `3 / |F|` circuit soundness bound independent of `C.size`. -/
theorem succProbability_voleCircuitCheckGame_le {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {p k m : ℕ} (C : Circuit (arithSignature F) (p + k) m) {α : Type}
    (adv : VOLECircuitAdv F C α)
    (hfalse : ¬ ∃ w, C.eval (arithInterpretation F) (Fin.append adv.statement.1 w) =
      adv.statement.2) :
    Game.succProbability (voleCircuitCheckGame C adv) ≤ 3 / (Fintype.card F : ℝ≥0) := by
  refine (succProbability_voleCircuitCheckGame_le_mixture C adv hfalse).trans ?_
  calc (Fintype.card F : ℝ≥0)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0)⁻¹) * (2 / (Fintype.card F : ℝ≥0))
      ≤ (Fintype.card F : ℝ≥0)⁻¹ + 1 * (2 / (Fintype.card F : ℝ≥0)) := by
        gcongr
        exact tsub_le_self
    _ = 3 / (Fintype.card F : ℝ≥0) := by rw [inv_eq_one_div, one_mul]; ring

/-- **Concrete mixture `Game.SuccWithin` bound for `circuitCheck`.** -/
theorem voleCircuit_succWithin_mixture {Adversary Resource : Type*}
    {F α : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {p k m : ℕ → ℕ} (C : ∀ κ, Circuit (arithSignature (F κ)) (p κ + k κ) (m κ))
    (strategy : Adversary → ∀ κ, VOLECircuitAdv (F κ) (C κ) (α κ))
    (hfalse : ∀ A κ, ¬ ∃ w, (C κ).eval (arithInterpretation (F κ))
      (Fin.append (strategy A κ).statement.1 w) = (strategy A κ).statement.2)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => voleCircuitCheckGame (C κ) (strategy A κ)) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹ +
        (1 - (Fintype.card (F κ) : ℝ≥0)⁻¹) * (2 / (Fintype.card (F κ) : ℝ≥0))) :=
  fun κ _ A _ => succProbability_voleCircuitCheckGame_le_mixture (C κ) (strategy A κ) (hfalse A κ)

/-- **Concrete `3 / |F|` `Game.SuccWithin` bound for `circuitCheck`** (independent of `C.size`). -/
theorem voleCircuit_succWithin {Adversary Resource : Type*}
    {F α : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {p k m : ℕ → ℕ} (C : ∀ κ, Circuit (arithSignature (F κ)) (p κ + k κ) (m κ))
    (strategy : Adversary → ∀ κ, VOLECircuitAdv (F κ) (C κ) (α κ))
    (hfalse : ∀ A κ, ¬ ∃ w, (C κ).eval (arithInterpretation (F κ))
      (Fin.append (strategy A κ).statement.1 w) = (strategy A κ).statement.2)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin
      (fun A κ => voleCircuitCheckGame (C κ) (strategy A κ)) Within
      (fun κ _ => 3 / (Fintype.card (F κ) : ℝ≥0)) :=
  fun κ _ A _ => succProbability_voleCircuitCheckGame_le (C κ) (strategy A κ) (hfalse A κ)

/-- **Concrete `3 / |F|` `Game.IndistinguishableWithin` bound for `circuitCheck`.** -/
theorem voleCircuit_indistinguishableWithin {Adversary Resource : Type*}
    {F α : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {p k m : ℕ → ℕ} (C : ∀ κ, Circuit (arithSignature (F κ)) (p κ + k κ) (m κ))
    (strategy : Adversary → ∀ κ, VOLECircuitAdv (F κ) (C κ) (α κ))
    (hfalse : ∀ A κ, ¬ ∃ w, (C κ).eval (arithInterpretation (F κ))
      (Fin.append (strategy A κ).statement.1 w) = (strategy A κ).statement.2)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin
      (fun A κ => voleCircuitCheckGame (C κ) (strategy A κ))
      (fun _ _ => PMF.pure false) Within
      (fun κ _ => 3 / (Fintype.card (F κ) : ℝ≥0)) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
    (voleCircuit_succWithin C strategy hfalse Within)

/-! ### Circuit zero-knowledge privacy & native PPT concrete simulation (`0`-error) -/

/-- **Concrete `0`-error `Game.IndistinguishableWithin` zero-knowledge privacy** of
`circuitReceiverView` against the witness-free simulator `circuitReceiverSimulate` for every
satisfying circuit witness `w κ` and arbitrary distinguisher class `Within`. -/
theorem circuitReceiver_indistinguishableWithin {Resource : Type*} {Aux View : Type}
    {F : ℕ → Type} [∀ κ, CommRing (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {p k m : ℕ → ℕ} (C : ∀ κ, Circuit (arithSignature (F κ)) (p κ + k κ) (m κ))
    (stmt : ∀ κ, (Fin (p κ) → F κ) × (Fin (m κ) → F κ))
    (V : ∀ κ, Aux → ProbOracleComp (voleReceiverSpec (F κ) (((p κ + k κ) + (C κ).size) + 1))
      (VerifierStrategy
        (ProbOracleComp (voleReceiverSpec (F κ) (((p κ + k κ) + (C κ).size) + 1)))
        (circuitCheckSpec (C κ)) View))
    (w : ∀ κ, Fin (k κ) → F κ) (z : Aux)
    (hy : ∀ κ, (C κ).eval (arithInterpretation (F κ)) (Fin.append (stmt κ).1 (w κ)) =
      (stmt κ).2)
    (Within : ℕ → Resource →
      (∀ κ, (F κ × (Fin (((p κ + k κ) + (C κ).size) + 1) → F κ)) ×
        Transcript (circuitCheckSpec (C κ)) × View → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (circuitReceiverView (C κ) (stmt κ) (V κ) (w κ) z).bind
        fun v => ProbComp.eval (D κ v))
      (fun D κ => ProbComp.eval (circuitReceiverSimulate (C κ) (stmt κ) (V κ) z >>= D κ))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [circuitReceiverView_eq_simulate (C κ) (stmt κ) (V κ) (w κ) z (hy κ), ← ProbComp.eval_bind]
    exact (Game.advantage_self _).le

/-- **Concrete `0`-error `Game.IndistinguishableWithin` simulation by the list-level native
simulator `Native.simulate`**, over fixed ring `F`, layout `layout`, and receiver callbacks
`receiver`. -/
theorem nativeVOLE_indistinguishableWithin {Resource F I First State Result : Type}
    [CommRing F] [Fintype F] [DecidableEq F]
    {n m : ℕ → ℕ} (left right output : ∀ κ, Fin (m κ) → Fin (n κ))
    (sample : ProbComp F) (hsample : ProbComp.eval sample = PMF.uniformOfFintype F)
    (receiver : Native.Receiver F I First State Result) (layout : I → Native.Input)
    (first : I → Native.Share F → List F → First) (input : ℕ → I)
    (hlayout : ∀ κ, layout (input κ) = Native.inputOfMaps (left κ) (right κ) (output κ))
    (w : ∀ κ, Fin (n κ) → F)
    (hw : ∀ κ i, w κ (left κ i) * w κ (right κ i) = w κ (output κ i))
    (Within : ℕ → Resource → (∀ _ : ℕ, Native.View F Result → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((maskedMulCheckReceiverView (left κ) (right κ) (output κ)
          ((receiver.mapFirst first).strategy (n κ) List.ofFn (Fin.val (n := m κ)))
          (w κ) (input κ)).map Native.viewToLists).bind fun v => ProbComp.eval (D κ v))
      (fun D κ =>
        ProbComp.eval (Native.simulate sample receiver layout first (input κ) >>= D κ))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [Native.receiverView_eq_eval_simulate (left κ) (right κ) (output κ) sample hsample
      receiver layout first (input κ) (hlayout κ) (w κ) (hw κ), ← ProbComp.eval_bind]
    exact (Game.advantage_self _).le

/-- Uniform strict-PPT runtime certificate of `Native.simulate` lifted alongside
`nativeVOLE_indistinguishableWithin`. -/
theorem nativeVOLE_isPPTOn {F I First State Result : Type} [CommRing F] [Finite F]
    {eF : F ↪ List Bool} {eInput : I ↪ List Bool} {eFirst : First ↪ List Bool}
    {eState : State ↪ List Bool} {eResult : Result ↪ List Bool}
    (sample : ProbComp F) (receiver : Native.Receiver F I First State Result)
    (layout : I → Native.Input) (first : I → Native.Share F → List F → First)
    (hsample : IsPPTOn encUnit eF (fun _ : Unit => sample))
    (hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2)
      (encProd eF eF) eF)
    (hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2)
      (encProd eF eF) eF)
    (hmul : ComputableInPolyTime (fun p : F × F => p.1 * p.2)
      (encProd eF eF) eF)
    (hlayout : ComputableInPolyTime layout eInput Native.encInput)
    (hfirst : ComputableInPolyTime
      (fun p : I × Native.Share F × List F => first p.1 p.2.1 p.2.2)
      (encProd eInput (encProd (Native.encShare eF) (encList eF))) eFirst)
    (hinit : IsPPTOn (encProd eInput (Native.encShare eF)) eState
      (fun p : I × Native.Share F => receiver.init p.1 p.2))
    (hchallenge : IsPPTOn
      (encProd eInput (encProd (Native.encShare eF) (encProd eState eFirst)))
      (encProd (encList eF) eState)
      (fun p : I × Native.Share F × State × First =>
        receiver.challenge p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hreceive : IsPPTOn
      (encProd eInput (encProd (Native.encShare eF)
        (encProd eState (encProd eF eF)))) eState
      (fun p : I × Native.Share F × State × (F × F) =>
        receiver.receive p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hterminal : IsPPTOn (encProd eInput (encProd (Native.encShare eF) eState))
      eResult (fun p : I × Native.Share F × State => receiver.terminal p.1 p.2.1 p.2.2)) :
    IsPPTOn eInput (Native.encView eF eResult)
      (Native.simulate sample receiver layout first) :=
  Native.isPPTOn_simulate sample receiver layout first eInput eFirst eState eResult
    hsample hadd hsub hmul hlayout hfirst hinit hchallenge hreceive hterminal

/-! ### Non-vacuity: false `1 * 1 = 0` squaring circuit cheating prover (`≥ 2 / |F|`) -/

/-- One-gate squaring circuit `x ↦ x * x` with `1` public input, `0` witness inputs, and `1`
public output. -/
@[expose, reducible] def voleCircuitSquare (F : Type) : Circuit (arithSignature F) (1 + 0) 1 :=
  Circuit.oneGate .mul (fun _ => 0)

/-- No witness exists for `voleCircuitSquare F` on the false statement `1 * 1 = 0`. -/
theorem voleCircuitSquare_false (F : Type) [Field F] :
    ¬ ∃ w : Fin 0 → F,
      (voleCircuitSquare F).eval (arithInterpretation F) (Fin.append (fun _ => 1) w) =
        fun _ => 0 := by
  rintro ⟨w, h⟩
  have h0 := congrFun h 0
  change (1 : F) * 1 = 0 at h0
  simp at h0

private lemma voleCircuitSquare_line0 (F : Type) :
    (voleCircuitSquare F).program.lines ⟨0, by simp [voleCircuitSquare]⟩ =
      ⟨(ArithOp.mul : (arithSignature F).Op), fun _ => .input 0⟩ := by
  have hfin : (⟨0, by simp [voleCircuitSquare]⟩ : Fin (voleCircuitSquare F).size) =
      Fin.last 0 := Fin.ext rfl
  dsimp [voleCircuitSquare, Circuit.oneGate] at hfin ⊢
  rw [hfin]
  exact Program.lines_gate_last _ _

/-- The unique multiplication gate index `0` of `voleCircuitSquare F`. -/
@[expose] def voleCircuitSquareGate (F : Type) : CircuitMulGate (voleCircuitSquare F) :=
  ⟨⟨0, by simp [voleCircuitSquare]⟩, by rw [voleCircuitSquare_line0 F]⟩

/-- Role-local cheating prover strategy claiming `1 * 1 = 0` on `voleCircuitSquare F`. -/
@[expose] noncomputable def voleCircuitCheatProver (F : Type) [CommRing F] :
    ProbOracleComp (voleSenderSpec F (((1 + 0) + (voleCircuitSquare F).size) + 1))
      (ProverStrategy
        (ProbOracleComp (voleSenderSpec F (((1 + 0) + (voleCircuitSquare F).size) + 1)))
        (circuitCheckSpec (voleCircuitSquare F)) Unit) := do
  let setup ← ProbOracleComp.query ()
  let aTarget : Fin ((1 + 0) + (voleCircuitSquare F).size) → F := ![1, 0]
  let d : Fin ((1 + 0) + (voleCircuitSquare F).size) → F := aTarget - Fin.init setup.1
  let linOpen : (Fin 1 ⊕ Fin (voleCircuitSquare F).size ⊕ Fin 1) → F :=
    fun row => (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ Fin.init setup.2) row
  return (show ProbOracleComp
      (voleSenderSpec F (((1 + 0) + (voleCircuitSquare F).size) + 1))
      (((Fin ((1 + 0) + (voleCircuitSquare F).size) → F) ×
        ((Fin 1 ⊕ Fin (voleCircuitSquare F).size ⊕ Fin 1) → F)) ×
        ((CircuitMulGate (voleCircuitSquare F) → F) →
          ProbOracleComp (voleSenderSpec F (((1 + 0) + (voleCircuitSquare F).size) + 1))
            (ProbOracleComp (voleSenderSpec F (((1 + 0) + (voleCircuitSquare F).size) + 1))
              ((F × F) × Unit)))) from pure
    ((d, linOpen), fun r =>
      let w0 := r (voleCircuitSquareGate F)
      pure (pure
        ((w0 * (2 * setup.2 0 - setup.2 1 + 1) + setup.1 2,
          w0 * (setup.2 0 * setup.2 0) + setup.2 2), ()))))

/-- Explicit cheating prover claiming `1 * 1 = 0` on `voleCircuitSquare F`: commits to wire values
`![1, 0]` (satisfying all linear checks identically) and chooses its masked multiplication reply so
that `Δ = 0` and `Δ = 1` always verify. -/
@[expose] noncomputable def voleCircuitCheatAdv (F : Type) [CommRing F] :
    VOLECircuitAdv F (voleCircuitSquare F) Unit where
  statement := (fun _ => 1, fun _ => 0)
  prover := voleCircuitCheatProver F

private lemma voleCircuitSquare_linear (F : Type) [CommRing F]
    (row : Fin 1 ⊕ Fin (voleCircuitSquare F).size ⊕ Fin 1) :
    (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ (![1, 0] : Fin _ → F)) row =
      circuitLinearTargets (voleCircuitSquare F) (fun _ => 1) (fun _ => 0) row := by
  rcases row with i | (i | j)
  · have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    have hidx : ((Wire.equiv (1 + 0) (voleCircuitSquare F).size).trans finSumFinEquiv)
        (.input (Fin.castAdd 0 (0 : Fin 1))) = 0 := Fin.ext rfl
    rw [hi]
    simp only [circuitLinearCoeffs, circuitLinearTargets, Matrix.mulVec, dotProduct]
    rw [hidx, Finset.sum_eq_single_of_mem (0 : Fin ((1 + 0) + (voleCircuitSquare F).size))
      (Finset.mem_univ _)]
    · rw [Pi.single_eq_same, one_mul]; rfl
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_mul]
  · have hlt : i.val < 1 := by simpa [voleCircuitSquare] using i.isLt
    have hi : i = ⟨0, by simp [voleCircuitSquare]⟩ := Fin.ext (Nat.lt_one_iff.mp hlt)
    have hline := voleCircuitSquare_line0 F
    rw [hi]
    dsimp only [circuitLinearCoeffs, circuitLinearTargets, Matrix.mulVec]
    rw [hline]
    dsimp only [dotProduct]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    have hidx : (((Wire.equiv (1 + 0) (voleCircuitSquare F).size).trans finSumFinEquiv)
        ((voleCircuitSquare F).outputs 0)) = 1 := Fin.ext rfl
    rw [hj]
    simp only [circuitLinearCoeffs, circuitLinearTargets, Matrix.mulVec, dotProduct]
    rw [hidx, Finset.sum_eq_single_of_mem (1 : Fin ((1 + 0) + (voleCircuitSquare F).size))
      (Finset.mem_univ _)]
    · rw [Pi.single_eq_same, one_mul]; rfl
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_mul]

private lemma voleCircuitSquare_mulInput (F : Type) (side : Fin 2) :
    circuitMulInput (voleCircuitSquare F) (voleCircuitSquareGate F) side = 0 := by
  have hcast : ∀ (line : Line (arithSignature F) (1 + 0) (voleCircuitSquare F).size)
      (_ : line = ⟨(ArithOp.mul : (arithSignature F).Op), fun _ => .input 0⟩)
      (hop : line.op = ArithOp.mul),
      line.wires (Fin.cast (by rw [hop]) side) = .input 0 := by
    rintro _ rfl _; rfl
  have hline : (voleCircuitSquare F).program.lines (voleCircuitSquareGate F).val =
      ⟨(ArithOp.mul : (arithSignature F).Op), fun _ => .input 0⟩ :=
    voleCircuitSquare_line0 F
  rw [circuitMulInput, hcast _ hline (voleCircuitSquareGate F).property]
  exact Fin.ext rfl

private lemma voleCircuitCheat_verify (F : Type) [CommRing F] [DecidableEq F]
    (u v : Fin (((1 + 0) + (voleCircuitSquare F).size) + 1) → F)
    (r : CircuitMulGate (voleCircuitSquare F) → F) (delta : F)
    (hdelta : delta = 0 ∨ delta = 1) :
    let g0 := voleCircuitSquareGate F
    let aTarget : Fin ((1 + 0) + (voleCircuitSquare F).size) → F := ![1, 0]
    let first : (Fin ((1 + 0) + (voleCircuitSquare F).size) → F) ×
        ((Fin 1 ⊕ Fin (voleCircuitSquare F).size ⊕ Fin 1) → F) :=
      (aTarget - Fin.init u,
        fun row => (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ Fin.init v) row)
    let reply : F × F :=
      (r g0 * (2 * v 0 - v 1 + 1) + u 2, r g0 * (v 0 * v 0) + v 2)
    circuitVerify (voleCircuitSquare F) (fun _ => 1, fun _ => 0)
      (voleSample u v delta).receiverView first r reply = true := by
  intro g0 aTarget first reply
  have hiff := circuitVerify_sample_iff (voleCircuitSquare F) (fun _ => 1, fun _ => 0)
    u v first r reply delta
  dsimp only at hiff
  rw [hiff]
  have ha : Fin.init u + first.1 = aTarget := add_sub_cancel _ _
  rw [ha]
  constructor
  · intro row
    rw [voleCircuitSquare_linear F row]
  · have huniv : (Finset.univ : Finset (CircuitMulGate (voleCircuitSquare F))) = {g0} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      rcases i with ⟨iv, hp⟩
      fin_cases iv
      exact Subtype.ext (Fin.ext (by simp [g0, voleCircuitSquareGate]))
    have hin0 := voleCircuitSquare_mulInput F 0
    have hin1 := voleCircuitSquare_mulInput F 1
    have hout : circuitMulOutput (voleCircuitSquare F) g0 = 1 := by
      ext; simp [circuitMulOutput, g0]
    rw [Finset.sum_eq_single_of_mem g0 (Finset.mem_univ _) fun i _ hi =>
      (hi (Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ i))).elim]
    change r g0 * (((aTarget (circuitMulInput (voleCircuitSquare F) g0 0) * delta +
          v (circuitMulInput (voleCircuitSquare F) g0 0).castSucc) *
        (aTarget (circuitMulInput (voleCircuitSquare F) g0 1) * delta +
          v (circuitMulInput (voleCircuitSquare F) g0 1).castSucc)) -
        (aTarget (circuitMulOutput (voleCircuitSquare F) g0) * delta +
          v (circuitMulOutput (voleCircuitSquare F) g0).castSucc) * delta) =
      (reply.1 - u 2) * delta + (reply.2 - v 2)
    rw [hin0, hin1, hout]
    have ha0 : aTarget 0 = 1 := rfl
    have ha1 : aTarget 1 = 0 := rfl
    have hc0 : (0 : Fin ((1 + 0) + (voleCircuitSquare F).size)).castSucc = 0 := Fin.ext rfl
    have hc1 : (1 : Fin ((1 + 0) + (voleCircuitSquare F).size)).castSucc = 1 := Fin.ext rfl
    rw [ha0, ha1, hc0, hc1]
    simp only [reply]
    rcases hdelta with rfl | rfl <;> ring

private theorem le_bind_apply_of_forall_le {α β : Type} (p : PMF α) (f : α → PMF β)
    (s : Set β) (c : ℝ≥0∞) (hc : ∀ a, c ≤ (f a).toOuterMeasure s) :
    c ≤ (p.bind f).toOuterMeasure s := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc c = (∑' a, p a) * c := by rw [p.tsum_coe, one_mul]
    _ = ∑' a, p a * c := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' a, p a * (f a).toOuterMeasure s :=
        tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (hc a) zero_le

private lemma voleCircuitCheat_law (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    voleCircuitCheckGame (voleCircuitSquare F) (voleCircuitCheatAdv F) = do
      let u ← PMF.uniformOfFintype (Fin (((1 + 0) + (voleCircuitSquare F).size) + 1) → F)
      let v ← PMF.uniformOfFintype (Fin (((1 + 0) + (voleCircuitSquare F).size) + 1) → F)
      let r ← PMF.uniformOfFintype (CircuitMulGate (voleCircuitSquare F) → F)
      let delta ← PMF.uniformOfFintype F
      let g0 := voleCircuitSquareGate F
      let aTarget : Fin ((1 + 0) + (voleCircuitSquare F).size) → F := ![1, 0]
      let first := (aTarget - Fin.init u,
        fun row => (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ Fin.init v) row)
      let reply := (r g0 * (2 * v 0 - v 1 + 1) + u 2, r g0 * (v 0 * v 0) + v 2)
      return circuitVerify (voleCircuitSquare F) (fun _ => 1, fun _ => 0)
        (voleSample u v delta).receiverView first r reply := by
  rw [voleCircuitCheckGame, voleCircuitCheatAdv, circuitCheck_eval_execute]
  simp only [voleCircuitCheatProver, interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  congr 1 with u : 1; congr 1 with v : 1; congr 1 with r : 1; congr 1 with delta : 1
  refine congrArg PMF.pure ?_
  split_ifs with h
  · simpa using h.symm
  · simpa using (Bool.eq_false_iff.mpr h).symm

/-- Exact lower bound `2 / |F| ≤ succProbability (voleCircuitCheckGame (voleCircuitSquare F)
(voleCircuitCheatAdv F))` over every finite field `F`. -/
theorem two_div_le_succProbability_voleCircuitCheat (F : Type) [Field F] [Fintype F]
    [DecidableEq F] :
    2 / (Fintype.card F : ℝ≥0) ≤
      Game.succProbability (voleCircuitCheckGame (voleCircuitSquare F)
        (voleCircuitCheatAdv F)) := by
  have houter : (2 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
      (voleCircuitCheckGame (voleCircuitSquare F) (voleCircuitCheatAdv F)).toOuterMeasure
        {true} := by
    rw [voleCircuitCheat_law]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine le_bind_apply_of_forall_le _ _ _ _ fun u =>
      le_bind_apply_of_forall_le _ _ _ _ fun v =>
      le_bind_apply_of_forall_le _ _ _ _ fun r => ?_
    change (2 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
      ((PMF.uniformOfFintype F).map fun delta => _).toOuterMeasure {true}
    classical
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype]
    let g0 := voleCircuitSquareGate F
    let aTarget : Fin ((1 + 0) + (voleCircuitSquare F).size) → F := ![1, 0]
    let first := (aTarget - Fin.init u,
      fun row => (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ Fin.init v) row)
    let reply := (r g0 * (2 * v 0 - v 1 + 1) + u 2, r g0 * (v 0 * v 0) + v 2)
    have hpair : ({0, 1} : Finset F).card ≤
        (Finset.univ.filter fun delta : F =>
          delta ∈ (fun d : F => circuitVerify (voleCircuitSquare F) (fun _ => 1, fun _ => 0)
            (voleSample u v d).receiverView first r reply) ⁻¹' {true}).card := by
      refine Finset.card_le_card fun delta hmem => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, voleCircuitCheat_verify F u v r delta hmem⟩
    rw [Finset.card_pair zero_ne_one] at hpair
    dsimp only [first, reply, aTarget, g0] at hpair
    rw [div_eq_mul_inv]
    gcongr
    exact_mod_cast hpair
  rw [PMF.toOuterMeasure_apply_singleton] at houter
  have hcoe : (((2 : ℝ≥0) / (Fintype.card F : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
      (2 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_ofNat,
      ENNReal.coe_natCast]
  rw [← hcoe] at houter
  have htop : (voleCircuitCheckGame (voleCircuitSquare F) (voleCircuitCheatAdv F)) true ≠ ⊤ :=
    PMF.apply_ne_top _ true
  have hnn := ENNReal.toNNReal_mono htop houter
  simpa only [Game.succProbability, ENNReal.toNNReal_coe] using hnn

/-- **Non-vacuity refutation for arithmetic-circuit VOLE soundness:** no bound strictly below
`2 / |F|` (in particular `1 / |F|` or `0`) can hold for `voleCircuitCheckGame`, even on the
single-gate `voleCircuitSquare F` circuit against `voleCircuitCheatAdv F`. -/
theorem not_voleCircuit_succWithin_lt (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε : ℝ≥0} (hε : ε < 2 / (Fintype.card F : ℝ≥0)) :
    ¬ Game.SuccWithin
      (fun (_ : Unit) (_ : ℕ) =>
        voleCircuitCheckGame (voleCircuitSquare F) (voleCircuitCheatAdv F))
      (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  intro h
  have hle := h 0 () () trivial
  exact not_lt_of_ge ((two_div_le_succProbability_voleCircuitCheat F).trans hle) hε

end Cslib.Crypto.Protocols.VOLE
