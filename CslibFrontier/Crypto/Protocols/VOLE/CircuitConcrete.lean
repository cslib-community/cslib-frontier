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
import CslibFrontier.Crypto.Protocols.VOLE.CircuitSound
public import CslibFrontier.Crypto.Protocols.VOLE.Native
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete-Security Bounds for Arithmetic-Circuit VOLE-ZK and Native Simulation

This module lifts the circuit-level VOLE soundness theorem (`circuitCheck_sound`), full-view
receiver simulation (`circuitReceiverView_eq_simulate`), and list-level native simulation
(`Native.receiverView_eq_eval_simulate`) into canonical `Game.SuccWithin` and
`Game.IndistinguishableWithin` statements, together with an explicit two-root cheating prover
achieving probability `≥ 2 / |F|` against a false `1 * 1 = 0` circuit statement.

## Scope and model boundaries

* **Ideal cached-VOLE session (`voleCircuitCheckGame`, `circuitReceiver_indistinguishableWithin`)**:
  both statements operate in the single-session ideal VOLE world `voleWorld` against an honest
  receiver querying cached shares. In particular, `circuitReceiver_indistinguishableWithin`
  establishes single-session view simulation against the `noncomputable` simulator
  `circuitReceiverSimulate` with no runtime bound; it does not establish plain-model, concurrent,
  or PPT-simulator zero knowledge.
* **First-order native receiver (`nativeVOLE_indistinguishableWithin`)**: fixes a single commutative
  ring `F` and applies to the first-order callback subclass `Native.Receiver` rather than arbitrary
  higher-order verifier strategies; uniform strict-PPT certification of `Native.simulate` is
  separately proved in `VOLE.NativePPT` (`Native.isPPTOn_simulate`).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.VOLECircuitAdv`: bundled public circuit statement and role-local
  prover strategy for `circuitCheck C`.
* `Cslib.Crypto.Protocols.VOLE.voleCircuitCheckGame`: Boolean verifier acceptance game in
  `voleWorld`.
* `Cslib.Crypto.Protocols.VOLE.voleCircuitSquare`,
  `Cslib.Crypto.Protocols.VOLE.voleCircuitCheatAdv`: explicit false `1 * 1 = 0` circuit statement
  and cheating prover accepting on both `Δ = 0` and `Δ = 1`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.succProbability_voleCircuitCheckGame_le_mixture`,
  `Cslib.Crypto.Protocols.VOLE.succProbability_voleCircuitCheckGame_le`,
  `Cslib.Crypto.Protocols.VOLE.voleCircuit_succWithin_mixture`,
  `Cslib.Crypto.Protocols.VOLE.voleCircuit_succWithin`: circuit-size-independent
  `1 / |F| + (1 - 1 / |F|) * (2 / |F|)` and `3 / |F|` concrete soundness bounds.
* `Cslib.Crypto.Protocols.VOLE.circuitReceiver_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` single-session ideal receiver view simulation for satisfying
  circuit traces.
* `Cslib.Crypto.Protocols.VOLE.nativeVOLE_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` native simulation over fixed ring `F` and `Native.Receiver`.
* `Cslib.Crypto.Protocols.VOLE.two_div_le_succProbability_voleCircuitCheat`,
  `Cslib.Crypto.Protocols.VOLE.not_voleCircuit_succWithin_lt`: non-vacuity lower bound refuting
  every false-circuit `Game.SuccWithin` bound strictly below `2 / |F|` over arbitrary
  `{Adversary Resource}` and `{Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib.Circuits Cslib.Crypto Cslib.Interactive Cslib.Interactive.Spec Cslib.Probability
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
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ← PMF.toOuterMeasure_apply_singleton, voleCircuitCheckGame, PMF.toOuterMeasure_map_apply,
    ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_sub, ENNReal.coe_one,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_ofNat,
    ENNReal.coe_natCast]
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
    (Within : ℕ → Resource → Adversary → Prop)
    (hfalse : ∀ κ r A, Within κ r A → ¬ ∃ w, (C κ).eval (arithInterpretation (F κ))
      (Fin.append (strategy A κ).statement.1 w) = (strategy A κ).statement.2) :
    Game.SuccWithin
      (fun A κ => voleCircuitCheckGame (C κ) (strategy A κ)) Within
      (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹ +
        (1 - (Fintype.card (F κ) : ℝ≥0)⁻¹) * (2 / (Fintype.card (F κ) : ℝ≥0))) :=
  fun κ r A hw =>
    succProbability_voleCircuitCheckGame_le_mixture (C κ) (strategy A κ) (hfalse κ r A hw)

/-- **Concrete `3 / |F|` `Game.SuccWithin` bound for `circuitCheck`** (independent of `C.size`). -/
theorem voleCircuit_succWithin {Adversary Resource : Type*}
    {F α : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {p k m : ℕ → ℕ} (C : ∀ κ, Circuit (arithSignature (F κ)) (p κ + k κ) (m κ))
    (strategy : Adversary → ∀ κ, VOLECircuitAdv (F κ) (C κ) (α κ))
    (Within : ℕ → Resource → Adversary → Prop)
    (hfalse : ∀ κ r A, Within κ r A → ¬ ∃ w, (C κ).eval (arithInterpretation (F κ))
      (Fin.append (strategy A κ).statement.1 w) = (strategy A κ).statement.2) :
    Game.SuccWithin
      (fun A κ => voleCircuitCheckGame (C κ) (strategy A κ)) Within
      (fun κ _ => 3 / (Fintype.card (F κ) : ℝ≥0)) :=
  fun κ r A hw => succProbability_voleCircuitCheckGame_le (C κ) (strategy A κ) (hfalse κ r A hw)

/-! ### Circuit ideal view privacy & native concrete simulation (`0`-error) -/

/-- **Concrete `0`-error `Game.IndistinguishableWithin` single-session ideal receiver view
simulation** of `circuitReceiverView` against the `noncomputable` witness-free simulator
`circuitReceiverSimulate` in `voleWorld` (no runtime bound; does not establish plain-model,
concurrent, or PPT-simulator zero knowledge). -/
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
simulator `Native.simulate`**, over fixed ring `F`, layout `layout`, and first-order receiver
callbacks `receiver`. -/
theorem nativeVOLE_indistinguishableWithin {Resource : Type*} {F I First State Result : Type}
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

/-! ### Non-vacuity: false `1 * 1 = 0` squaring circuit cheating prover (`≥ 2 / |F|`) -/

/-- One-gate squaring circuit `x ↦ x * x` with `1` public input, `0` witness inputs, and `1`
public output. -/
@[expose, reducible] def voleCircuitSquare (F : Type) : Circuit (arithSignature F) (1 + 0) 1 :=
  Circuit.oneGate .mul (fun _ => 0)

/-- No witness exists for `voleCircuitSquare F` on the false statement `1 * 1 = 0`. -/
theorem voleCircuitSquare_false (F : Type) [CommRing F] [Nontrivial F] :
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

private def voleCircuitSquareGate (F : Type) : CircuitMulGate (voleCircuitSquare F) :=
  ⟨⟨0, by simp [voleCircuitSquare]⟩, by rw [voleCircuitSquare_line0 F]⟩

/-- Explicit cheating prover claiming `1 * 1 = 0` on `voleCircuitSquare F`: commits to wire values
`![1, 0]` (satisfying all linear checks identically) and chooses its masked multiplication reply so
that `Δ = 0` and `Δ = 1` always verify. -/
noncomputable def voleCircuitCheatAdv (F : Type) [CommRing F] :
    VOLECircuitAdv F (voleCircuitSquare F) Unit where
  statement := (fun _ => 1, fun _ => 0)
  prover := do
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

@[simp] theorem voleCircuitCheatAdv_statement (F : Type) [CommRing F] :
    (voleCircuitCheatAdv F).statement = (fun _ => 1, fun _ => 0) := by rfl

private lemma voleCircuitSquare_linear (F : Type) [CommRing F]
    (row : Fin 1 ⊕ Fin (voleCircuitSquare F).size ⊕ Fin 1) :
    (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ (![1, 0] : Fin _ → F)) row =
      circuitLinearTargets (voleCircuitSquare F) (fun _ => 1) (fun _ => 0) row := by
  suffices h : ∀ a : Fin ((1 + 0) + (voleCircuitSquare F).size) → F,
      a 0 = 1 → a 1 = 0 →
      (circuitLinearCoeffs (voleCircuitSquare F) *ᵥ a) row =
        circuitLinearTargets (voleCircuitSquare F) (fun _ => 1) (fun _ => 0) row from
    h ![1, 0] rfl rfl
  intro a ha0 ha1
  rcases row with i | (i | j)
  · fin_cases i
    simp only [circuitLinearCoeffs, circuitLinearTargets, Matrix.mulVec, dotProduct,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ha0
  · have hi : i = ⟨0, by simp [voleCircuitSquare]⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (by simpa [voleCircuitSquare] using i.isLt))
    rw [hi]
    dsimp only [circuitLinearCoeffs, circuitLinearTargets, Matrix.mulVec]
    rw [voleCircuitSquare_line0 F]
    simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · fin_cases j
    simp only [circuitLinearCoeffs, circuitLinearTargets, Matrix.mulVec, dotProduct,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ha1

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
  simp only [interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  congr 1 with u : 1; congr 1 with v : 1; congr 1 with r : 1; congr 1 with delta : 1
  refine congrArg PMF.pure ?_
  split_ifs with h
  · simpa using h.symm
  · simpa using (Bool.eq_false_iff.mpr h).symm

/-- Concrete lower bound `2 / |F| ≤ succProbability (voleCircuitCheckGame (voleCircuitSquare F)
(voleCircuitCheatAdv F))` over every finite field `F`. -/
theorem two_div_le_succProbability_voleCircuitCheat (F : Type) [Field F] [Fintype F]
    [DecidableEq F] :
    2 / (Fintype.card F : ℝ≥0) ≤
      Game.succProbability (voleCircuitCheckGame (voleCircuitSquare F)
        (voleCircuitCheatAdv F)) := by
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_ofNat,
    ENNReal.coe_natCast, voleCircuitCheat_law]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Cslib.Probability.PMF.le_bind_apply_on_support _ fun u _ =>
    Cslib.Probability.PMF.le_bind_apply_on_support _ fun v _ =>
    Cslib.Probability.PMF.le_bind_apply_on_support _ fun r _ => ?_
  rw [← PMF.toOuterMeasure_apply_singleton]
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

/-- **Non-vacuity refutation for arithmetic-circuit VOLE soundness:** over any field family `F`,
arbitrary `{Adversary Resource}`, and any predicate `Within` admitting `A₀` at `(κ₀, r₀)` with
`strategy A₀ κ₀ = voleCircuitCheatAdv (F κ₀)`, no `Game.SuccWithin` bound strictly below
`2 / |F κ₀|` at `(κ₀, r₀)` can hold for `voleCircuitCheckGame`. -/
theorem not_voleCircuit_succWithin_lt {Adversary Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    (strategy : Adversary → ∀ κ, VOLECircuitAdv (F κ) (voleCircuitSquare (F κ)) Unit)
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {κ₀ : ℕ} {r₀ : Resource} (A₀ : Adversary) (hA : Within κ₀ r₀ A₀)
    (hstrat : strategy A₀ κ₀ = voleCircuitCheatAdv (F κ₀))
    (hε : ε κ₀ r₀ < 2 / (Fintype.card (F κ₀) : ℝ≥0)) :
    ¬ Game.SuccWithin
      (fun A κ => voleCircuitCheckGame (voleCircuitSquare (F κ)) (strategy A κ)) Within ε := by
  intro h
  have hle := h κ₀ r₀ A₀ hA
  dsimp only at hle
  rw [hstrat] at hle
  exact not_lt_of_ge ((two_div_le_succProbability_voleCircuitCheat (F κ₀)).trans hle) hε

end Cslib.Crypto.Protocols.VOLE
