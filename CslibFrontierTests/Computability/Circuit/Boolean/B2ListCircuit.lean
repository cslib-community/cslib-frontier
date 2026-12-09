/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests for B2ListCircuit)

import CslibFrontier.Computability.Circuit.Boolean.B2ListCircuit
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `Cslib.Circuits.Boolean.B2ListCircuit`

Ordinary-`import` client checks (no `public import`, no `import all`, zero exported declarations,
zero `native_decide`, zero `sorry`) exercising:

1. Bijective `Fin 16` truth-table codec (`encodeB2Op`, `decodeB2Op`) and operation classifiers
   (`isConstOp`, `isLeftUnary`, `isRightUnary`, `isXorOp`, `isAndOp`, `isAffineOp`, `flipInputsOp`,
   `B2Gate.isProper`, and `isAffineOp_iff_semiCircuit`).
2. Wire-level evaluation (`evalWire_input`, `evalWire_gate`), `snoc`/`append`,
   `and_add_xor_eq_size`, and boundary case `n = 0` empty circuit.
3. Concrete non-proper circuit simplification (`simplify_spec`), `fold` with a non-trivial gate
   override (`fold_spec`, `fold_size_add_override_le`), input restriction with strict gate
   elimination (`restrictInput_spec`), and interior dead-gate deletion with wire shifting
   (`dropDeadGate_spec`).
4. Concrete two-way canonical `Circuit (fullSignature 2 Bool)` bridges
   (`B2MultiCircuit.toCanonical`, `B2MultiCircuit.ofCanonical`, including nullary constant gates).
-/

set_option linter.privateModule false

open Cslib.Circuits
open Cslib.Circuits.Boolean

namespace CslibFrontierTests.Computability.Circuit.Boolean.B2ListCircuit

/-! ### 1. `Fin 16` Codec and Operation Classification -/

example :
    encodeB2Op (fun _ _ => false) = ⟨0, by decide⟩ ∧
    encodeB2Op Bool.xor = ⟨6, by decide⟩ ∧
    encodeB2Op (· && ·) = ⟨8, by decide⟩ ∧
    encodeB2Op (· || ·) = ⟨14, by decide⟩ ∧
    encodeB2Op (fun _ _ => true) = ⟨15, by decide⟩ := by
  decide

example :
    isConstOp (fun _ _ => true) = true ∧
    isLeftUnary (fun a _ => !a) = true ∧
    isRightUnary (fun _ b => b) = true ∧
    isXorOp Bool.xor = true ∧
    isAndOp (· && ·) = true ∧
    isAffineOp Bool.xor = true ∧
    isAffineOp (· && ·) = false := by
  decide

example : SemiCircuit.IsAffineOp Bool.xor ∧ ¬ SemiCircuit.IsAffineOp (· && ·) :=
  ⟨(isAffineOp_iff_semiCircuit Bool.xor).mp (by decide),
   fun h => by have := (isAffineOp_iff_semiCircuit (· && ·)).mpr h; exact Bool.false_ne_true this⟩

example :
    (B2Gate.mk (· && ·) 0 1).isProper = true ∧
    (B2Gate.mk (· && ·) 0 0).isProper = false ∧
    (B2Gate.mk (fun a _ => !a) 0 1).isProper = false := by
  decide

/-! ### 2. Boundary `n = 0` Empty Circuit and Concrete 3-Input Circuits -/

private def emptyZeroCircuit : B2ListCircuit 0 where
  gates := []
  wf := trivial

example :
    emptyZeroCircuit.simplify.isProper ∧
    emptyZeroCircuit.simplify.size = 0 ∧
    emptyZeroCircuit.simplify.computesLit (fun _ => true) := by
  obtain ⟨hp, hsz, _, hlit⟩ := emptyZeroCircuit.simplify_spec
  refine ⟨hp, Nat.le_zero.mp hsz, hlit _ (Or.inl ⟨true, fun _ => rfl⟩)⟩

/-- A non-proper 3-input circuit with 5 gates:
- gate 0 (wire 3): constant `true`
- gate 1 (wire 4): unary negation `!x₀`
- gate 2 (wire 5): `x₀ ∧ x₁` (proper AND)
- gate 3 (wire 6): same-wire `x₂ ∨ x₂` (degenerate)
- gate 4 (wire 7): `(x₀ ∧ x₁) ⊕ x₂` (proper XOR) -/
private def messyCircuit : B2ListCircuit 3 where
  gates :=
    [ ⟨fun _ _ => true, 0, 1⟩,
      ⟨fun a _ => !a, 0, 1⟩,
      ⟨(· && ·), 0, 1⟩,
      ⟨(· || ·), 2, 2⟩,
      ⟨Bool.xor, 5, 6⟩ ]
  wf := by simp [B2GatesWf]

private def targetAndXor (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) ^^ x 2

private theorem messyCircuit_computesExact : messyCircuit.computesExact targetAndXor := by
  refine ⟨7, by decide, fun x => ?_⟩
  have h5 : messyCircuit.evalWire x 5 = (x 0 && x 1) := by
    have := messyCircuit.evalWire_gate x (j := 2) (by decide)
    simpa [messyCircuit] using this
  have h6 : messyCircuit.evalWire x 6 = x 2 := by
    have := messyCircuit.evalWire_gate x (j := 3) (by decide)
    simpa [messyCircuit] using this
  have h7 : messyCircuit.evalWire x 7 =
      (messyCircuit.evalWire x 5 ^^ messyCircuit.evalWire x 6) := by
    have := messyCircuit.evalWire_gate x (j := 4) (by decide)
    simpa [messyCircuit] using this
  rw [h7, h5, h6]; rfl

example :
    messyCircuit.simplify.isProper ∧
    messyCircuit.simplify.size ≤ 5 ∧
    messyCircuit.simplify.andGateCount ≤ 2 ∧
    messyCircuit.simplify.computesLit targetAndXor := by
  obtain ⟨hp, hsz, hand, hlit⟩ := messyCircuit.simplify_spec
  refine ⟨hp, hsz, hand.trans (by decide), hlit _ messyCircuit_computesExact.toLit⟩

/-! ### 3. Input Restriction (`restrictInput_spec`) and Dead-Gate Deletion (`dropDeadGate_spec`) -/

/-- A proper 3-input circuit with an interior dead gate at index `1` (wire `4`):
- gate 0 (wire 3): `x₀ ∧ x₁`
- gate 1 (wire 4): `x₀ ⊕ x₂` (dead: `wireDeg 4 = 0`, while `wireDeg 0 = 2`)
- gate 2 (wire 5): `(x₀ ∧ x₁) ⊕ x₂` -/
private def deadGateCircuit : B2ListCircuit 3 where
  gates :=
    [ ⟨(· && ·), 0, 1⟩,
      ⟨Bool.xor, 0, 2⟩,
      ⟨Bool.xor, 3, 2⟩ ]
  wf := by simp [B2GatesWf]

private theorem deadGateCircuit_proper : deadGateCircuit.isProper := by
  intro j hj
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, hj =>
    simp only [deadGateCircuit, List.length_cons, List.length_nil] at hj
    omega

example :
    deadGateCircuit.andGateCount = 1 ∧
    deadGateCircuit.xorGateCount = 2 ∧
    deadGateCircuit.andGateCount + deadGateCircuit.xorGateCount = deadGateCircuit.size ∧
    deadGateCircuit.wireDeg 0 = 2 ∧
    deadGateCircuit.wireDeg 4 = 0 :=
  ⟨by decide, by decide, deadGateCircuit.and_add_xor_eq_size deadGateCircuit_proper,
   by decide, by decide⟩

example :
    let init := List.ofFn fun i : Fin 3 => WireVal.lit i.val false
    let ov : ℕ → Option Bool := fun j => if j = 0 then some true else none
    let (C', env, kept) := deadGateCircuit.fold 3 init ov
    C'.isProper ∧
    C'.size = (kept.filter id).length ∧
    C'.size ≤ 1 ∧
    kept.length = 3 ∧
    kept[0]? = some false ∧
    env[3]? = some (.const true) ∧
    ∀ x : Fin 3 → Bool, (x 0 && x 1) = true →
      ∃ hw : 5 < env.length,
        (env[5]'hw).eval (C'.evalWire x) = deadGateCircuit.evalWire x 5 := by
  intro init ov
  have hlen : init.length = 3 := by simp [init]
  have hwf : ∀ v ∈ init, v.wf 3 := fun v hv => by
    rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
    exact i.isLt
  have hspec := deadGateCircuit.fold_spec 3 init ov hlen hwf
  have hdrop := deadGateCircuit.fold_size_add_override_le 3 init ov hlen hwf
    (j₀ := 0) (by decide) (b := true) rfl
  have hdeg3 : deadGateCircuit.wireDeg (3 + 0) = 1 := by decide
  have hsz3 : deadGateCircuit.size = 3 := rfl
  rcases hfold : deadGateCircuit.fold 3 init ov with ⟨C', env, kept⟩
  rw [hfold] at hspec hdrop
  dsimp only at hdrop
  rcases hspec with ⟨hp, _, hkept_sz, _, _, henv_len, hkept_len, _, hov_spec, hev⟩
  rcases hov_spec 0 (by decide) true rfl with ⟨hk0, he3⟩
  refine ⟨hp, hkept_sz, by omega, hkept_len, hk0, he3, fun x hx => ?_⟩
  refine ⟨by omega, hev x x (fun i hi => by
      simp only [init, List.getElem_ofFn, WireVal.eval, Bool.xor_false, initBoolWireVal, hi,
        ↓reduceDIte])
    (fun m hm c hc => ?_) 5 (by omega)⟩
  have hm0 : m = 0 := by
    by_contra hne
    simp [ov, hne] at hc
  subst hm0
  simp only [ov, ↓reduceIte, Option.some.injEq] at hc
  subst hc
  have h3 : deadGateCircuit.evalWire x 3 = (x 0 && x 1) := by
    simpa [deadGateCircuit] using deadGateCircuit.evalWire_gate x (j := 0) (by decide)
  exact h3.trans hx

example :
    (deadGateCircuit.restrictInput 0 true).isProper ∧
    (deadGateCircuit.restrictInput 0 true).size ≤ 1 ∧
    (deadGateCircuit.restrictInput 0 true).andGateCount ≤ 1 ∧
    (deadGateCircuit.restrictInput 0 true).computesLit (fun y : Fin 2 → Bool => y 0 ^^ y 1) := by
  obtain ⟨hp, hdeg, hand, hlit⟩ := deadGateCircuit.restrictInput_spec 0 true
  have hcomp : deadGateCircuit.computesLit targetAndXor := by
    refine Or.inr ⟨5, by decide, false, fun x => ?_⟩
    simp only [Bool.xor_false]
    have h3 : deadGateCircuit.evalWire x 3 = (x 0 && x 1) := by
      simpa [deadGateCircuit] using deadGateCircuit.evalWire_gate x (j := 0) (by decide)
    have h5 : deadGateCircuit.evalWire x 5 =
        (deadGateCircuit.evalWire x 3 ^^ x 2) := by
      simpa [deadGateCircuit] using deadGateCircuit.evalWire_gate x (j := 2) (by decide)
    rw [h5, h3]; rfl
  have hdeg0 : deadGateCircuit.wireDeg 0 = 2 := by decide
  have hsz3 : deadGateCircuit.size = 3 := rfl
  have hand1 : deadGateCircuit.andGateCount = 1 := by decide
  simp only [Fin.val_zero] at hdeg
  have hr := hlit targetAndXor hcomp
  have hfun : (fun y : Fin 2 → Bool =>
      targetAndXor (Fin.insertNth (α := fun _ => Bool) 0 true y)) =
      (fun y : Fin 2 → Bool => y 0 ^^ y 1) := by
    funext y
    have h0 : Fin.insertNth (α := fun _ => Bool) 0 true y 0 = true :=
      Fin.insertNth_apply_same (α := fun _ => Bool) 0 true y
    have h1 : Fin.insertNth (α := fun _ => Bool) 0 true y 1 = y 0 :=
      Fin.insertNth_apply_succAbove (α := fun _ => Bool) 0 true y 0
    have h2 : Fin.insertNth (α := fun _ => Bool) 0 true y 2 = y 1 :=
      Fin.insertNth_apply_succAbove (α := fun _ => Bool) 0 true y 1
    simp only [targetAndXor, h0, h1, h2, Bool.true_and]
  rw [hfun] at hr
  exact ⟨hp, by omega, by omega, hr⟩

example :
    let hdead : deadGateCircuit.wireDeg (3 + 1) = 0 := by decide
    let C' := deadGateCircuit.dropDeadGate ⟨1, by decide⟩ hdead
    C'.size = 2 ∧
    C'.isProper ∧
    C'.andGateCount ≤ 1 ∧
    ∀ x : Fin 3 → Bool,
      C'.evalWire x 3 = deadGateCircuit.evalWire x 3 ∧
      C'.evalWire x 4 = deadGateCircuit.evalWire x 5 := by
  intro hdead C'
  obtain ⟨hsz, hp, hand, hev⟩ := deadGateCircuit.dropDeadGate_spec ⟨1, by decide⟩ hdead
  refine ⟨hsz, hp deadGateCircuit_proper, hand.trans (by decide), fun x => ?_⟩
  exact ⟨by simpa using hev x 3 (by decide) (by decide),
    by simpa using hev x 5 (by decide) (by decide)⟩

/-! ### 4. Canonical `Circuit (fullSignature 2 Bool)` Bridges -/

/-- Two-output half-adder `B2MultiCircuit 2 2` computing `(x₀ ⊕ x₁, x₀ ∧ x₁)`. -/
private def halfAdderCircuit : B2MultiCircuit 2 2 where
  gates := [⟨Bool.xor, 0, 1⟩, ⟨(· && ·), 0, 1⟩]
  wf := by simp [B2GatesWf]
  outputs := ![⟨2, by decide⟩, ⟨3, by decide⟩]

example :
    halfAdderCircuit.toCanonical.size = 2 ∧
    halfAdderCircuit.toCanonical.innerSize = 2 ∧
    ∀ x : Fin 2 → Bool,
      halfAdderCircuit.toCanonical.eval fullInterpretation x 0 = (x 0 ^^ x 1) ∧
      halfAdderCircuit.toCanonical.eval fullInterpretation x 1 = (x 0 && x 1) := by
  refine ⟨halfAdderCircuit.size_toCanonical, halfAdderCircuit.innerSize_toCanonical, fun x => ?_⟩
  rw [halfAdderCircuit.eval_toCanonical]
  have h2 : halfAdderCircuit.evalWire x 2 = (x 0 ^^ x 1) := by
    simpa [halfAdderCircuit] using
      halfAdderCircuit.toB2ListCircuit.evalWire_gate x (j := 0) (by decide)
  have h3 : halfAdderCircuit.evalWire x 3 = (x 0 && x 1) := by
    simpa [halfAdderCircuit] using
      halfAdderCircuit.toB2ListCircuit.evalWire_gate x (j := 1) (by decide)
  exact ⟨by simpa [B2MultiCircuit.eval, halfAdderCircuit] using h2,
    by simpa [B2MultiCircuit.eval, halfAdderCircuit] using h3⟩

/-- Canonical `Circuit (fullSignature 2 Bool) 2 1` with one nullary constant gate (`true`) and one
binary `AND` gate (`true ∧ x₀`). -/
private def constAndCanonical : Circuit (fullSignature 2 Bool) 2 1 where
  size := 2
  program :=
    ((Program.empty : Program (fullSignature 2 Bool) 2 0).gate ⟨.con true, Fin.elim0⟩).gate
      ⟨.fn fun t => t 0 && t 1, ![Wire.gate 0, Wire.input 0]⟩
  outputs := fun _ => Wire.gate (Fin.last 1)

example :
    let B := B2MultiCircuit.ofCanonical (by decide) constAndCanonical
    B.size = 2 ∧
    B.affCount + B.nonAffCount = 2 ∧
    B.nonAffCount ≤ constAndCanonical.innerSize ∧
    ∀ x : Fin 2 → Bool, B.eval x 0 = x 0 := by
  intro B
  refine ⟨B2MultiCircuit.size_ofCanonical (by decide) constAndCanonical,
    B2MultiCircuit.counts_ofCanonical (by decide) constAndCanonical,
    B2MultiCircuit.nonAffCount_ofCanonical_le_innerSize (by decide) constAndCanonical,
    fun x => ?_⟩
  rw [B2MultiCircuit.eval_ofCanonical]
  change (true && x 0) = x 0
  simp

end CslibFrontierTests.Computability.Circuit.Boolean.B2ListCircuit
