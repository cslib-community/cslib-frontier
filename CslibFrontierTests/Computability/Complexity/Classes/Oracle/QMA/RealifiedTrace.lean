/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.RealifiedTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for `RealifiedTrace`

Concrete checks for `realHadamardCount`, positivity and completeness of `realAcceptOp`,
trace-of-powers bounds for `realTraceGap`, and
`QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial` on the identity unitary oracle.
-/

public section

namespace CslibFrontierTests.OracleQMARealifiedTrace

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

example : realHadamardCount [] = 0 := rfl

example :
    realHadamardCount
      [.gate (true, (false, 0, [])), .gate (false, (true, 0, [])),
       .gate (false, (false, 0, [])), .query ⟨false, none, [0]⟩] = 3 := by
  decide

/-- Minimal witness-free unitary-oracle verifier that measures qubit `0` directly. -/
def trivialVerifier : UniformUnitaryOracleVerifierFamily where
  description ℓ := ⟨ℓ + 1, 0, []⟩
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription in
    fun_prop
  wellFormed ℓ := ⟨Nat.succ_pos ℓ, Nat.le_succ ℓ, fun _ h => by simp at h⟩

private noncomputable def idOracle : UnitaryOracle := fun _ => 1

private theorem idOracle_im_eq_zero (k : ℕ) (y x : Fin k → Bool) :
    ((idOracle k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0 := by
  change ((1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0
  rw [Matrix.one_apply]
  split_ifs <;> simp

private theorem eval_ket_of_gate_eq_one {k : ℕ} (g : PlacedGate k) (hg : g.gate = 1)
    (z : Fin k → Bool) : g.eval (ket z) = ket z := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, hg, ket_apply]
  change (if ∀ j, (¬∃ i, g.wires i = j) → y j = z j then
    (1 : Matrix _ _ ℂ) (y ∘ g.wires) (z ∘ g.wires) else 0) = _
  rw [Matrix.one_apply]
  by_cases h : y = z
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exfalso
      apply h
      funext j
      by_cases hj : ∃ i, g.wires i = j
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun h2 i
      · exact h1 j hj
    · rfl
    · rfl

private theorem idOracle_eval {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k)
    (z : Fin k → Bool) :
    ∃ z' : Fin k → Bool, List.ofFn z' = List.ofFn z ∧
      (q.toPlacedGate idOracle hq).eval (ket z) =
        (if false then (-1 : ℂ) else 1) • ket z' := by
  refine ⟨z, rfl, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
  refine eval_ket_of_gate_eq_one _ ?_ z
  rcases q with ⟨inv, ctrl, wires⟩
  cases ctrl <;> cases inv <;>
    simp [UnitaryOracleQueryCode.toPlacedGate, idOracle, Gate.controlledGate_one] <;> rfl

example (x : List Bool) : (realAcceptOp trivialVerifier idOracle x).IsPositive :=
  isPositive_realAcceptOp trivialVerifier idOracle x

example (x : List Bool) (ψ : Qubits 0) :
    RCLike.re (inner ℂ (realEncode ψ) (realAcceptOp trivialVerifier idOracle x (realEncode ψ))) =
      trivialVerifier.acceptProb idOracle x ψ :=
  re_inner_realAcceptOp_realEncode trivialVerifier idOracle idOracle_im_eq_zero x ψ

example (x : List Bool) (d : ℕ) :
    0 ≤ realTraceGap (fun _ s => (s, false)) trivialVerifier x d :=
  realTraceGap_nonneg trivialVerifier idOracle idOracle_im_eq_zero
    (fun _ s => (s, false)) (fun _ _ => rfl) idOracle_eval x d

example :
    realHadamardCount [.query ⟨true, some 1, [0]⟩, .gate (true, (true, 0, [1]))] = 2 := by
  decide

example (A : Set (List Bool)) (enc : ℕ ↪ List Bool) :
    QMAWithUnitaryOracle idOracle enc ⊆ A0PPWithOracle A enc := by
  refine QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial A idOracle idOracle_im_eq_zero
    (fun _ s => (s, false)) (fun _ _ => rfl) idOracle_eval
    (fun p => pure (p.2, false)) ?_ ?_ (fun _ _ => rfl) enc
  · have hpt : ComputableInPolyTime (fun p : UnitaryOracleQueryCode × List Bool => (p.2, false))
        (encProd encUnitaryOracleQueryCode encBits) (encProd encBits encBool) := by fun_prop
    simpa only [OracleComp.interpret_pure] using hpt.isOraclePPTOn
  · intro _ _ res hres
    rw [OracleComp.interpret_pure] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact le_rfl

end CslibFrontierTests.OracleQMARealifiedTrace
