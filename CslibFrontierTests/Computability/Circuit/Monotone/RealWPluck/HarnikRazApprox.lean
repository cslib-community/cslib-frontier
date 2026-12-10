/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazApprox
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.HarnikRazApprox`

Concrete checks for `approxWire` (constant, active/dummy input, and gate wires;
`approxWire_unspread` at sharp `r = 3 / 2 > 1`; `approxWire_valid`) and `circuit_pref_approx`
on a 1-gate `max` circuit.
-/

public section

namespace CslibFrontierTests.RealWPluckHarnikRazApprox

open Cslib.Circuits.Monotone.RealWPluck Cslib.Combinatorics.BernoulliSubset

/-- `approxWire` evaluates constants, active input coordinates (`< hrN 2 1`), dummy input
coordinates (`≥ hrN 2 1`), and preserves `r`-unspreadness (at `r = 3 / 2 > 1`) and `IsValid`. -/
example :
    let N := hrN 2 1 + 1
    have hCol : 0 < hrCol 2 1 := Nat.mul_pos (by decide) (by unfold hrBits; omega)
    have hQ : 0 < hrQ 2 1 := hrQ_pos 2 1
    let F : Fin 0 → WeightedFamily (Fin (hrCol 2 1) × Fin (hrQ 2 1)) := Fin.elim0
    let z : Finset (Fin (hrCol 2 1) × Fin (hrQ 2 1)) := {(⟨0, hCol⟩, ⟨0, hQ⟩)}
    (approxWire (k := 2) (ℓ := 1) (N := N) F (Wire.const 3)).eval z = 3 ∧
      (approxWire (k := 2) (ℓ := 1) (N := N) F (Wire.input ⟨0, by omega⟩)).eval z = 1 ∧
      (approxWire (k := 2) (ℓ := 1) (N := N) F (Wire.input ⟨hrN 2 1, by omega⟩)).eval z = 0 ∧
      IsUnspread (3 / 2 : ℝ) 1
        (approxWire (k := 2) (ℓ := 1) (N := N) F (Wire.input ⟨0, by omega⟩)).dom ∧
      (∀ T ∈ (approxWire (k := 2) (ℓ := 1) (N := N) F (Wire.input ⟨0, by omega⟩)).dom,
        IsValid T) := by
  intro N hCol hQ F z
  refine ⟨approxWire_eval_const F 3 z, ?_, ?_,
    approxWire_unspread (by decide) (by norm_num) (fun i => Fin.elim0 i) _,
    approxWire_valid (fun i => Fin.elim0 i) _⟩
  · rw [approxWire_eval_input]
    have hmem : (⟨0, by omega⟩ : Fin N) ∈ padToN N z := by
      unfold padToN
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨0, hCol⟩, ⟨0, hQ⟩, Finset.mem_singleton_self _, by simp⟩
    split_ifs
    rfl
  · rw [approxWire_eval_input]
    have hnot : (⟨hrN 2 1, by omega⟩ : Fin N) ∉ padToN N z := by
      unfold padToN
      rw [Finset.mem_filter]
      rintro ⟨_, i, j, _, heq⟩
      have hlt : i.val * hrQ 2 1 + j.val < hrCol 2 1 * hrQ 2 1 :=
        calc i.val * hrQ 2 1 + j.val < i.val * hrQ 2 1 + hrQ 2 1 := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * hrQ 2 1 := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ hrCol 2 1 * hrQ 2 1 := Nat.mul_le_mul_right _ i.isLt
      change i.val * hrQ 2 1 + j.val = hrCol 2 1 * hrQ 2 1 at heq
      omega
    split_ifs
    rfl

/-- Concrete instantiation of `circuit_pref_approx` on a 1-gate `max` circuit at `k = 2`,
`N = hrN 2 10`: both YES and NO failure probabilities are bounded by `(1 / 2) * (4 ^ ℓ)⁻¹`
and the approximating family dominates `C` outside `E_yes` and is dominated outside `E_no`. -/
example :
    let N := hrN 2 10
    let ℓ := hrEll 2 N
    have hN0 : 0 < N := by
      unfold N hrN hrCol
      exact Nat.mul_pos (Nat.mul_pos (by decide) (by unfold hrBits; omega)) (hrQ_pos 2 10)
    let C : MonotoneRealCircuit 2 N 1 :=
      { gateFn := fun _ v => max (v 0) (v 1)
        gateMono := fun _ _ _ hab => max_le_max (hab 0) (hab 1)
        gateIn := fun _ _ => Wire.input ⟨0, hN0⟩
        out := Wire.gate 0 }
    ∃ (F : Fin 1 → WeightedFamily (Fin (hrCol 2 ℓ) × Fin (hrQ 2 ℓ)))
      (E_yes : (Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ)) → Prop)
      (E_no : Finset (Fin (hrCol 2 ℓ) × Fin (hrQ 2 ℓ)) → Prop),
      IsUnspread (hrR 2 ℓ : ℝ) ℓ (F 0).dom ∧
      hrPolyProb 2 ℓ E_yes ≤ (1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ ∧
      bernProb Finset.univ ((1 : ℝ) / 4) E_no ≤ (1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ ∧
      (∀ P, ¬ E_yes P →
        C.evalPrefix (padToN N (hrGraph 2 ℓ P)) 1 le_rfl 0 ≤ (F 0).eval (hrGraph 2 ℓ P)) ∧
      (∀ Y, ¬ E_no Y →
        (F 0).eval Y ≤ C.evalPrefix (padToN N Y) 1 le_rfl 0) := by
  intro N ℓ hN0 C
  obtain ⟨F, E_yes, E_no, hU, _, hpy, hpn, hyes, hno⟩ :=
    circuit_pref_approx (k := 2) (N := N) (by decide) le_rfl C 1 le_rfl
  exact ⟨F, E_yes, E_no, hU 0, by simpa using hpy, by simpa using hpn,
    fun P hP => hyes P hP 0, fun Y hY => hno Y hY 0⟩

end CslibFrontierTests.RealWPluckHarnikRazApprox
