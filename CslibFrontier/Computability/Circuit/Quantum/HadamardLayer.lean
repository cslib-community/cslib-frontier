/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Ring

/-!
# A layer of Hadamard gates

The gate codes `hadamardCodes o p` put one Hadamard gate on each of the qubits `o, …, o + p - 1`.
On an arbitrary basis state `|X⟩`, the layer produces the Walsh–Hadamard superposition over the
`2^p` strings on those qubits weighted by `(-1)^{(X ∘ blockEmb o h) ⬝ᵥ z} · 2^{-p/2}`
(`Cslib.Quantum.eval_hadamardCodes_ket_signVal`). When qubits `o, …, o + p - 1` are zero, every
sign is `1` and the layer prepares the uniform superposition
(`Cslib.Quantum.eval_hadamardCodes_ket`). This is how a quantum circuit simulates `p` fair coins:
Hadamard gates on fresh qubits, followed by a classical circuit reading them
[Watrous][Watrous2008], Section IV.3.

## Main definitions

* `Cslib.Quantum.hadamardCodes`: Hadamard gates on a block of qubits.

## Main results

* `Cslib.Quantum.eval_hadamardCodes_ket_signVal`: Walsh–Hadamard action of the layer on any basis
  state.
* `Cslib.Quantum.eval_hadamardCodes_ket`: the layer on zero qubits prepares the uniform
  superposition.
* `Cslib.Quantum.wellFormed_hadamardCodes`: every emitted gate is valid when the target block fits.
* `Cslib.Quantum.computableInPolyTime_hadamardCodes`: the codes are computable in polynomial time
  from the block in unary.

## References

* [J. Watrous, *Quantum computational complexity*][Watrous2008]
-/

@[expose] public section

namespace Cslib.Quantum

open Finset GateCode Turing.MultiTapeTM

variable {N : ℕ}

/-- Hadamard gate codes on the qubits `o, …, o + p - 1`. -/
def hadamardCodes (o p : ℕ) : List GateCode := (List.range p).map fun j => (true, o + j, [])

private theorem update_glue_blockEmb_snoc {W o p : ℕ} (h : o + (p + 1) ≤ W)
    (X : Fin W → Bool) (z : Fin p → Bool) (c : Bool) :
    Function.update (glue (blockEmb o (by omega : o + p ≤ W)) z X) ⟨o + p, by omega⟩ c =
      glue (blockEmb o h) (Fin.snoc z c) X := by
  funext i
  by_cases h1 : i = ⟨o + p, by omega⟩
  · subst i
    rw [Function.update_self, glue_blockEmb_apply, dite_eq_left (by dsimp; omega)]
    have hlast : (⟨o + p - o, by omega⟩ : Fin (p + 1)) = Fin.last p :=
      Fin.ext (Nat.add_sub_cancel_left o p)
    rw [hlast, Fin.snoc_last]
  · have hi_ne : (i : ℕ) ≠ o + p := Fin.val_ne_of_ne h1
    rw [Function.update_of_ne h1, glue_blockEmb_apply, glue_blockEmb_apply]
    by_cases h2 : o ≤ (i : ℕ) ∧ (i : ℕ) < o + p
    · rw [dite_eq_left h2, dite_eq_left ⟨h2.1, by omega⟩]
      have hidx : (⟨(i : ℕ) - o, by omega⟩ : Fin (p + 1)) =
          Fin.castSucc (⟨(i : ℕ) - o, by omega⟩ : Fin p) := rfl
      rw [hidx, Fin.snoc_castSucc]
    · rw [dite_eq_right h2, dite_eq_right (by omega)]

/-- **General Walsh–Hadamard action of `hadamardCodes` on any computational basis state**:
applying Hadamard gates to `o, …, o + p - 1` on `|X⟩` produces the uniform superposition over
`z : Fin p → Bool` weighted by `(-1)^{(X ∘ blockEmb o h) ⬝ᵥ z} · 2^{-p/2}`. -/
theorem eval_hadamardCodes_ket_signVal {W o p : ℕ} (h : o + p ≤ W) (X : Fin W → Bool) :
    Circuit.eval (Circuit.ofCodes W (hadamardCodes o p)) (ket X) =
      ∑ z : Fin p → Bool,
        (((BitString.signVal ((X ∘ blockEmb o h) ⬝ᵥ z) : ℝ) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p) • ket (glue (blockEmb o h) z X) := by
  induction p with
  | zero =>
    have hg (z : Fin 0 → Bool) : glue (blockEmb o h) z X = X := by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun h' => by omega
    simp [hadamardCodes, hg, dotProduct, Bool.zero_eq_false]
  | succ p ih =>
    have h' : o + p ≤ W := by omega
    have ht : o + p < W := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.eval_append,
      show (List.range p).map (fun j => ((true, o + j, []) : GateCode)) = hadamardCodes o p
        from rfl,
      ih h']
    obtain ⟨g, hg⟩ : ∃ g, toPlacedGate? W (true, o + p, []) = some g :=
      Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
    have hC : Circuit.ofCodes W [(true, o + p, [])] = [g] := by simp [Circuit.ofCodes, hg]
    simp only [List.map_cons, List.map_nil, hC, map_sum, map_smul, Circuit.eval_cons,
      Circuit.eval_nil, eval_toPlacedGate_hadamard_ket hg ht]
    have hlast (z : Fin p → Bool) : glue (blockEmb o h') z X ⟨o + p, ht⟩ = X ⟨o + p, ht⟩ := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp)]
    have hsign (z : Fin p → Bool) (c : Bool) :
        (((BitString.signVal ((X ∘ blockEmb o h') ⬝ᵥ z) : ℝ) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p) *
          ((if X ⟨o + p, ht⟩ && c then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
        ((BitString.signVal ((X ∘ blockEmb o h) ⬝ᵥ Fin.snoc z c) : ℝ) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1) := by
      have hdot : (X ∘ blockEmb o h) ⬝ᵥ Fin.snoc z c =
          (((X ∘ blockEmb o h') ⬝ᵥ z) ^^ (X ⟨o + p, ht⟩ && c)) := by
        rw [dotProduct, Fin.sum_univ_castSucc, Bool.add_eq_xor]
        congr 1
        · rw [dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fin.snoc_castSucc, Function.comp_apply]
          congr 2
        · simp only [Fin.snoc_last, Function.comp_apply, Bool.mul_eq_and]
          congr 2
          exact Fin.ext (by simp; omega)
      have hc_eq : (if X ⟨o + p, ht⟩ && c then (-1 : ℂ) else 1) =
          ((BitString.signVal (X ⟨o + p, ht⟩ && c) : ℝ) : ℂ) := by
        cases X ⟨o + p, ht⟩ <;> cases c <;> simp [BitString.signVal]
      rw [hdot, BitString.signVal_xor, Complex.ofReal_mul, hc_eq, pow_succ]
      ring
    simp only [hlast, update_glue_blockEmb_snoc h, smul_sum, smul_smul, hsign]
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, sum_comm]
    rfl

/-- **A layer of Hadamard gates on zero qubits** prepares the uniform superposition: on a basis
state `|X⟩` whose qubits `o, …, o + p - 1` are zero, it gives `2^{-p/2} ∑_r |X with r on them⟩`. -/
theorem eval_hadamardCodes_ket {o p : ℕ} (h : o + p ≤ N) (X : Fin N → Bool)
    (hX : ∀ i : Fin p, X (blockEmb o h i) = false) :
    Circuit.eval (Circuit.ofCodes N (hadamardCodes o p)) (ket X) =
      ∑ r : Fin p → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p • ket (glue (blockEmb o h) r X) := by
  rw [eval_hadamardCodes_ket_signVal h X]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hdot : (X ∘ blockEmb o h) ⬝ᵥ r = false := by
    simp only [dotProduct, Function.comp_apply, hX, Bool.mul_eq_and, Bool.false_and]
    exact Finset.sum_eq_zero fun _ _ => rfl
  simp [hdot]

/-- A Hadamard layer whose target block fits in the register consists of well-formed gates. -/
theorem wellFormed_hadamardCodes {W o p : ℕ} (hW : o + p ≤ W) :
    ∀ g ∈ hadamardCodes o p, g.WellFormed W := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have hj := List.mem_range.mp hj
  simp only [WellFormed, and_true]
  omega

/-- The Hadamard codes on a block are computable in polynomial time from the block in unary. -/
theorem computableInPolyTime_hadamardCodes {γ : Type} {enc : γ ↪ List Bool} {o p : γ → ℕ}
    (ho : ComputableInPolyTime o enc encUnary) (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun c => hadamardCodes (o c) (p c)) enc (encList encGateCode) := by
  unfold hadamardCodes
  fun_prop

end Cslib.Quantum
