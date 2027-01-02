/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation

/-!
# Polynomial time relative to an oracle in polynomial space

Relative to an oracle language decided within polynomial space, polynomial time and
nondeterministic polynomial time are within polynomial space. The proofs are direct; see
[Arora and Barak, §§3.4 and 4.1][AroraBarak09] for background on oracles and space bounds.

A computation in polynomial time relative to `A` is the clocked run, with every coin fixed to
`false`, of a finite oracle machine (`Cslib.Probability.IsOraclePPTOn.exists_fin_run_pure_false`).
The run is simulated instruction by instruction, answering each query with the decider of `A` on
the request, which is no longer than the clock
(`Turing.MultiTapePTM.exists_computableInO_run`).
So the space is polynomial, while the time charges the decider of `A` once per instruction
(`Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_computableInO`,
`Cslib.Complexity.PWithOracle_subset_PSPACE`).

For `NP` relative to `A`, `Cslib.Complexity.mem_PSPACE_of_isVerifier` and
`Cslib.Complexity.NPWithOracle_subset_PSPACE` follow from closure of `PSPACE` under polynomially
bounded existential quantification (`Cslib.Complexity.setOf_exists_mem_PSPACE`).

## Main results

* `Cslib.Complexity.mem_PSPACE_of_isVerifier`: certificate search within polynomial space.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_computableInO`: polynomial time
  relative to an oracle in `PSPACE` is within polynomial space.
* `Cslib.Complexity.PWithOracle_subset_PSPACE`, `Cslib.Complexity.NPWithOracle_subset_PSPACE`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool}

/-! ### Certificate search -/

/-- **Certificate search in polynomial space.** A problem with a verifier decidable within
polynomial space and certificates of polynomial length is in `PSPACE`, by closure of `PSPACE` under
polynomially bounded existential quantification (`Cslib.Complexity.setOf_exists_mem_PSPACE`). -/
theorem mem_PSPACE_of_isVerifier {p : Polynomial ℕ} {V : α × List Bool → Bool} {L : Set α}
    {T S : α × List Bool → ℕ}
      (hV : Turing.MultiTapeTM.ComputableInOWithOutput V (encProd enc encBits) encBool T S)
    (hS : PolyBounded (fun x => (encProd enc encBits x).length) S) (hL : ∀ a, a ∈ L ↔
      ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true) :
    L ∈ PSPACE enc := by
  have hB : {x | V x = true} ∈ PSPACE (encProd enc encBits) :=
    mem_PSPACE_iff_computableInO.mpr ⟨V, T, S, hV, hS, fun _ => Iff.rfl⟩
  have hℓ : Turing.MultiTapeTM.ComputableInPolyTime (fun a : α => p.eval (enc a).length) enc
      encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_eval p).comp (.encoding_length enc)
  have hEq : L = {x | ∃ w : List Bool, w.length = p.eval (enc x).length ∧
      (x, w) ∈ {x : α × List Bool | V x = true}} :=
    Set.ext fun a => hL a
  exact hEq ▸ setOf_exists_mem_PSPACE hB hℓ

/-! ### Oracles in polynomial space -/

open Classical in
/-- **Oracle polynomial time within polynomial space.** Relative to an oracle language in
`PSPACE`, a function computable in polynomial time relative to it is computable within space
polynomial in the length of the encoded input. -/
theorem ComputableInPolyTimeWithOracle.exists_computableInO {A : Set (List Bool)}
    {f : α → β} {output : β ↪ List Bool} (hA : A ∈ PSPACE encBits)
    (hf : ComputableInPolyTimeWithOracle A f enc output) :
    ∃ T S, PolyBounded (fun a => (enc a).length) S ∧ ComputableInOWithOutput f enc output T S := by
  obtain ⟨g, TA, SA, hg, hSA, hgA⟩ := mem_PSPACE_iff_computableInO.mp hA
  have hg' : g = fun w => decide (w ∈ A) := funext fun w =>
    Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true ((hgA w).mpr h),
      fun h => (hgA w).mp (of_decide_eq_true h)⟩
  subst hg'
  obtain ⟨program, hcert, hprogram⟩ := hf
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  obtain ⟨T, S, hS, h⟩ := machine.exists_computableInO_run (input := enc) hg
    (by simpa [encBits_apply] using hSA) c d
  refine ⟨T, S, hS, h.of_enc_eq fun a => ?_⟩
  have hr := hrun a (languageOracle A)
  rw [encBits_apply, hprogram a] at hr
  exact hr.symm

/-- **`P` relative to an oracle in `PSPACE` is within `PSPACE`.** -/
theorem PWithOracle_subset_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits) :
    PWithOracle A enc ⊆ PSPACE enc := fun _ ⟨f, hf, hL⟩ =>
  let ⟨T, S, hS, h⟩ := hf.exists_computableInO hA
  mem_PSPACE_iff_computableInO.mpr ⟨f, T, S, h, hS, hL⟩

/-- **`NP` relative to an oracle in `PSPACE` is within `PSPACE`.** The direct proof simulates the
verifier in polynomial space and searches for an accepting certificate by reusing workspace. -/
theorem NPWithOracle_subset_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits) :
    NPWithOracle A enc ⊆ PSPACE enc := fun _ hL =>
  let ⟨_, _, hV, hL⟩ := mem_NPWithOracle.1 hL
  let ⟨_, _, hS, h⟩ := hV.exists_computableInO hA
  mem_PSPACE_of_isVerifier h hS hL

end Cslib.Complexity
