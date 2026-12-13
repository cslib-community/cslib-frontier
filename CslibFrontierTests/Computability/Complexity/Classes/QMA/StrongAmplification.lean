/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.QMA.StrongAmplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for Marriott–Watrous witness-preserving `QMA` strong error reduction

Strict `module` client exercising `Cslib.Quantum.UniformVerifierFamily.strongAmplify`,
`witnessLength_strongAmplify`, `acceptProb_strongAmplify_le`,
`exists_one_sub_le_acceptProb_strongAmplify`, and
`Cslib.Complexity.exists_strongAmplify_of_isQMAVerifier` on a concrete 1-witness-qubit verifier.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.QMA.StrongAmplification

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Concrete 1-witness-qubit verifier accepting iff the first input bit is `true`. -/
def headBitVerifier : UniformVerifierFamily where
  width n := n + 2
  gates _ := []
  le_width _ := by omega
  width_pos _ := by omega
  wellFormed _ _ hg := nomatch hg
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_gates := by fun_prop
  witnessLength _ := 1
  add_witnessLength_le _ := by omega
  computableInPolyTime_witnessLength := by fun_prop

/-- Concrete promise problem: yes when `x.head? = some true`, no when `x.head? = some false`. -/
def headBitPromise : PromiseProblem (List Bool) where
  yes := {x | x.head? = some true}
  no := {x | x.head? = some false}
  disjoint := Set.disjoint_left.mpr fun _ hy hn => by simp_all

/-- Constant repetition schedule `r(n) = 2` is polynomial-time computable in unary. -/
theorem hr2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by fun_prop

private theorem headBitVerifier_acceptProb_ket (x : List Bool)
    (z : Fin (headBitVerifier.witnessLength x.length) → Bool) :
    headBitVerifier.acceptProb x (ket z) =
      if (x ++ List.ofFn z).getD 0 false = true then 1 else 0 := by
  have hcl :
      GateCode.IsClassical (headBitVerifier.width x.length) (headBitVerifier.gates x.length) :=
    fun _ hg => nomatch hg
  rw [UniformVerifierFamily.acceptProb_ket, Cslib.Quantum.acceptProb, Circuit.run,
    Circuit.eval_ofCodes_ket hcl, measureProb_ket]
  simp only [mem_accepting (headBitVerifier.width_pos _)]
  rfl

private theorem headBitVerifier_acceptProb_false (x : List Bool) (hx : x.head? = some false)
    (ψ : Qubits (headBitVerifier.witnessLength x.length)) :
    headBitVerifier.acceptProb x ψ = 0 := by
  refine headBitVerifier.acceptProb_eq_zero_of_forall_ket x (fun z => ?_) ψ
  cases x with
  | nil => simp at hx
  | cons b bs =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    simp only [headBitVerifier_acceptProb_ket, List.cons_append, List.getD_cons_zero,
      Bool.false_eq_true, ↓reduceIte]

/-- Concrete witness-length preservation check on `headBitVerifier`. -/
theorem witnessLength_strongAmplify_concrete :
    (headBitVerifier.strongAmplify (fun _ => 2) hr2).witnessLength = fun _ => 1 :=
  headBitVerifier.witnessLength_strongAmplify (fun _ => 2) hr2

/-- Concrete soundness amplification on a no-instance with a 1-qubit witness. -/
theorem acceptProb_strongAmplify_le_concrete
    (ψ : Qubits ((headBitVerifier.strongAmplify (fun _ => 2) hr2).witnessLength 1)) :
    (headBitVerifier.strongAmplify (fun _ => 2) hr2).acceptProb [false] ψ ≤
      (8 / 9 : ℝ) ^ 2 * ‖ψ‖ ^ 2 :=
  headBitVerifier.acceptProb_strongAmplify_le (x := [false]) hr2
    (fun φ _ => by rw [headBitVerifier_acceptProb_false [false] rfl φ]; norm_num) ψ

/-- Concrete completeness amplification preserving the 1-qubit witness length. -/
theorem exists_one_sub_le_acceptProb_strongAmplify_concrete :
    ∃ ψStar : Qubits ((headBitVerifier.strongAmplify (fun _ => 2) hr2).witnessLength 1),
      ‖ψStar‖ = 1 ∧
      1 - (8 / 9 : ℝ) ^ 2 ≤
        (headBitVerifier.strongAmplify (fun _ => 2) hr2).acceptProb [true] ψStar :=
  headBitVerifier.exists_one_sub_le_acceptProb_strongAmplify (x := [true]) hr2
    (ψ := ket (fun _ => false)) (norm_ket _)
    (by rw [headBitVerifier_acceptProb_ket]; norm_num)

/-- End-to-end check of `exists_strongAmplify_of_isQMAVerifier` on `headBitPromise`. -/
theorem exists_strongAmplify_of_isQMAVerifier_concrete :
    ∃ V' : UniformVerifierFamily,
      V'.witnessLength = headBitVerifier.witnessLength ∧
      headBitPromise.IsQMAVerifier (Function.Embedding.refl _)
        (fun n => 1 - ((2 : ℝ) ^ (Polynomial.C 3).eval n)⁻¹)
        (fun n => ((2 : ℝ) ^ (Polynomial.C 3).eval n)⁻¹) V' := by
  refine exists_strongAmplify_of_isQMAVerifier (V := headBitVerifier) (fun x => ⟨fun hx => ?_, ?_⟩)
    (Polynomial.C 3)
  · refine ⟨ket (fun _ => false), norm_ket _, ?_⟩
    cases x with
    | nil => simp [headBitPromise] at hx
    | cons b bs =>
      simp only [headBitPromise, Set.mem_ofPred_eq, List.head?_cons, Option.some.injEq] at hx
      subst hx
      rw [headBitVerifier_acceptProb_ket]
      norm_num
  · intro hx ψ _
    rw [headBitVerifier_acceptProb_false ((Function.Embedding.refl _) x) hx ψ]
    norm_num

end CslibFrontierTests.Computability.Complexity.Classes.QMA.StrongAmplification
