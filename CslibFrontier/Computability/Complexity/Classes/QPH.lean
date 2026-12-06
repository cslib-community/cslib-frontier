/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Quantified
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-!
# The mixed-state quantum polynomial hierarchy

Each level fixes a number of alternating quantifiers over polynomial-width density
operators. The verifier receives the tensor product of the witnesses. On yes-instances,
the existential-first level begins with an existential choice and requires the acceptance
probability to be at least the completeness threshold. On no-instances, the prefix is
dualized and the acceptance probability is at most the soundness threshold.

The thresholds are polynomial-time computable rationals with an inverse-polynomial gap,
following [GharibianSanthaSikoraSundaramYirka2022, arXiv:1805.11139v2, Definitions 2.7–2.9].
The published definitions also permit polynomial-time computable real thresholds and
arbitrary 1- and 2-qubit gates (Definition 2.1). Here verifiers use the library's
polynomial-time uniform phase-gate circuit family (`Cslib.Quantum.UniformPhaseCircuitFamily`,
which contains Kitaev's universal set `{Λ(P(i)), H}`), and rational approximations to accuracy
smaller than a constant fraction of the gap suffice, using a lower completeness threshold and
a higher soundness threshold.

## Main definitions

* `Cslib.Complexity.quantifiedProofs`: alternating quantifiers over a common witness type.
* `Cslib.Complexity.PromiseQPHLevel`: a level with the chosen first quantifier.
* `Cslib.Complexity.PromiseQPH` and `Cslib.Complexity.QPH`: the unions over fixed finite levels.

## Main results

* `Cslib.Complexity.not_quantifiedProofs`: negation duality of alternating proof quantifiers.
* `Cslib.Complexity.compl_mem_PromiseQPHLevel_iff`: complementing a promise problem exchanges the
  existential-first and universal-first levels (`QΠₖ = co-QΣₖ`).
* `Cslib.Complexity.PromiseQPHLevel_subset_succ`: adding an unused proof register embeds level `k`
  into level `k + 1`.
* `Cslib.Complexity.BQP_subset_QPH`: `BQP ⊆ QPH` via level `k = 0`.
-/

public section

namespace Cslib.Complexity

open Cslib.Quantum Turing.MultiTapeTM

/-- Alternate a fixed number of quantifiers over a common witness type. A true flag
starts with an existential quantifier. -/
@[expose] def quantifiedProofs (W : Type*) : (k : ℕ) → Bool → ((Fin k → W) → Prop) → Prop
  | 0, _, accepts => accepts Fin.elim0
  | k + 1, true, accepts => ∃ w, quantifiedProofs W k false fun ws => accepts (Fin.cons w ws)
  | k + 1, false, accepts => ∀ w, quantifiedProofs W k true fun ws => accepts (Fin.cons w ws)

/-- Level `k` with the given initial quantifier, separately bounded completeness and
soundness, and one independent mixed state per proof register. -/
@[expose] def PromiseQPHLevel {α : Type} (enc : α ↪ List Bool) (k : ℕ) (existsFirst : Bool) :
    Set (PromiseProblem α) :=
  {X | ∃ (V : UniformQuantifiedVerifier k) (complete sound : ℕ → ℚ) (C d : ℕ),
    ComputableInPolyTime complete encUnary encRat ∧
    ComputableInPolyTime sound encUnary encRat ∧
    0 < C ∧
    (∀ n, 0 ≤ sound n ∧ complete n ≤ 1 ∧ (1 : ℚ) / ↑(C * (n + 1) ^ d) ≤ complete n - sound n) ∧
    (∀ a ∈ X.yes, quantifiedProofs _ k existsFirst fun states =>
      (complete (enc a).length : ℝ) ≤ V.acceptProb (enc a) states) ∧
    (∀ a ∈ X.no, quantifiedProofs _ k (!existsFirst) fun states =>
      V.acceptProb (enc a) states ≤ (sound (enc a).length : ℝ))}

/-- Quantum polynomial hierarchy of promise problems, the union of the existential-first levels. -/
@[expose] def PromiseQPH {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  ⋃ k, PromiseQPHLevel enc k true

/-- Quantum polynomial hierarchy of languages. -/
@[expose] def QPH {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseQPH enc}

/-- **Negation duality** of alternating proof quantifiers: negating `quantifiedProofs` flips the
initial quantifier and negates the inner predicate, matching the `no`-instance prefix of
`PromiseQPHLevel`. -/
theorem not_quantifiedProofs (W : Type*) (k : ℕ) (existsFirst : Bool)
    (accepts : (Fin k → W) → Prop) :
    (¬ quantifiedProofs W k existsFirst accepts) ↔
      quantifiedProofs W k (!existsFirst) fun states => ¬ accepts states := by
  induction k generalizing existsFirst with
  | zero => exact Iff.rfl
  | succ k ih =>
    cases existsFirst
    · simp only [quantifiedProofs, Bool.not_false, not_forall]
      exact exists_congr fun w => ih true _
    · simp only [quantifiedProofs, Bool.not_true, not_exists]
      exact forall_congr' fun w => ih false _

private theorem quantifiedProofs_congr {W : Type*} :
    ∀ (k : ℕ) (existsFirst : Bool) {P Q : (Fin k → W) → Prop},
      (∀ states, P states ↔ Q states) →
      (quantifiedProofs W k existsFirst P ↔ quantifiedProofs W k existsFirst Q)
  | 0, _, _, _, h => h Fin.elim0
  | k + 1, true, _, _, h =>
    exists_congr fun w => quantifiedProofs_congr k false fun ws => h (Fin.cons w ws)
  | k + 1, false, _, _, h =>
    forall_congr' fun w => quantifiedProofs_congr k true fun ws => h (Fin.cons w ws)

private theorem quantifiedProofs_init {W : Type*} [Nonempty W] :
    ∀ (k : ℕ) (existsFirst : Bool) (accepts : (Fin k → W) → Prop),
      quantifiedProofs W (k + 1) existsFirst (fun ws => accepts (Fin.init ws)) ↔
        quantifiedProofs W k existsFirst accepts
  | 0, true, accepts => by
    have hsub (w : W) : (Fin.init (Fin.cons w Fin.elim0 : Fin 1 → W) : Fin 0 → W) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [quantifiedProofs, hsub, exists_const]
  | 0, false, accepts => by
    have hsub (w : W) : (Fin.init (Fin.cons w Fin.elim0 : Fin 1 → W) : Fin 0 → W) = Fin.elim0 :=
      funext fun i => i.elim0
    simp only [quantifiedProofs, hsub, forall_const]
  | k + 1, true, accepts => by
    simp only [quantifiedProofs]
    refine exists_congr fun w => ?_
    have hcons (ws : Fin (k + 1) → W) :
        (Fin.init (Fin.cons w ws : Fin (k + 2) → W) : Fin (k + 1) → W) =
          Fin.cons w (Fin.init ws : Fin k → W) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [hcons]
    exact quantifiedProofs_init k false fun ws => accepts (Fin.cons w ws)
  | k + 1, false, accepts => by
    simp only [quantifiedProofs]
    refine forall_congr' fun w => ?_
    have hcons (ws : Fin (k + 1) → W) :
        (Fin.init (Fin.cons w ws : Fin (k + 2) → W) : Fin (k + 1) → W) =
          Fin.cons w (Fin.init ws : Fin k → W) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [hcons]
    exact quantifiedProofs_init k true fun ws => accepts (Fin.cons w ws)

private theorem compl_mem_PromiseQPHLevel {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {existsFirst : Bool} {X : PromiseProblem α} (hX : X ∈ PromiseQPHLevel enc k existsFirst) :
    Xᶜ ∈ PromiseQPHLevel enc k (!existsFirst) := by
  obtain ⟨V, complete, sound, C, d, hcomp, hsound, hC, hgap, hyes, hno⟩ := hX
  refine ⟨V.appendNot, fun n => 1 - sound n, fun n => 1 - complete n, C, d, by fun_prop,
    by fun_prop, hC, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨hs0, hc1, hdiff⟩ := hgap n
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro a ha
    refine (quantifiedProofs_congr k (!existsFirst) fun states => ?_).mp (hno a ha)
    have hprob := V.acceptProb_appendNot (enc a) states
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · intro a ha
    rw [Bool.not_not]
    refine (quantifiedProofs_congr k existsFirst fun states => ?_).mp (hyes a ha)
    have hprob := V.acceptProb_appendNot (enc a) states
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Complementation duality** (`QΠₖ = co-QΣₖ`): complementing a promise problem exchanges the
existential-first and universal-first levels of `QPH`. -/
@[simp] theorem compl_mem_PromiseQPHLevel_iff {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {existsFirst : Bool} {X : PromiseProblem α} :
    Xᶜ ∈ PromiseQPHLevel enc k (!existsFirst) ↔ X ∈ PromiseQPHLevel enc k existsFirst :=
  ⟨fun h => by simpa using compl_mem_PromiseQPHLevel h, compl_mem_PromiseQPHLevel⟩

/-- **Level monotonicity** (`QΣₖ ⊆ QΣₖ₊₁` and `QΠₖ ⊆ QΠₖ₊₁`): appending an unused mixed-state proof
register embeds each level into the next with the same initial quantifier. -/
theorem PromiseQPHLevel_subset_succ {α : Type} (enc : α ↪ List Bool) (k : ℕ)
    (existsFirst : Bool) :
    PromiseQPHLevel enc k existsFirst ⊆ PromiseQPHLevel enc (k + 1) existsFirst := by
  rintro X ⟨V, complete, sound, C, d, hcomp, hsound, hC, hgap, hyes, hno⟩
  have hne (p : ℕ) : Nonempty (MixedProof p) :=
    ⟨⟨pureState (ket fun _ => false), isDensityMatrix_pureState (norm_ket _)⟩⟩
  cases k with
  | zero =>
    refine ⟨UniformQuantifiedVerifier.ofPhaseCircuitFamily 1 V.toUniformPhaseCircuitFamily,
      complete, sound, C, d, hcomp, hsound, hC, hgap, ?_, ?_⟩
    · intro a ha
      have := hne 0
      have h0 := hyes a ha
      rw [quantifiedProofs, V.acceptProb_of_mul_eq_zero (enc a) (Nat.zero_mul _) Fin.elim0] at h0
      refine (quantifiedProofs_congr 1 existsFirst fun states => ?_).mpr
        ((quantifiedProofs_init 0 existsFirst fun _ => _).mpr h0)
      rw [UniformQuantifiedVerifier.acceptProb_of_mul_eq_zero _ _ (Nat.mul_zero 1)]
      rfl
    · intro a ha
      have := hne 0
      have h0 := hno a ha
      rw [quantifiedProofs, V.acceptProb_of_mul_eq_zero (enc a) (Nat.zero_mul _) Fin.elim0] at h0
      refine (quantifiedProofs_congr 1 (!existsFirst) fun states => ?_).mpr
        ((quantifiedProofs_init 0 (!existsFirst) fun _ => _).mpr h0)
      rw [UniformQuantifiedVerifier.acceptProb_of_mul_eq_zero _ _ (Nat.mul_zero 1)]
      rfl
  | succ k =>
    refine ⟨V.appendUnused, complete, sound, C, d, hcomp, hsound, hC, hgap, ?_, ?_⟩
    · intro a ha
      have := hne (V.proofWidth (enc a).length)
      refine (quantifiedProofs_congr (k + 2) existsFirst fun states => ?_).mpr
        ((quantifiedProofs_init (k + 1) existsFirst fun states =>
          (complete (enc a).length : ℝ) ≤ V.acceptProb (enc a) states).mpr (hyes a ha))
      rw [V.acceptProb_appendUnused (enc a) states]
    · intro a ha
      have := hne (V.proofWidth (enc a).length)
      refine (quantifiedProofs_congr (k + 2) (!existsFirst) fun states => ?_).mpr
        ((quantifiedProofs_init (k + 1) (!existsFirst) fun states =>
          V.acceptProb (enc a) states ≤ (sound (enc a).length : ℝ)).mpr (hno a ha))
      rw [V.acceptProb_appendUnused (enc a) states]

/-- **`BQP ⊆ QPH`**: every `BQP` language lies in the base (`k = 0`) level of `QPH` with
completeness `2 / 3` and soundness `1 / 3`. -/
theorem BQP_subset_QPH {α : Type} (enc : α ↪ List Bool) : BQP enc ⊆ QPH enc := by
  rintro A ⟨F, hF⟩
  refine Set.mem_iUnion.mpr ⟨0, UniformQuantifiedVerifier.ofPhaseCircuitFamily 0 F.toPhaseFamily,
    fun _ => 2 / 3, fun _ => 1 / 3, 3, 0, .const (2 / 3), .const (1 / 3), by omega, ?_, ?_, ?_⟩
  · intro n
    norm_num
  · intro a ha
    rw [quantifiedProofs,
      UniformQuantifiedVerifier.acceptProb_of_mul_eq_zero _ _ (Nat.zero_mul _)]
    change ((2 / 3 : ℚ) : ℝ) ≤
      measureProb (Circuit.run (Circuit.ofPhaseCodes (F.width (enc a).length)
        ((F.gates (enc a).length).map fun g => (false, g)))
        (inputState (F.width (enc a).length) (enc a))) (accepting (F.width (enc a).length))
    rw [Circuit.ofPhaseCodes_map]
    change ((2 / 3 : ℚ) : ℝ) ≤ F.acceptProb (enc a)
    simpa using (hF a).1 ha
  · intro a ha
    rw [quantifiedProofs,
      UniformQuantifiedVerifier.acceptProb_of_mul_eq_zero _ _ (Nat.zero_mul _)]
    change measureProb (Circuit.run (Circuit.ofPhaseCodes (F.width (enc a).length)
        ((F.gates (enc a).length).map fun g => (false, g)))
        (inputState (F.width (enc a).length) (enc a))) (accepting (F.width (enc a).length)) ≤
      ((1 / 3 : ℚ) : ℝ)
    rw [Circuit.ofPhaseCodes_map]
    change F.acceptProb (enc a) ≤ ((1 / 3 : ℚ) : ℝ)
    simpa using (hF a).2 ha

end Cslib.Complexity
