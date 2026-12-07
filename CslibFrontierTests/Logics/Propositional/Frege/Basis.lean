/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Logics.Propositional.Frege.Basis

/-!
# Tests for Finite Propositional Connective Bases and Spira–Reckhow Balanced Translation

Strict `module`, ordinary-`import` checks and concrete positive/negative boundary witnesses for
`CslibFrontier.Logics.Propositional.Frege.Basis`.
-/

namespace CslibFrontierTests.Logics.Propositional.Frege.Basis

open Cslib.Logic.PL Cslib.Logic.PL.Frege

/-! ### 1. Positive and negative boundary witnesses for `IsFunctionallyComplete` -/

/-- `stdBasis` and `nandBotBasis` are functionally complete at all arities `k ≥ 0`, whereas
variable-only `nandBasis` fails `IsFunctionallyComplete` at `k = 0` (no closed formulas exist)
while still expressing every positive-arity Boolean function such as 2-input XOR. -/
example :
    stdBasis.IsFunctionallyComplete ∧
    nandBotBasis.IsFunctionallyComplete ∧
    ¬ nandBasis.IsFunctionallyComplete ∧
    (∃ φ : BasisFormula nandBasis (Fin 2), ∀ σ, φ.eval σ = xor (σ 0) (σ 1)) := by
  have hno0 : ∀ φ : BasisFormula nandBasis (Fin 0), False := fun φ => by
    induction φ with
    | atom v => exact v.elim0
    | app c _ ih =>
      cases c
      exact ih ⟨0, by decide⟩
  have hnot : ¬ nandBasis.IsFunctionallyComplete := fun hcomp => by
    obtain ⟨φ, _⟩ := hcomp 0 (fun _ => false)
    exact hno0 φ
  exact ⟨stdBasis_isFunctionallyComplete, nandBotBasis_isFunctionallyComplete, hnot,
    nandBasis_expresses_pos (by decide : 0 < 2) (fun σ => xor (σ 0) (σ 1))⟩

/-! ### 2. Concrete `stdBasis` ↔ `Proposition` round-trip, size, and `nandFormula` checks -/

/-- Round-trip, size, semantic evaluation, and `nandFormula` checks on concrete formulas. -/
example :
    let φ : Proposition (Fin 3) :=
      .or (.and (.imp (.atom 0) (.atom 1)) (Proposition.neg (.atom 2))) (.atom 0)
    (BasisFormula.ofProposition φ).toProposition = φ ∧
    (BasisFormula.ofProposition φ).size = 9 ∧
    (BasisFormula.ofProposition φ).eval (fun i : Fin 3 => i.val ≠ 1) = true ∧
    (nandFormula (.atom (0 : Fin 2)) (nandFormula (.atom 0) (.atom 0))).eval
      (fun i : Fin 2 => i.val = 0) = true ∧
    (nandFormula (.atom (0 : Fin 2)) (nandFormula (.atom 0) (.atom 0))).eval
      (fun i : Fin 2 => i.val = 1) = true := by
  intro φ
  refine ⟨BasisFormula.toProposition_ofProposition φ, ?_, ?_, ?_, ?_⟩
  · rw [BasisFormula.size_ofProposition]
    rfl
  · rw [BasisFormula.eval_ofProposition]
    rfl
  · simp [eval_nandFormula]
  · simp [eval_nandFormula]

/-! ### 3. Concrete 1-hole context (`CtxFrame`, `plugCtx`, `heavySplit`, `midSplitIdx`) witness -/

/-- On a 3-step left-nested implication chain, `heavySplit` and `midSplitIdx` satisfy their
exact reconstruction and halving invariants, and `evalCtx` matches `plugCtx`. -/
example (σ : Fin 4 → Bool) :
    let φ : BasisFormula stdBasis (Fin 4) :=
      BasisFormula.ofProposition (.imp (.imp (.imp (.atom 0) (.atom 1)) (.atom 2)) (.atom 3))
    let sp := heavySplit φ.size φ
    let F : CtxFrame stdBasis (Fin 4) :=
      ⟨.imp, ⟨0, by decide⟩, fun i => if i.val = 0 then .atom 0 else .atom 1⟩
    let C : List (CtxFrame stdBasis (Fin 4)) := [F, F, F]
    plugCtx sp.1 sp.2 = φ ∧
    φ.size < 2 * sp.2.size ∧
    midSplitIdx C < C.length ∧
    2 * ctxSize (C.take (midSplitIdx C)) ≤ ctxSize C ∧
    ctxSize C < 2 * ctxSize (C.take (midSplitIdx C + 1)) ∧
    2 * ctxSize (C.drop (midSplitIdx C + 1)) < ctxSize C ∧
    (plugCtx C (.atom 2)).eval σ = evalCtx σ C (σ 2) ∧
    (plugCtx C (.atom 2)).size = ctxSize C + 1 := by
  intro φ sp F C
  have hC : C ≠ [] := by simp [C]
  obtain ⟨hlt, hpre, hpost⟩ := midSplitIdx_spec hC
  exact ⟨plugCtx_heavySplit φ.size φ, heavySplit_size_gt (by have := φ.size_pos; omega),
    hlt, hpre, hpost, ctxSize_drop_midSplitIdx_lt hC,
    eval_plugCtx σ C (.atom 2), size_plugCtx C (.atom 2)⟩

/-! ### 4. Spira–Reckhow balanced translation (`bal0`, `bal1`, `balancedTranslate`) witnesses -/

/-- Explicit semantic preservation, logarithmic depth bound, and explicit polynomial size bound
for `balancedTranslate` from `stdBasis` to `nandBotBasis` on an unbalanced implication chain. -/
example (σ : Fin 4 → Bool) :
    let T₁ := BasisTranslation.ofComplete stdBasis stdBasis_isFunctionallyComplete
    let T₂ := BasisTranslation.ofComplete stdBasis nandBotBasis_isFunctionallyComplete
    let φ : BasisFormula stdBasis (Fin 4) :=
      BasisFormula.ofProposition (.imp (.imp (.imp (.atom 0) (.atom 1)) (.atom 2)) (.atom 3))
    let ψ := BasisFormula.balancedTranslate T₁ T₂ φ
    ψ.eval σ = φ.eval σ ∧
    propDepth (BasisFormula.bal0 T₁ φ) ≤
      3 * (stdTrMaxDepth T₁ + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T₁ + 5) ∧
    ψ.depth ≤
      T₂.maxDepth * (3 * (stdTrMaxDepth T₁ + 5) * Nat.clog 2 φ.size + (stdTrMaxDepth T₁ + 6)) ∧
    ψ.size ≤
      T₂.maxSize ^ ((stdTrMaxDepth T₁ + 5) + 2) *
        (2 * (T₂.maxSize + 1)) ^ (3 * (stdTrMaxDepth T₁ + 5)) *
        (φ.size + 1) ^ (3 * (stdTrMaxDepth T₁ + 5) * Nat.clog 2 T₂.maxSize) := by
  intro T₁ T₂ φ ψ
  exact ⟨BasisFormula.eval_balancedTranslate T₁ T₂ σ φ,
    BasisFormula.depth_bal0_le T₁ φ,
    BasisFormula.depth_balancedTranslate_le T₁ T₂ φ,
    BasisFormula.size_balancedTranslate_le T₁ T₂ φ⟩

/-- Concrete computable `BasisTranslation` from `nandBotBasis` to `stdBasis` evaluating
`bal0` and `bal1` on a Sheffer-stroke formula and 1-hole context. -/
example (σ : Fin 2 → Bool) :
    let T : BasisTranslation nandBotBasis stdBasis :=
      { tr
          | .bot => BasisFormula.ofProposition .falsum
          | .nand =>
            BasisFormula.ofProposition
              (Proposition.neg (.and (.atom ⟨0, by decide⟩) (.atom ⟨1, by decide⟩)))
        eval_tr := fun c v => by
          cases c with
          | bot => rfl
          | nand =>
            rw [BasisFormula.eval_ofProposition]
            simp only [Proposition.neg, nandBotBasis]
            rfl }
    let φ : BasisFormula nandBotBasis (Fin 2) :=
      .app .nand (fun i => if i.val = 0 then .atom 0 else .atom 1)
    let F : CtxFrame nandBotBasis (Fin 2) :=
      ⟨.nand, ⟨0, by decide⟩, fun i => if i.val = 0 then .atom 0 else .atom 1⟩
    (BasisFormula.bal0 T φ).eval σ = !(σ 0 && σ 1) ∧
    (BasisFormula.bal1 T [F] true).eval σ = !(σ 1) ∧
    (BasisFormula.bal1 T [F] false).eval σ = true ∧
    propDepth (BasisFormula.bal1 T [F] true) ≤
      3 * (stdTrMaxDepth T + 5) * Nat.clog 2 (ctxSize [F]) + 2 * (stdTrMaxDepth T + 5) := by
  intro T φ F
  refine ⟨?_, ?_, ?_, BasisFormula.depth_bal1_le T [F] true⟩
  · rw [BasisFormula.eval_bal0]
    rfl
  · rw [BasisFormula.eval_bal1]
    simp [evalCtx, evalFrame, nandBotBasis, F, Function.update]
  · rw [BasisFormula.eval_bal1]
    simp [evalCtx, evalFrame, nandBotBasis, F, Function.update]

end CslibFrontierTests.Logics.Propositional.Frege.Basis
