/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

module

public import CslibFrontier.Foundations.Computability.LowBasis
public import CslibFrontier.Foundations.Computability.KleeneTree

/-! The low basis theorem applied to Kleene's tree: its hypotheses hold for `kleeneTree`, which
gives a path that is low and, by Kleene's theorem, not computable. So the low basis theorem's
hypotheses are satisfiable, and its path cannot in general be chosen computable. -/

public section

namespace CslibFrontierTests.LowBasis

open Nat.RecursiveIn Nat.RecursiveIn.KleenePost Nat.Partrec.Code
open scoped Computability

/-- Kleene's tree has a low path that is not computable. -/
theorem exists_low_noncomputable_path_kleeneTree :
    ∃ x : ℕ → Bool, (∀ k, (List.ofFn fun i : Fin k => x i) ∈ kleeneTree) ∧ ¬Computable x ∧
      (fun e => (jump (fun n => (x n).toNat : ℕ → ℕ)).indicator 1 e : ℕ → ℕ) ≡ᵀ
        (fun n => halting.indicator 1 n : ℕ → ℕ) := by
  obtain ⟨x, hx, hlow⟩ := exists_path_jump_turingEquivalent_halting
    computablePred_mem_kleeneTree (fun _ _ => kleeneTree_mono) exists_mem_kleeneTree_length_eq
  refine ⟨x, hx, fun hc => ?_, hlow⟩
  obtain ⟨k, hk⟩ := exists_ofFn_notMem_kleeneTree x hc
  exact hk (hx k)

end CslibFrontierTests.LowBasis
