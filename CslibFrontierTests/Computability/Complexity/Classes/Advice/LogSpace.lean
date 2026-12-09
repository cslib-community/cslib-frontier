/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Advice.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Tests for `LWithAdvice`, `NLWithAdvice`, `LPoly`, `NLPoly`, and `coNLPoly`

Exercises deterministic and nondeterministic logarithmic-space advice classes on concrete
languages, zero-advice collapse, 1-bit advice length languages, inclusion into `P/length`,
and Immerman–Szelepcsényi complement closure (`NL/poly = coNL/poly`).
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Advice.LogSpace

open Cslib.Complexity Turing.MultiTapeTM

/-- Any length-dependent bit language lies in `LWithAdvice (fun _ => 1)`, hence in `LPoly`,
`NLPoly`, `coNLPoly`, and `PWithAdvice (fun _ => 1)`, with complement closure. -/
example (A : Set ℕ) :
    let S : Set (List Bool) := List.length ⁻¹' A
    S ∈ LWithAdvice (fun _ => 1) ∧ S ∈ LPoly ∧ Sᶜ ∈ LPoly ∧
      S ∈ NLPoly ∧ S ∈ coNLPoly ∧ S ∈ PWithAdvice (fun _ => 1) := by
  classical
  intro S
  have hL1 : S ∈ LWithAdvice (fun _ => 1) := by
    refine ⟨fun n => [decide (n ∈ A)], fun _ => rfl,
      {p : List Bool × List Bool | p.1.headD false = true},
      ⟨fun p => p.1.headD false,
        (ComputableInLogSpace.bitsHeadD false).comp' (ComputableInLogSpace.fst encBits encBits),
        fun _ => Iff.rfl⟩,
      fun x => by simp [S]⟩
  have hLP : S ∈ LPoly := ⟨fun _ => 1, by fun_prop, hL1⟩
  have hNLP : S ∈ NLPoly := LPoly_subset_NLPoly hLP
  exact ⟨hL1, hLP, compl_mem_LPoly hLP, hNLP, NLPoly_eq_coNLPoly ▸ hNLP,
    NLWithAdvice_subset_PWithAdvice (fun _ => 1) (LWithAdvice_subset_NLWithAdvice (fun _ => 1) hL1)⟩

/-- A concrete non-constant language in `L encBits` separates `[true]` from `[false]` and `[]`,
belongs to `LWithAdvice (fun _ => 0)`, `NLWithAdvice (fun _ => 0)`, and arbitrary advice schedules,
and stays closed under complement. -/
example (length : ℕ → ℕ) :
    let S : Set (List Bool) := {x | x.headD false = true}
    [true] ∈ S ∧ [false] ∉ S ∧ [] ∉ S ∧
      S ∈ LWithAdvice (fun _ => 0) ∧ S ∈ NLWithAdvice (fun _ => 0) ∧
      S ∈ LWithAdvice length ∧ Sᶜ ∈ LWithAdvice length ∧
      S ∈ NLWithAdvice length ∧ Sᶜ ∈ NLWithAdvice length ∧
      S ∈ coNLWithAdvice length := by
  intro S
  have hL : S ∈ L encBits := ⟨fun x => x.headD false, ComputableInLogSpace.bitsHeadD false,
    fun _ => Iff.rfl⟩
  have hNL : S ∈ NL encBits := L_subset_NL hL
  have hLlen : S ∈ LWithAdvice length := L_subset_LWithAdvice length hL
  have hNLlen : S ∈ NLWithAdvice length := NL_subset_NLWithAdvice length hNL
  exact ⟨by simp [S], by simp [S], by simp [S],
    LWithAdvice_zero_eq_L.symm ▸ hL, NLWithAdvice_zero_eq_NL.symm ▸ hNL,
    hLlen, compl_mem_LWithAdvice hLlen,
    hNLlen, compl_mem_NLWithAdvice hNLlen,
    NLWithAdvice_eq_coNLWithAdvice length ▸ hNLlen⟩

/-- `L ⊆ L/poly ⊆ NL/poly = coNL/poly` and `NL ⊆ NL/poly` compose cleanly on any `S ∈ L encBits`. -/
example {S : Set (List Bool)} (hS : S ∈ L encBits) :
    S ∈ LPoly ∧ S ∈ NLPoly ∧ Sᶜ ∈ NLPoly ∧ S ∈ coNLPoly ∧ Sᶜ ∈ coNLPoly := by
  have hLP : S ∈ LPoly := L_subset_LPoly hS
  have hNLP : S ∈ NLPoly := NL_subset_NLPoly (L_subset_NL hS)
  have hcNLP : Sᶜ ∈ NLPoly := compl_mem_NLPoly hNLP
  exact ⟨hLP, hNLP, hcNLP, NLPoly_eq_coNLPoly ▸ hNLP, NLPoly_eq_coNLPoly ▸ hcNLP⟩

end CslibFrontierTests.Computability.Complexity.Classes.Advice.LogSpace
