/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.QBF.QResolution

/-!
# Concrete tests for Q-Resolution and QU-Resolution Proof Complexity

Exercises:
* an explicit 3-step `Q-Resolution` refutation of the concrete false PCNF
  `∃ x ∀ z. (x ∨ z) ∧ (¬x ∨ ¬z)` (`∀ z` universal reduction + existential resolution) and
  soundness (`PCNF.IsProof.soundness`);
* concrete `KBKF_8` strict separation `Q-Res ⊊ QU-Res` (`104`-line `QU-Res` refutation vs.
  strictly `> 104` lines in `Q-Res`, `qRes_lt_quRes_kbkf`);
* concrete `QParity_64` and `QDotProduct` lower-bound instances (`qParity_quRes_lowerBound`,
  `qDotProduct_quRes_lowerBound`).
-/

public section

namespace CslibFrontierTests.Logics.Propositional.QBF.QResolution

open Cslib.Logic.PL Cslib.Logic.PL.QBF

/-- Concrete false 2-variable PCNF `∃ 0 ∀ 1. (0 ∨ 1) ∧ (¬0 ∨ ¬1)`. -/
def toyPCNF : PCNF (Fin 2) where
  pref := [(true, [0]), (false, [1])]
  matrix := [[(0, true), (1, true)], [(0, false), (1, false)]]

/-- `toyPCNF` is well-formed. -/
theorem toyPCNF_wellFormed : toyPCNF.WellFormed := by
  refine ⟨by decide, fun v hv => ?_⟩
  fin_cases v <;> decide

/-- Explicit `Q-Resolution` refutation of `toyPCNF` via universal reduction on `1` and resolution
on `0`, yielding `toyPCNF.toQBF.eval (fun _ => false) = false` by soundness. -/
theorem test_toyPCNF_qRes_refutation :
    ∃ ls : List (Clause (Fin 2)),
      toyPCNF.IsProof false ls ∧ [] ∈ ls ∧
      toyPCNF.toQBF.eval (fun _ => false) = false := by
  let c₁ : Clause (Fin 2) := [(0, true), (1, true)]
  let c₂ : Clause (Fin 2) := [(0, false), (1, false)]
  have h1 : toyPCNF.IsProof false [c₁] :=
    PCNF.IsProof.nil.axiom_ (by simp [toyPCNF, c₁]) (by decide)
  have h2 : toyPCNF.IsProof false [c₂, c₁] :=
    h1.axiom_ (by simp [toyPCNF, c₂]) (by decide)
  have hred₁ : ∀ l ∈ c₁, toyPCNF.isEx l.1 = true → toyPCNF.level l.1 < toyPCNF.level 1 := by
    intro l hl hex
    simp only [c₁, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · decide
    · exact absurd hex (by decide)
  have hred₂ : ∀ l ∈ c₂, toyPCNF.isEx l.1 = true → toyPCNF.level l.1 < toyPCNF.level 1 := by
    intro l hl hex
    simp only [c₂, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · decide
    · exact absurd hex (by decide)
  have h3 : toyPCNF.IsProof false [[(0, true)], c₂, c₁] :=
    h2.univRed 1 (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) hred₁
  have h4 : toyPCNF.IsProof false [[(0, false)], [(0, true)], c₂, c₁] :=
    h3.univRed 1 (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) hred₂
  have h5 : toyPCNF.IsProof false [[], [(0, false)], [(0, true)], c₂, c₁] :=
    h4.resolvent 0 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (Or.inl (by decide)) (by decide) (by decide) (by decide)
  exact ⟨_, h5, List.mem_cons_self, h5.soundness toyPCNF_wellFormed List.mem_cons_self⟩

/-- Concrete `KBKF_8` strict separation: `QU-Res` refutes `KBKF_8` in `≤ 104` lines while every
`Q-Res` refutation needs `> 104` (at least `128`) lines. -/
example :
    (kbkfPCNF 8).RefutableInSize true 104 ∧
    ∀ s, (kbkfPCNF 8).RefutableInSize false s → 104 < s :=
  qRes_lt_quRes_kbkf 8 (by decide)

/-- Concrete `QParity_16` `QU-Resolution` lower-bound instance: `4 ≤ 9 * s` (so `s ≥ 1`), and
for `QParity_64`, `256 ≤ 9 * s` (so `s ≥ 29`). -/
example {s : ℕ} (h : (qParityPCNF 64).RefutableInSize true s) : 29 ≤ s := by
  have hlb := qParity_quRes_lowerBound 64 s h
  omega

/-- Concrete `QDotProduct_2` well-formedness and falsity witness. -/
example :
    (qDotProductPCNF 2).WellFormed ∧ (qDotProductPCNF 2).toQBF.eval (fun _ => false) = false :=
  ⟨qDotProductPCNF_wellFormed 2, qDotProductPCNF_eval_false 2⟩

/-- Concrete `QDotProduct_16` `QU-Resolution` lower-bound instance: `255 ≤ s` (from
`2^16 ≤ (s + 1)^2`). -/
example {s : ℕ} (h : (qDotProductPCNF 16).RefutableInSize true s) : 255 ≤ s := by
  have hlb := qDotProduct_quRes_lowerBound 16 s h
  nlinarith

/-- Concrete `QParity_2` well-formedness and falsity witness. -/
example : (qParityPCNF 2).WellFormed ∧ (qParityPCNF 2).toQBF.eval (fun _ => false) = false :=
  ⟨qParityPCNF_wellFormed 2, qParityPCNF_eval_false 2⟩

end CslibFrontierTests.Logics.Propositional.QBF.QResolution
