/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Resolution.Regular

/-!
# Tests for Regular Resolution

Concrete finite-formula and parameter-boundary witnesses exercising `CNF.ResolutionDAG`,
`CNF.ResolutionDAG.IsRegular`, `CNF.RegularRefutableInSize`,
`CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG`,
`CNF.Derivation.exists_regularRefutableInSize`, `regularRefutableInSize_xorPebbling_pyramid`,
and `two_pow_le_regularRefutableInSize_binaryStoneCNF`.
-/

namespace CslibFrontierTests.Logics.Propositional.Resolution.Regular

open Cslib.Logic.PL Cslib.Pebbling

/-- Explicit 3-node regular `ResolutionDAG` refuting `[[(0, true)], [(0, false)]]`,
giving both regular and general Resolution size `3`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    CNF.RegularRefutableInSize φ 3 ∧ CNF.RefutableInSize φ 3 := by
  intro φ
  let step : (i : Fin 3) → DAGStep (Fin 1) i.val
    | ⟨0, _⟩ => .mem [(0, true)]
    | ⟨1, _⟩ => .mem [(0, false)]
    | ⟨2, _⟩ => .resolve 0 ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  have h0 : dagClause step ⟨0, by decide⟩ = [(0, true)] := dagClause_mem step rfl
  have h1 : dagClause step ⟨1, by decide⟩ = [(0, false)] := dagClause_mem step rfl
  let P : CNF.ResolutionDAG φ :=
    { size := 3
      step := step
      valid := fun
        | ⟨0, _⟩ => by simp [DAGStepValid, step, φ]
        | ⟨1, _⟩ => by simp [DAGStepValid, step, φ]
        | ⟨2, _⟩ => by
            simp only [DAGStepValid, step]
            exact ⟨by rw [h0]; simp, by rw [h1]; simp⟩
      root := ⟨2, by decide⟩
      root_eq_nil := by
        rw [dagClause_resolve step rfl, h0, h1]
        decide }
  have hreg : P.IsRegular := by
    intro vs hp
    cases hp with
    | mem hm => cases hm
    | resolve_left hm hp' =>
      cases hm
      cases hp' with
      | mem _ => decide
      | resolve_left hm' _ => cases hm'
      | resolve_right hm' _ => cases hm'
    | resolve_right hm hp' =>
      cases hm
      cases hp' with
      | mem _ => decide
      | resolve_left hm' _ => cases hm'
      | resolve_right hm' _ => cases hm'
  have hR : CNF.RegularRefutableInSize φ 3 := ⟨P, hreg, le_rfl⟩
  exact ⟨hR, hR.refutableInSize⟩

/-- Soundness / non-vacuity witness: a satisfiable unit CNF has no regular refutation
of any size. -/
example (s : ℕ) :
    let φ : CNF (Fin 1) := [[(0, true)]]
    ¬ CNF.RegularRefutableInSize φ s := by
  intro φ
  rintro ⟨P, -, -⟩
  obtain ⟨hc, heval⟩ := P.findsFalsifiedClause_toDecisionDAG (fun _ => true)
  simp only [φ, List.mem_singleton] at hc
  rw [hc] at heval
  exact Bool.false_ne_true heval.symm

/-- Read-once `DecisionDAG` equivalence witness on `[[(0, true)], [(0, false)]]`: the extracted
search DAG returns `[(0, false)]` on `true` and `[(0, true)]` on `false`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    ∃ D : DecisionDAG (Fin 1) (Clause (Fin 1)),
      D.IsReadOnce ∧ D.FindsFalsifiedClause φ ∧ D.size ≤ 3 ∧
      D.eval (fun _ => true) = [(0, false)] ∧
      D.eval (fun _ => false) = [(0, true)] := by
  intro φ
  let hderiv : φ.Derivation [] :=
    CNF.Derivation.resolvent (c₁ := [(0, true)]) (c₂ := [(0, false)]) 0
      (.mem (by simp [φ])) (.mem (by simp [φ])) (by simp) (by simp)
  have hreg : CNF.RegularRefutableInSize φ 3 :=
    hderiv.exists_regularRefutableInSize.mono (by simp [hderiv, CNF.Derivation.size])
  obtain ⟨D, hro, hfind, hsz⟩ :=
    (CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG φ 3).1 hreg
  refine ⟨D, hro, hfind, hsz, ?_, ?_⟩
  · obtain ⟨hmem, heval⟩ := hfind (fun _ => true)
    rcases (by simpa [φ] using hmem : D.eval (fun _ => true) = [(0, true)] ∨
      D.eval (fun _ => true) = [(0, false)]) with h | h
    · rw [h] at heval; exact absurd heval (by decide)
    · exact h
  · obtain ⟨hmem, heval⟩ := hfind (fun _ => false)
    rcases (by simpa [φ] using hmem : D.eval (fun _ => false) = [(0, true)] ∨
      D.eval (fun _ => false) = [(0, false)]) with h | h
    · exact h
    · rw [h] at heval; exact absurd heval (by decide)

/-- Concrete parameter boundary witnesses for both hierarchy separations: `pyramid 1` admits a
size-`83` regular refutation, and `binaryStoneCNF` at `r = 10` forces regular size `≥ 256`. -/
example :
    (CNF.PebblingSpace.xorPebbling (pyramid 1) (PyramidVertex.top 1)).RegularRefutableInSize 83 ∧
    ∀ s, (binaryStoneCNF (xorPreds 10) (xorSink 10 (by decide))
      (stoneBits 10)).RegularRefutableInSize s → 256 ≤ s := by
  refine ⟨(regularRefutableInSize_xorPebbling_pyramid 1).mono (by decide), fun s hs => ?_⟩
  have hlb := two_pow_le_regularRefutableInSize_binaryStoneCNF (r := 10) (by decide) hs
  exact le_trans (by decide) hlb

end CslibFrontierTests.Logics.Propositional.Resolution.Regular
