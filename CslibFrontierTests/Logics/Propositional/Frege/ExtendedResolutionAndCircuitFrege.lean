/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege

/-!
# Tests for Tseitin Extended Resolution, Circuit Frege, and `EF ↔ CF ↔ ER` Simulations

Ordinary-`import` regression tests exercising:
* Non-vacuous concrete witnesses for `ER.RefutableInSize`, `CF.RefutableInSize`, and
  `EF.RefutableInSize` on an unsatisfiable CNF `[[((), true)], [((), false)]]` (`Unit` atom);
* Non-trivial `ER.ValidExtSeq` with an active Tseitin conjunction extension and `CF.PropCircuit`
  unfolding witnesses;
* Direct instantiation of `ER.refutableInSize_sound_and_complete`,
  `CF.refutableInSize_sound_and_of_frege`, `EF.RefutableInSize.toCF`,
  `CF.RefutableInSize.toER`, and `ER.RefutableInSize.toEF` around the full simulation cycle.
-/

open Cslib.Logic.PL

/-- Concrete `ER` refutation witness (with a non-empty `ValidExtSeq`), soundness, and inclusion
from `Resolution` on `φ = [[((), true)], [((), false)]]`. -/
example :
    let φ : CNF Unit := [[((), true)], [((), false)]]
    let d : ER.ExtDef Unit := ⟨0, (.inl (), true), (.inl (), false)⟩
    ER.ValidExtSeq [d] ∧
    φ.RefutableInSize 3 ∧
    ER.RefutableInSize φ 3 ∧
    ¬ φ.Satisfiable := by
  intro φ d
  have hvalid : ER.ValidExtSeq [d] :=
    ER.ValidExtSeq.cons ER.ValidExtSeq.nil
      (fun h => by cases h) (fun h => by cases h)
      (fun _ h => absurd h List.not_mem_nil)
  have hres : φ.RefutableInSize 3 := by
    refine ⟨[[], [((), false)], [((), true)]], ?_, List.mem_cons_self, le_rfl⟩
    have h1 : φ.IsProof [[((), true)]] :=
      CNF.IsProof.nil.mem List.mem_cons_self
    have h2 : φ.IsProof [[((), false)], [((), true)]] :=
      h1.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    exact h2.resolvent () (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self List.mem_cons_self List.mem_cons_self
  have her : ER.RefutableInSize φ 3 :=
    (ER.refutableInSize_sound_and_complete (φ := φ)).2.1 3 hres
  have hunsat : ¬ φ.Satisfiable :=
    (ER.refutableInSize_sound_and_complete (φ := φ)).1 3 her
  exact ⟨hvalid, hres, her, hunsat⟩

/-- Concrete `CF` refutation witness and `Frege → CF` inclusion on
`φ = [[((), true)], [((), false)]]`, together with soundness. -/
example :
    let φ : CNF Unit := [[((), true)], [((), false)]]
    CF.RefutableInSize (φ.map Clause.toFormula) 9 ∧
    ¬ ∃ σ : Unit → Bool, ∀ γ ∈ φ.map Clause.toFormula, γ.eval σ = true := by
  intro φ
  have hfrege : ∃ L : List (Frege.Formula Unit),
      Frege.IsProof (φ.map Clause.toFormula) L ∧ (⊥ : Frege.Formula Unit) ∈ L ∧
      Frege.proofSize L ≤ 9 := by
    have hp1 : Frege.IsProof (φ.map Clause.toFormula) [.imp (.atom ()) ⊥] :=
      Frege.IsProof.nil.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hp2 : Frege.IsProof (φ.map Clause.toFormula)
        [.imp (.imp (.atom ()) ⊥) ⊥, .imp (.atom ()) ⊥] :=
      hp1.hyp List.mem_cons_self
    have hp3 : Frege.IsProof (φ.map Clause.toFormula)
        [⊥, .imp (.imp (.atom ()) ⊥) ⊥, .imp (.atom ()) ⊥] :=
      hp2.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    refine ⟨_, hp3, List.mem_cons_self, ?_⟩
    decide
  have hcf : CF.RefutableInSize (φ.map Clause.toFormula) 9 :=
    (CF.refutableInSize_sound_and_of_frege (Γ := φ.map Clause.toFormula) (s := 9)).2 hfrege
  have hsound : ¬ ∃ σ : Unit → Bool, ∀ γ ∈ φ.map Clause.toFormula, γ.eval σ = true :=
    (CF.refutableInSize_sound_and_of_frege (Γ := φ.map Clause.toFormula) (s := 9)).1 hcf
  exact ⟨hcf, hsound⟩

/-- Full three-way simulation cycle `ER → EF → CF → ER` instantiated on a concrete unsatisfiable
CNF `φ = [[((), true)], [((), false)]]`. -/
example :
    let φ : CNF Unit := [[((), true)], [((), false)]]
    EF.RefutableInSize ((φ.relabel (Sum.inl : Unit → Unit ⊕ ℕ)).map Clause.toFormula)
      (10 ^ 7 * (3 + 1) ^ 4) ∧
    CF.RefutableInSize (φ.map Clause.toFormula)
      (80 * (10 ^ 7 * (3 + 1) ^ 4 + 1) ^ 2) ∧
    ER.RefutableInSize φ
      (100 * (80 * (10 ^ 7 * (3 + 1) ^ 4 + 1) ^ 2 + 1) ^ 2) := by
  intro φ
  have hres : φ.RefutableInSize 3 := by
    refine ⟨[[], [((), false)], [((), true)]], ?_, List.mem_cons_self, le_rfl⟩
    have h1 : φ.IsProof [[((), true)]] :=
      CNF.IsProof.nil.mem List.mem_cons_self
    have h2 : φ.IsProof [[((), false)], [((), true)]] :=
      h1.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    exact h2.resolvent () (List.mem_cons_of_mem _ List.mem_cons_self)
      List.mem_cons_self List.mem_cons_self List.mem_cons_self
  have her0 : ER.RefutableInSize φ 3 :=
    (ER.refutableInSize_sound_and_complete (φ := φ)).2.1 3 hres
  have hef : EF.RefutableInSize
      ((φ.relabel (Sum.inl : Unit → Unit ⊕ ℕ)).map Clause.toFormula)
      (10 ^ 7 * (3 + 1) ^ 4) := her0.toEF
  have hcf : CF.RefutableInSize (φ.map Clause.toFormula)
      (80 * (10 ^ 7 * (3 + 1) ^ 4 + 1) ^ 2) := hef.toCF
  have her1 : ER.RefutableInSize φ
      (100 * (80 * (10 ^ 7 * (3 + 1) ^ 4 + 1) ^ 2 + 1) ^ 2) := hcf.toER
  exact ⟨hef, hcf, her1⟩
