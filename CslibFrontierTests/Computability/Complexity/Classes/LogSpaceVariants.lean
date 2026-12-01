/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.Counting
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Function
import CslibFrontier.Computability.Complexity.Classes.LogSpace.NondeterministicOracle
import CslibFrontier.Computability.Complexity.Classes.NP.Logarithmic
import CslibFrontierTests.CountingAmbiguity

/-! # Boundary witnesses for logspace counting, function, oracle, and `LOGNP0` definitions -/

open Cslib.Complexity Cslib.Logic.FO Turing Turing.MultiTapeTM

-- Two occurrences of the same accepting action violate weak unambiguity.
example : ¬ (CslibFrontierTests.CountingAmbiguity.machine 2).WeaklyUnambiguousFrom
    (Cfg.init () [true]) := by
  intro h
  have collision := h (first := [0]) (second := [1]) rfl rfl rfl rfl
  cases collision

-- The verifier can feed a tagged end marker to the NL bit-graph machine.
example (x : List Bool) (i : ℕ) :
    encFNLQuery encBits ⟨x, i, none⟩ = encPair encBits (encPair encNat (encOption encBool))
      (x, i, none) := rfl

-- A non-vacuous `LOGNP0` query using the canonical numeric vocabulary (`Ordered.bit`,
-- `Ordered.one`): every chosen element has bit 1 set. It holds at universe size 4 and fails at 2.
example :
    let emptyStr (n : ℕ) : FirstOrder.Language.empty.Structure (Fin n) :=
      ⟨fun f => Empty.elim f, fun r => Empty.elim r⟩
    let K : Ordered.Query FirstOrder.Language.empty :=
      {M | ∃ chosen : Fin (Nat.log2 M.size) → M, StrictMono chosen ∧
        ∀ rank : Fin (Nat.log2 M.size), (chosen rank).val.testBit 1 = true}
    LOGNP0 K ∧
      (⟨4, by decide, emptyStr 4⟩ : Ordered.Structure FirstOrder.Language.empty) ∈ K ∧
      (⟨2, by decide, emptyStr 2⟩ : Ordered.Structure FirstOrder.Language.empty) ∉ K := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨0, 0,
      Ordered.bit FirstOrder.Language.empty (.var (.inl 0)) (Ordered.one FirstOrder.Language.empty),
      FirstOrder.Language.BoundedFormula.IsQF.of_isAtomic (.rel _ _), fun M => ?_⟩
    constructor
    · rintro ⟨chosen, hmono, hbit⟩
      refine ⟨chosen, hmono, fun _ => ⟨Fin.elim0, fun rank => ?_⟩⟩
      simpa [Ordered.realize_bit] using hbit rank
    · rintro ⟨chosen, hmono, h⟩
      obtain ⟨_, hbit⟩ := h Fin.elim0
      exact ⟨chosen, hmono, fun rank => by simpa [Ordered.realize_bit] using hbit rank⟩
  · refine ⟨fun i => ⟨i.val + 2, by change i.val + 2 < 4; have : i.val < 2 := i.isLt; omega⟩,
      fun i j hij => ?_, fun rank => ?_⟩
    · exact Nat.add_lt_add_right hij 2
    · fin_cases rank <;> decide
  · rintro ⟨chosen, -, hbit⟩
    have h0 := hbit ⟨0, by decide⟩
    have hlt : (chosen ⟨0, by decide⟩).val < 2 := (chosen ⟨0, by decide⟩).isLt
    interval_cases (chosen ⟨0, by decide⟩).val <;> exact absurd h0 (by decide)

-- Two nondeterministic choices on the same input write different oracle query bits.
example (A : Set (List Bool)) (x : List Bool) :
    let chooseQueryBit : MultiTapeMachine 0 Bool Unit Unit List :=
      { initial := ()
        tr := fun _ _ _ _ => [false, true].map fun bit =>
          .step ⟨0, Fin.elim0, none, none⟩ (fun _ => some bit) (fun _ => 0) }
    (∃ cfg : MultiTapeMachine.Config 0 Bool Unit Unit x,
      OracleReaches chooseQueryBit A [0] cfg ∧ (cfg.channels ()).queryBuffer = [false]) ∧
    (∃ cfg : MultiTapeMachine.Config 0 Bool Unit Unit x,
      OracleReaches chooseQueryBit A [1] cfg ∧ (cfg.channels ()).queryBuffer = [true]) :=
  ⟨⟨_, ⟨[0], rfl⟩, rfl⟩, ⟨_, ⟨[1], rfl⟩, rfl⟩⟩
