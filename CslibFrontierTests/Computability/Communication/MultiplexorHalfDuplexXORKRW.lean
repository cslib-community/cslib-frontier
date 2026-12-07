/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW
import Mathlib.Data.Fin.VecNotation

/-!
# Tests: Multiplexor Relation, Half-Duplex KW Games, and XOR-KRW Reductions

Concrete positive, negative, and boundary witnesses for
`CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW`.
-/

namespace CslibFrontierTests.Computability.Communication.MultiplexorHalfDuplexXORKRW

open Cslib Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean Cslib.Communication
open Cslib.Complexity Turing.MultiTapeTM
open scoped Cslib.Circuits

/-! ### Multiplexor relation and `P` membership -/

example :
    let T : BitString 4 := ![false, false, true, true]
    let T' : BitString 4 := ![true, false, true, true]
    let x : BitString 2 := ![true, false]
    let y : BitString 2 := ![false, false]
    MuxRel 2 (T, x) (T, y) 0 ∧ ¬ MuxRel 2 (T, x) (T, y) 1 ∧ MuxRel 2 (T, x) (T', y) 1 := by
  intro T T' x y
  refine ⟨muxRel_iff.mpr fun _ => differsAt_iff.mpr (by decide), fun h => ?_,
    muxRel_iff.mpr fun h => absurd (congrFun h.1 0) (by decide)⟩
  have hd := muxRel_iff.mp h ⟨rfl, by decide, by decide⟩
  exact absurd (differsAt_iff.mp hd) (by decide)

example : Protocol.ecomplexity (MuxRel 2) Set.univ Set.univ ≤ 2 := by
  have hle : 2 - 1 + Nat.clog 2 2 ≤ 2 := by decide
  exact (ecomplexity_muxRel_le (n := 2) (by decide)).trans (by exact_mod_cast hle)

example : (muxIterLang : Set (List Bool)) ∈ P encBits := muxIterLang_mem_P

/-! ### Silent half-duplex channel, parity separation, and non-equality cover -/

example :
    hdStep (.send true) (.send false) = (.sent, .sent) ∧
      hdStep .recv .recv = (.sil, .sil) ∧
      hdStep .recv (.send true) = (.got true, .sent) :=
  ⟨rfl, rfl, rfl⟩

example :
    hdSilentComplexity DiffersAt
      {x : BitString 3 | parity 3 x = true} {y : BitString 3 | parity 3 y = false} <
      (formulaDepth (parity 3) : ℕ∞) :=
  hdSilentComplexity_kwParity_three_lt_formulaDepth

example :
    ((4 : ℕ) : ℕ∞) ≤
      Nondeterministic.coverNumberFun true (fun T T' : BitString 4 => decide (T ≠ T'))
        Set.univ Set.univ :=
  two_pow_le_coverNumberFun_ne_truthTable 2

/-! ### XOR-KRW invariance, equivalence, `P` membership, and KRW slack -/

example (z : BitString 2) : formulaDepth (fun w => parity 2 (w + z)) = formulaDepth (parity 2) :=
  formulaDepth_comp_add (parity 2) z

example (g : BitString 2 → BitString 2) :
    Protocol.ecomplexity (xorKWCompose (d := 1) (m := 2) (parity 2) g) Set.univ Set.univ =
      (formulaDepth (xorComposeFn (d := 1) (m := 2) (parity 2) g) : ℕ∞) :=
  ecomplexity_xorKWCompose_eq_formulaDepth_xorComposeFn (d := 1) (m := 2)
    (by decide) (by decide) (parity 2) g

example : (iterXorKrwLang : Set (List Bool)) ∈ P encBits := iterXorKrwLang_mem_P

example :
    formulaDepth (parity 3 ⋄ parity 5) + 1 ≤ formulaDepth (parity 3) + formulaDepth (parity 5) :=
  parity_three_five_formulaDepth_slack

end CslibFrontierTests.Computability.Communication.MultiplexorHalfDuplexXORKRW
