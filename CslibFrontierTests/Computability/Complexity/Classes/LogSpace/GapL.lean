/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL

/-! # GapL, exact logspace counting (`C=L`), and probabilistic logspace (`PL`)

Exercise `SharpL.subsemiring`, `GapL.subring`, `CeqL`, `coCeqL`, and the Allender–Ogihara
characterization of `PL` on concrete non-constant and boundary instances.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.LogSpace.GapL

open Cslib.Complexity Turing Turing.MultiTapeCTM Turing.MultiTapeTM

/-- Concrete non-constant `#L`, `GapL`, `C=L`, `coC=L`, and `PL` witnesses built from a 0-tape
1-step counting machine whose indicator separates `true` from `false`, exercising
`SharpL.subsemiring`, `GapL.subring`, `CeqL` union/intersection closure, `CeqL_subset_PL`,
`compl_mem_PL`, and the `#L` characterization of `PL`. -/
example :
    (fun b : Bool => if b then 1 else 0) ∈ SharpL.subsemiring encBool ∧
    (∃ g ∈ GapL.subring encBool, g true = 1 ∧ g false = -1) ∧
    ({true} : Set Bool) ∈ CeqL encBool ∧
    ({true} : Set Bool) ∈ coCeqL encBool ∧
    ({true} : Set Bool) ∈ PL encBool ∧
    ({false} : Set Bool) ∈ PL encBool ∧
    ({true} ∪ {false} : Set Bool) ∈ CeqL encBool ∧
    ({true} ∩ {false} : Set Bool) ∈ CeqL encBool ∧
    ∃ f₁ ∈ SharpL encBool, ∃ f₂ ∈ SharpL encBool,
      ∀ b : Bool, b ∈ ({true} : Set Bool) ↔ f₂ b < f₁ b := by
  let readBitCTM : MultiTapeCTM 0 Bool Unit :=
    { initial := ()
      tr := fun _ bit _ _ => [
        .step { inputTape := 0, workTapes := Fin.elim0,
                output := some (bit.getD false), state := none }
          Empty.elim Empty.elim] }
  have hindSharp : (fun b : Bool => if b then 1 else 0) ∈ SharpL.subsemiring encBool := by
    refine ⟨0, Unit, inferInstance, readBitCTM, 0, fun a => ?_⟩
    refine ⟨fun _ => by simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space], 1,
      ?_, by cases a <;> decide⟩
    refine HaltsWithin.step (by cases a <;> decide) fun index => HaltsWithin.halt ?_
    cases a <;> cases index with
    | mk val isLt =>
      have h0 : val = 0 := Nat.lt_one_iff.mp isLt
      subst h0
      rfl
  have hind := GapL.natCast_mem hindSharp
  have hT : ({true} : Set Bool) ∈ CeqL encBool :=
    ⟨1 - fun b => ((if b then 1 else 0 : ℕ) : ℤ), GapL.sub_mem GapL.one_mem hind, by decide⟩
  have hF : ({false} : Set Bool) ∈ CeqL encBool :=
    ⟨fun b => ((if b then 1 else 0 : ℕ) : ℤ), hind, by decide⟩
  have hcoCeq : ({true} : Set Bool) ∈ coCeqL encBool :=
    mem_coCeqL_iff_exists_GapL.mpr ⟨_, hind, by decide⟩
  have hPL : ({true} : Set Bool) ∈ PL encBool := CeqL_subset_PL hT
  have hcompl : ({false} : Set Bool) ∈ PL encBool := by
    have heq : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> decide
    rw [heq]
    exact compl_mem_PL hPL
  refine ⟨hindSharp,
    ⟨(2 : Bool → ℤ) * (fun b => ((if b then 1 else 0 : ℕ) : ℤ)) - 1,
      GapL.sub_mem (GapL.mul_mem (GapL.intCast_mem 2) hind) GapL.one_mem, by decide, by decide⟩,
    hT, hcoCeq, hPL, hcompl, union_mem_CeqL hT hF, inter_mem_CeqL hT hF,
    mem_PL_iff_exists_SharpL.mp hPL⟩

end CslibFrontierTests.Computability.Complexity.Classes.LogSpace.GapL
