/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.OnePartitionBound

/-!
# Tests for `CslibFrontier.Computability.Communication.OnePartitionBound`

Concrete instances exercising `blockDiagId`, `zeroPad`, exact `χ₁` evaluation, and the sharp `+1`
separation between unpadded `2 × 2` identity (`CC ≤ 2`, `χ₁ = 2`) and its zero-padded extension
(`χ₁ = 2`, hence `CC > 2` via `ecomplexityFun_le_succ_imp_partitionCoverNumberFun_le_sub_one`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.OnePartitionBound

open Cslib Cslib.Communication Cslib.Communication.Nondeterministic

/-- The `2 × 2` block-diagonal identity over `Empty` has exact 1-partition number `χ₁ = 2`, and
zero-padding it preserves `χ₁ = 2`. -/
example :
    let id2 : (Empty ⊕ Fin 2) → (Empty ⊕ Fin 2) → Bool :=
      blockDiagId (fun x _ => Empty.elim x) 2
    partitionCoverNumberFun true id2 Set.univ Set.univ = 2 ∧
    partitionCoverNumberFun true (zeroPad id2 Unit Unit) Set.univ Set.univ = 2 := by
  intro id2
  have h0 : partitionCoverNumberFun true (fun (x : Empty) (_ : Empty) => Empty.elim x)
      Set.univ Set.univ = 0 := by
    refine le_antisymm ?_ zero_le
    have hcov : IsPartitionCover true
        (fun (x : Empty) (_ : Empty) (b : Bool) => Empty.elim x = b)
        Set.univ Set.univ (Fin.elim0 : Fin 0 → Set Empty × Set Empty) :=
      ⟨fun w => w.elim0, fun x => Empty.elim x⟩
    exact hcov.partitionCoverNumber_le
  have hid2 : partitionCoverNumberFun true id2 Set.univ Set.univ = 2 := by
    rw [partitionCoverNumberFun_blockDiagId, h0, zero_add]
    rfl
  exact ⟨hid2, (partitionCoverNumberFun_zeroPad id2 Unit Unit).trans hid2⟩

/-- Sharp `+1` separation witness: the unpadded `2 × 2` identity admits a depth-2 deterministic
protocol (`CC(id2) ≤ 2`), whereas zero-padding adds an all-zero row and column and forces
`¬ (CC(zeroPad id2) ≤ 2)` via `ecomplexityFun_le_succ_imp_partitionCoverNumberFun_le_sub_one`. -/
example :
    let id2 : (Empty ⊕ Fin 2) → (Empty ⊕ Fin 2) → Bool :=
      blockDiagId (fun x _ => Empty.elim x) 2
    Protocol.ecomplexityFun id2 ≤ 2 ∧
    ¬ Protocol.ecomplexityFun (zeroPad id2 Unit Unit) ≤ 2 := by
  intro id2
  have hp_le : Protocol.ecomplexityFun id2 ≤ 2 := by
    let p : Protocol (Empty ⊕ Fin 2) (Empty ⊕ Fin 2) Bool :=
      .alice (fun x => match x with | .inl e => Empty.elim e | .inr i => decide (i = 1))
        (.bob (fun y => match y with | .inl e => Empty.elim e | .inr j => decide (j = 0))
          (.output false) (.output true))
        (.bob (fun y => match y with | .inl e => Empty.elim e | .inr j => decide (j = 1))
          (.output false) (.output true))
    have hrun : p.run = id2 := by
      funext x y
      rcases x with e | i
      · exact Empty.elim e
      rcases y with e | j
      · exact Empty.elim e
      fin_cases i <;> fin_cases j <;> rfl
    have hdepth : p.depth ≤ 2 := by simp [p]
    exact Protocol.ecomplexityFun_le_iff.mpr ⟨p, hrun, hdepth⟩
  have hpad_gt : ¬ Protocol.ecomplexityFun (zeroPad id2 Unit Unit) ≤ 2 := by
    intro hle
    have hbound := ecomplexityFun_le_succ_imp_partitionCoverNumberFun_le_sub_one
      (f := zeroPad id2 Unit Unit) (x₀ := Sum.inr ()) (y₀ := Sum.inr ()) (ℓ := 1)
      (fun _ => rfl) (fun x => by cases x <;> rfl) hle
    have h0 : partitionCoverNumberFun true (fun (x : Empty) (_ : Empty) => Empty.elim x)
        Set.univ Set.univ = 0 := by
      refine le_antisymm ?_ zero_le
      have hcov : IsPartitionCover true
          (fun (x : Empty) (_ : Empty) (b : Bool) => Empty.elim x = b)
          Set.univ Set.univ (Fin.elim0 : Fin 0 → Set Empty × Set Empty) :=
        ⟨fun w => w.elim0, fun x => Empty.elim x⟩
      exact hcov.partitionCoverNumber_le
    have hchi : partitionCoverNumberFun true (zeroPad id2 Unit Unit) Set.univ Set.univ = 2 := by
      rw [partitionCoverNumberFun_zeroPad, partitionCoverNumberFun_blockDiagId, h0, zero_add]
      rfl
    rw [hchi] at hbound
    exact absurd hbound (by decide)
  exact ⟨hp_le, hpad_gt⟩

end CslibFrontierTests.Computability.Communication.OnePartitionBound
