/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.UniqueEOPL
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for `UEOPL` (*Unique End of Potential Line*)

Kernel-checked strict-`module` tests (without `import all`, `sorry`, `axiom`, or `native_decide`)
exercising `CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.UniqueEOPL`:

1. **Single clean potential line on `{0, 1} ^ 2` (`00 → 01 → 10`, isolated `11`):**
   `PromisedPotentialLine` holds, `false :: [true, false]` is a `(U1)` solution, while the origin
   `00`, interior vertex `01`, isolated vertex `11`, and active pairs fail all four solution types.
2. **All three violation types `(UV1)`, `(UV2)`, `(UV3)`:**
   * `(UV1)` non-increasing potential edge (`V (01) = 3 ≥ V (10) = 3`);
   * `(UV2)` start of a second line (`10 → 11` alongside `00 → 01`);
   * `(UV3)` both potential collision (`V x = V y`) and potential-interval intrusion
     (`V x < V y < V (S x)`), together with negative checks for reversed order and fixed points.
3. **Failed source-promise fallback and `n = 0` boundary:**
   * fixpoint at `0 ^ 2` (`S = id, P = id`), nonzero source potential (`V (00) = 4`), and `n = 0`
     each fail `PromisedPotentialLine` and accept the fallback witness `false :: 0 ^ n` under
     `uniqueEOPLViolationRel` (while rejecting it under `uniqueEOPLPromisedRel`).
4. **Explicit Boolean-circuit `UniqueEOPLInstance` witness:**
   1-bit De Morgan circuits for `P (b) = 0`, `S (b) = 1`, `V (b) = b` satisfy
   `PromisedPotentialLine`, `UniqueEOPL_iff_promised`, `UniqueEOPL I [false, true]`,
   `¬UniqueEOPL I [false, false]`, and `evalUniqueEOPLPotential_lt_two_pow`.
5. **Uniform single-line client (`mem_UEOPL_of_singleLine`) and class hierarchy:**
   a uniform polynomial-time family on `Unit` enters `UEOPL`, hence `EOPL`, `SOPL`, `PLS`,
   `PPAD`, `PLS ∩ PPAD`, and `TFNP`, and reduces to canonical circuit `UniqueEOPL`.
-/

public section

namespace CslibFrontierTests.TFNPUniqueEOPL

open Cslib.BitString Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Clean single potential line (`00 → 01 → 10`, isolated `11`) -/

private def n2 : Unit → ℕ := fun _ => 2

private def SLine (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, false] then [false, true]
  else if p.2 = [false, true] then [true, false]
  else p.2

private def PLine (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, true] then [false, false]
  else if p.2 = [true, false] then [false, true]
  else p.2

private def VLine (p : Unit × List Bool) : ℕ :=
  if p.2 = [false, false] then 0
  else if p.2 = [false, true] then 1
  else if p.2 = [true, false] then 2
  else 0

/-- The clean single-line instance satisfies `PromisedPotentialLine` and accepts the unique `(U1)`
endpoint `false :: [true, false]`. -/
example :
    PromisedPotentialLine n2 PLine SLine VLine () ∧
    IsUniqueEOPLSolU1 PLine SLine () [true, false] ∧
    uniqueEOPLPromisedRel n2 PLine SLine VLine () [false, true, false] ∧
    uniqueEOPLViolationRel n2 PLine SLine VLine () [false, true, false] := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact .inl ⟨[true, false], rfl, rfl, .inl (by decide)⟩
  · exact .inr (.inl ⟨[true, false], rfl, rfl, .inl (by decide)⟩)

/-- Origin `00`, interior vertex `01`, isolated vertex `11`, and the active pair `(00, 01)` are not
solutions of the clean single line. -/
example :
    ¬uniqueEOPLViolationRel n2 PLine SLine VLine () [false, false, false] ∧
    ¬uniqueEOPLViolationRel n2 PLine SLine VLine () [false, false, true] ∧
    ¬uniqueEOPLViolationRel n2 PLine SLine VLine () [false, true, true] ∧
    ¬IsUniqueEOPLSolUV3 SLine VLine () [false, false] [false, true] := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rintro (⟨-, hnp⟩ | ⟨x, hx, -, hsol⟩ | ⟨x, y, hxy, -⟩)
    · exact hnp (by decide)
    · injection hx with _ hxeq
      subst hxeq
      revert hsol
      decide
    · cases hxy
  · rintro (⟨h0, -⟩ | ⟨x, hx, -, hsol⟩ | ⟨x, y, hxy, -⟩)
    · cases h0
    · injection hx with _ hxeq
      subst hxeq
      revert hsol
      decide
    · cases hxy
  · rintro (⟨h0, -⟩ | ⟨x, hx, -, hsol⟩ | ⟨x, y, hxy, -⟩)
    · cases h0
    · injection hx with _ hxeq
      subst hxeq
      revert hsol
      decide
    · cases hxy

/-! ### 2. All three violation types: `(UV1)`, `(UV2)`, and `(UV3)` -/

private def VFlat (p : Unit × List Bool) : ℕ :=
  if p.2 = [false, false] then 0 else 3

/-- `(UV1)` witness: active edge `01 → 10` has equal potential `V (01) = V (10) = 3`. -/
example :
    IsUniqueEOPLSolUV1 PLine SLine VFlat () [false, true] ∧
    uniqueEOPLPromisedRel n2 PLine SLine VFlat () [false, false, true] :=
  ⟨by decide, .inl ⟨[false, true], rfl, rfl, .inr (.inl (by decide))⟩⟩

private def STwo (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, false] then [false, true]
  else if p.2 = [true, false] then [true, true]
  else p.2

private def PTwo (p : Unit × List Bool) : List Bool :=
  if p.2 = [false, true] then [false, false]
  else if p.2 = [true, true] then [true, false]
  else p.2

private def VTwoDisjoint (p : Unit × List Bool) : ℕ :=
  if p.2 = [false, false] then 0
  else if p.2 = [false, true] then 1
  else if p.2 = [true, false] then 2
  else 3

/-- `(UV2)` witness: `10` starts a second line (`S (P 10) ≠ 10 ≠ 00`), whereas `00` does not. -/
example :
    IsUniqueEOPLSolUV2 n2 PTwo STwo () [true, false] ∧
    ¬IsUniqueEOPLSolUV2 n2 PTwo STwo () [false, false] ∧
    uniqueEOPLPromisedRel n2 PTwo STwo VTwoDisjoint () [false, true, false] :=
  ⟨by decide, by decide, .inl ⟨[true, false], rfl, rfl, .inr (.inr (by decide))⟩⟩

private def VTwoCollide (p : Unit × List Bool) : ℕ :=
  if p.2 = [false, false] then 0
  else if p.2 = [false, true] then 2
  else if p.2 = [true, false] then 0
  else 2

private def VTwoIntrude (p : Unit × List Bool) : ℕ :=
  if p.2 = [false, false] then 0
  else if p.2 = [false, true] then 5
  else if p.2 = [true, false] then 2
  else 7

/-- `(UV3)` witnesses: both potential collision (`V 00 = V 10 = 0`) and potential-interval intrusion
(`V 00 = 0 < V 10 = 2 < V (S 00) = 5`), with negative boundary checks for reversed pairs and fixed
points. -/
example :
    IsUniqueEOPLSolUV3 STwo VTwoCollide () [false, false] [true, false] ∧
    uniqueEOPLPromisedRel n2 PTwo STwo VTwoCollide () [true, false, false, true, false] ∧
    IsUniqueEOPLSolUV3 STwo VTwoIntrude () [false, false] [true, false] ∧
    uniqueEOPLPromisedRel n2 PTwo STwo VTwoIntrude () [true, false, false, true, false] ∧
    ¬IsUniqueEOPLSolUV3 STwo VTwoIntrude () [true, false] [false, false] ∧
    ¬IsUniqueEOPLSolUV3 STwo VTwoIntrude () [false, false] [true, true] :=
  ⟨by decide,
   .inr ⟨[false, false], [true, false], rfl, rfl, rfl, by decide⟩,
   by decide,
   .inr ⟨[false, false], [true, false], rfl, rfl, rfl, by decide⟩,
   by decide,
   by decide⟩

/-! ### 3. Failed source-promise fallback and zero-width (`n = 0`) boundary -/

private def SId (p : Unit × List Bool) : List Bool := p.2

private def VShift (p : Unit × List Bool) : ℕ :=
  VLine p + 4

/-- When `PromisedPotentialLine` fails (fixpoint at `0 ^ 2`, nonzero `V (00) = 4`, or `n = 0`),
`uniqueEOPLViolationRel` accepts the fallback witness `false :: 0 ^ n`, while
`uniqueEOPLPromisedRel` rejects `false :: 0 ^ 2` on the identity graph. -/
example :
    ¬uniqueEOPLPromisedRel n2 SId SId VLine () [false, false, false] ∧
    uniqueEOPLViolationRel n2 SId SId VLine () [false, false, false] ∧
    uniqueEOPLViolationRel n2 PLine SLine VShift () [false, false, false] ∧
    uniqueEOPLViolationRel (fun _ : Unit => 0) SId SId (fun _ => 0) () [false] := by
  refine ⟨?_, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩⟩
  rintro (⟨x, hx, -, hsol⟩ | ⟨x, y, hxy, -⟩)
  · injection hx with _ hxeq
    subst hxeq
    revert hsol
    decide
  · cases hxy

/-! ### 4. Explicit Boolean-circuit `UniqueEOPLInstance` witness -/

/-- Concrete 1-bit `UniqueEOPLInstance` (`P (b) = 0`, `S (b) = 1`, `V (b) = b`). -/
@[expose] def oneBitInstance : UniqueEOPLInstance where
  width := 1
  potWidth := 1
  predCircuit := ([(.not, [0]), (.and, [0, 1])], [2])
  succCircuit := ([(.not, [0]), (.or, [0, 1])], [2])
  potCircuit := ([], [0])

/-- Concrete 1-bit Boolean-circuit instance: `P (b) = 0`, `S (b) = 1`, `V (b) = b` satisfies
`PromisedPotentialLine`, respects `evalUniqueEOPLPotential_lt_two_pow`, accepts `[false, true]`,
and rejects `[false, false]`. -/
theorem oneBitInstance_witness :
    PromisedPotentialLine UniqueEOPLInstance.width
      (fun p => evalCircuitCode p.1.width p.1.predCircuit p.2)
      (fun p => evalCircuitCode p.1.width p.1.succCircuit p.2)
      (fun p => evalUniqueEOPLPotential p.1 p.2) oneBitInstance ∧
    evalUniqueEOPLPotential oneBitInstance [true] < 2 ^ oneBitInstance.potWidth ∧
    UniqueEOPL oneBitInstance [false, true] ∧
    ¬UniqueEOPL oneBitInstance [false, false] := by
  have hprom : PromisedPotentialLine UniqueEOPLInstance.width
      (fun p => evalCircuitCode p.1.width p.1.predCircuit p.2)
      (fun p => evalCircuitCode p.1.width p.1.succCircuit p.2)
      (fun p => evalUniqueEOPLPotential p.1 p.2) oneBitInstance := by
    decide
  refine ⟨hprom, evalUniqueEOPLPotential_lt_two_pow oneBitInstance [true], ?_, ?_⟩
  · exact (UniqueEOPL_iff_promised hprom).mpr (.inl ⟨[true], rfl, rfl, .inl (by decide)⟩)
  · intro h
    rcases (UniqueEOPL_iff_promised hprom).mp h with ⟨x, hx, -, hsol⟩ | ⟨x, y, hxy, -⟩
    · injection hx with _ hxeq
      subst hxeq
      revert hsol
      decide
    · cases hxy

/-! ### 5. Uniform single-line client and `UEOPL` class inclusions -/

private def singleStepRel (_ : Unit) (w : List Bool) : Prop := w = [true]

private def singlePred (_ : Unit × List Bool) : List Bool := [false]

private def singleSucc (_ : Unit × List Bool) : List Bool := [true]

private def singlePot (p : Unit × List Bool) : ℕ := if p.2.headD false then 1 else 0

private theorem singleStepRel_mem_FNP : singleStepRel ∈ FNP encUnit := by
  refine mem_FNP.mpr ⟨⟨1, fun _ w hw => ?_⟩, fun p => decide (p.2 = [true]), ?_,
    fun _ w => by simp only [singleStepRel, decide_eq_true_eq]⟩
  · subst hw
    simp only [List.length_singleton, Polynomial.eval_one, le_refl]
  · polytime

/-- A uniform single-line family enters `UEOPL` via `mem_UEOPL_of_singleLine`, hence lies in
`EOPL`, `SOPL`, `PLS ∩ PPAD`, and `TFNP`, admits a promised presentation, and reduces to canonical
Boolean-circuit `UniqueEOPL`. -/
example :
    singleStepRel ∈ UEOPL encUnit ∧
    singleStepRel ∈ EOPL encUnit ∧
    singleStepRel ∈ SOPL encUnit ∧
    singleStepRel ∈ PLS encUnit ∩ PPAD encUnit ∧
    singleStepRel ∈ TFNP encUnit ∧
    SearchReducible encUnit encUniqueEOPL singleStepRel UniqueEOPL := by
  have hmem : singleStepRel ∈ UEOPL encUnit :=
    mem_UEOPL_of_singleLine
      (n := fun _ : Unit => 1) (P := singlePred) (S := singleSucc) (V := singlePot)
      (g := fun p => p.2)
      singleStepRel_mem_FNP
      (by polytime)
      (by polytime [singlePred])
      (by polytime [singleSucc])
      (by polytime [singlePot])
      (by polytime)
      (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun _ => rfl)
      (fun _ => rfl)
      (fun _ x hx hne => by
        rcases x with _ | ⟨b, _ | _⟩
        · cases hx
        · cases b
          · rfl
          · exact absurd rfl hne
        · cases hx)
      (fun _ x hx hne => by
        rcases x with _ | ⟨b, _ | _⟩
        · cases hx
        · cases b
          · exact absurd rfl hne
          · rfl
        · cases hx)
      (fun _ x y hx hy hxS hyS _ => by
        rcases x with _ | ⟨bx, _ | _⟩
        · cases hx
        · rcases y with _ | ⟨by_, _ | _⟩
          · cases hy
          · cases bx <;> cases by_
            · rfl
            · exact absurd rfl hyS
            · exact absurd rfl hxS
            · rfl
          · cases hy
        · cases hx)
      (fun _ x hx h => by
        rcases x with _ | ⟨b, _ | _⟩
        · cases hx
        · cases b
          · rcases h with hU1 | ⟨-, hS⟩
            · exact absurd rfl hU1
            · cases hS
          · rfl
        · cases hx)
  exact ⟨hmem, UEOPL_subset_EOPL hmem, UEOPL_subset_SOPL hmem,
    UEOPL_subset_PLS_inter_PPAD hmem, UEOPL_subset_TFNP hmem,
    (mem_UEOPL_iff_searchReducible_UniqueEOPL.mp hmem).2⟩

end CslibFrontierTests.TFNPUniqueEOPL
