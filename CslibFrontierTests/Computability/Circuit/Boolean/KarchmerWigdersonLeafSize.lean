/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize

/-!
# Client checks for Karchmer–Wigderson protocol-leaf formula-size equivalence

Concrete boundary and non-vacuity checks for
`CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize`:
- Constant boundary (`constTrue1`): `formulaSize = 0` while `minLeafCount = 1`
  (`max_one_formulaSize_eq_minLeafCount`).
- Non-constant two-bit conjunction (`and2`): exact leaf counts of `kwProtocol`,
  `monotoneKWProtocol`, and `F.restrict`, protocol-to-formula leaf bounds, rectangle-partition
  lower bound (`le_formulaSize_of_forall_rectanglePartition`), and exact identity
  `formulaSize and2 = 2` (`formulaSize_eq_minLeafCount`).
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication

/-! ### 1. Constant boundary (`formulaSize = 0`, `minLeafCount = 1`) -/

/-- Constant `true` on `1` bit. -/
def constTrue1 : BooleanFunction 1 := fun _ => true

theorem formulaSize_constTrue1 : formulaSize constTrue1 = 0 :=
  Nat.eq_zero_of_le_zero <| formulaSize_le (F := Formula.const true) fun _ => rfl

theorem minLeafCount_constTrue1 :
    Protocol.minLeafCount DiffersAt {x | constTrue1 x = true} {y | constTrue1 y = false} = 1 := by
  have h := max_one_formulaSize_eq_minLeafCount constTrue1
  rw [formulaSize_constTrue1] at h
  simpa using h.symm

/-! ### 2. Non-constant `and2` and exact leaf-count identities -/

/-- Two-bit conjunction `x₀ ∧ x₁`. -/
def and2 : BooleanFunction 2 := fun x => x 0 && x 1

theorem surjective_and2 : Function.Surjective and2 := by
  intro b
  cases b
  · exact ⟨![false, false], rfl⟩
  · exact ⟨![true, true], rfl⟩

/-- Constant-free De Morgan formula for `and2`. -/
def and2Formula : Formula Boolean.signature 2 :=
  (Formula.input 0).and (Formula.input 1)

theorem and2Formula_noNullary : and2Formula.NoNullary :=
  ⟨Nat.zero_lt_two, fun | 0 => trivial | 1 => trivial⟩

theorem and2Formula_computes : and2Formula.Computes interpretation and2 :=
  fun _ => rfl

theorem and2Formula_kwProtocol_leafCount :
    (and2Formula.kwProtocol true).leafCount = 2 := by
  rw [Formula.leafCount_kwProtocol_eq_of_noNullary and2Formula_noNullary]
  rfl

/-- Constant-free monotone formula for `and2`. -/
def and2MonotoneFormula : Formula Monotone.signature 2 :=
  Monotone.and (Formula.input 0) (Formula.input 1)

theorem and2MonotoneFormula_noNullary : and2MonotoneFormula.NoNullary :=
  ⟨Nat.zero_lt_two, fun | 0 => trivial | 1 => trivial⟩

theorem and2MonotoneFormula_kwProtocol_leafCount :
    and2MonotoneFormula.monotoneKWProtocol.leafCount = 2 := by
  rw [Formula.leafCount_monotoneKWProtocol_eq_of_noNullary and2MonotoneFormula_noNullary]
  rfl

theorem and2_kwFormula_leafSize_le :
    ((and2Formula.kwProtocol true).kwFormula {x | and2 x = true} {y | and2 y = false}).leafSize ≤
        2 ∧
      ((and2Formula.kwProtocol true).monotoneKWFormula
        {x | and2 x = true} {y | and2 y = false}).leafSize ≤ 2 := by
  have hle : (and2Formula.kwProtocol true).leafCount ≤ 2 :=
    and2Formula_kwProtocol_leafCount.le
  exact ⟨(Protocol.leafSize_kwFormula_le _ _ _).trans hle,
    (Protocol.leafSize_monotoneKWFormula_le _ _ _).trans hle⟩

theorem and2Formula_restrict_leafCount :
    ((and2Formula.restrict ![some false, none]).kwProtocol true).leafCount = 1 ∧
      ((and2Formula.restrict ![some true, none]).kwProtocol true).leafCount = 1 := by
  constructor <;>
    rw [Formula.leafCount_kwProtocol_restrict_eq_max_one] <;>
    decide

/-- Two-piece rectangle lower bound and exact protocol-leaf formula size for `and2`. -/
theorem two_le_formulaSize_and2 : 2 ≤ formulaSize and2 := by
  refine le_formulaSize_of_forall_rectanglePartition surjective_and2 fun P hmono => ?_
  let x : BitString 2 := ![true, true]
  let y₀ : BitString 2 := ![false, true]
  let y₁ : BitString 2 := ![true, false]
  have hx : and2 x = true := rfl
  have hy₀ : and2 y₀ = false := rfl
  have hy₁ : and2 y₁ = false := rfl
  have hmem₀ := P.part_mem x y₀
  have hmem₁ := P.part_mem x y₁
  have hdiff₀ : DiffersAt x y₀ (P.output (P.part x y₀)) :=
    hmono (P.part x y₀) x hx hmem₀.1 y₀ hy₀ hmem₀.2
  have hdiff₁ : DiffersAt x y₁ (P.output (P.part x y₁)) :=
    hmono (P.part x y₁) x hx hmem₁.1 y₁ hy₁ hmem₁.2
  have hout₀ : P.output (P.part x y₀) = 0 := by
    match h : P.output (P.part x y₀) with
    | 0 => rfl
    | 1 => exact absurd (h ▸ hdiff₀) (by simp [DiffersAt, x, y₀])
  have hout₁ : P.output (P.part x y₁) = 1 := by
    match h : P.output (P.part x y₁) with
    | 0 => exact absurd (h ▸ hdiff₁) (by simp [DiffersAt, x, y₁])
    | 1 => rfl
  have hne : P.part x y₀ ≠ P.part x y₁ := fun heq => by
    have : (0 : Fin 2) = 1 := hout₀.symm.trans ((congrArg P.output heq).trans hout₁)
    exact Fin.zero_ne_one this
  have hinj : Function.Injective (fun b : Bool => if b then P.part x y₁ else P.part x y₀) := by
    intro a b hab
    cases a <;> cases b <;> simp_all [hne.symm]
  simpa using Fintype.card_le_of_injective _ hinj

theorem formulaSize_and2_eq_two :
    formulaSize and2 = 2 ∧
      Protocol.minLeafCount DiffersAt {x | and2 x = true} {y | and2 y = false} = 2 := by
  have hle : formulaSize and2 ≤ 2 := formulaSize_le and2Formula_computes
  have heq : formulaSize and2 = 2 := le_antisymm hle two_le_formulaSize_and2
  refine ⟨heq, ?_⟩
  simpa [heq] using (formulaSize_eq_minLeafCount surjective_and2).symm

theorem minLeafCount_and2_le_two_pow :
    Protocol.minLeafCount DiffersAt {x | and2 x = true} {y | and2 y = false} ≤
      2 ^ Protocol.ecomplexity DiffersAt {x | and2 x = true} {y | and2 y = false} :=
  Protocol.minLeafCount_le_two_pow_ecomplexity _ _ _

end CslibFrontierTests.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
