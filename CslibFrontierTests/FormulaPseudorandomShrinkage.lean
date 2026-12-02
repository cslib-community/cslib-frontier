module

import CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage.Averaging

namespace Cslib.Circuits.Boolean.Tests

open BitString Finset
open scoped BigOperators

-- A formula using the distinguished input can be split into bounded blocks.
example (F : Formula signature 3) :
    ∃ T : BlockTree 3, T.IsValid 2 ∧ (∀ x, T.eval x = F.eval interpretation x) ∧
      T.origLeaves = F.leafSize ∧ 2 * T.numBlocks ≤ 4 * F.leafSize + 2 :=
  BlockTree.exists_blockTree_decomp (by decide) F

-- The single-leaf formula on the distinguished input survives every ordinary restriction.
example (ρ : PartialAssignment (Fin 2)) (x : BitString 3) :
    (Formula.input (Fin.last 2) : Formula signature 3).eval interpretation ((snocNone ρ).fill x) =
      x (Fin.last 2) :=
  PartialAssignment.fill_of_eq_none (snocNone_last ρ) x

-- A 2-wise independent restriction with `P = 1` gives the shrinkage bound on any Boolean function.
example {ι Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {h : ι → Fin 2 → Y} {d : ℕ} (hh : Probability.IsKWiseIndependentHash d h) (hd : 2 ≤ d)
    (decode : Y → Option Bool) {q : ℚ≥0}
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = 1)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (f : BooleanFunction 2) :
    (𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0)) ≤
      19 * formulaSize f + 4 := by
  simpa using expect_formulaSize_comp_hashFill_le hh hd decode (P := 1) (q := q) le_rfl
    (by decide) (by exact_mod_cast (by omega : 1 ≤ d)) (by simpa using hp) hq f

end Cslib.Circuits.Boolean.Tests
