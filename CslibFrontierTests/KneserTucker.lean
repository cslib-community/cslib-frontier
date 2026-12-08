/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.KneserTucker

set_option linter.privateModule false

/-! ### Concrete Kneser graph chromatic number witnesses -/

-- Petersen graph `KG(5, 2)` has exact chromatic number `3`.
example : (SimpleGraph.kneserGraph 5 2).chromaticNumber = 3 := by
  simpa using SimpleGraph.kneserGraph_chromaticNumber (n := 5) (k := 2) (by omega) (by omega)

example : (SimpleGraph.kneserGraph 5 2).Colorable 3 :=
  SimpleGraph.kneserGraph_colorable (n := 5) (k := 2) (by omega) (by omega)

example : ¬ (SimpleGraph.kneserGraph 5 2).Colorable 2 :=
  SimpleGraph.not_kneserGraph_colorable (n := 5) (k := 2) (by omega) (by omega)

-- Concrete edge in Petersen graph `KG(5, 2)`: `{0, 1}` is adjacent to `{2, 3}`.
example :
    (SimpleGraph.kneserGraph 5 2).Adj
      ⟨{(0 : Fin 5), 1}, by decide⟩ ⟨{(2 : Fin 5), 3}, by decide⟩ := by
  rw [SimpleGraph.kneserGraph_adj]
  decide

-- `KG(4, 2)` (`3 K₂`) has exact chromatic number `2`.
example : (SimpleGraph.kneserGraph 4 2).chromaticNumber = 2 := by
  simpa using SimpleGraph.kneserGraph_chromaticNumber (n := 4) (k := 2) (by omega) (by omega)

-- `KG(6, 2)` has exact chromatic number `4`.
example : (SimpleGraph.kneserGraph 6 2).chromaticNumber = 4 := by
  simpa using SimpleGraph.kneserGraph_chromaticNumber (n := 6) (k := 2) (by omega) (by omega)

-- `KG(2, 1) = K₂` and `KG(3, 1) = K₃`.
example : (SimpleGraph.kneserGraph 2 1).chromaticNumber = 2 := by
  simpa using SimpleGraph.kneserGraph_chromaticNumber (n := 2) (k := 1) (by omega) (by omega)

example : (SimpleGraph.kneserGraph 3 1).chromaticNumber = 3 := by
  simpa using SimpleGraph.kneserGraph_chromaticNumber (n := 3) (k := 1) (by omega) (by omega)

-- `k = 0` boundary irreflexivity witness: `∅` is not adjacent to itself in `KG(3, 0)`.
example : ¬ (SimpleGraph.kneserGraph 3 0).Adj ⟨∅, rfl⟩ ⟨∅, rfl⟩ := by
  rw [SimpleGraph.kneserGraph_adj]
  simp

/-! ### Concrete Octahedral Tucker and Ky Fan parity witnesses -/

-- Concrete `n = 2, s = 1` octahedral Tucker witness: first-nonzero sign labeling in `{±1}`.
example :
    let lam : (Fin 2 → Option Bool) → ℤ := fun x =>
      match x 0 with
      | some true => 1
      | some false => -1
      | none =>
        match x 1 with
        | some true => 1
        | some false => -1
        | none => 0
    ∃ x y : Fin 2 → Option Bool,
      x ≠ (fun _ => none) ∧ y ≠ (fun _ => none) ∧
      (∀ i, x i ≠ none → x i = y i) ∧
      lam x + lam y = 0 := by
  intro lam
  refine Cslib.Combinatorics.octahedral_tucker (n := 2) (s := 1) (by omega) lam ?_ ?_
  · intro x hx
    cases h0 : x 0 with
    | none =>
      cases h1 : x 1 with
      | none =>
        exfalso; apply hx; funext i; fin_cases i <;> assumption
      | some b => cases b <;> simp [lam, h0, h1]
    | some b => cases b <;> simp [lam, h0]
  · intro x hx
    cases h0 : x 0 with
    | none =>
      cases h1 : x 1 with
      | none =>
        exfalso; apply hx; funext i; fin_cases i <;> assumption
      | some b => cases b <;> simp [lam, h0, h1]
    | some b => cases b <;> simp [lam, h0]

-- Concrete `n = 2` Ky Fan parity witness: coordinate-index labeling has odd `(+)`-alt flags.
open scoped Classical in
example :
    let lam : (Fin 2 → Option Bool) → ℤ := fun x =>
      match x 0 with
      | some true => 1
      | some false => -1
      | none =>
        match x 1 with
        | some true => 2
        | some false => -2
        | none => 0
    (Finset.univ.filter fun fs : Equiv.Perm (Fin 2) × (Fin 2 → Bool) =>
      Cslib.Combinatorics.IsAltSeq true
        (fun r : Fin 2 => lam (Cslib.Combinatorics.flagVec fs.1 fs.2 r))).card % 2 = 1 := by
  intro lam
  refine Cslib.Combinatorics.kyFan_odd_alternating_flags (n := 2) lam ?_ ?_
  · intro x hx
    cases h0 : x 0 with
    | none =>
      cases h1 : x 1 with
      | none =>
        exfalso; apply hx; funext i; fin_cases i <;> assumption
      | some b => cases b <;> simp [lam, h0, h1]
    | some b => cases b <;> simp [lam, h0]
  · intro x y hx hy hle
    cases hx0 : x 0 with
    | none =>
      cases hx1 : x 1 with
      | none => exfalso; apply hx; funext i; fin_cases i <;> assumption
      | some bx =>
        have hy1 : y 1 = some bx := by
          have := hle 1 (by simp [hx1]); rw [hx1] at this; exact this.symm
        cases hy0 : y 0 with
        | none => cases bx <;> simp [lam, hx0, hx1, hy0, hy1]
        | some by0 => cases bx <;> cases by0 <;> simp [lam, hx0, hx1, hy0]
    | some bx =>
      have hy0 : y 0 = some bx := by
        have := hle 0 (by simp [hx0]); rw [hx0] at this; exact this.symm
      cases bx <;> simp [lam, hx0, hy0]
