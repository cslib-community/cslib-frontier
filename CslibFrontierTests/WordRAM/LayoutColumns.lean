/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (tests of the layout tactics)

import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Tests for `layout_arithmetic`, `layout_column` and `layout_forms`

The examples run in a `module` client with an ordinary import, so they also check that `Columns`
and `Bank` unfold where callers need them.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LayoutColumns

open Cslib.WordRAM.LayoutExpression

variable {α : Type*} {A : Subsemiring (α → ℕ)}

-- Sums, products, literals and vector assembly over an arbitrary subsemiring.
example (f g : α → ℕ) (hf : Word A f) (hg : Word A g) :
    Columns A (fun x => Fin.snoc ![f x * g x + 3, g x] 7) := by
  layout_arithmetic

-- A dimension and its span come from the hypothesis, a literal dimension from `Dimension.literal`.
example (r : α → ℕ) (hr : Dimension A r) :
    Columns A (fun x => ![2 ^ r x, r x + 5]) := by
  layout_arithmetic

example (r : α → ℕ) (hr : Dimension A r) : Dimension A (r + fun _ => 4) := by
  layout_arithmetic

-- `layout_column` handles an index that is not a higher-order pattern.
example (f g : α → ℕ) (hf : Word A f) (hg : Word A g) (i : Fin 4) (h : i.val - 1 < 3) :
    Word A (fun x => ![f x * g x, g x, 7] ⟨i.val - 1, h⟩) := by
  layout_column
  layout_arithmetic

-- The register goals that `intro` produces on `Columns` have the shape `layout_column` expects.
example (f : α → ℕ) (hf : Word A f) :
    Columns A (fun x (i : Fin 3) => ![f x, f x + 1, 9] i) := by
  intro i
  layout_column
  layout_arithmetic

/-- error: expected a goal Word A (fun x => bank x i) -/
#guard_msgs in
example (f : α → ℕ) (hf : Word A f) : Columns A (fun x (_ : Fin 1) => f x) := by
  layout_column

/-- error: register index depends on the input -/
#guard_msgs in
example (f : α → Fin 2 → ℕ) (k : α → Fin 2) : Word A (fun x => f x (k x)) := by
  layout_column

-- Native expressions: `layout_forms` closes `Scalar` and `Bank` goals.
example {n : ℕ} (env : α → Fin n → ℕ) (f : α → ℕ) (hf : Scalar env f) :
    Bank env (fun x => Fin.snoc ![f x * 2 ^ f x, 5] (f x + 1)) := by
  layout_forms

-- A `Columns` proof at `scalars env` is a `Bank` proof, and the `Bank` lemmas apply by name.
example {n : ℕ} (env : α → Fin n → ℕ) (f : α → Fin 2 → ℕ) (hf : Columns (scalars env) f) :
    Bank env f := hf

example {n : ℕ} (env : α → Fin n → ℕ) (f : α → Fin 2 → ℕ) (g : α → ℕ) (hf : Bank env f)
    (hg : Scalar env g) : Bank env (fun x => Fin.append (Function.update (f x) 0 (g x)) ![3]) :=
  Bank.append (Bank.update 0 hf hg) (Bank.constant _)

end CslibFrontierTests.LayoutColumns
