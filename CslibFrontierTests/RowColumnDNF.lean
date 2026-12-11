/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

-- upstream: local-only (tests)
import CslibFrontier.Computability.Circuit.Boolean.RowColumnDNF

open Cslib.Circuits.Boolean

-- The empty square belongs to the extremal layer.
example : rowColumnExtremal (fun p : Fin 0 × Fin 0 => p.1.elim0) = true := by decide

-- These two zero entries meet both rows but miss the second column.
example : rowColumnExtremal (fun p : Fin 2 × Fin 2 => decide (p.2 = 1)) = false := by decide

-- These two zero entries meet both columns but miss the second row.
example : rowColumnExtremal (fun p : Fin 2 × Fin 2 => decide (p.1 = 1)) = false := by decide

-- An all-zero 2 × 2 matrix covers all rows and columns but does not have extremal weight.
example : rowColumnExtremal (fun _ : Fin 2 × Fin 2 => false) = false := by decide

-- A nonempty (n = 2) positive extremal example (identity permutation).
example : rowColumnExtremal (fun p : Fin 2 × Fin 2 => decide (p.1 ≠ p.2)) = true := by decide

-- A nonempty (n = 2) positive extremal example (swap permutation).
example : rowColumnExtremal (fun p : Fin 2 × Fin 2 => decide (p.1.val + p.2.val ≠ 1)) = true := by
  decide
