/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Foundations.Geometry.CAT0.LampCertificate

/-! Checks for the real-valued quarter-size threshold in the lamp layout definition. -/

open Cslib.CAT0

-- A 2–3 split on five rows is balanced even though the sides differ in size.
example : IsBalanced fun i : Fin 5 => decide (i.val < 2) := by
  have hfalse : ((Finset.univ : Finset (Fin 5)).filter fun i => decide (i.val < 2) = false).card =
      3 := by decide
  have htrue : ((Finset.univ : Finset (Fin 5)).filter fun i => decide (i.val < 2) = true).card =
      2 := by decide
  intro v
  cases v <;> simp only [hfalse, htrue] <;> norm_num

-- A 1–4 split fails because the real threshold is 5 / 4.
example : ¬IsBalanced (fun i : Fin 5 => decide (i.val < 1)) := by
  intro h
  have hcount : ((Finset.univ : Finset (Fin 5)).filter fun i => decide (i.val < 1) = true).card =
      1 := by decide
  specialize h true
  rw [hcount] at h
  norm_num at h
