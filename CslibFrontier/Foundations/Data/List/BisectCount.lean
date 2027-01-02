/-
Copyright (c) 2027 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.Bisect
public import Cslib.Algorithms.Lean.Query.FreeM
import CslibFrontier.Foundations.Data.Nat.HalvingRecurrence

/-!
# The number of queries of a bisection

Bisecting a list of `n` elements runs its test at most `⌈log₂ (n + 1)⌉` times. Here the test is a
program of `Cslib.FreeM F` that makes at most one query, and the statement counts the queries of
`Cslib.bisectM`. It holds on every list and under every oracle: the number of probes depends on
the length of the list only, not on the answers.

## Main results

* `Cslib.countQueries_bisectM_le`: bisection makes at most `⌈log₂ (n + 1)⌉` queries on `n`
  elements when each test makes at most one.
-/

public section

namespace Cslib

variable {F : Type → Type} {γ : Type} (oracle : {ι : Type} → F ι → ι)

/-- Bisection makes at most `⌈log₂ (n + 1)⌉` queries on `n` elements when each test makes at most
one, on every list and under every oracle. -/
theorem countQueries_bisectM_le (p : γ → FreeM F Bool)
    (hp : ∀ e, (p e).countQueries oracle ≤ 1) (l : List γ) :
    (bisectM p l).countQueries oracle ≤ Nat.clog 2 (l.length + 1) := by
  induction l using (_root_.measure List.length).wf.induction with
  | h l ih =>
    rcases l with _ | ⟨e, l⟩
    · simp
    · have hsub : ∀ l' : List γ, l'.length ≤ (l.length + 1) / 2 →
          (bisectM p l').countQueries oracle + 1 ≤ Nat.clog 2 (l.length + 1 + 1) :=
        fun l' hl' =>
          (Nat.add_le_add_right (ih l' (show l'.length < (e :: l).length by simp; omega)) 1).trans
            (Nat.clog_two_lt_clog_two_of_le_half (by omega) (by omega))
      have ht := hsub ((e :: l).take ((l.length + 1) / 2)) (by simp)
      have hd := hsub (l.drop ((l.length + 1) / 2)) (by simp; omega)
      have hm := hp ((e :: l)[(l.length + 1) / 2]'(by simp only [List.length_cons]; omega))
      rw [bisectM_cons]
      by_cases h : (p ((e :: l)[(l.length + 1) / 2]'(by
          simp only [List.length_cons]; omega))).eval oracle = true <;>
        simp [h] <;> omega

end Cslib
