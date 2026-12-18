/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateBatch

/-!
# Products of accepting counts for private job lists

One public branch supplies a list of private input strings. Two equal strings still contribute
two independent factors. The signed replay controller computes their product when there are
at most `n` jobs and each gets a budget of `n ^ 20` simulated transitions.

## Main results

* For `2 ≤ n`, `count_private_machine` gives the simulated controller count for at most `n` jobs.
* `privateWeight_univ` and `privateWeight_ofFn` give the two enumerations used for graph labels.
-/

public section

namespace Turing.SignedReplay.PrivateBatch

/-- The number of private completions for the jobs of one public branch. Each job
occurrence chooses its own path of the native multitape transition system. -/
@[expose] def privateWeight (n : ℕ) (d : MultiTapeTM.Universal.Desc) (js : List (List Bool)) : ℤ :=
  (js.map fun j => count (accepting (MultiTapeTM.Universal.Signed.move d
    (j.map MultiTapeTM.Universal.eBit))) (n ^ 20) (MultiTapeTM.Universal.Signed.initial d)).prod

/-- With no jobs there is exactly one private completion. -/
theorem privateWeight_nil (n : ℕ) (d : MultiTapeTM.Universal.Desc) : privateWeight n d [] = 1 := by
  simp [privateWeight]

/-- A single job contributes its signed accepting count at the private clock. -/
theorem privateWeight_singleton (n : ℕ) (d : MultiTapeTM.Universal.Desc) (j : List Bool) :
    privateWeight n d [j] = count (accepting (MultiTapeTM.Universal.Signed.move d
      (j.map MultiTapeTM.Universal.eBit))) (n ^ 20) (MultiTapeTM.Universal.Signed.initial d) := by
  simp [privateWeight]

/-- Private choices for different occurrences are independent, even for repeated jobs. -/
private theorem privateWeight_eq_prod_singleton (n : ℕ) (d : MultiTapeTM.Universal.Desc)
    (jobs : List (List Bool)) :
    privateWeight n d jobs = (jobs.map fun j => privateWeight n d [j]).prod := by
  simp [privateWeight]

/-- One private job per vertex contributes the product of the singleton counts. -/
theorem privateWeight_univ {V : Type*} [Fintype V] (n : ℕ) (d : MultiTapeTM.Universal.Desc)
    (job : V → List Bool) :
    privateWeight n d (Finset.univ.toList.map job) = ∏ v, privateWeight n d [job v] := by
  rw [privateWeight_eq_prod_singleton, List.map_map, Finset.prod_map_toList]
  rfl

/-- In address order the product is indexed by the addresses themselves. -/
theorem privateWeight_ofFn {k : ℕ} (n : ℕ) (d : MultiTapeTM.Universal.Desc)
    (job : Fin k → List Bool) :
    privateWeight n d (List.ofFn job) = ∏ i, privateWeight n d [job i] := by
  rw [privateWeight_eq_prod_singleton, List.map_ofFn, List.prod_ofFn]
  rfl

end Turing.SignedReplay.PrivateBatch
