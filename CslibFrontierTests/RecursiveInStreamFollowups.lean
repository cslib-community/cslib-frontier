/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

module

public import CslibFrontier.Foundations.Computability.RecursiveInStreamFan

/-! Clients of the effective fan theorem, under module encapsulation. The identity map on Baire
space, computed by reading the right half of the join, is computable and total on Cantor space,
so the hypotheses of the effective fan theorem are satisfiable. Every modulus of the identity map
on Cantor space reads past entry `n`, so the conclusion is not satisfied by a trivial modulus. -/

public section

namespace CslibFrontierTests.RecursiveInStreamFollowups

open Nat.RecursiveIn Nat.RecursiveIn.Code
open scoped Partrec Computability

/-- The identity map is computed, relative to every oracle, by reading the input. -/
theorem computesStream_id (p : ℕ →. ℕ) : ComputesStream p joinRight (id : (ℕ → ℕ) → ℕ → ℕ) :=
  computesStream_coe_iff.2 fun x n => by rw [eval_joinRight]; rfl

/-- The identity map is computable. -/
theorem streamComputable_id : StreamComputable (id : (ℕ → ℕ) → ℕ → ℕ) :=
  ⟨_, computesStream_id _⟩

/-- The effective fan theorem applies to the identity map, which is total on Cantor space. -/
example : ∃ m : ℕ → ℕ, Computable m ∧
    ∀ n, ∀ x (_hx : x ∈ cantorSpace) y (_hy : y ∈ cantorSpace), (∀ i < m n, x i = y i) →
      ((id : (ℕ → ℕ) → ℕ → ℕ) x : Part (ℕ → ℕ)).get trivial n =
        ((id : (ℕ → ℕ) → ℕ → ℕ) y : Part (ℕ → ℕ)).get trivial n :=
  streamComputable_id.exists_computable_uniformModulus fun _ _ => trivial

/-- Every modulus of the identity map on Cantor space reads past entry `n`: the sequences `0` and
the indicator of `n` agree below `n` and differ at `n`. -/
example (m : ℕ → ℕ) (hm : ∀ n, ∀ x ∈ cantorSpace, ∀ y ∈ cantorSpace,
    (∀ i < m n, x i = y i) → x n = y n) (n : ℕ) : n < m n := by
  by_contra h
  have := hm n 0 (mem_cantorSpace.2 fun _ => Nat.zero_le _) (fun i => if i = n then 1 else 0)
    (mem_cantorSpace.2 fun i => by split <;> omega) fun i hi => by
      simp only [Pi.zero_apply]; split <;> omega
  simp at this

end CslibFrontierTests.RecursiveInStreamFollowups
