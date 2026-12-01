/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, viniciusdepadua
-/

module

public import CslibFrontier.Foundations.Computability.RecursiveInStreamPoints
public import CslibFrontier.Foundations.Computability.RecursiveInStreamFan
public import CslibFrontier.Foundations.Computability.RecursiveInStreamUniversal
public import CslibFrontier.Foundations.Computability.RecursiveInStreamLimit
public import CslibFrontier.Foundations.Computability.KleeneTree

/-! Clients of the type-2 computability follow-ups, under module encapsulation. The identity map
on Baire space, computed by reading the right half of the join, instantiates the hypotheses of
the effective fan theorem, of the Turing-degree bound on outputs and of the universal machine, so
none of them is vacuous. The limit operator is defined on sequences that are constant in the
stage, and the empty word lies on Kleene's tree. -/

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

/-- The identity map sends a computable point to a computable point. -/
example (x : ℕ → ℕ) (hx : Computable x) : Computable x :=
  streamComputable_id.computable_of_mem hx (Part.mem_some x)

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

/-- The identity map is the universal map with a fixed index prefixed to the input. -/
example : ∃ e : ℕ, ∀ x : ℕ → ℕ,
    ((id : (ℕ → ℕ) → ℕ → ℕ) x : Part (ℕ → ℕ)) =
      universalStream ((fun _ => 0 : ℕ → ℕ) : ℕ →. ℕ) (Stream'.cons e x) := by
  obtain ⟨e, he⟩ := streamComputable_id.exists_eq_universalStream_cons
  exact ⟨e, fun x => he x trivial⟩

/-- The limit operator is defined on sequences that are constant in the stage. -/
example : (fun _ => 7) ∈ limStream fun _ => 7 :=
  limStream_const fun _ => 7

/-- The limit operator is not computable. -/
example : ¬ StreamComputable limStream :=
  not_streamComputableIn_limStream 0

/-- The empty word lies on Kleene's tree. -/
example : [] ∈ Nat.Partrec.Code.kleeneTree :=
  fun _ he => absurd he (Nat.not_lt_zero _)

end CslibFrontierTests.RecursiveInStreamFollowups
