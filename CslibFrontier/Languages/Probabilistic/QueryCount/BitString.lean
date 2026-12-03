/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# Query budget for uniform bit strings

The fixed-length binary sampler is bounded by its length times the price of one fair bit.
Programs that draw at most `n` fair bits have at most `2 ^ n` possible outputs.
-/

public section

namespace Cslib.BitString

open OracleComp

/-- Sampling `n` bits charges the price of the binary query `1` at most `n` times. -/
theorem isCostBounded_sampleList (cost : ℕ → ℕ) (n : ℕ) :
    IsCostBounded cost (sampleList n) (n * cost 1) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    have hb : IsCostBounded cost (ProbComp.uniform Bool) (cost 1) :=
      (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query 1)
    rw [sampleList, Nat.succ_mul, Nat.add_comm]
    exact hb.bind fun bit => ih.bind fun rest => .pure (bit :: rest) 0

end Cslib.BitString

namespace Cslib.ProbComp

open OracleComp

/-- The possible outputs of a program with at most `n` binary draws form a finset of
size at most `2 ^ n`. -/
theorem exists_finset_support_of_binary_queries {α : Type} {program : ProbComp α} {n : ℕ}
    (hbudget : program.IsQueryBounded n) (hbinary : QueriesSatisfy (· = 1) program) :
    ∃ outputs : Finset α, (outputs : Set α) = program.support ∧ outputs.card ≤ 2 ^ n := by
  classical
  induction hbudget with
  | pure a n =>
    exact ⟨{a}, by simp, by simpa only [Finset.card_singleton] using Nat.one_le_two_pow⟩
  | liftBind q cont n _ ih =>
    change QueriesSatisfy (· = 1) (PFunctor.FreeM.liftBind (P := ⟨ℕ, unifSpec⟩) q cont)
      at hbinary
    obtain ⟨rfl, hcont⟩ := (QueriesSatisfy.liftBind_iff (spec := unifSpec)).mp hbinary
    choose outputs houtputs hcard using fun r => ih r (hcont r)
    refine ⟨Finset.univ.biUnion outputs, ?_, ?_⟩
    · change (↑(Finset.univ.biUnion outputs) : Set α) =
        ⋃ r ∈ (Set.univ : Set (Fin 2)), (cont r).support
      simp only [Finset.coe_biUnion, Finset.coe_univ, houtputs]
    calc
      _ ≤ ∑ r : Fin 2, (outputs r).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin 2, 2 ^ n := Finset.sum_le_sum fun r _ => hcard r
      _ = 2 ^ (n + 1) := by simp [pow_succ, Nat.mul_comm]

end Cslib.ProbComp
