/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import Mathlib.Data.Finset.Union

/-!
# External query covers after private binary sampling

If a sampled value determines a finite external query cover, the union over the sampler's
support covers every possible continuation. A binary budget bounds the size of that union.

## Main results

* `exists_finset_query_cover_sample_bind`: a cardinality bound for the combined query cover.
-/

public section

namespace Cslib.ProbOracleComp

open OracleComp

/-- At most `bits` private binary draws select a continuation. If each continuation's external
queries lie in a set of at most `count` addresses, all possible external queries lie in one
set with at most `count * 2 ^ bits` addresses. -/
theorem exists_finset_query_cover_sample_bind {Query α β : Type} {spec : Query → Type}
    {sampler : ProbComp α} {next : α → ProbOracleComp spec β} {bits count : ℕ}
    (hbits : sampler.IsQueryBounded bits) (hbinary : OracleComp.QueriesSatisfy (· = 1) sampler)
    (addresses : α → Finset Query)
    (hcount : ∀ a ∈ sampler.support, (addresses a).card ≤ count)
    (hnext : ∀ a ∈ sampler.support, (next a).QueriesSatisfy (· ∈ addresses a)) :
    ∃ cover : Finset Query, cover.card ≤ count * 2 ^ bits ∧
      (sample sampler >>= next).QueriesSatisfy (· ∈ cover) := by
  classical
  obtain ⟨outputs, hsupport, hout⟩ := ProbComp.exists_finset_support_of_binary_queries hbits hbinary
  let cover := outputs.biUnion addresses
  refine ⟨cover, ?_, ?_⟩
  · calc
      cover.card ≤ ∑ a ∈ outputs, (addresses a).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ outputs, count :=
        Finset.sum_le_sum fun a ha => hcount a (by rw [← hsupport]; exact ha)
      _ = count * outputs.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ count * 2 ^ bits := Nat.mul_le_mul_left _ hout
  · change IsCostBounded _ _ (0 + 0)
    refine (QueriesSatisfy.sample (p := (· ∈ cover)) sampler).bind_on_support ?_
    intro a ha
    rw [sample_eq_liftLeft, support_liftLeft] at ha
    have hout' : a ∈ outputs := by rwa [← hsupport] at ha
    exact (hnext a ha).mono fun q hq => Finset.mem_biUnion.mpr ⟨a, hout', hq⟩

end Cslib.ProbOracleComp
