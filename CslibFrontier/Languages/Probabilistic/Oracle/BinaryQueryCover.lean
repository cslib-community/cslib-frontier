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
* `exists_finset_query_cover_of_binary`: an adaptive query cover of size at most
  `(2 ^ queries - 1) * 2 ^ bits` for a binary-reply external oracle with interleaved fair-bit draws
  and external queries.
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

/-- An adaptive randomized program over a binary-reply external oracle that draws at most `bits`
fair coins (`unifSpec 1`) and makes at most `queries` external queries — in any adaptively
interleaved order — has all of its external queries covered by a single finite set of size at most
`(2 ^ queries - 1) * 2 ^ bits` (and in particular at most `2 ^ (queries + bits)`). -/
theorem exists_finset_query_cover_of_binary {Query α : Type}
    {prog : ProbOracleComp (fun _ : Query => Bool) α} {bits queries : ℕ}
    (hbits : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog bits)
    (hbinary : OracleComp.QueriesSatisfy (Sum.elim (· = 1) (fun _ => True)) prog)
    (hqueries : prog.IsQueryBounded queries) :
    ∃ cover : Finset Query, cover.card ≤ (2 ^ queries - 1) * 2 ^ bits ∧
      prog.QueriesSatisfy (· ∈ cover) := by
  classical
  induction prog generalizing bits queries with
  | pure a => exact ⟨∅, Nat.zero_le _, OracleComp.QueriesSatisfy.pure a⟩
  | liftBind q cont ih =>
    rw [IsQueryBounded] at hqueries
    rw [IsCostBounded.liftBind_iff] at hbits hqueries
    obtain ⟨hqbin, hcontbin⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hbinary
    cases q with
    | inl k =>
      rcases hqbin with rfl
      have hbits1 : 1 ≤ bits := hbits.1
      obtain ⟨c0, hcard0, hsat0⟩ := ih 0 (hbits.2 0) (hcontbin 0) (by simpa using hqueries.2 0)
      obtain ⟨c1, hcard1, hsat1⟩ := ih 1 (hbits.2 1) (hcontbin 1) (by simpa using hqueries.2 1)
      refine ⟨c0 ∪ c1, ?_, OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun i => ?_⟩⟩
      · have hpow : 2 ^ bits = 2 ^ (bits - 1) + 2 ^ (bits - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hbits1, pow_succ, mul_two]
        calc (c0 ∪ c1).card ≤ c0.card + c1.card := Finset.card_union_le _ _
          _ ≤ (2 ^ queries - 1) * 2 ^ (bits - 1) + (2 ^ queries - 1) * 2 ^ (bits - 1) :=
            Nat.add_le_add hcard0 hcard1
          _ = (2 ^ queries - 1) * 2 ^ bits := by rw [← Nat.mul_add, ← hpow]
      · fin_cases i
        · exact hsat0.mono fun _ h => Finset.mem_union_left _ h
        · exact hsat1.mono fun _ h => Finset.mem_union_right _ h
    | inr x =>
      simp only [Sum.elim_inr, Nat.sub_zero] at hbits hqueries
      have hq1 : 1 ≤ queries := hqueries.1
      obtain ⟨cf, hcardf, hsatf⟩ := ih false (hbits.2 false) (hcontbin false) (hqueries.2 false)
      obtain ⟨ct, hcardt, hsatt⟩ := ih true (hbits.2 true) (hcontbin true) (hqueries.2 true)
      refine ⟨insert x (cf ∪ ct), ?_,
        OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨Finset.mem_insert_self _ _, fun b => ?_⟩⟩
      · have hpowq : 1 ≤ 2 ^ (queries - 1) := Nat.one_le_pow _ _ Nat.two_pos
        have hpowb : 1 ≤ 2 ^ bits := Nat.one_le_pow _ _ Nat.two_pos
        have hstep : 2 ^ queries - 1 = 2 * (2 ^ (queries - 1) - 1) + 1 := by
          have : 2 ^ queries = 2 * 2 ^ (queries - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hq1, pow_succ, mul_comm]
          omega
        calc (insert x (cf ∪ ct)).card
            ≤ (cf ∪ ct).card + 1 := Finset.card_insert_le _ _
          _ ≤ cf.card + ct.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ ≤ (2 ^ (queries - 1) - 1) * 2 ^ bits + (2 ^ (queries - 1) - 1) * 2 ^ bits +
              2 ^ bits := by
            have := Nat.add_le_add hcardf hcardt
            omega
          _ = (2 ^ queries - 1) * 2 ^ bits := by
            rw [hstep, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, two_mul]
      · cases b
        · exact hsatf.mono fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
        · exact hsatt.mono fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)

end Cslib.ProbOracleComp
