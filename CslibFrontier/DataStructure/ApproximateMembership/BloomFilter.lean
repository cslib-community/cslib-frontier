/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform

/-!
# Static Bloom filters and their false-positive probability

A static Bloom filter [Bloom1970] stores a finite set `S` of keys as a bit array: each of `h`
hash functions marks one position per key, and a query accepts `b` when all `h` positions of `b`
are marked. Queries never reject a key of `S`; a key outside `S` is accepted (a *false
positive*) with a probability depending on the hashes.

This file treats the hashes as independent uniformly random functions and computes the
false-positive probability exactly for the *partitioned* variant, in which hash `t` addresses its
own slice of `m` bits; this calculation is elementary and not presented as a cited result.
Unlike the dynamic `spec` of this directory, these filters are static: built once from `S`, with
no deletions. The classical *unpartitioned* variant, in which all hashes share one array,
does not satisfy the textbook formula `(1 - (1 - 1 / m) ^ (h * |S|)) ^ h`; we check the
counterexample of Bose et al. [BoseEtAl2008, §1].

## Main definitions

* `PartitionedBloomFilter h m`: `h` bit slices of length `m`, with
  `PartitionedBloomFilter.build` and `PartitionedBloomFilter.query`.
* `BloomFilter m`: one shared array of `m` bits, with `BloomFilter.build` and
  `BloomFilter.query`.

## Main results

* `PartitionedBloomFilter.query_build_of_mem`, `BloomFilter.query_build_of_mem`: no false
  negatives.
* `PartitionedBloomFilter.fp_prob_eq`: for `b ∉ S` and independent uniform hashes, the
  false-positive probability is exactly `(1 - (1 - 1 / m) ^ |S|) ^ h`.
* `PartitionedBloomFilter.fp_prob_le_of_card_le`, `PartitionedBloomFilter.fp_prob_le`: the
  same bound for any `|S| ≤ N`, and the Bernoulli bound `(|S| / m) ^ h`.
* `BloomFilter.textbook_lt_fp_prob`: with `m = 2` bits, `h = 2` hashes and one stored key, the
  false-positive probability of the unpartitioned filter is `5 / 8`, strictly above the textbook
  value `9 / 16` ([BoseEtAl2008, §1]). Their general strict lower bound for `h ≥ 2` is not
  formalized here.

## References

* [B. H. Bloom, *Space/time trade-offs in hash coding with allowable errors*][Bloom1970]
* [P. Bose, H. Guo, E. Kranakis, A. Maheshwari, P. Morin, J. Morrison, M. Smid and Y. Tang,
  *On the false-positive rate of Bloom filters*][BoseEtAl2008]
-/

public section

namespace Cslib.DataStructure.ApproximateMembership

open Cslib.Probability

/-! ### Partitioned Bloom filters -/

/-- A partitioned Bloom filter: `h` disjoint bit slices of length `m`, slice `t` addressed only
by hash `t`. -/
structure PartitionedBloomFilter (h m : ℕ) where
  /-- `bits t r = true` iff position `r` of slice `t` is set. -/
  bits : Fin h → Fin m → Bool
  deriving DecidableEq, Fintype

namespace PartitionedBloomFilter

variable {α : Type*} {h m : ℕ}

/-- The partitioned Bloom filter storing `S` under the hashes `H`: position `r` of slice `t` is
set iff some `s ∈ S` has `H t s = r`. -/
@[expose] def build (H : Fin h → α → Fin m) (S : Finset α) : PartitionedBloomFilter h m where
  bits t r := decide (∃ s ∈ S, H t s = r)

/-- Query `b` against `F` under the hashes `H`: accept iff every slice has `b`'s position set. -/
@[expose] def query (H : Fin h → α → Fin m) (F : PartitionedBloomFilter h m) (b : α) : Bool :=
  decide (∀ t, F.bits t (H t b) = true)

/-- A query against the filter storing `S` accepts `b` iff, in every slice, `b` collides with
some element of `S`. -/
theorem query_build_iff (H : Fin h → α → Fin m) (S : Finset α) (b : α) :
    query H (build H S) b = true ↔ ∀ t, ∃ s ∈ S, H t s = H t b := by
  simp [query, build]

/-- No false negatives: the filter storing `S` accepts every `b ∈ S`. -/
theorem query_build_of_mem (H : Fin h → α → Fin m) {S : Finset α} {b : α} (hb : b ∈ S) :
    query H (build H S) b = true :=
  (query_build_iff H S b).2 fun _ => ⟨b, hb, rfl⟩

/-- Functions on `insert b S` whose values on `S` all avoid their value at `b` number
`m * (m - 1) ^ |S|`. -/
private theorem card_avoiding_on_insert [DecidableEq α] (m : ℕ) (S : Finset α) {b : α}
    (hb : b ∉ S) :
    (Finset.univ.filter (fun g : ↥(insert b S) → Fin m =>
      ∀ s ∈ S, ∀ hs : s ∈ insert b S,
        g ⟨s, hs⟩ ≠ g ⟨b, Finset.mem_insert_self b S⟩)).card =
      m * (m - 1) ^ S.card := by
  let e : (Σ v : Fin m, (↥S → {r : Fin m // r ≠ v})) ≃
      {g : ↥(insert b S) → Fin m //
        ∀ s ∈ S, ∀ hs : s ∈ insert b S, g ⟨s, hs⟩ ≠ g ⟨b, Finset.mem_insert_self b S⟩} :=
    { toFun := fun ⟨v, f⟩ =>
        ⟨fun x => if hxb : x.val = b then v else
            f ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hxb⟩, by
          intro s hs hsi
          have hsb : s ≠ b := fun h => hb (h ▸ hs)
          simp only [hsb, ↓reduceDIte]
          exact (f ⟨s, hs⟩).property⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨g ⟨b, Finset.mem_insert_self b S⟩, fun s =>
          ⟨g ⟨s.val, Finset.mem_insert_of_mem s.property⟩,
            hg s.val s.property (Finset.mem_insert_of_mem s.property)⟩⟩
      left_inv := by
        rintro ⟨v, f⟩
        refine Sigma.ext (by simp) ?_
        refine Function.hfunext rfl fun s₁ s₂ hs => ?_
        cases hs
        have hsb : s₁.val ≠ b := fun h => hb (h ▸ s₁.property)
        refine (Subtype.heq_iff_coe_eq fun _ => by simp).mpr ?_
        simp [hsb]
      right_inv := by
        rintro ⟨g, hg⟩
        refine Subtype.ext (funext fun x => ?_)
        by_cases hxb : x.val = b
        · simp only [hxb, ↓reduceDIte]
          exact congrArg g (Subtype.ext hxb.symm)
        · simp [hxb] }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_sigma]
  have hterm : ∀ v : Fin m, Fintype.card (↥S → {r : Fin m // r ≠ v}) = (m - 1) ^ S.card := by
    intro v
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  simp [hterm]

/-- For `b ∉ S`, a uniform hash `α → Fin m` sends no element of `S` to the position of `b` with
probability `(1 - 1 / m) ^ |S|`. -/
private theorem slice_miss_prob_eq [Fintype α] [DecidableEq α] (m : ℕ) [NeZero m]
    (S : Finset α) {b : α} (hb : b ∉ S) :
    ((PMF.uniformOfFintype (α → Fin m)).toOuterMeasure {f | ∀ s ∈ S, f s ≠ f b}).toReal =
      (1 - 1 / (m : ℝ)) ^ S.card := by
  let I : Finset α := insert b S
  let E : Set (↥I → Fin m) :=
    {g | ∀ s ∈ S, ∀ hs : s ∈ I, g ⟨s, hs⟩ ≠ g ⟨b, Finset.mem_insert_self b S⟩}
  have hpre : {f : α → Fin m | ∀ s ∈ S, f s ≠ f b} = I.restrict ⁻¹' E := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, Finset.restrict]
    exact ⟨fun hf s hs _ => hf s hs, fun hg s hs => hg s hs (Finset.mem_insert_of_mem hs)⟩
  rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_pi_map_restrict I,
    PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcardE : (Finset.univ.filter (· ∈ E)).card = m * (m - 1) ^ S.card := by
    convert card_avoiding_on_insert m S hb
  have hcardU : Fintype.card (↥I → Fin m) = m ^ (S.card + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_insert_of_notMem hb]
  rw [hcardE, hcardU]
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (NeZero.one_le : 1 ≤ m)
  push_cast [hsub]
  rw [pow_succ', mul_div_mul_left _ _ hm.ne', ← div_pow, sub_div, div_self hm.ne']

/-- **Exact false-positive probability.** For `b ∉ S` and `h` independent uniform hashes
`α → Fin m`, the partitioned filter storing `S` accepts `b` with probability
`(1 - (1 - 1 / m) ^ |S|) ^ h`. -/
theorem fp_prob_eq [Fintype α] [DecidableEq α] (h m : ℕ) [NeZero m] (S : Finset α) {b : α}
    (hb : b ∉ S) :
    ((PMF.uniformOfFintype (Fin h → α → Fin m)).toOuterMeasure
      {H | query H (build H S) b = true}).toReal = (1 - (1 - 1 / (m : ℝ)) ^ S.card) ^ h := by
  have hset : {H : Fin h → α → Fin m | query H (build H S) b = true} =
      {H | ∀ t, H t ∈ {f : α → Fin m | ∀ s ∈ S, f s ≠ f b}ᶜ} := by
    ext H
    simp [query_build_iff]
  rw [← PMF.iid_uniformOfFintype, hset, PMF.toOuterMeasure_iid_forall, ENNReal.toReal_pow,
    PMF.toOuterMeasure_toReal_compl, slice_miss_prob_eq m S hb]

/-- `0 ≤ 1 - 1 / m ≤ 1` for a positive natural `m`. -/
private theorem one_sub_inv_mem_Icc (m : ℕ) [NeZero m] :
    0 ≤ 1 - 1 / (m : ℝ) ∧ 1 - 1 / (m : ℝ) ≤ 1 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.one_le : 1 ≤ m)
  refine ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr hm), ?_⟩
  linarith [one_div_nonneg.mpr (zero_le_one.trans hm)]

/-- For `b ∉ S` with `|S| ≤ N`, the partitioned filter storing `S` accepts `b` with probability
at most `(1 - (1 - 1 / m) ^ N) ^ h`. -/
theorem fp_prob_le_of_card_le [Fintype α] [DecidableEq α] (h m : ℕ) [NeZero m] {S : Finset α}
    {b : α} (hb : b ∉ S) {N : ℕ} (hN : S.card ≤ N) :
    ((PMF.uniformOfFintype (Fin h → α → Fin m)).toOuterMeasure
      {H | query H (build H S) b = true}).toReal ≤ (1 - (1 - 1 / (m : ℝ)) ^ N) ^ h := by
  obtain ⟨h0, h1⟩ := one_sub_inv_mem_Icc m
  rw [fp_prob_eq h m S hb]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ h0 h1))
    (sub_le_sub_left (pow_le_pow_of_le_one h0 h1 hN) 1) h

/-- **Bernoulli bound.** For `b ∉ S`, the partitioned filter storing `S` accepts `b` with
probability at most `(|S| / m) ^ h`. -/
theorem fp_prob_le [Fintype α] [DecidableEq α] (h m : ℕ) [NeZero m] (S : Finset α) {b : α}
    (hb : b ∉ S) :
    ((PMF.uniformOfFintype (Fin h → α → Fin m)).toOuterMeasure
      {H | query H (build H S) b = true}).toReal ≤ ((S.card : ℝ) / m) ^ h := by
  obtain ⟨h0, h1⟩ := one_sub_inv_mem_Icc m
  rw [fp_prob_eq h m S hb]
  have hbern := one_add_mul_le_pow (a := -(1 / (m : ℝ))) (by linarith) S.card
  have hsub : 1 - (1 - 1 / (m : ℝ)) ^ S.card ≤ (S.card : ℝ) / m := by
    rw [← sub_eq_add_neg] at hbern
    linarith [show (S.card : ℝ) * -(1 / (m : ℝ)) = -((S.card : ℝ) / m) by ring]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ h0 h1)) hsub h

end PartitionedBloomFilter

/-! ### Unpartitioned Bloom filters -/

/-- A classical (unpartitioned) Bloom filter: one array of `m` bits shared by all hashes. -/
structure BloomFilter (m : ℕ) where
  /-- `bits r = true` iff position `r` is set. -/
  bits : Fin m → Bool
  deriving DecidableEq, Fintype

namespace BloomFilter

variable {α : Type*} {h m : ℕ}

/-- The Bloom filter storing `S` under the hashes `H`: position `r` is set iff some hash sends
some `s ∈ S` to `r`. -/
@[expose] def build (H : Fin h → α → Fin m) (S : Finset α) : BloomFilter m where
  bits r := decide (∃ t, ∃ s ∈ S, H t s = r)

/-- Query `b` against `F` under the hashes `H`: accept iff all `h` positions of `b` are set. -/
@[expose] def query (H : Fin h → α → Fin m) (F : BloomFilter m) (b : α) : Bool :=
  decide (∀ t, F.bits (H t b) = true)

/-- No false negatives: the filter storing `S` accepts every `b ∈ S`. -/
theorem query_build_of_mem (H : Fin h → α → Fin m) {S : Finset α} {b : α} (hb : b ∈ S) :
    query H (build H S) b = true := by
  simp only [query, build, decide_eq_true_eq]
  exact fun t => ⟨t, b, hb, rfl⟩

/-- **The textbook formula is not exact for unpartitioned filters.** With `m = 2` bits, `h = 2`
independent uniform hashes and `S = {0}`, the filter accepts the key `1 ∉ S` with probability
`5 / 8`, strictly above the textbook value `(1 - (1 - 1 / 2) ^ (2 * |S|)) ^ 2 = 9 / 16`: the two
hashes of the query may coincide, correlating its two lookups. This is the counterexample of
[BoseEtAl2008, §1]. -/
theorem textbook_lt_fp_prob :
    ((PMF.uniformOfFintype (Fin 2 → Fin 2 → Fin 2)).toOuterMeasure
        {H | query H (build H ({0} : Finset (Fin 2))) 1 = true}).toReal = 5 / 8 ∧
      (1 - (1 - 1 / (2 : ℝ)) ^ (2 * ({0} : Finset (Fin 2)).card)) ^ 2 <
        ((PMF.uniformOfFintype (Fin 2 → Fin 2 → Fin 2)).toOuterMeasure
          {H | query H (build H ({0} : Finset (Fin 2))) 1 = true}).toReal := by
  have hcount : (Finset.univ.filter (· ∈ {H : Fin 2 → Fin 2 → Fin 2 |
      query H (build H ({0} : Finset (Fin 2))) 1 = true})).card = 10 := by
    decide
  have hprob : ((PMF.uniformOfFintype (Fin 2 → Fin 2 → Fin 2)).toOuterMeasure
      {H | query H (build H ({0} : Finset (Fin 2))) 1 = true}).toReal = 5 / 8 := by
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal, hcount]
    norm_num
  refine ⟨hprob, ?_⟩
  rw [hprob]
  norm_num

end BloomFilter

end Cslib.DataStructure.ApproximateMembership
