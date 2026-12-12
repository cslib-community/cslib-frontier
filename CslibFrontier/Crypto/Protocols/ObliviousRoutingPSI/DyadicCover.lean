/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Canonical Dyadic Interval Cover

Standalone canonical maximal dyadic interval decomposition (`DyadicBlock`, `dyadicCover`) built
as infrastructure toward `#14000` (fuzzy PSI), motivated by oblivious-protocol-routing and
prefix-decomposition constructions ([RichardsonRosulekXu2024]; Sections 4.1 and 4.4 of ePrint
2024/1642 describe bucket hashing and garbled distance comparisons rather than defining this
maximal dyadic cover verbatim). Maximal aligned dyadic blocks
`B = ⟨step, idx⟩ ↦ [idx * 2 ^ step, (idx + 1) * 2 ^ step - 1]` contained in `[lo, hi]` partition
`[lo, hi]`, and `dyadicCover` constructs them directly from the `2 * (Nat.log 2 (hi - lo + 1) + 1)`
canonical endpoint candidates (`canonical_idx_cases`, `card_dyadicCover_le_log`).

## Main definitions

* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.DyadicBlock`: named `(step, idx)` record for an
  aligned dyadic block `[idx * 2 ^ step, (idx + 1) * 2 ^ step - 1]`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.InBlock`: membership `x / 2 ^ B.step = B.idx` of
  `x` in dyadic block `B`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.BlockSub`: inclusion of `B` in `[lo, hi]`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.IsCanonicalBlock`: maximal dyadic blocks of
  `[lo, hi]`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.dyadicCover`: computable finset of canonical dyadic
  blocks covering `[lo, hi]`.

## Main results

* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.dyadicCover_partition`: `lo ≤ x ∧ x ≤ hi` holds iff
  `x` lies in a unique block of `dyadicCover lo hi`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.card_dyadicCover_le_log`: `(dyadicCover lo hi).card`
  is at most `2 * (Nat.log 2 (hi - lo + 1) + 1)`.
-/

public section

namespace Cslib.Crypto.Protocols.ObliviousRoutingPSI

/-- An aligned dyadic block `[idx * 2 ^ step, (idx + 1) * 2 ^ step - 1]`. -/
@[ext]
structure DyadicBlock where
  /-- Dyadic scale exponent `step` (`width = 2 ^ step`). -/
  step : ℕ
  /-- Aligned block index at scale `step`. -/
  idx : ℕ
  deriving Repr

instance : DecidableEq DyadicBlock := fun a b =>
  decidable_of_iff (a.step = b.step ∧ a.idx = b.idx)
    ⟨fun h => DyadicBlock.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `x` lies in the aligned dyadic block `B`, i.e. in
`[B.idx * 2 ^ B.step, (B.idx + 1) * 2 ^ B.step - 1]`. -/
@[expose] def InBlock (x : ℕ) (B : DyadicBlock) : Prop := x / 2 ^ B.step = B.idx

instance (x : ℕ) (B : DyadicBlock) : Decidable (InBlock x B) :=
  inferInstanceAs (Decidable (x / 2 ^ B.step = B.idx))

/-- The aligned dyadic block `B` is contained in the integer interval `[lo, hi]`. -/
@[expose] def BlockSub (lo hi : ℕ) (B : DyadicBlock) : Prop :=
  lo ≤ B.idx * 2 ^ B.step ∧ (B.idx + 1) * 2 ^ B.step ≤ hi + 1

instance (lo hi : ℕ) (B : DyadicBlock) : Decidable (BlockSub lo hi B) :=
  inferInstanceAs (Decidable (lo ≤ B.idx * 2 ^ B.step ∧ (B.idx + 1) * 2 ^ B.step ≤ hi + 1))

/-- A canonical block of `[lo, hi]`: contained in `[lo, hi]`, while its parent is not. -/
@[expose] def IsCanonicalBlock (lo hi : ℕ) (B : DyadicBlock) : Prop :=
  BlockSub lo hi B ∧ ¬ BlockSub lo hi ⟨B.step + 1, B.idx / 2⟩

instance (lo hi : ℕ) (B : DyadicBlock) : Decidable (IsCanonicalBlock lo hi B) :=
  inferInstanceAs (Decidable (BlockSub lo hi B ∧ ¬ BlockSub lo hi ⟨B.step + 1, B.idx / 2⟩))

private theorem canonical_idx_cases {lo hi : ℕ} {B : DyadicBlock} (h : IsCanonicalBlock lo hi B) :
    B.idx = (lo + 2 ^ B.step - 1) / 2 ^ B.step ∨ B.idx = (hi + 1) / 2 ^ B.step - 1 := by
  rcases B with ⟨s, a⟩
  dsimp only
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [BlockSub] at h1 h2 h3
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  rw [pow_succ] at h3
  generalize 2 ^ s = p at hp h1 h2 h3 ⊢
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' a
  all_goals
    have e1 : q * (p * 2) = 2 * (q * p) := by ring
    have e2 : (q + 1) * (p * 2) = 2 * (q * p) + 2 * p := by ring
    have e4 : (2 * q + 1) * p = 2 * (q * p) + p := by ring
    have e5 : (2 * q + 1 + 1) * p = 2 * (q * p) + 2 * p := by ring
  · right
    have e0 : 2 * q / 2 = q := by omega
    have e3 : 2 * q * p = 2 * (q * p) := by ring
    rw [e0, e1, e2] at h3
    rw [e3] at h1
    have h2' := h2
    rw [e4] at h2
    have hlt : hi + 1 < (2 * q + 1 + 1) * p := by
      rw [e5]
      omega
    have hd : (hi + 1) / p = 2 * q + 1 := Nat.div_eq_of_lt_le h2' hlt
    omega
  · left
    have e0 : (2 * q + 1) / 2 = q := by omega
    rw [e0, e1, e2] at h3
    rw [e4] at h1
    rw [e5] at h2
    have hd : (lo + p - 1) / p = 2 * q + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega

/-- Computable canonical dyadic decomposition of `[lo, hi]`: filters the
`2 * (Nat.log 2 (hi - lo + 1) + 1)` endpoint candidates at scales `s ≤ Nat.log 2 (hi - lo + 1)`
by `IsCanonicalBlock lo hi`. -/
@[expose] def dyadicCover (lo hi : ℕ) : Finset DyadicBlock :=
  ((Finset.range (Nat.log 2 (hi - lo + 1) + 1)).biUnion
    (fun s => {⟨s, (lo + 2 ^ s - 1) / 2 ^ s⟩, ⟨s, (hi + 1) / 2 ^ s - 1⟩})).filter
    (IsCanonicalBlock lo hi)

/-- Semantic form of `BlockSub`: every point of the block lies in `[lo, hi]`. -/
theorem blockSub_iff {lo hi : ℕ} {B : DyadicBlock} :
    BlockSub lo hi B ↔ ∀ y, y / 2 ^ B.step = B.idx → lo ≤ y ∧ y ≤ hi := by
  rcases B with ⟨s, idx⟩
  dsimp only [BlockSub]
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  constructor
  · rintro ⟨h1, h2⟩ y rfl
    have a := Nat.div_mul_le_self y (2 ^ s)
    have b := Nat.lt_div_mul_add (a := y) hp
    have c := add_one_mul (y / 2 ^ s) (2 ^ s)
    constructor <;> omega
  · intro h
    have h1 := (h (idx * 2 ^ s) (Nat.mul_div_cancel idx hp)).1
    have c := add_one_mul idx (2 ^ s)
    have hd : ((idx + 1) * 2 ^ s - 1) / 2 ^ s = idx :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have h2 := (h _ hd).2
    exact ⟨h1, by omega⟩

/-- Membership in `dyadicCover` is exactly canonicity. -/
theorem mem_dyadicCover {lo hi : ℕ} {B : DyadicBlock} :
    B ∈ dyadicCover lo hi ↔ IsCanonicalBlock lo hi B := by
  unfold dyadicCover
  rw [Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨fun h => h.2, fun h => ⟨⟨B.step, ?_, ?_⟩, h⟩⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := h
    have c := add_one_mul B.idx (2 ^ B.step)
    have hp : 2 ^ B.step ≤ hi - lo + 1 := by omega
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hp))
  · rcases canonical_idx_cases h with idx_eq | idx_eq
    · simp [DyadicBlock.ext_iff, idx_eq]
    · simp [DyadicBlock.ext_iff, idx_eq]

/-- Every block of `dyadicCover lo hi` has size at most `hi - lo + 1`. -/
theorem pow_le_of_mem_dyadicCover {lo hi : ℕ} {B : DyadicBlock} (h : B ∈ dyadicCover lo hi) :
    2 ^ B.step ≤ hi - lo + 1 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_dyadicCover.1 h
  have c := add_one_mul B.idx (2 ^ B.step)
  omega

/-- Every point of a block of `dyadicCover lo hi` lies in `[lo, hi]`. -/
theorem mem_Icc_of_mem_dyadicCover {lo hi x : ℕ} {B : DyadicBlock} (h : B ∈ dyadicCover lo hi)
    (hx : InBlock x B) : lo ≤ x ∧ x ≤ hi :=
  blockSub_iff.1 (mem_dyadicCover.1 h).1 x hx

private theorem blockSub_mono {lo hi x s t : ℕ} (hst : s ≤ t)
    (h : BlockSub lo hi ⟨t, x / 2 ^ t⟩) : BlockSub lo hi ⟨s, x / 2 ^ s⟩ := by
  rw [blockSub_iff] at h ⊢
  intro y hy
  apply h y
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hy]

private theorem div_two_pow_div_two (x s : ℕ) : x / 2 ^ s / 2 = x / 2 ^ (s + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

private theorem exists_not_blockSub (lo hi x : ℕ) :
    ∃ s, ¬ BlockSub lo hi ⟨s + 1, x / 2 ^ (s + 1)⟩ := by
  refine ⟨hi, fun ⟨_, h⟩ => ?_⟩
  dsimp only at h
  have h1 : hi + 1 < 2 ^ (hi + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (hi + 1) ≤ (x / 2 ^ (hi + 1) + 1) * 2 ^ (hi + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  generalize 2 ^ (hi + 1) = P at h h1 h2
  omega

private theorem blockSub_of_lt_find {lo hi x : ℕ} (hx : lo ≤ x ∧ x ≤ hi) :
    ∀ s, (∀ t < s, BlockSub lo hi ⟨t + 1, x / 2 ^ (t + 1)⟩) → BlockSub lo hi ⟨s, x / 2 ^ s⟩
  | 0, _ => by
    simp only [BlockSub, pow_zero, Nat.div_one, mul_one]
    omega
  | t + 1, h => h t (Nat.lt_succ_self t)

/-- **Exact disjoint partition**: a point lies in `[lo, hi]` iff it lies in exactly one block of
`dyadicCover lo hi` (its unique canonical ancestor). -/
theorem dyadicCover_partition (lo hi x : ℕ) :
    (lo ≤ x ∧ x ≤ hi) ↔ ∃! B, B ∈ dyadicCover lo hi ∧ InBlock x B := by
  classical
  constructor
  · intro hx
    have hex := exists_not_blockSub lo hi x
    refine ⟨⟨Nat.find hex, x / 2 ^ Nat.find hex⟩, ⟨mem_dyadicCover.2 ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact blockSub_of_lt_find hx _ fun t ht => not_not.1 (Nat.find_min hex ht)
    · change ¬ BlockSub lo hi ⟨Nat.find hex + 1, x / 2 ^ Nat.find hex / 2⟩
      rw [div_two_pow_div_two]
      exact Nat.find_spec hex
    · rintro ⟨s, idx⟩ ⟨hmem, hin⟩
      obtain ⟨h1, h2⟩ := mem_dyadicCover.1 hmem
      change x / 2 ^ s = idx at hin
      subst hin
      change ¬ BlockSub lo hi ⟨s + 1, x / 2 ^ s / 2⟩ at h2
      rw [div_two_pow_div_two] at h2
      have hle : Nat.find hex ≤ s := Nat.find_min' hex h2
      have hge : s ≤ Nat.find hex := by
        by_contra hlt
        exact Nat.find_spec hex (blockSub_mono (by omega) h1)
      obtain rfl : s = Nat.find hex := le_antisymm hge hle
      rfl
  · rintro ⟨B, ⟨hmem, hin⟩, -⟩
    exact mem_Icc_of_mem_dyadicCover hmem hin

/-- **Logarithmic cover size**: `dyadicCover lo hi` filters at most two candidate blocks per scale,
hence output cardinality at most `2 * (Nat.log 2 (hi - lo + 1) + 1)`. -/
theorem card_dyadicCover_le_log (lo hi : ℕ) :
    (dyadicCover lo hi).card ≤ 2 * (Nat.log 2 (hi - lo + 1) + 1) := by
  unfold dyadicCover
  refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun _ _ => Finset.card_le_two).trans_eq ?_
  simp [mul_comm]

/-- Straddling boundary check: `[7, 8]` decomposes into `{⟨0, 7⟩, ⟨0, 8⟩}`. -/
private example : dyadicCover 7 8 = {⟨0, 7⟩, ⟨0, 8⟩} := by
  decide

end Cslib.Crypto.Protocols.ObliviousRoutingPSI
