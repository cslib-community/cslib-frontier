/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean`)

public import CslibFrontier.Foundations.Combinatorics.Partition.Basis
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Andrews' conjecture on 3-regular and basis partitions

Andrews [Andrews2021, §6, p. 80] conjectured that the number `p₃(n)` of partitions of `n` with no
part divisible by `3` is at least the number `B(n)` of basis partitions of `n`, with strict
inequality for `n > 3`. The difference `p₃(n) - B(n)` is [OEISA350636]. This file states the
conjecture; it is not proved here.

In this library `p₃(n)` is `#(Nat.Partition.restricted n (¬ 3 ∣ ·))`, Mathlib's count of partitions
of `n` into parts satisfying a predicate, whose generating function is
`Nat.Partition.hasProd_powerSeriesMk_card_restricted`. `B(n)` is
`#(Nat.Partition.basisPartitions n)`, with generating function
`Nat.Partition.hasSum_basisPartitions`. Both counts can be evaluated by the kernel through
`Nat.Partition.card_restricted_eq_restrictedCount` and `Nat.Partition.card_basisPartitions`.

## Main definitions

* `Nat.Partition.AndrewsConjecture`: the statement of the conjecture.

## References

* [G. E. Andrews, *Partition identities for two-color partitions*][Andrews2021]
* [J. M. Nolan, C. D. Savage, H. S. Wilf, *Basis partitions*][NolanSavageWilf1998]
* [OEIS, *Number of basis partitions (or basic partitions) of n*][OEISA066447]
* [OEIS, entry A350636][OEISA350636]
-/

public section

open Finset

namespace Nat.Partition

/-- **Andrews' conjecture** [Andrews2021, §6, Conjecture, p. 80]: for every `n`, the number of
partitions of `n` with no part divisible by `3` is at least the number of basis partitions of `n`
(`Nat.Partition.basisPartitions`), and strictly greater when `n > 3`.

Andrews does not define basis partitions; he uses only their generating function
[Andrews2021, eq. (3.6), p. 76], which he attributes to [NolanSavageWilf1998]. Here basis
partitions follow the definition `Nat.Partition.IsBasis` of [NolanSavageWilf1998, §1], and
`Nat.Partition.hasSum_basisPartitions` proves that their generating function is eq. (3.6). The
conjecture is not proved in this library. -/
def AndrewsConjecture : Prop :=
  ∀ n : ℕ, #(basisPartitions n) ≤ #(restricted n (¬ 3 ∣ ·)) ∧
    (3 < n → #(basisPartitions n) < #(restricted n (¬ 3 ∣ ·)))

end Nat.Partition
