/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/
module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.Partition.Andrews
import CslibFrontier.Foundations.Combinatorics.Partition.RestrictedCount

public section

open Finset Nat.Partition

namespace Cslib.Tests.AndrewsBasis

/-! The counts are evaluated by the kernel through the proved bridges
`card_basisPartitions` and `card_restricted_eq_restrictedCount`; the expected values are the
OEIS entries A066447 (basis partitions) and A000726 (partitions with no part divisible by `3`). -/

/-- `B(n)` for `n ≤ 24`, as in OEIS A066447. The value `B(3) = 2` separates the definition with
ranks up to the Durfee side from the one with ranks up to the number of parts, which gives `3`. -/
example : (List.range 25).map (fun n => #(basisPartitions n)) =
    [1, 1, 2, 2, 3, 4, 6, 8, 10, 13, 16, 20, 26, 32, 40, 50, 61, 74, 90, 108, 130, 156, 186, 222,
      264] := by
  rw [show (fun n => #(basisPartitions n)) = basisCount from funext card_basisPartitions]
  decide +kernel

/-- `p₃(n)` for `n ≤ 20`, as in OEIS A000726. -/
example : (List.range 21).map (fun n => #(restricted n (¬ 3 ∣ ·))) =
    [1, 1, 2, 2, 4, 5, 7, 9, 13, 16, 22, 27, 36, 44, 57, 70, 89, 108, 135, 163, 202] := by
  rw [show (fun n => #(restricted n (¬ 3 ∣ ·))) = fun n => restrictedCount (¬ 3 ∣ ·) n n from
    funext (card_restricted_eq_restrictedCount _)]
  decide +kernel

/-- The two counts agree for `n ≤ 3`, the cases excluded from the strict inequality of
`AndrewsConjecture`. -/
example : ∀ n < 4, #(basisPartitions n) = #(restricted n (¬ 3 ∣ ·)) := by
  simp only [card_basisPartitions, card_restricted_eq_restrictedCount]
  decide +kernel

/-- The strict inequality of `AndrewsConjecture` for `4 ≤ n ≤ 20`. -/
example : ∀ n < 21, 3 < n → #(basisPartitions n) < #(restricted n (¬ 3 ∣ ·)) := by
  simp only [card_basisPartitions, card_restricted_eq_restrictedCount]
  decide +kernel

/-- The strict inequality beyond the range `n < 10⁴` of the kernel computation. -/
example : #(basisPartitions (10 ^ 6)) < #(restricted (10 ^ 6) (¬ 3 ∣ ·)) :=
  card_basisPartitions_lt_card_restricted (by norm_num)

/-- A client reads both inequalities off `andrewsConjecture`, since `AndrewsConjecture` unfolds
outside its module. -/
example (n : ℕ) (hn : 3 < n) :
    #(basisPartitions n) ≤ #(restricted n (¬ 3 ∣ ·)) ∧
      #(basisPartitions n) < #(restricted n (¬ 3 ∣ ·)) :=
  ⟨(andrewsConjecture n).1, (andrewsConjecture n).2 hn⟩

/-- The basis partition with rank vector `[1]` is the partition `2 = 2`: its Young diagram is a
single row of two cells, with Durfee side `1` and successive rank `2 - 1`. -/
example : (YoungDiagram.ofSuccessiveRanks [1]).card = 2 := by
  rw [YoungDiagram.ofSuccessiveRanks_eq, YoungDiagram.card_basisDiagram]
  decide

/-- The empty rank vector belongs to the empty partition. -/
example : (YoungDiagram.ofSuccessiveRanks []).card = 0 := by
  rw [YoungDiagram.ofSuccessiveRanks_eq, YoungDiagram.card_basisDiagram]
  decide

end Cslib.Tests.AndrewsBasis
