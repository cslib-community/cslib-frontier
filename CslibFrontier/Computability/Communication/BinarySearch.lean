/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.Nat.HalvingRecurrence

/-!
# Binary search in a list of indices

Alice holds `x`, Bob holds `y`, and some property `P x y` of lists of indices fails for the empty
list and, when it holds for a concatenation, holds for one of the two parts. If the players decide
`P` on a sublist with `c` bits, then for a list `l` with `P x y l` they find with `⌈log₂ |l|⌉ · c`
bits an index `i` with `P x y [i]`: they decide `P` on the first half of the list and recurse into
the first half if it holds there and into the second half otherwise
(`Cslib.Communication.Protocol.exists_search_append`).

The case of Bob's sum being smaller than Alice's, where each index carries Alice's integer `f x i`
and Bob's integer `g y i` (`Cslib.Communication.Protocol.exists_search_lt`), is the search step in
the proof of Krajíček's interpolation theorem for cutting planes
[Krajíček, Theorem 6.4][Krajicek1997], where `f x i` and `g y i` are the contributions `aᵢ uᵢ` and
`aᵢ vᵢ` of a shared variable to a linear inequality, and the comparison costs
`⌈log₂ (2 M n + 1)⌉ + 1` bits for coefficients at most `M` in absolute value.

## Main results

* `Cslib.Communication.Protocol.exists_search_append`: binary search for an index along a property
  of lists that passes from a concatenation to one of its parts.
* `Cslib.Communication.Protocol.exists_search_lt`: binary search for an index where Bob's summand is
  smaller than Alice's.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*, Theorem 6.4][Krajicek1997]
-/

public section

namespace Cslib.Communication.Protocol

variable {X Y ι : Type*}

/-- **Binary search along a property of lists.** Let `P x y` be a property of lists of indices that
fails for the empty list and, when it holds for `l₁ ++ l₂` and fails for `l₁`, holds for `l₂`.
Suppose that for every list of at most `L` indices, Alice holding `x` and Bob holding `y` can
decide `P x y` with `c` bits. Then for every list `l` of at most `L` indices they can find, with
`⌈log₂ |l|⌉ · c` bits, an index `i` with `P x y [i]` whenever `P x y l`. -/
theorem exists_search_append (P : X → Y → List ι → Prop) (hnil : ∀ x y, ¬ P x y [])
    (happend : ∀ x y l₁ l₂, P x y (l₁ ++ l₂) → ¬ P x y l₁ → P x y l₂) (L c : ℕ)
    (hcmp : ∀ l : List ι, l.length ≤ L → ∃ p : Protocol X Y Bool, p.depth ≤ c ∧
      ∀ x y, p.run x y = true ↔ P x y l)
    (l : List ι) (hl : l.length ≤ L) :
    ∃ p : Protocol X Y (Option ι), p.depth ≤ Nat.clog 2 l.length * c ∧
      ∀ x y, P x y l → ∃ i ∈ p.run x y, P x y [i] := by
  induction l using (_root_.measure List.length).wf.induction with
  | h l ih =>
    obtain hzero | hone | hm2 : l.length = 0 ∨ l.length = 1 ∨ 2 ≤ l.length := by omega
    · obtain rfl := List.length_eq_zero_iff.mp hzero
      exact ⟨.output none, by simp, fun x y h => absurd h (hnil x y)⟩
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hone
      exact ⟨.output (some i), by simp, fun x y h => ⟨i, rfl, h⟩⟩
    · -- Decide `P` on the first half, then search in a half on which it holds; both halves have
      -- `⌈log₂⌉` of their length at most `⌈log₂ m⌉ - 1`.
      set m := l.length
      have hlen₁ : (l.take (m / 2)).length = m / 2 := by rw [List.length_take]; omega
      have hlen₂ : (l.drop (m / 2)).length = m - m / 2 := List.length_drop
      obtain ⟨p₁, hp₁d, hp₁⟩ := ih (l.take (m / 2))
        (show (l.take (m / 2)).length < m by omega) (by omega)
      obtain ⟨p₂, hp₂d, hp₂⟩ := ih (l.drop (m / 2))
        (show (l.drop (m / 2)).length < m by omega) (by omega)
      obtain ⟨q, hqd, hq⟩ := hcmp (l.take (m / 2)) (by omega)
      have hc₁ := Nat.clog_two_lt_clog_two_of_le_half hm2 (k := (l.take (m / 2)).length) (by omega)
      have hc₂ := Nat.clog_two_lt_clog_two_of_le_half hm2 (k := (l.drop (m / 2)).length) (by omega)
      refine ⟨q.bind fun b => bif b then p₁ else p₂, ?_, fun x y hxy => ?_⟩
      · obtain ⟨e, he⟩ : ∃ e, Nat.clog 2 m = e + 1 := ⟨_, Nat.clog_of_two_le one_lt_two hm2⟩
        rw [he, add_one_mul]
        refine (depth_bind_le (d := e * c) fun b => ?_).trans (by omega)
        cases b
        · exact hp₂d.trans (Nat.mul_le_mul_right c (by omega))
        · exact hp₁d.trans (Nat.mul_le_mul_right c (by omega))
      · rw [run_bind]
        cases hb : q.run x y
        · exact hp₂ x y (happend x y (l.take (m / 2)) _ (by rwa [List.take_append_drop])
            (by rw [← hq]; simp [hb]))
        · exact hp₁ x y ((hq x y).1 hb)

/-- **Binary search for a coordinate where a sum drops.** Suppose that for every list of at most
`L` indices, Alice holding `x` and Bob holding `y` can decide with `c` bits whether
`∑ g y < ∑ f x` over the list. Then for every list `l` of at most `L` indices they can find, with
`⌈log₂ |l|⌉ · c` bits, an index `i` with `g y i < f x i` whenever `∑ g y < ∑ f x` over `l`. -/
theorem exists_search_lt (f : X → ι → ℤ) (g : Y → ι → ℤ) (L c : ℕ)
    (hcmp : ∀ l : List ι, l.length ≤ L → ∃ p : Protocol X Y Bool, p.depth ≤ c ∧
      ∀ x y, p.run x y = true ↔ (l.map (g y)).sum < (l.map (f x)).sum)
    (l : List ι) (hl : l.length ≤ L) :
    ∃ p : Protocol X Y (Option ι), p.depth ≤ Nat.clog 2 l.length * c ∧
      ∀ x y, (l.map (g y)).sum < (l.map (f x)).sum → ∃ i ∈ p.run x y, g y i < f x i := by
  obtain ⟨p, hd, hp⟩ := exists_search_append
    (fun x y l => (l.map (g y)).sum < (l.map (f x)).sum) (fun _ _ => by simp)
    (fun x y l₁ l₂ h h₁ => by
      simp only [List.map_append, List.sum_append] at h h₁ ⊢
      omega) L c hcmp l hl
  exact ⟨p, hd, fun x y h => by simpa using hp x y h⟩

end Cslib.Communication.Protocol
