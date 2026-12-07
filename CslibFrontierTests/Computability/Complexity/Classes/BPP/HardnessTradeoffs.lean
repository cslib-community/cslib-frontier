/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.HardnessTradeoffs

/-!
# Tests for `Classes.BPP.HardnessTradeoffs`

Strict `module` client checks exercising the Nisan–Wigderson `ExponentialTimePRG` constructors,
variable-block STV amplification, and the `QP`, `SUBEXP`, `i.o.-PromiseP`, `i.o.-P`, and
`i.o.-NP` derandomization endpoints on concrete parameters and encodings.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.HardnessTradeoffs

open Filter Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-! ### PRG constructor and variable-block STV schedule -/

example {H : Language Bool} (hH : (H : Set (List Bool)) ∈ E encBits)
    (hhard : ∀ᶠ n : ℕ in atTop, IsAverageCaseHard (H.slice n) (2 ^ n)) :
    ∃ (G : List Bool → List Bool) (S : ℕ → ℕ),
      ExponentialTimePRG G S ∧ ∀ᶠ ℓ : ℕ in atTop, S ℓ = 2 ^ (Nat.nthRoot 2 (ℓ / 11) / 5) :=
  exists_exponentialTimePRG_of_isAverageCaseHard hH monotone_id .id' (fun _ => le_rfl)
    tendsto_id hhard

example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    {b : ℕ → ℕ} (hb_mono : Monotone b) (hb_pt : ComputableInPolyTime b encUnary encUnary)
    (hb_top : Tendsto b atTop atTop)
    (h16b : ∀ᶠ N : ℕ in atTop, 16 * b N ≤ N)
    (hN_exp : ∀ᶠ N : ℕ in atTop, N ≤ 2 ^ (b N / 20))
    (h40b : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ 8 * n → 4 * n ≤ N →
      2 ^ (40 * b N) ≤ complexity interpretation (single (L.slice n))) :
    ∃ (H : Language Bool) (σ : ℕ → ℕ),
      (H : Set (List Bool)) ∈ E encBits ∧ Monotone σ ∧
      ComputableInPolyTime σ encUnary encUnary ∧ (∀ N, σ N ≤ N) ∧ Tendsto σ atTop atTop ∧
      (∀ᶠ N : ℕ in atTop, IsAverageCaseHard (H.slice N) (2 ^ σ N)) ∧
      (∀ᶠ N : ℕ in atTop, σ N = b N / 50 - 2) :=
  exists_mem_E_isAverageCaseHard_of_block_schedule hL hb_mono hb_pt hb_top h16b hN_exp h40b

/-! ### `BPP ⊆ QP` and `BPP ⊆ SUBEXP` tradeoffs -/

example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ complexity interpretation (single (L.slice n))) :
    BPP encBits ⊆ ⋃ c : ℕ, DTIME encBits fun n => 2 ^ Nat.log 2 n ^ c :=
  BPP_subset_quasiPoly_of_eventually_two_pow_rpow_le_complexity hL (half_pos zero_lt_one)
    hard encBits

example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) ^ k : ℝ) ≤ complexity interpretation (single (L.slice n))) :
    BPP encUnary ⊆ ⋂ (δ : ℝ) (_ : 0 < δ), DTIME encUnary fun n => 2 ^ ⌈(n : ℝ) ^ δ⌉₊ :=
  BPP_subset_subexp_of_forall_poly_le_complexity hL hard encUnary

/-! ### Infinitely-often `PromiseBPP`, `BPP`, and `MA` tradeoffs -/

example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((1 / 2 : ℝ) * n) ≤ complexity interpretation (single (L.slice n)))
    (Q : PromiseProblem (List Bool)) (hQ : Q ∈ PromiseBPP encBits)
    (hinh : ∀ᶠ N : ℕ in atTop, ∃ a : List Bool, (a ∈ Q.yes ∨ a ∈ Q.no) ∧ a.length = N) :
    Q ∈ InfinitelyOftenPromise encBits (P encBits) :=
  PromiseBPP_subset_ioPromiseP_of_frequently_two_pow_le_complexity hL (half_pos zero_lt_one)
    hard encBits Q hQ hinh

example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((1 / 2 : ℝ) * n) ≤ complexity interpretation (single (L.slice n)))
    (A : Set (List Bool)) (hA : A ∈ BPP encBits) (B : Set (List Bool)) (hB : B ∈ MA encBits) :
    (∃ p : Polynomial ℕ, A ∈ InfinitelyOften encBits (DTIME encBits fun N => p.eval N)) ∧
      B ∈ InfinitelyOften encBits (NP encBits) :=
  ⟨BPP_subset_ioP_encBits_of_frequently_two_pow_le_complexity hL (half_pos zero_lt_one) hard A hA,
    MA_subset_ioNP_encBits_of_frequently_two_pow_le_complexity hL (half_pos zero_lt_one) hard B hB⟩

example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((1 / 2 : ℝ) * n) ≤ complexity interpretation (single (L.slice n)))
    (A : Set ℕ) (hA : A ∈ BPP encUnary) (B : Set ℕ) (hB : B ∈ MA encUnary) :
    (∃ p : Polynomial ℕ, A ∈ InfinitelyOften encUnary (DTIME encUnary fun N => p.eval N)) ∧
      B ∈ InfinitelyOften encUnary (NP encUnary) := by
  have hsurj : ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, (encUnary a).length = N :=
    Eventually.of_forall fun N => ⟨N, by simp [encUnary_apply]⟩
  exact ⟨BPP_subset_ioP_of_frequently_two_pow_le_complexity hL (half_pos zero_lt_one) hard
      encUnary A hA hsurj,
    MA_subset_ioNP_of_frequently_two_pow_le_complexity hL (half_pos zero_lt_one) hard
      encUnary B hB hsurj⟩

end CslibFrontierTests.Computability.Complexity.Classes.BPP.HardnessTradeoffs
