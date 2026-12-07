/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.HardnessTradeoffs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Tactic.NormNum

/-!
# Concrete schedule and boundary witnesses for `Classes.BPP.HardnessTradeoffs`

Exercises non-vacuity of the schedule, block-length, and slice-inhabitation hypotheses of
`Classes.BPP.HardnessTradeoffs`:

* Concrete sub-identity NW schedule `σ(n) = n / 2` and explicit seed-length arithmetic for
  `exists_exponentialTimePRG_of_isAverageCaseHard`.
* Concrete linear STV block schedule `b(N) = N / 16` verifying all monotonicity, unary
  polynomial-time computability, divergence, `16 * b N ≤ N`, and `N ≤ 2 ^ (b N / 20)` hypotheses
  of `exists_mem_E_isAverageCaseHard_of_block_schedule`.
* Concrete encoding slice-inhabitation boundary: `encBits` and `encUnary` satisfy `hsurj`, while
  `encBool` violates `hsurj` and indeed admits `∅ ∈ BPP encBool` with
  `∅ ∉ InfinitelyOften encBool (P encBool)`, showing `hsurj` is genuinely necessary.
* Concrete partial promise problem (`nonEmptyHeadTrue`, omitting `[]`) satisfying `PromiseBPP` and
  slice inhabitation `hinh` for `PromiseBPP_subset_ioPromiseP_of_frequently_two_pow_le_complexity`.
* Concrete `SUBEXP` membership extraction at `δ = 1 / 10` from
  `BPP_subset_subexp_of_forall_poly_le_complexity`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.HardnessTradeoffs

open Filter Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-! ### 1. Concrete NW schedule `σ(n) = n / 2` and STV block schedule `b(N) = N / 16` -/

/-- Concrete NW schedule `σ(n) = n / 2`: verifies monotonicity, unary poly-time computability,
`σ n ≤ n`, and `Tendsto σ atTop atTop`, plus concrete stretch exponent at `ℓ = 1100`. -/
example {H : Language Bool} (hH : (H : Set (List Bool)) ∈ E encBits)
    (hhard : ∀ᶠ n : ℕ in atTop, IsAverageCaseHard (H.slice n) (2 ^ (n / 2))) :
    (Nat.nthRoot 2 (1100 / 11) / 2 / 5 = 1) ∧
    ∃ (G : List Bool → List Bool) (S : ℕ → ℕ),
      ExponentialTimePRG G S ∧
      ∀ᶠ ℓ : ℕ in atTop, S ℓ = 2 ^ ((Nat.nthRoot 2 (ℓ / 11) / 2) / 5) := by
  refine ⟨by decide, exists_exponentialTimePRG_of_isAverageCaseHard hH
    (fun _ _ h => Nat.div_le_div_right h) (ComputableInPolyTime.unary_div_const 2)
    (fun n => Nat.div_le_self n 2)
    (tendsto_atTop.mpr fun m => eventually_atTop.mpr ⟨2 * m, fun n hn => by omega⟩) hhard⟩

/-- Concrete variable-block STV schedule `b(N) = N / 16`: verifies all five schedule hypotheses of
`exists_mem_E_isAverageCaseHard_of_block_schedule`, yielding `σ N = N / 16 / 50 - 2`. -/
example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (h40b : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ 8 * n → 4 * n ≤ N →
      2 ^ (40 * (N / 16)) ≤ complexity interpretation (single (L.slice n))) :
    ∃ (H : Language Bool) (σ : ℕ → ℕ),
      (H : Set (List Bool)) ∈ E encBits ∧ Monotone σ ∧
      ComputableInPolyTime σ encUnary encUnary ∧ (∀ N, σ N ≤ N) ∧ Tendsto σ atTop atTop ∧
      (∀ᶠ N : ℕ in atTop, IsAverageCaseHard (H.slice N) (2 ^ σ N)) ∧
      (∀ᶠ N : ℕ in atTop, σ N = (N / 16) / 50 - 2) := by
  have hb_mono : Monotone (fun N : ℕ => N / 16) := fun _ _ h => Nat.div_le_div_right h
  have hb_pt : ComputableInPolyTime (fun N : ℕ => N / 16) encUnary encUnary :=
    ComputableInPolyTime.unary_div_const 16
  have hb_top : Tendsto (fun N : ℕ => N / 16) atTop atTop :=
    tendsto_atTop.mpr fun m => eventually_atTop.mpr ⟨16 * m, fun N hN => by omega⟩
  have h16b : ∀ᶠ N : ℕ in atTop, 16 * (N / 16) ≤ N :=
    Eventually.of_forall fun N => Nat.mul_div_le N 16
  have hN_exp : ∀ᶠ N : ℕ in atTop, N ≤ 2 ^ ((N / 16) / 20) := by
    refine eventually_atTop.mpr ⟨4160, fun N hN => ?_⟩
    have hdiv : N / 16 / 20 = N / 320 := Nat.div_div_eq_div_mul N 16 20
    rw [hdiv]
    have h13 : 13 ≤ N / 320 := by omega
    have hlt : N ≤ 320 * (N / 320 + 1) := by omega
    have hpow : ∀ k : ℕ, 13 ≤ k → 320 * (k + 1) ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : 13 ≤ m
        · have h := ih hm
          rw [pow_succ]
          omega
        · have : m = 12 := by omega
          subst this
          decide
    exact hlt.trans (hpow (N / 320) h13)
  exact exists_mem_E_isAverageCaseHard_of_block_schedule hL hb_mono hb_pt hb_top h16b hN_exp h40b

/-! ### 2. Encoding slice-inhabitation boundary (`encBool` failure vs `encBits`/`encUnary`) -/

/-- Necessity of `hsurj`: `∅ ∈ BPP encBool`, yet `encBool` encodes every input to length `1`, so
`hsurj` fails and `∅ ∉ InfinitelyOften encBool (P encBool)`. -/
example :
    (∅ : Set Bool) ∈ BPP encBool ∧
    ¬ (∀ᶠ N : ℕ in atTop, ∃ b : Bool, (encBool b).length = N) ∧
    (∅ : Set Bool) ∉ InfinitelyOften encBool (P encBool) := by
  have hBPP : (∅ : Set Bool) ∈ BPP encBool :=
    P_subset_BPP ⟨fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
  refine ⟨hBPP, ?_, ?_⟩
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    obtain ⟨b, hb⟩ := hN (max N 2) (le_max_left _ _)
    have hlen : (encBool b).length = 1 := rfl
    omega
  · rintro ⟨B, -, hio⟩
    obtain ⟨n, hn, ⟨b, hb⟩, -⟩ := (frequently_atTop.mp hio) 2
    have hlen : (encBool b).length = 1 := rfl
    omega

/-- Contrast with `encBits` and `encUnary`: both satisfy `hsurj`, and concrete languages in `BPP`
and `MA` enter `InfinitelyOften enc (P enc)` and `InfinitelyOften enc (NP enc)` directly. -/
example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((1 / 3 : ℝ) * n) ≤ complexity interpretation (single (L.slice n)))
    {A : Set (List Bool)} (hA : A ∈ BPP encBits) {B : Set ℕ} (hB : B ∈ MA encUnary) :
    A ∈ InfinitelyOften encBits (P encBits) ∧ B ∈ InfinitelyOften encUnary (NP encUnary) := by
  have hsurjBits : ∀ᶠ N : ℕ in atTop, ∃ a : List Bool, (encBits a).length = N :=
    Eventually.of_forall fun N => ⟨List.replicate N false, by simp [encBits]⟩
  have hsurjUnary : ∀ᶠ N : ℕ in atTop, ∃ a : ℕ, (encUnary a).length = N :=
    Eventually.of_forall fun N => ⟨N, by simp [encUnary_apply]⟩
  exact ⟨BPP_subset_ioP_of_frequently_two_pow_le_complexity hL (by norm_num) hard
      encBits A hA hsurjBits,
    MA_subset_ioNP_of_frequently_two_pow_le_complexity hL (by norm_num) hard
      encUnary B hB hsurjUnary⟩

/-! ### 3. Concrete partial promise problem and `SUBEXP` exponent extraction -/

/-- A genuinely partial promise problem (`[] ∉ Q.yes ∪ Q.no`) that is in `PromiseBPP encBits` and
inhabits every slice of length `N ≥ 1`. -/
example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((1 / 4 : ℝ) * n) ≤ complexity interpretation (single (L.slice n))) :
    let Q : PromiseProblem (List Bool) :=
      { yes := {x | x ≠ [] ∧ x.headD false = true}
        no := {x | x ≠ [] ∧ x.headD false = false}
        disjoint := by
          rw [Set.disjoint_left]
          intro x ⟨_, h1⟩ ⟨_, h2⟩
          rw [h1] at h2
          exact Bool.noConfusion h2 }
    ([] ∉ Q.yes ∧ [] ∉ Q.no) ∧ Q ∈ InfinitelyOftenPromise encBits (P encBits) := by
  intro Q
  have hQ : Q ∈ PromiseBPP encBits := by
    refine ⟨0, fun p => p.1.headD false, by fun_prop, fun x => ?_⟩
    constructor
    · rintro ⟨_, hhead⟩
      simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, hhead, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
    · rintro ⟨_, hhead⟩
      simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, hhead, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
  have hinh : ∀ᶠ N : ℕ in atTop,
      ∃ a : List Bool, (a ∈ Q.yes ∨ a ∈ Q.no) ∧ (encBits a).length = N := by
    refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    refine ⟨List.replicate N true, Or.inl ⟨?_, ?_⟩, by simp [encBits]⟩
    · intro h
      have := congrArg List.length h
      simp at this
      omega
    · cases N with
      | zero => omega
      | succ m => simp [List.replicate_succ]
  exact ⟨⟨by simp [Q], by simp [Q]⟩,
    PromiseBPP_subset_ioPromiseP_of_frequently_two_pow_le_complexity hL (by norm_num) hard
      encBits Q hQ hinh⟩

/-- `BPP_subset_subexp_of_forall_poly_le_complexity` targets `SUBEXP` directly, yielding concrete
subexponential `DTIME` membership at `δ = 1 / 10`. -/
example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) ^ k : ℝ) ≤ complexity interpretation (single (L.slice n)))
    {A : Set (List Bool)} (hA : A ∈ BPP encBits) :
    A ∈ SUBEXP encBits ∧ A ∈ DTIME encBits (fun n => 2 ^ ⌈(n : ℝ) ^ (1 / 10 : ℝ)⌉₊) := by
  have hsub : A ∈ SUBEXP encBits :=
    BPP_subset_subexp_of_forall_poly_le_complexity hL hard encBits hA
  exact ⟨hsub, (mem_SUBEXP_iff.mp hsub) (1 / 10) (by norm_num)⟩

end CslibFrontierTests.Computability.Complexity.Classes.BPP.HardnessTradeoffs
