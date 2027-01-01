/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.ChainSafe
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pairwise Collision Bound for the Inner CBC Chain

This module proves that for a uniform random function `f0 : BitString m -> BitString m`, any two
distinct messages `M1 != M2` of length at most `L` collide under `saltedCBCChain` with probability
at most `3 * L ^ 2 / 2 ^ m`, and deduces the union bound over any duplicate-free list of messages.

## Main results

* `Cslib.Crypto.AIROM.prob_saltedCBCChain_eq_le`: pairwise inner-CBC collision probability bound.
* `Cslib.Crypto.AIROM.prob_saltedCBCChain_not_nodup_le`: union bound for a list of distinct
  messages of length at most `L`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section ChainCollision

variable {m : ℕ}

private theorem saltedCBCChain_append (f0 : BitString m → BitString m)
    (c : BitString m) (a b : List (BitString m)) :
    saltedCBCChain (fun x => f0 x.2) c (a ++ b) =
      saltedCBCChain (fun x => f0 x.2) (saltedCBCChain (fun x => f0 x.2) c a) b := by
  induction a generalizing c with
  | nil => rfl
  | cons y ys ih => exact ih (f0 (c + y))

private theorem chainSafe_prefix_bound {p : List (BitString m)}
    (targets : Finset (BitString m)) (ht : 1 ≤ targets.card)
    (cont : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool)
    {B : ℝ} (hB : 0 ≤ B) (hnone : cont none = pure true)
    (hcont : ∀ (c' : BitString m) (J' : Finset (BitString m)) (z' : BitString m → BitString m),
      J'.card = p.length → c' = c' → (∀ t ∈ targets, c' + t ∉ J') →
      cylinderAcc (uniformOracle (BitString m) (BitString m)) J' z' (cont (some (c', J'))) ≤
        B / (2 ^ m : ℝ) ^ J'.card) :
    Pr[evalAgainstOracle (uniformOracle (BitString m) (BitString m))
        (chainSafeRun ∅ targets ∅ ∅ 0 p >>= cont)] ≤
      B + ((p.length * p.length * targets.card : ℕ) : ℝ) / (2 ^ m : ℝ) := by
  cases p with
  | nil =>
    have h0 : chainSafeRun ∅ targets ∅ ∅ (0 : BitString m) [] >>= cont = cont (some (0, ∅)) := by
      simp [chainSafeRun_nil]
    rw [h0, ← cylinderAcc_empty (z := fun _ => 0)]
    simpa using hcont 0 ∅ (fun _ => 0) rfl rfl (by simp)
  | cons x xs =>
    have h := cylinderAcc_chainSafeRun_bind_le ∅ targets ∅ cont hB hnone ∅ (fun _ => 0) 0
      (x :: xs) x xs rfl (by simp) (by simp)
      (fun c' J' z' _ hcard _ _ htg => hcont c' J' z' (by simpa using hcard) rfl htg)
      (Finset.disjoint_empty_left _)
    simp only [cylinderAcc_empty, Finset.card_empty, zero_add, add_zero, pow_zero, div_one,
      max_eq_right ht] at h
    refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity)))
    have hnat : ((x :: xs).length - 1) * (x :: xs).length * targets.card +
        targets.card * (x :: xs).length =
        (x :: xs).length * (x :: xs).length * targets.card := by
      set r := (x :: xs).length
      have hr : 1 ≤ r := Nat.succ_pos _
      calc (r - 1) * r * targets.card + targets.card * r
          = ((r - 1) + 1) * r * targets.card := by ring
        _ = r * r * targets.card := by rw [Nat.sub_add_cancel hr]
    exact_mod_cast hnat.le

private theorem prob_set_le_eval_of_run_true {S : Set (BitString m → BitString m)}
    (prog : ProbOracleComp (fun _ : BitString m => BitString m) Bool)
    (h : ∀ f0 ∈ S, prog.run (fun x => pure (f0 x)) = pure true) :
    Pr[uniformOracle (BitString m) (BitString m), S] ≤
      Pr[evalAgainstOracle (uniformOracle (BitString m) (BitString m)) prog] := by
  classical
  rw [Probability.PMF.toOuterMeasure_apply_toReal, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal]
  refine Finset.sum_le_sum fun f0 _ => ?_
  by_cases hf : f0 ∈ S
  · rw [ite_eq_left hf, h f0 hf, ProbComp.eval_pure]
    simp
  · rw [ite_eq_right hf]
    exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem prob_chain_prefix_eq_le {p : List (BitString m)} {b : BitString m}
    {s₂' : List (BitString m)} {L : ℕ} (hpL2 : p.length + (b :: s₂').length ≤ L) :
    Pr[uniformOracle (BitString m) (BitString m),
        {f0 | saltedCBCChain (fun x => f0 x.2) 0 p =
          saltedCBCChain (fun x => f0 x.2) 0 (p ++ b :: s₂')}] ≤
      (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  let cont₂ : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool
    | none => pure true | some _ => pure false
  let cont₁ : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool
    | none => pure true
    | some (c_p, J_p) => chainSafeRun ∅ ∅ {c_p} J_p c_p (b :: s₂') >>= cont₂
  have hprob_le := prob_set_le_eval_of_run_true
    (S := {f0 | saltedCBCChain (fun x => f0 x.2) 0 p =
      saltedCBCChain (fun x => f0 x.2) 0 (p ++ b :: s₂')})
    (chainSafeRun ∅ {b} ∅ ∅ 0 p >>= cont₁) fun f0 heq => by
    obtain ⟨o₁, ho₁⟩ := chainSafeRun_run_exists f0 ∅ {b} ∅ ∅ 0 p
    rw [run_bind, ho₁]
    cases o₁ with
    | none => simp [cont₁]
    | some pair =>
      obtain ⟨hc_p, _, _, _, _, _⟩ := chainSafeRun_run_some_spec f0 ∅ {b} ∅ ∅ 0 p pair.1 pair.2
        (Finset.disjoint_empty_left _) ho₁
      obtain ⟨o₂, ho₂⟩ := chainSafeRun_run_exists f0 ∅ ∅ {pair.1} pair.2 pair.1 (b :: s₂')
      simp only [pure_bind, cont₁, run_bind, ho₂]
      cases o₂ with
      | none => simp [cont₂]
      | some pair₂ =>
        obtain ⟨hc₂, _, _, _, hex, _⟩ := chainSafeRun_run_some_spec f0 ∅ ∅ {pair.1} pair.2 pair.1
          (b :: s₂') pair₂.1 pair₂.2 (Finset.disjoint_empty_right _) ho₂
        exact absurd (by
          simp only [Finset.mem_singleton, hc₂, hc_p]
          exact Eq.symm (by simpa only [Set.mem_ofPred_eq, saltedCBCChain_append] using heq)) hex
  set B₂ : ℝ := (((((b :: s₂').length - 1) * L + 1 : ℕ) : ℝ)) / (2 ^ m : ℝ)
  have h1 := chainSafe_prefix_bound (p := p) {b} (by simp) cont₁ (B := B₂)
    (by positivity) rfl fun c_p J_p z_p hcard _ htg => by
      refine (cylinderAcc_chainSafeRun_bind_le ∅ ∅ {c_p} cont₂ (B := 0) le_rfl rfl
        J_p z_p c_p (b :: s₂') b s₂' rfl (htg b (by simp)) (by simp)
        (fun _ _ _ _ _ _ _ _ => by simp [cont₂, cylinderAcc_pure_false])
        (Finset.disjoint_empty_right _)).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      simp only [zero_add, Finset.card_empty, add_zero, Finset.card_singleton, hcard]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by
        simp only [Nat.max_eq_left (Nat.zero_le 1), mul_one, zero_mul, add_zero]
        nlinarith : ((b :: s₂').length - 1) * (p.length + (b :: s₂').length) * max 1 0 +
          0 * (p.length + (b :: s₂').length) + 1 ≤ ((b :: s₂').length - 1) * L + 1)
  refine hprob_le.trans (h1.trans ?_)
  dsimp only [B₂]
  simp only [Finset.card_singleton, mul_one, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hnat : ((b :: s₂').length - 1) * L + 1 + p.length * p.length ≤ 3 * L * L := by
    have hsub : (b :: s₂').length = ((b :: s₂').length - 1) + 1 := by simp
    nlinarith [hpL2]
  have hreal : ((((b :: s₂').length - 1) * L + 1 : ℕ) : ℝ) + ((p.length * p.length : ℕ) : ℝ) ≤
      ((3 * L * L : ℕ) : ℝ) := by exact_mod_cast hnat
  refine hreal.trans_eq ?_
  push_cast
  ring

private theorem prob_chain_branch_run_true {p : List (BitString m)} {a b : BitString m}
    {s₁' s₂' : List (BitString m)} (f0 : BitString m → BitString m)
    (heq : saltedCBCChain (fun x => f0 x.2) 0 (p ++ a :: s₁') =
      saltedCBCChain (fun x => f0 x.2) 0 (p ++ b :: s₂')) :
    let cont₃ : Option (BitString m × Finset (BitString m)) →
        ProbOracleComp (fun _ : BitString m => BitString m) Bool :=
      fun | none => pure true | some _ => pure false
    let cont₂ c_p : Option (BitString m × Finset (BitString m)) →
        ProbOracleComp (fun _ : BitString m => BitString m) Bool :=
      fun | none => pure true | some (c₁, J₁) => chainSafeRun ∅ ∅ {c₁} J₁ c_p (b :: s₂') >>= cont₃
    let cont₁ : Option (BitString m × Finset (BitString m)) →
        ProbOracleComp (fun _ : BitString m => BitString m) Bool :=
      fun
        | none => pure true
        | some (c_p, J_p) => chainSafeRun {c_p + b} ∅ ∅ J_p c_p (a :: s₁') >>= cont₂ c_p
    (chainSafeRun ∅ {a, b} ∅ ∅ 0 p >>= cont₁).run (fun x => pure (f0 x)) = pure true := by
  intro cont₃ cont₂ cont₁
  obtain ⟨o₁, ho₁⟩ := chainSafeRun_run_exists f0 ∅ {a, b} ∅ ∅ 0 p
  rw [run_bind, ho₁]
  cases o₁ with
  | none => simp [cont₁]
  | some p₁ =>
    obtain ⟨hc₁p, _, _, _, _, htg⟩ := chainSafeRun_run_some_spec f0 ∅ {a, b} ∅ ∅ 0 p p₁.1 p₁.2
      (Finset.disjoint_empty_left _) ho₁
    obtain ⟨o₂, ho₂⟩ := chainSafeRun_run_exists f0 {p₁.1 + b} ∅ ∅ p₁.2 p₁.1 (a :: s₁')
    simp only [pure_bind, cont₁, run_bind, ho₂]
    cases o₂ with
    | none => simp [cont₂]
    | some p₂ =>
      obtain ⟨hc₁, _, _, _, _, _⟩ := chainSafeRun_run_some_spec f0 {p₁.1 + b} ∅ ∅ p₁.2 p₁.1
        (a :: s₁') p₂.1 p₂.2 (Finset.disjoint_singleton_right.mpr (htg b (by simp))) ho₂
      obtain ⟨o₃, ho₃⟩ := chainSafeRun_run_exists f0 ∅ ∅ {p₂.1} p₂.2 p₁.1 (b :: s₂')
      simp only [pure_bind, cont₂, run_bind, ho₃]
      cases o₃ with
      | none => simp [cont₃]
      | some p₃ =>
        obtain ⟨hc₂, _, _, _, hex, _⟩ := chainSafeRun_run_some_spec f0 ∅ ∅ {p₂.1} p₂.2 p₁.1
          (b :: s₂') p₃.1 p₃.2 (Finset.disjoint_empty_right _) ho₃
        exact absurd (by
          simp only [Finset.mem_singleton, hc₁, hc₂, hc₁p]
          exact Eq.symm (by simpa only [saltedCBCChain_append] using heq)) hex

private theorem chain_branch_arith {r s₁len s₂len L m : ℕ}
    (h1' : 1 ≤ s₁len) (h2' : 1 ≤ s₂len)
    (hpL1 : r + s₁len ≤ L) (hpL2 : r + s₂len ≤ L) :
    (((s₂len - 1) * (r + s₁len + s₂len) + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) +
        (((s₁len - 1) * (r + s₁len + 1) : ℕ) : ℝ) / (2 ^ m : ℝ) +
        ((r * r * 2 : ℕ) : ℝ) / (2 ^ m : ℝ) ≤
      (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  simp only [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hnat : (s₂len - 1) * (r + s₁len + s₂len) + 1 + (s₁len - 1) * (r + s₁len + 1) +
      r * r * 2 ≤ 3 * L * L := by
    have hs1 : s₁len = (s₁len - 1) + 1 := by omega
    have hs2 : s₂len = (s₂len - 1) + 1 := by omega
    nlinarith [hpL1, hpL2]
  have hreal : (((s₂len - 1) * (r + s₁len + s₂len) + 1 : ℕ) : ℝ) +
      (((s₁len - 1) * (r + s₁len + 1) : ℕ) : ℝ) + ((r * r * 2 : ℕ) : ℝ) ≤
      ((3 * L * L : ℕ) : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact_mod_cast hnat
  exact hreal.trans_eq (by
    push_cast
    ring)

private theorem prob_chain_branch_eq_le {p : List (BitString m)} {a b : BitString m}
    {s₁' s₂' : List (BitString m)} {L : ℕ} (hab : a ≠ b)
    (hpL1 : p.length + (a :: s₁').length ≤ L) (hpL2 : p.length + (b :: s₂').length ≤ L) :
    Pr[uniformOracle (BitString m) (BitString m),
        {f0 | saltedCBCChain (fun x => f0 x.2) 0 (p ++ a :: s₁') =
          saltedCBCChain (fun x => f0 x.2) 0 (p ++ b :: s₂')}] ≤
      (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  let cont₃ : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool :=
    fun | none => pure true | some _ => pure false
  let cont₂ c_p : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool :=
    fun | none => pure true | some (c₁, J₁) => chainSafeRun ∅ ∅ {c₁} J₁ c_p (b :: s₂') >>= cont₃
  let cont₁ : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool :=
    fun
      | none => pure true
      | some (c_p, J_p) => chainSafeRun {c_p + b} ∅ ∅ J_p c_p (a :: s₁') >>= cont₂ c_p
  have hprob_le := prob_set_le_eval_of_run_true
    (S := {f0 | saltedCBCChain (fun x => f0 x.2) 0 (p ++ a :: s₁') =
      saltedCBCChain (fun x => f0 x.2) 0 (p ++ b :: s₂')})
    (chainSafeRun ∅ {a, b} ∅ ∅ 0 p >>= cont₁) fun f0 heq =>
      prob_chain_branch_run_true f0 heq
  set r := p.length
  set s₁len := (a :: s₁').length
  set s₂len := (b :: s₂').length
  set B₃ : ℝ := (((s₂len - 1) * (r + s₁len + s₂len) + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)
  set B₂ : ℝ := B₃ + (((s₁len - 1) * (r + s₁len + 1) : ℕ) : ℝ) / (2 ^ m : ℝ)
  have h1 := chainSafe_prefix_bound (p := p) {a, b} (by
      rw [Finset.card_pair hab]
      omega) cont₁ (B := B₂)
    (by positivity) rfl fun c_p J_p z_p hcard _ htg => by
      have hne_ab : c_p + a ∉ ({c_p + b} : Finset (BitString m)) := fun h =>
        hab (add_left_cancel (Finset.mem_singleton.mp h))
      refine (cylinderAcc_chainSafeRun_bind_le {c_p + b} ∅ ∅ (cont₂ c_p) (B := B₃)
        (by positivity) rfl J_p z_p c_p (a :: s₁') a s₁' rfl (htg a (by simp)) hne_ab
        (fun c₁ J₁ z₁ _ hcard₁ hdisj₁ _ _ => by
          refine (cylinderAcc_chainSafeRun_bind_le ∅ ∅ {c₁} cont₃ (B := 0) le_rfl rfl
            J₁ z₁ c_p (b :: s₂') b s₂' rfl (Finset.disjoint_singleton_right.mp hdisj₁) (by simp)
            (fun _ _ _ _ _ _ _ _ => by simp [cont₃, cylinderAcc_pure_false])
            (Finset.disjoint_empty_right _)).trans (div_le_div_of_nonneg_right ?_ (by positivity))
          simp [B₃, r, s₁len, s₂len, hcard₁, hcard])
        (Finset.disjoint_singleton_right.mpr (htg b (by simp)))).trans
        (div_le_div_of_nonneg_right ?_ (by positivity))
      simp [B₂, r, s₁len, hcard]
  refine hprob_le.trans (h1.trans ?_)
  rw [Finset.card_pair hab]
  exact chain_branch_arith (Nat.succ_pos _) (Nat.succ_pos _) hpL1 hpL2

private theorem prob_chain_split_eq_le {p s₁ s₂ : List (BitString m)} {L : ℕ}
    (hpL : p.length + s₁.length ≤ L) (hpL2 : p.length + s₂.length ≤ L)
    (hcase : (∃ b s₂', s₁ = [] ∧ s₂ = b :: s₂') ∨
      (∃ a b s₁' s₂', a ≠ b ∧ s₁ = a :: s₁' ∧ s₂ = b :: s₂')) :
    Pr[uniformOracle (BitString m) (BitString m),
        {f0 | saltedCBCChain (fun x => f0 x.2) 0 (p ++ s₁) =
          saltedCBCChain (fun x => f0 x.2) 0 (p ++ s₂)}] ≤
      (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  rcases hcase with ⟨b, s₂', rfl, rfl⟩ | ⟨a, b, s₁', s₂', hab, rfl, rfl⟩
  · simpa only [List.append_nil] using prob_chain_prefix_eq_le hpL2
  · exact prob_chain_branch_eq_le hab hpL hpL2

private theorem list_split_common_prefix {α : Type*} :
    ∀ (l₁ l₂ : List α), l₁ ≠ l₂ →
      ∃ (p s₁ s₂ : List α), l₁ = p ++ s₁ ∧ l₂ = p ++ s₂ ∧
        ((∃ b s₂', s₁ = [] ∧ s₂ = b :: s₂') ∨
         (∃ a s₁', s₂ = [] ∧ s₁ = a :: s₁') ∨
         (∃ a b s₁' s₂', a ≠ b ∧ s₁ = a :: s₁' ∧ s₂ = b :: s₂'))
  | [], [], h => absurd rfl h
  | [], b :: s₂', _ => ⟨[], [], b :: s₂', rfl, rfl, Or.inl ⟨b, s₂', rfl, rfl⟩⟩
  | a :: s₁', [], _ => ⟨[], a :: s₁', [], rfl, rfl, Or.inr (Or.inl ⟨a, s₁', rfl, rfl⟩)⟩
  | a :: s₁', b :: s₂', h => by
    classical
    by_cases hab : a = b
    · subst hab
      obtain ⟨p, t₁, t₂, h1, h2, hcase⟩ := list_split_common_prefix s₁' s₂'
        (fun he => h (by rw [he]))
      exact ⟨a :: p, t₁, t₂, by simp [h1], by simp [h2], hcase⟩
    · exact ⟨[], a :: s₁', b :: s₂', rfl, rfl, Or.inr (Or.inr ⟨a, b, s₁', s₂', hab, rfl, rfl⟩)⟩

/-- **Pairwise Inner-CBC Collision Bound.** Under a uniform random function
`f0 : BitString m -> BitString m`, any two distinct messages `M1 != M2` of length at most `L`
collide under `saltedCBCChain` with probability at most `3 * L ^ 2 / 2 ^ m`. -/
public theorem prob_saltedCBCChain_eq_le {L : ℕ} {M₁ M₂ : List (BitString m)}
    (hne : M₁ ≠ M₂) (hL₁ : M₁.length ≤ L) (hL₂ : M₂.length ≤ L) :
    Pr[uniformOracle (BitString m) (BitString m),
        {f0 | saltedCBCChain (fun x => f0 x.2) 0 M₁ = saltedCBCChain (fun x => f0 x.2) 0 M₂}] ≤
      (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  obtain ⟨p, s₁, s₂, rfl, rfl, hcase⟩ := list_split_common_prefix M₁ M₂ hne
  rw [List.length_append] at hL₁ hL₂
  rcases hcase with h1 | ⟨a, s₁', rfl, rfl⟩ | h3
  · exact prob_chain_split_eq_le hL₁ hL₂ (Or.inl h1)
  · have hsym : {f0 : BitString m → BitString m |
        saltedCBCChain (fun x => f0 x.2) 0 (p ++ a :: s₁') =
          saltedCBCChain (fun x => f0 x.2) 0 (p ++ [])} =
        {f0 | saltedCBCChain (fun x => f0 x.2) 0 (p ++ []) =
          saltedCBCChain (fun x => f0 x.2) 0 (p ++ a :: s₁')} :=
      Set.ext fun _ => eq_comm
    rw [hsym]
    exact prob_chain_split_eq_le hL₂ hL₁ (Or.inl ⟨a, s₁', rfl, rfl⟩)
  · exact prob_chain_split_eq_le hL₁ hL₂ (Or.inr h3)

private theorem not_nodup_map_le_sum_pairs {α β : Type*} [DecidableEq β]
    (g : α → β) :
    ∀ (l : List α), (if (l.map g).Nodup then (0 : ℝ) else 1) ≤
      ∑ i : Fin l.length, ∑ j : Fin l.length,
        if i < j ∧ g (l.get i) = g (l.get j) then (1 : ℝ) else 0
  | [] => by simp
  | a :: as => by
    by_cases hnd : ((a :: as).map g).Nodup
    · rw [ite_eq_left hnd]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    · rw [ite_eq_right hnd]
      rw [List.map_cons, List.nodup_cons] at hnd
      push Not at hnd
      by_cases hmem : g a ∈ as.map g
      · obtain ⟨b, hb, hgb⟩ := List.mem_map.mp hmem
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
        have h1 : (1 : ℝ) =
            (if (⟨0, Nat.succ_pos _⟩ : Fin (a :: as).length) < j.succ ∧
              g ((a :: as).get ⟨0, Nat.succ_pos _⟩) = g ((a :: as).get j.succ)
             then (1 : ℝ) else 0) := by
          simp [Fin.succ_pos, hgb.symm]
        exact h1.trans_le <|
          (Finset.single_le_sum (f := fun j' : Fin (a :: as).length =>
            if (⟨0, Nat.succ_pos _⟩ : Fin (a :: as).length) < j' ∧
              g ((a :: as).get ⟨0, Nat.succ_pos _⟩) = g ((a :: as).get j')
            then (1 : ℝ) else 0) (fun _ _ => by positivity) (Finset.mem_univ j.succ)).trans
          (Finset.single_le_sum (f := fun i' : Fin (a :: as).length =>
            ∑ j' : Fin (a :: as).length,
              if i' < j' ∧ g ((a :: as).get i') = g ((a :: as).get j')
              then (1 : ℝ) else 0) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (Finset.mem_univ (⟨0, Nat.succ_pos _⟩ : Fin (a :: as).length)))
      · have hnot : ¬ (as.map g).Nodup := hnd hmem
        refine (ite_eq_right hnot ▸ not_nodup_map_le_sum_pairs g as).trans ?_
        change _ ≤ ∑ i : Fin (as.length + 1), ∑ j : Fin (as.length + 1),
          if i < j ∧ g ((a :: as).get i) = g ((a :: as).get j) then (1 : ℝ) else 0
        rw [Fin.sum_univ_succ]
        refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => by positivity) ?_
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Fin.sum_univ_succ]
        refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun j _ => ?_)
        simp [Fin.succ_lt_succ_iff]

private theorem sum_fin_lt_eq_choose_two :
    ∀ n : ℕ, (∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ℕ) else 0) = n.choose 2
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_succ]
    have h0 : (∑ j : Fin (n + 1), if (0 : Fin (n + 1)) < j then (1 : ℕ) else 0) = n := by
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_pos]
    have hrest : (∑ i : Fin n, ∑ j : Fin (n + 1), if i.succ < j then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]
    rw [h0, hrest, sum_fin_lt_eq_choose_two n, Nat.choose_succ_succ n 1, Nat.choose_one_right]

private theorem prob_saltedCBCChain_not_nodup_le_sum (msgs : List (List (BitString m))) :
    ∑ f0 : BitString m → BitString m,
        (uniformOracle (BitString m) (BitString m) f0).toReal *
          (if (msgs.map (saltedCBCChain (fun x => f0 x.2) 0)).Nodup then (0 : ℝ) else 1) ≤
      ∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
        if i < j then
          Pr[uniformOracle (BitString m) (BitString m),
            {f0 | saltedCBCChain (fun x => f0 x.2) 0 (msgs.get i) =
              saltedCBCChain (fun x => f0 x.2) 0 (msgs.get j)}]
        else 0 := by
  calc _ ≤ ∑ f0 : BitString m → BitString m,
          (uniformOracle (BitString m) (BitString m) f0).toReal *
            ∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
              if i < j ∧ saltedCBCChain (fun x => f0 x.2) 0 (msgs.get i) =
                saltedCBCChain (fun x => f0 x.2) 0 (msgs.get j) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun f0 _ => mul_le_mul_of_nonneg_left
          (not_nodup_map_le_sum_pairs (fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms) msgs)
          ENNReal.toReal_nonneg
    _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · rw [ite_eq_left hij, Probability.PMF.toOuterMeasure_apply_toReal]
          exact Finset.sum_congr rfl fun f0 _ => by simp [hij]
        · simp [hij]

/-- **Multi-Message Inner-CBC Collision Union Bound.** For any duplicate-free list of messages of
length at most `L`, the probability that any two collide under `saltedCBCChain` for a uniform
`f0 : BitString m -> BitString m` is at most `(msgs.length.choose 2) * 3 * L ^ 2 / 2 ^ m`. -/
public theorem prob_saltedCBCChain_not_nodup_le {L : ℕ} {msgs : List (List (BitString m))}
    (hnd : msgs.Nodup) (hL : ∀ ms ∈ msgs, ms.length ≤ L) :
    ∑ f0 : BitString m → BitString m,
        (uniformOracle (BitString m) (BitString m) f0).toReal *
          (if (msgs.map (saltedCBCChain (fun x => f0 x.2) 0)).Nodup then (0 : ℝ) else 1) ≤
      ((msgs.length.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  refine (prob_saltedCBCChain_not_nodup_le_sum msgs).trans ?_
  calc ∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
          (if i < j then
            Pr[uniformOracle (BitString m) (BitString m),
              {f0 | saltedCBCChain (fun x => f0 x.2) 0 (msgs.get i) =
                saltedCBCChain (fun x => f0 x.2) 0 (msgs.get j)}]
          else 0)
      ≤ ∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
          if i < j then (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) else 0 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          split_ifs with hij
          · exact prob_saltedCBCChain_eq_le
              (fun he => hij.ne ((List.nodup_iff_injective_get.mp hnd) he))
              (hL _ (List.get_mem _ _)) (hL _ (List.get_mem _ _))
          · exact le_rfl
    _ = ((msgs.length.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
        have hcard : (∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
            if i < j then (1 : ℝ) else 0) = ((msgs.length.choose 2 : ℕ) : ℝ) := by
          exact_mod_cast sum_fin_lt_eq_choose_two msgs.length
        have hfactor : (∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
            if i < j then (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) else 0) =
            (∑ i : Fin msgs.length, ∑ j : Fin msgs.length, if i < j then (1 : ℝ) else 0) *
              ((3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hfactor, hcard]
        ring

end ChainCollision

end Cslib.Crypto.AIROM
