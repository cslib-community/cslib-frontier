/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.AffinePlaneAndBCHReadK
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Balanced-Rectangle Alphabet Barrier and Affine-Plane / BCH Read-`k` Lower Bounds

Ordinary-`import` client tests (no `import all`, zero exported declarations, zero `native_decide`,
zero `sorry`) verifying:
* Concrete `BalancedRectangle` witnesses for `exists_balancedRectangle_subset_card_le` over `Bool`
  and `Fin 3`;
* Concrete computable evaluations of `affinePlaneQuadForm` at primes `p = 2, 3, 5`;
* Superlinear-regime sanity checks for `affinePlaneQuadForm_readK_nbp_log_lower_bound`
  (`k = 1`, `p = 1048583 > 2 ^ 20`), `affinePlaneQuadForm_oblivious_timeSpace_log_lower_bound`
  (parametric `2 ^ 48 ≤ p`, `P.size ≤ 2 ^ 200` with infinite-prime witness, deducing `p ^ 2 < T`),
  `logExpanderWalkPower` vs. `expanderWalkPower`, `expanderWalkQuadForm_logPower_*`, and binary BCH
  codes (`d = 3, t = 1` Hamming `[7, 4, 3]` parameters and `k = 1, a = 7, d = 29` superlinear
  exponential regime);
* Standard-axiom `#guard_msgs (whitespace := lax) in #print axioms` checks for all 13 public
  theorems (`propext`, `Classical.choice`, `Quot.sound` only).
-/

open Finset Cslib.BranchingPrograms

/-! ### Concrete `BalancedRectangle` alphabet-barrier witnesses -/

/-- Over `Bool` with `m = 4, s' = 1` and `W = univ` (`#W = 16`), the barrier produces a balanced
`1`-rectangle `R` with `R.left.card = 1`, `R.right.card = 1`, and `4 ≤ R.toSet.ncard`. -/
example :
    ∃ R : BalancedRectangle 4 Bool 1,
      R.left.card = 1 ∧ R.right.card = 1 ∧ 4 ≤ R.toSet.ncard := by
  obtain ⟨R, hL, hR, _, hcard⟩ :=
    exists_balancedRectangle_subset_card_le (α := Bool) (m := 4) (s' := 1) (by decide) univ
  refine ⟨R, hL, hR, ?_⟩
  have h1 : (univ : Finset (Fin 4 → Bool)).card = 16 := by decide
  have h2 : Fintype.card Bool ^ (2 * 1) = 4 := by decide
  rw [h1, h2] at hcard
  omega

/-- Over `Fin 3` with `m = 4, s' = 1` and a 2-element set `W`, the barrier extracts a nonempty
balanced `1`-rectangle inside `W`. -/
example :
    let W : Finset (Fin 4 → Fin 3) := {fun _ => 0, fun _ => 1}
    ∃ R : BalancedRectangle 4 (Fin 3) 1,
      R.left.card = 1 ∧ R.right.card = 1 ∧ R.toSet ⊆ (W : Set (Fin 4 → Fin 3)) ∧
      1 ≤ R.toSet.ncard := by
  intro W
  obtain ⟨R, hL, hR, hsub, hcard⟩ :=
    exists_balancedRectangle_subset_card_le (α := Fin 3) (m := 4) (s' := 1) (by decide) W
  have hW_pos : 1 ≤ W.card := by decide
  refine ⟨R, hL, hR, hsub, ?_⟩
  by_contra h0
  have hzero : R.toSet.ncard = 0 := by omega
  rw [hzero, mul_zero] at hcard
  omega

/-! ### Concrete computable evaluations of `affinePlaneQuadForm` at `p = 2, 3, 5` -/

/-- At `p = 2` (`m = 4`), `affinePlaneQuadForm 2` vanishes on `0` and evaluates to `true` on the
adjacent pair `{0, 2}` corresponding to `(0, 0) ~ (1, 0)`. -/
example :
    affinePlaneQuadForm 2 (fun _ => false) = false ∧
    affinePlaneQuadForm 2 (fun i => decide (i.val = 0 ∨ i.val = 2)) = true ∧
    affinePlaneQuadForm 2 (fun i => decide (i.val = 0 ∨ i.val = 1)) = false := by
  decide

/-- At `p = 3` (`m = 9`), `affinePlaneQuadForm 3` vanishes on `0` and on the non-edge `{0, 1}`,
and evaluates to `true` on the affine-plane edge `{0, 3}` (`(0, 0) ~ (1, 0)`). -/
example :
    affinePlaneQuadForm 3 (fun _ => false) = false ∧
    affinePlaneQuadForm 3 (fun i => decide (i.val = 0 ∨ i.val = 3)) = true ∧
    affinePlaneQuadForm 3 (fun i => decide (i.val = 0 ∨ i.val = 1)) = false := by
  decide

/-- At `p = 5` (`m = 25`), `affinePlaneQuadForm 5` vanishes on `0` and on the non-edge `{0, 1}`,
and evaluates to `true` on the affine-plane edge `{0, 5}` (`(0, 0) ~ (1, 0)`). -/
example :
    affinePlaneQuadForm 5 (fun _ => false) = false ∧
    affinePlaneQuadForm 5 (fun i => decide (i.val = 0 ∨ i.val = 5)) = true ∧
    affinePlaneQuadForm 5 (fun i => decide (i.val = 0 ∨ i.val = 1)) = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [affinePlaneQuadForm_apply]
  · rw [affinePlaneQuadForm_apply]
    have hfilt :
        (univ.filter fun uv : Fin (5 ^ 2) × Fin (5 ^ 2) =>
          uv.1 < uv.2 ∧ decide (uv.1.val = 0 ∨ uv.1.val = 5) = true ∧
          decide (uv.2.val = 0 ∨ uv.2.val = 5) = true ∧
          ((uv.2.val % 5 : ℕ) : ZMod 5) =
            ((uv.1.val / 5 : ℕ) : ZMod 5) * ((uv.2.val / 5 : ℕ) : ZMod 5) -
              ((uv.1.val % 5 : ℕ) : ZMod 5)) = {(⟨0, by omega⟩, ⟨5, by omega⟩)} := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq,
        decide_eq_true_eq, Fin.ext_iff, Fin.lt_def]
      constructor
      · rintro ⟨hlt, hu | hu, hv | hv, _⟩ <;> omega
      · rintro ⟨hu, hv⟩
        simp [hu, hv]
    rw [hfilt, card_singleton]
    rfl
  · rw [affinePlaneQuadForm_apply]
    have hfilt :
        (univ.filter fun uv : Fin (5 ^ 2) × Fin (5 ^ 2) =>
          uv.1 < uv.2 ∧ decide (uv.1.val = 0 ∨ uv.1.val = 1) = true ∧
          decide (uv.2.val = 0 ∨ uv.2.val = 1) = true ∧
          ((uv.2.val % 5 : ℕ) : ZMod 5) =
            ((uv.1.val / 5 : ℕ) : ZMod 5) * ((uv.2.val / 5 : ℕ) : ZMod 5) -
              ((uv.1.val % 5 : ℕ) : ZMod 5)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨u, v⟩ h
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, Fin.lt_def] at h
      rcases h with ⟨hlt, hu | hu, hv | hv, heq⟩
      · omega
      · rw [hu, hv] at heq
        exact absurd heq (by decide)
      · omega
      · omega
    rw [hfilt, card_empty]
    rfl

/-! ### Concrete threshold and superlinear-regime sanity checks -/

/-- Superlinear read-`1` NBP regime for `affinePlaneQuadForm`: at prime `p = 1048583 > 2 ^ 20`
(`m = p ^ 2 < 2 ^ 41`), `Nat.log 2 (1048583 / 64) = 14 > 13 = 4 * 1 + 9`, so any syntactic
read-`1` NBP computing `affinePlaneQuadForm 1048583` satisfies `2 ^ 63 ≤ P.wireCount`, strictly
beating the input length `m = 1048583 ^ 2`. -/
example {n : ℕ} (P : NBP (Fin (1048583 ^ 2)) Bool n) (hread : P.IsReadK 1)
    (hcomp : ∀ x, P.Accepts x ↔ affinePlaneQuadForm 1048583 x = true) :
    2 ^ 63 ≤ P.wireCount ∧ 1048583 ^ 2 < P.wireCount := by
  have : Fact (Nat.Prime 1048583) := ⟨by norm_num⟩
  have hwire : 2 ^ 63 ≤ P.wireCount := by
    by_contra hlt
    have hS : P.wireCount + 1 ≤ 2 ^ 63 := by omega
    have hlb := affinePlaneQuadForm_readK_nbp_log_lower_bound P le_rfl hread hS hcomp
    have hlog : 14 ≤ Nat.log 2 (1048583 / (63 + 1)) :=
      (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega)).mpr (by norm_num)
    omega
  have hlt : 1048583 ^ 2 < 2 ^ 63 := by norm_num
  exact ⟨hwire, by omega⟩

/-- Companion non-vacuity witness for the oblivious prime regime: infinitely many primes satisfy
`2 ^ 48 ≤ p`. -/
example (N : ℕ) : ∃ p, N ≤ p ∧ 2 ^ 48 ≤ p ∧ Nat.Prime p := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N (2 ^ 48))
  exact ⟨p, le_trans (le_max_left _ _) hp_ge, le_trans (le_max_right _ _) hp_ge, hp_prime⟩

/-- Superlinear oblivious time–space regime for `affinePlaneQuadForm`: for every prime
`p ≥ 2 ^ 48` (`m = p ^ 2 ≥ 2 ^ 96`), any oblivious deterministic branching program of size
`P.size ≤ 2 ^ 200` (achieved for `2 ^ 48 ≤ p < 2 ^ 49` by the width-`4` edge-scan oblivious
program of size `≤ 4 * p ^ 3 < 2 ^ 150 < 2 ^ 200`) computing `affinePlaneQuadForm p` in time `T`
satisfies `p ^ 2 < T`. -/
example {p T : ℕ} [Fact p.Prime] (hp : 2 ^ 48 ≤ p)
    (P : BranchingProgram (Fin (p ^ 2)) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hS : P.size ≤ 2 ^ 200)
    (hP : ∀ x, P.eval x = affinePlaneQuadForm p x) :
    p ^ 2 < T := by
  have hlb := affinePlaneQuadForm_oblivious_timeSpace_log_lower_bound P hrun hobl hS hP
  have hq : 2 ^ 40 ≤ p / (200 + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 ^ 40 * (200 + 1) ≤ 2 ^ 40 * 2 ^ 8 := by norm_num
      _ = 2 ^ 48 := by norm_num
      _ ≤ p := hp
  have hlog : 40 ≤ Nat.log 2 (p / (200 + 1)) := by
    rw [Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega)]
    exact hq
  have hmul : p ^ 2 * 40 ≤ 16 * T + 23 * p ^ 2 :=
    (Nat.mul_le_mul_left _ hlog).trans hlb
  have hp2_pos : 0 < p ^ 2 := pow_pos (Fact.out : p.Prime).pos 2
  omega

/-- `logExpanderWalkPower` strictly improves on `expanderWalkPower` already at `k = 1`. -/
example : logExpanderWalkPower 0 = 0 ∧
    logExpanderWalkPower (2 * 1 + 5) < expanderWalkPower 1 := by
  refine ⟨rfl, ?_⟩
  simp only [logExpanderWalkPower, expanderWalkPower]
  have hpos : 0 < 257 ^ 16 := pow_pos (by omega) 16
  have h1 : (2 * 1 + 5) * (45 * 257 ^ 16) = 315 * 257 ^ 16 := by ring
  have h2 : 64 * 4 ^ 1 * (400 * 257 ^ 16) = 102400 * 257 ^ 16 := by ring
  rw [h1, h2]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hpos

/-- Non-vacuous parametric read-`k` NBP lower bound via
`expanderWalkQuadForm_logPower_readK_nbp_lower_bound`: for any `1 ≤ k`, `r : ℕ`, and
`m ≥ 16 * 4 ^ k * D * (4 * k ^ 2 * r + 2)` (with
`D = 2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (2 * k + 5)`), every syntactic read-`k` NBP
computing `expanderWalkQuadForm m (logExpanderWalkPower (2 * k + 5))` satisfies
`2 ^ r ≤ P.wireCount + 1`. -/
example {m n k r : ℕ} (hk : 1 ≤ k) (hm_k : 64 * k ^ 2 * 4 ^ k ≤ m)
    (hm : 16 * 4 ^ k * (2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (2 * k + 5)) *
      (4 * k ^ 2 * r + 2) ≤ m)
    (P : NBP (Fin m) Bool n) (hread : P.IsReadK k)
    (hcomp : ∀ x, P.Accepts x ↔
      expanderWalkQuadForm m (logExpanderWalkPower (2 * k + 5)) x = true) :
    2 ^ r ≤ P.wireCount + 1 := by
  let D := 2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (2 * k + 5)
  have hD_pos : 0 < D :=
    Nat.mul_pos (by omega) (pow_pos (Nat.mul_pos (by omega) (pow_pos (by omega) 12)) _)
  have h16_pos : 0 < 16 * 4 ^ k := Nat.mul_pos (by omega) (pow_pos (by omega) k)
  have hm_rank : 16 * 4 ^ k * D ≤ m :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 4 * k ^ 2 * r + 2)).trans hm
  have hlb := expanderWalkQuadForm_logPower_readK_nbp_lower_bound P hk hread hm_k hm_rank hcomp
  have hq : 4 * k ^ 2 * r + 2 ≤ m / (16 * 4 ^ k) / D := by
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos h16_pos hD_pos)).mpr (by rw [mul_comm]; exact hm)
  have hpow : 4 * (2 ^ r) ^ (4 * k ^ 2) ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2) := by
    have hstep : 4 * (2 ^ r) ^ (4 * k ^ 2) = 2 ^ (4 * k ^ 2 * r + 2) := by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; ring
    have hmono : 2 ^ (4 * k ^ 2 * r + 2) ≤ 2 ^ (m / (16 * 4 ^ k) / D) :=
      Nat.pow_le_pow_right (by omega) hq
    simpa only [hstep] using hmono.trans hlb
  have hle : (2 ^ r) ^ (4 * k ^ 2) ≤ (P.wireCount + 1) ^ (4 * k ^ 2) :=
    Nat.le_of_mul_le_mul_left hpow (by omega)
  have hexp_pos : 4 * k ^ 2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (pow_pos (by omega) 2))
  by_contra hlt
  have hlt' : P.wireCount + 1 < 2 ^ r := by omega
  have := Nat.pow_lt_pow_left hlt' hexp_pos
  omega

/-- Non-vacuous parametric oblivious time–space lower bound via
`expanderWalkQuadForm_logPower_oblivious_timeSpace_lower_bound`: for any `1 ≤ k`, `r : ℕ`, and
`m ≥ 8 * 256 ^ k * D * ((32 * k ^ 2 + 1) * r + 2)` (with
`D = 2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (8 * k + 4)`), every oblivious BP running in time
`T ≤ k * m` and computing `expanderWalkQuadForm m (logExpanderWalkPower (8 * k + 4))` satisfies
`2 ^ r ≤ P.size`. -/
example {m T k r : ℕ} (hk : 1 ≤ k) (hm_k : 32 * k ≤ m)
    (hm : 8 * 256 ^ k * (2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (8 * k + 4)) *
      ((32 * k ^ 2 + 1) * r + 2) ≤ m)
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = expanderWalkQuadForm m (logExpanderWalkPower (8 * k + 4)) x) :
    2 ^ r ≤ P.size := by
  let D := 2 * (2 * 257 ^ 12) ^ logExpanderWalkPower (8 * k + 4)
  have hD_pos : 0 < D :=
    Nat.mul_pos (by omega) (pow_pos (Nat.mul_pos (by omega) (pow_pos (by omega) 12)) _)
  have h8_pos : 0 < 8 * 256 ^ k := Nat.mul_pos (by omega) (pow_pos (by omega) k)
  have hm_D : 8 * 256 ^ k * D ≤ m :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < (32 * k ^ 2 + 1) * r + 2)).trans hm
  have hlb := expanderWalkQuadForm_logPower_oblivious_timeSpace_lower_bound hk hm_k hm_D
    P hrun hobl hT hP
  have hq : (32 * k ^ 2 + 1) * r + 2 ≤ m / (8 * 256 ^ k) / D := by
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos h8_pos hD_pos)).mpr (by rw [mul_comm]; exact hm)
  have hpow : 4 * (2 ^ r) ^ (32 * k ^ 2 + 1) ≤ 4 * P.size ^ (32 * k ^ 2 + 1) := by
    have hstep : 4 * (2 ^ r) ^ (32 * k ^ 2 + 1) = 2 ^ ((32 * k ^ 2 + 1) * r + 2) := by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; ring
    have hmono : 2 ^ ((32 * k ^ 2 + 1) * r + 2) ≤ 2 ^ (m / (8 * 256 ^ k) / D) :=
      Nat.pow_le_pow_right (by omega) hq
    simpa only [hstep] using hmono.trans hlb
  have hle : (2 ^ r) ^ (32 * k ^ 2 + 1) ≤ P.size ^ (32 * k ^ 2 + 1) :=
    Nat.le_of_mul_le_mul_left hpow (by omega)
  by_contra hlt
  have hlt' : P.size < 2 ^ r := by omega
  have := Nat.pow_lt_pow_left hlt' (by omega : 32 * k ^ 2 + 1 ≠ 0)
  omega

/-- Binary BCH code at `d = 3, t = 1` (`m = 7`, Hamming `[7, 4, 3]` parameters): the zero word is
a codeword, `16 ≤ (bchCode 3 1).ncard`, and minimum distance is at least `3`. -/
example :
    (fun _ : Fin (2 ^ 3 - 1) => false) ∈ bchCode 3 1 ∧
    16 ≤ (bchCode 3 1).ncard ∧
    (2 : ℕ∞) < Cslib.Code.minDist (bchCode 3 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_bchCode_iff]
    dsimp only
    intro _
    simp
  · have h := pow_le_card_bchCode_mul (d := 3) (by omega) 1
    norm_num at h
    omega
  · simpa using two_mul_lt_minDist_bchCode (d := 3) (by omega) 1

/-- Superlinear exponential BCH read-`1` regime at `d = 29, a = 7` (`m = 2 ^ 29 - 1`,
`t = 2 ^ 7 = 128`, `4 * 1 + 2 * 7 + 11 = 29`): any syntactic read-`1` NBP recognizing
`bchCode 29 (2 ^ 7)` satisfies `2 ^ 32 ≤ P.wireCount + 1` and `2 ^ 29 - 1 < P.wireCount`,
strictly beating the input length `m = 2 ^ 29 - 1`. -/
example {n : ℕ} (P : NBP (Fin (2 ^ 29 - 1)) Bool n) (hread : P.IsReadK 1)
    (hcomp : ∀ x, P.Accepts x ↔ x ∈ bchCode 29 (2 ^ 7)) :
    2 ^ 32 ≤ P.wireCount + 1 ∧ 2 ^ 29 - 1 < P.wireCount := by
  have hlb := bchCode_readK_nbp_exp_lower_bound (d := 29) (a := 7) (k := 1)
    le_rfl (by omega) P hread hcomp
  have hpow : (2 ^ 32 : ℕ) ^ 4 = 2 ^ (2 ^ 7) := by norm_num
  have h4 : 4 * 1 ^ 2 = 4 := by norm_num
  rw [h4, ← hpow] at hlb
  have hle : 2 ^ 32 ≤ P.wireCount + 1 := by
    by_contra hlt
    have hlt' : P.wireCount + 1 < 2 ^ 32 := by omega
    have := Nat.pow_lt_pow_left hlt' (by omega : 4 ≠ 0)
    omega
  exact ⟨hle, by omega⟩

/-! ### Standard-axiom checks for every public theorem -/

/-- info: 'Cslib.BranchingPrograms.exists_balancedRectangle_subset_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_balancedRectangle_subset_card_le

/-- info: 'Cslib.BranchingPrograms.affinePlaneQuadForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affinePlaneQuadForm_apply

/-- info: 'Cslib.BranchingPrograms.affinePlaneQuadForm_readK_nbp_log_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affinePlaneQuadForm_readK_nbp_log_lower_bound

/-- info: 'Cslib.BranchingPrograms.affinePlaneQuadForm_oblivious_timeSpace_log_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affinePlaneQuadForm_oblivious_timeSpace_log_lower_bound

/-- info: 'Cslib.BranchingPrograms.spectralExpansion_arithmeticExpander_pow_logExpanderWalkPower_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spectralExpansion_arithmeticExpander_pow_logExpanderWalkPower_le

/-- info: 'Cslib.BranchingPrograms.expanderWalkQuadForm_logPower_readK_nbp_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expanderWalkQuadForm_logPower_readK_nbp_lower_bound

/-- info: 'Cslib.BranchingPrograms.expanderWalkQuadForm_logPower_oblivious_timeSpace_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expanderWalkQuadForm_logPower_oblivious_timeSpace_lower_bound

/-- info: 'Cslib.BranchingPrograms.mem_bchCode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_bchCode_iff

/-- info: 'Cslib.BranchingPrograms.pow_le_card_bchCode_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pow_le_card_bchCode_mul

/-- info: 'Cslib.BranchingPrograms.two_mul_lt_minDist_bchCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_mul_lt_minDist_bchCode

/-- info: 'Cslib.BranchingPrograms.BalancedRectangle.card_mul_sq_sum_choose_le_of_two_mul_lt_minDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BalancedRectangle.card_mul_sq_sum_choose_le_of_two_mul_lt_minDist

/-- info: 'Cslib.BranchingPrograms.bchCode_readK_nbp_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bchCode_readK_nbp_lower_bound

/-- info: 'Cslib.BranchingPrograms.bchCode_readK_nbp_exp_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bchCode_readK_nbp_exp_lower_bound
