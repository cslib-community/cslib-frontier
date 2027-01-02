/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Y. R. Pei, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import Mathlib.Data.List.DropRight

/-!
# Delayed padding and nondeterministic subexponential time

A guard `G n m` admits payloads of length `m` at length `n`. Once every fixed power of the
admitted lengths eventually fits in `n`, the cost of an exponential certificate for the
payload, even with polynomial overhead in the padded input, fits every root clock.

## Main results

* `mem_NSUBEXP_iff_forall_nthRoot` compares the two clock families on the same native machines.
* `eventually_paddingCost_le` bounds the cost uniformly over all admitted payloads.
* `mem_delayedPadding_iff` recovers a slice by fixing a suffix.
* `delayedPadding_mem_NSUBEXP_of_NP` requires a sound NP relation on input-certificate pairs.
  Constructing that relation for the hardness reporter remains open in #26405.

## References

* Y. R. Pei [PeiDelayedPadding2026], `Delay.scale_time`, `Delay.pack_mem_padded`
  and `Delay.padded_subexp`.
  The last argument here uses Frontier's all-paths-halting verifier construction instead of
  assuming a translation of Pei's machines.
-/

public section

namespace Cslib.Complexity

open Filter Turing.MultiTapeTM

/-- Every positive integer root clock suffices exactly when every positive real exponent
suffices. Rounding up instead of down costs at most a factor of two in running time. -/
theorem mem_NSUBEXP_iff_forall_nthRoot {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NSUBEXP enc ↔ ∀ r : ℕ, 0 < r → A ∈ NTIME enc (fun n => 2 ^ Nat.nthRoot r n) := by
  rw [mem_NSUBEXP_iff]
  constructor
  · intro h r hr
    refine NTIME_mono_of_le_mul_add (C := 2) ?_ (h (r : ℝ)⁻¹ (by positivity))
    intro n
    have hceil : ⌈(n : ℝ) ^ (r : ℝ)⁻¹⌉₊ ≤ Nat.nthRoot r n + 1 := by
      rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
      exact (Real.rpow_lt_natCast_nthRoot_add_one r n hr.ne').le
    refine (Nat.pow_le_pow_right two_pos hceil).trans ?_
    rw [pow_succ, mul_comm]
    exact Nat.le_add_right _ _
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hroot : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ε := by simpa using hk.le
    refine NTIME_mono ?_ (h (k + 1) (Nat.succ_pos k))
    exact fun n => Nat.pow_le_pow_right two_pos
      (Nat.nthRoot_le_ceil_rpow (Nat.succ_ne_zero k) hroot n)

/-- The guard need only control the single power `a * (r + 1)` for a given clock.
The extra root order absorbs the polynomial overhead, including when `a` or `b` is zero. -/
theorem eventually_paddingCost_le {G : ℕ → ℕ → Prop} (a b r : ℕ) (hr : 0 < r)
    (small : ∀ᶠ n in atTop, ∀ m : ℕ, G n m → m ^ (a * (r + 1)) ≤ n) :
    ∀ᶠ n in atTop, ∀ m : ℕ, G n m →
      (n + 2 ^ (m ^ a) + 2) ^ b ≤ 2 ^ Nat.nthRoot r n := by
  filter_upwards [small,
    Nat.eventually_mul_pow_mul_two_pow_nthRoot_le hr (Nat.lt_succ_self r) (3 ^ b) b b]
    with n hn hcost
  intro m hm
  have hroot : m ^ a ≤ Nat.nthRoot (r + 1) n := by
    rw [Nat.le_nthRoot_iff (Nat.succ_ne_zero r), ← pow_mul]
    exact hn m hm
  let E : ℕ := 2 ^ Nat.nthRoot (r + 1) n
  have hp : 0 < E := pow_pos two_pos _
  have hmE : 2 ^ (m ^ a) ≤ E := Nat.pow_le_pow_right two_pos hroot
  have hbase : n + 2 ^ (m ^ a) + 2 ≤ 3 * (n + 1) * E := by
    have hnE := Nat.le_mul_of_pos_right (n + 1) hp
    have hE := Nat.le_mul_of_pos_left E (Nat.succ_pos n)
    calc
      _ = (n + 1) + 2 ^ (m ^ a) + 1 := by omega
      _ ≤ (n + 1) * E + (n + 1) * E + (n + 1) * E :=
        Nat.add_le_add (Nat.add_le_add hnE (hmE.trans hE)) ((show 1 ≤ E from hp).trans hE)
      _ = _ := by rw [mul_assoc, ← two_mul, ← Nat.succ_mul]
  refine (Nat.pow_le_pow_left hbase b).trans ?_
  rw [mul_pow, mul_pow, show E ^ b = 2 ^ (b * Nat.nthRoot (r + 1) n) by
    rw [mul_comm b, pow_mul]]
  exact hcost

/-- Append one marker bit and any number of zeros, subject to the guard on total and
payload lengths. The marker forces a strict length increase, even for an empty payload. -/
@[expose] def delayedPadding (H : Set (List Bool)) (G : ℕ → ℕ → Prop) : Set (List Bool) :=
  {z | ∃ x ∈ H, ∃ k : ℕ, z = x ++ [true] ++ List.replicate k false ∧ G z.length x.length}

/-- Fixing an admitted suffix recovers precisely the original language, even if the payload
itself ends in zeros. -/
theorem mem_delayedPadding_iff {H : Set (List Bool)} {G : ℕ → ℕ → Prop} {x : List Bool}
    {k : ℕ} (hg : G (x.length + 1 + k) x.length) :
    x ++ [true] ++ List.replicate k false ∈ delayedPadding H G ↔ x ∈ H := by
  have trim (w : List Bool) (j : ℕ) :
      List.rdropWhile (fun b => !b) (w ++ [true] ++ List.replicate j false) = w ++ [true] := by
    induction j with
    | zero =>
      rw [List.replicate_zero, List.append_nil]
      exact List.rdropWhile_concat_neg (fun b : Bool => !b) w true (by decide)
    | succ j ih =>
      rw [List.replicate_succ', ← List.append_assoc,
        List.rdropWhile_concat_pos (fun b : Bool => !b) _ false (by decide)]
      exact ih
  constructor
  · rintro ⟨y, hy, j, he, _⟩
    have he' := congrArg (List.rdropWhile (fun b : Bool => !b)) he
    rw [trim, trim] at he'
    exact (List.append_cancel_right he').symm ▸ hy
  · intro hx
    refine ⟨x, hx, k, rfl, ?_⟩
    rw [List.length_append, List.length_append, List.length_replicate]
    exact hg

-- Even an unrestricted guard cannot admit a word with no marker.
example (H : Set (List Bool)) (G : ℕ → ℕ → Prop) : [] ∉ delayedPadding H G := by
  rintro ⟨x, _, k, he, _⟩
  have h := congrArg List.length he
  simp only [List.length_nil, List.length_append, List.length_cons, List.length_replicate] at h
  omega

-- A guard admitting just the empty payload is slow, including at power zero.
example (i : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m = 0 → m ^ i ≤ n := by
  filter_upwards [eventually_ge_atTop (0 ^ i)] with n hn
  rintro _ rfl
  exact hn

/-- Conditional step for #26405. Supply an NP relation sound for **every** certificate,
including oversized ones, and a short certificate on every admitted positive instance.
An accepting trace can be part of the certificate. Its entire length must be charged.
The NP verifier and the guessing clock then bound even rejecting computation paths. -/
theorem delayedPadding_mem_NSUBEXP_of_NP {H : Set (List Bool)} {G : ℕ → ℕ → Prop}
    (slow : ∀ i : ℕ, ∀ᶠ n in atTop, ∀ m : ℕ, G n m → m ^ i ≤ n)
    {B : Set (List Bool × List Bool)} (hB : B ∈ NP (encProd encBits encBits))
    (sound : ∀ z w, (z, w) ∈ B → z ∈ delayedPadding H G) (a b : ℕ)
    (complete : ∀ z x : List Bool, x ∈ H → ∀ k : ℕ,
      z = x ++ [true] ++ List.replicate k false → G z.length x.length →
      ∃ w : List Bool, (z, w) ∈ B ∧ w.length ≤ (z.length + 2 ^ (x.length ^ a) + 2) ^ b) :
    delayedPadding H G ∈ NSUBEXP encBits := by
  refine mem_NSUBEXP_of_NP_subexp_witness Decoder.bits hB sound fun δ hδ => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hroot : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ δ := by simpa using hk.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_paddingCost_le (G := G) a b (k + 1) (Nat.succ_pos k) (slow _))
  refine ⟨N, fun z hz hn => ?_⟩
  obtain ⟨x, hx, j, he, hg⟩ := hz
  obtain ⟨w, hw, hlen⟩ := complete z x hx j he hg
  simp only [encBits_apply] at hn ⊢
  exact ⟨w, hw, hlen.trans ((hN z.length hn x.length hg).trans
    (Nat.pow_le_pow_right two_pos (Nat.nthRoot_le_ceil_rpow (Nat.succ_ne_zero k) hroot _)))⟩

end Cslib.Complexity
