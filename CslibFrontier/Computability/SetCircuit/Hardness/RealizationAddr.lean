/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.Addresses
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Address facts for the realization lemma

Facts about the addresses of a Fractran program used in the realization lemma of
[Anonymous][Anonymous2026SetCircuits], Lemma 7.6: runs from `2 ^ e` to a power of two, the
configuration of an address `3 ^ a * n * p` for a prime `p` outside `S`, and successors of
addresses `Q * w * n` with `w` coprime to the denominators.

## Main results

* `Cslib.SetCircuit.Hardness.Addr.exists_run`: a run from `2 ^ e` to a power of two for
  `e` in the first-return set.
* `Cslib.SetCircuit.Hardness.Addr.config_three_pow_mul_mul`: `config (3 ^ a * n * p) = n` when
  the prime factors of `n` lie in `S` and `p` is a prime outside `S`.
* `Cslib.SetCircuit.Hardness.Addr.succ_mul_of_step`: if `n` steps to `n'`, then
  `succ (Q * w * n) = some (w * n')` for `3 ∣ w` with `w` coprime to the denominators.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness.Addr

open Cslib.Machines

variable {F : Fractran}

/-! ### Address facts -/

/-- The primes dividing a numerator or a denominator of a fraction of `F` lie in `S`. -/
theorem mem_S_of_dvd {q : ℚ} (hq : q ∈ F.fractions) {l : ℕ} (hl : l.Prime)
    (hd : l ∣ q.num.natAbs ∨ l ∣ q.den) : l ∈ S F := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  have hf : f F i ≠ 0 := by
    rw [f, fr_of_lt _ hi]
    exact Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (F.pos _ hq).ne')
  have hg : g F i ≠ 0 := by rw [g]; exact (fr F i).den_nz
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, ?_⟩)
  rcases hd with hd | hd
  · exact Finset.mem_union_left _ (Nat.mem_primeFactors.2 ⟨hl, by rwa [f, fr_of_lt _ hi], hf⟩)
  · exact Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hl, by rwa [g, fr_of_lt _ hi], hg⟩)

/-- The configuration of `v` is `n` when `v` and `n` have the same exponents at the primes of
`S` and all prime factors of `n` lie in `S`. -/
theorem config_eq {v n : ℕ} (hn : n ≠ 0) (hsub : ∀ l, l.Prime → l ∣ n → l ∈ S F)
    (hv : ∀ q ∈ S F, v.factorization q = n.factorization q) : config F v = n := by
  rw [config, Finset.prod_congr rfl fun q hq => by rw [hv q hq]]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  refine (Finsupp.prod_of_support_subset _ (fun l hl => ?_) _ fun _ _ => pow_zero _).symm
  rw [Nat.support_factorization] at hl
  exact hsub l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)

/-- Multiplying by a power of `3` and by a prime outside `S` does not change a configuration made
of primes in `S`. -/
theorem config_three_pow_mul_mul (hF : ThreeFree F) {a n p : ℕ} (hn : n ≠ 0)
    (hsub : ∀ l, l.Prime → l ∣ n → l ∈ S F) (hp : p.Prime) (hpS : p ∉ S F) :
    config F (3 ^ a * n * p) = n := by
  refine config_eq hn hsub fun q hq => ?_
  have hq' := prime_of_mem_S _ hq
  rw [Nat.factorization_mul (by positivity) hp.ne_zero,
    Nat.factorization_mul (by positivity) hn]
  have h3 : (3 ^ a).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hq' Nat.prime_three).1 (hq'.dvd_of_dvd_pow h)
    exact ThreeFree.three_notMem_S hF (this ▸ hq)
  have hpq : p.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hq' hp).1 h
    exact hpS (this ▸ hq)
  simp only [add_apply, h3, hpq, zero_add, add_zero]

private theorem findIdx?_congr {α : Type*} {p r : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = r x) → l.findIdx? p = l.findIdx? r
  | [], _ => rfl
  | x :: l, h => by
    rw [List.findIdx?_cons, List.findIdx?_cons, h x (List.mem_cons_self ..),
      findIdx?_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- If the configuration `n` steps to `n'`, the address `Q * w * n`, for `3 ∣ w` coprime to all
denominators, has the successor `w * n'`. -/
theorem succ_mul_of_step (hF : ThreeFree F) {n n' w : ℕ} (hstep : F.step n = some n')
    (hw3 : 3 ∣ w) (hw : ∀ q ∈ F.fractions, q.den.Coprime w) :
    succ F (Q F * w * n) = some (w * n') := by
  have hQ : ∀ q ∈ F.fractions, q.den.Coprime (Q F) := fun q hq =>
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (hF q hq).2).symm
  have hidx : F.fractions.findIdx? (fun q => decide (q.den ∣ Q F * w * n)) =
      F.fractions.findIdx? (fun q => decide (q.den ∣ n)) :=
    findIdx?_congr fun q hq => by
      rw [decide_eq_decide]
      exact Nat.Coprime.dvd_mul_left (Nat.Coprime.mul_right (hQ q hq) (hw q hq))
  rw [Fractran.step, List.find?_eq_bind_findIdx?_getElem?] at hstep
  obtain ⟨i, hi⟩ : ∃ i, F.fractions.findIdx? (fun q => decide (q.den ∣ n)) = some i := by
    cases h : F.fractions.findIdx? (fun q => decide (q.den ∣ n)) with
    | none => rw [h] at hstep; simp at hstep
    | some i => exact ⟨i, rfl⟩
  obtain ⟨hlt, hdvd, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
  rw [hi] at hstep
  simp only [Option.bind_some, List.getElem?_eq_getElem hlt, Option.map_some,
    Option.some.injEq] at hstep
  have hdvd : F.fractions[i].den ∣ n := by simpa using hdvd
  obtain ⟨k, rfl⟩ := hdvd
  have h3Q : 3 * Q F ∣ Q F * w * (F.fractions[i].den * k) := by
    obtain ⟨w', rfl⟩ := hw3
    exact ⟨w' * (F.fractions[i].den * k), by ring⟩
  simp only [succ, succIdx, h3Q, ↓reduceIte, hidx, hi, Option.map_some, Option.some.injEq, f, g,
    fr_of_lt _ hlt]
  rw [← hstep]
  have hd := F.fractions[i].den_pos
  rw [Nat.mul_div_cancel_left _ hd]
  refine Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by unfold Q; positivity) hd) ?_
  ring

/-- A step multiplies by a fraction of `F`: it keeps positivity, and new prime factors lie in
`S`. -/
theorem step_spec {n n' : ℕ} (hstep : F.step n = some n') (hn : n ≠ 0) :
    n' ≠ 0 ∧ ∀ l, l.Prime → l ∣ n' → l ∣ n ∨ l ∈ S F := by
  rw [Fractran.step, Option.map_eq_some_iff] at hstep
  obtain ⟨q, hq, rfl⟩ := hstep
  have hqm := List.mem_of_find?_eq_some hq
  have hdvd : q.den ∣ n := by simpa using List.find?_some hq
  refine ⟨?_, fun l hl hd => ?_⟩
  · refine mul_ne_zero ?_ (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (F.pos _ hqm).ne'))
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) q.den_pos).ne'
  · rcases hl.dvd_mul.1 hd with h | h
    · exact Or.inl (h.trans (Nat.div_dvd_of_dvd hdvd))
    · exact Or.inr (mem_S_of_dvd hqm hl (Or.inl h))

/-- For `e` in the first-return set, a run of length `H ≥ 1` from `2 ^ e` to a power of two. -/
theorem exists_run {e : ℕ} (he : e ∈ F.firstReturnSet) :
    ∃ H, 1 ≤ H ∧ ∃ n : ℕ → ℕ, n 0 = 2 ^ e ∧ (∃ k, n H = 2 ^ k) ∧
      ∀ j < H, F.step (n j) = some (n (j + 1)) := by
  obtain ⟨k, hk⟩ : ∃ m, StateTransition.Reaches₁ F.step (2 ^ e) (2 ^ m) := he
  suffices ∀ b, StateTransition.Reaches₁ F.step (2 ^ e) b → ∃ H, 1 ≤ H ∧ ∃ n : ℕ → ℕ,
      n 0 = 2 ^ e ∧ n H = b ∧ ∀ j < H, F.step (n j) = some (n (j + 1)) by
    obtain ⟨H, hH, n, h0, hn, hs⟩ := this _ hk
    exact ⟨H, hH, n, h0, ⟨k, hn⟩, hs⟩
  intro b hb
  induction hb with
  | @single c h =>
    exact ⟨1, le_rfl, fun j => if j = 0 then 2 ^ e else c, rfl, rfl,
      fun j hj => by obtain rfl : j = 0 := by omega
                     simpa using h⟩
  | @tail b' c _ h ih =>
    obtain ⟨H, hH, n, h0, hn, hs⟩ := ih
    refine ⟨H + 1, by omega, fun j => if j ≤ H then n j else c, by simpa using h0,
      by simp, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j H with hj' | hj'
    · simpa [hj'.le, Nat.succ_le_of_lt hj'] using hs j hj'
    · obtain rfl : j = H := by omega
      simpa [hn] using h

/-- Every configuration of a run from `2 ^ e` is positive and has its prime factors in `S`. -/
theorem run_spec {H e : ℕ} {n : ℕ → ℕ} (h0 : n 0 = 2 ^ e)
    (hs : ∀ j < H, F.step (n j) = some (n (j + 1))) :
    ∀ j ≤ H, n j ≠ 0 ∧ ∀ l, l.Prime → l ∣ n j → l ∈ S F := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨by simp [h0], fun l hl hd => ?_⟩
    rw [h0] at hd
    rw [(Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 (hl.dvd_of_dvd_pow hd)]
    exact Finset.mem_insert_self _ _
  | succ j ih =>
    intro hj
    obtain ⟨hn, hS⟩ := ih (by omega)
    obtain ⟨hn', hS'⟩ := step_spec (hs j (by omega)) hn
    exact ⟨hn', fun l hl hd => (hS' l hl hd).elim (hS l hl) id⟩

end Cslib.SetCircuit.Hardness.Addr
