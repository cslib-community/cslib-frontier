/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest.Property
public import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
public import CslibFrontier.Foundations.BooleanAnalysis.StandardExpansions
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear-length 3-query PCPPs for inner product and complete quadratic

Formalizes [O'Donnell, Exercise 7.17, p. 197][ODonnell2014]: 3-query, length-`O(n)` PCPP systems
with universal positive constant rejection rates for both:

* **Inner product mod 2** (`{w ∈ 𝔽₂^(2m) : IP_{2m}(w) = 1}`, i.e. `dotProductOneSet m` for
  `1 ≤ m`): `ipPcppTest m` uses proof length `2 * m + 1` (storing each pairwise product
  `x_i ∧ y_i` and the running XOR prefix sums) and `2 * m + 2` 3-query checks, achieving universal
  rejection rate `1 / 4` (`isPCPP_ipPcppTest`).
* **Complete quadratic** (`{w ∈ 𝔽₂^n : CQ_n(w) = 1}`, i.e. `completeQuadraticOneSet n` for
  `2 ≤ n`): `cqPcppTest n` uses proof length `3 * n + 2` (storing a 2-bit running Hamming-weight
  mod 4 counter together with carry bits) and `3 * n + 3` 3-query checks, achieving universal
  rejection rate `1 / 9` (`isPCPP_cqPcppTest`).

Both soundness proofs share `isPCPP_of_exact_of_radius`: every string lies within Hamming distance
at most `2` of the accepting set (relative distance `≤ 2 / n`), and any non-accepting string must
violate at least one of the `O(n)` checks, yielding rejection probability `Ω(1 / n) = Ω(dist)`.

## Main definitions

* `Cslib.BitString.ipPcppTest`: 3-query, length-`(2 * m + 1)` PCPP tester for `dotProductOneSet m`.
* `Cslib.BitString.completeQuadraticOneSet`: the accepting set `{w : BitString n | CQ_n w = true}`.
* `Cslib.BitString.cqPcppTest`: 3-query, length-`(3 * n + 2)` PCPP tester for
  `completeQuadraticOneSet n`.

## Main results

* `Cslib.BitString.isPCPP_of_exact_of_radius`: bounded covering-radius soundness criterion for exact
  proof-checking local tests.
* `Cslib.BitString.exists_mem_dotProductOneSet_hammingDist_le`,
  `Cslib.BitString.isPCPP_ipPcppTest`: Exercise 7.17(a) (`3` queries, proof length `2 * m + 1`,
  rejection rate `1 / 4`).
* `Cslib.BitString.completeQuadratic_eq_true_iff`,
  `Cslib.BitString.exists_mem_completeQuadraticOneSet_hammingDist_le`,
  `Cslib.BitString.isPCPP_cqPcppTest`: Exercise 7.17(b) (`3` queries, proof length `3 * n + 2`,
  rejection rate `1 / 9`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.5, Exercise 7.17, p. 197][ODonnell2014]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.BitString

open PCP

/-! ### Bounded covering-radius soundness criterion -/

section RadiusCriterion

/-- **Bounded covering-radius PCPP criterion**: if a local test `T` accepts every `w ∈ C` with
some proof (completeness), rejects every `(w, pf)` with `w ∉ C` on at least one coin string
(exactness), every string `w` lies within relative Hamming distance `d` of `C`, and
`lam * d ≤ 1 / |R|`, then `T` is a PCPP system for `C` with rejection rate `lam`. -/
theorem isPCPP_of_exact_of_radius {ι π R Q Γ : Type*} [Fintype ι] [Fintype R] [Nonempty R]
    [DecidableEq Γ] {T : LocalTest (ι ⊕ π) R Q Γ} {C : Set (ι → Γ)} {lam d : ℝ}
    (hlam : 0 < lam)
    (hcomp : ∀ w ∈ C, ∃ pf : π → Γ, ∀ r : R, T.Passes (Sum.elim w pf) r)
    (hexact : ∀ w, (∃ pf : π → Γ, ∀ r : R, T.Passes (Sum.elim w pf) r) → w ∈ C)
    (hradius : ∀ w : ι → Γ, ∃ w' ∈ C, (hammingDist w w' : ℝ) / Fintype.card ι ≤ d)
    (hrate : lam * d ≤ 1 / (Fintype.card R : ℝ)) :
    T.IsPCPP C lam where
  lam_pos := hlam
  complete w hw := by
    obtain ⟨pf, hpf⟩ := hcomp w hw
    exact ⟨pf, T.acceptProb_eq_one_iff.2 hpf⟩
  sound w pf ε hε0 _ hacc := by
    classical
    by_cases hw : w ∈ C
    · exact ⟨w, hw, by simpa using hε0⟩
    · have hfail : ∃ r : R, ¬ T.Passes (Sum.elim w pf) r := by
        by_contra h
        push Not at h
        exact hw (hexact w ⟨pf, h⟩)
      have hcard : (1 : ℝ) ≤ #{r | ¬ T.Passes (Sum.elim w pf) r} := by
        obtain ⟨r, hr⟩ := hfail
        exact_mod_cast Finset.card_pos.2 ⟨r, mem_filter.2 ⟨mem_univ r, hr⟩⟩
      have hrej : 1 / (Fintype.card R : ℝ) ≤ 1 - T.acceptProb (Sum.elim w pf) := by
        rw [T.one_sub_acceptProb]
        exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
      have hdε : d ≤ ε := by nlinarith
      obtain ⟨w', hw', hdist⟩ := hradius w
      exact ⟨w', hw', hdist.trans hdε⟩

/-- Updating two coordinates changes a function at Hamming distance at most `2`. -/
private theorem hammingDist_update_update_le {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Γ] (w : ι → Γ) (i j : ι) (a b : Γ) :
    hammingDist w (Function.update (Function.update w i a) j b) ≤ 2 := by
  calc hammingDist w (Function.update (Function.update w i a) j b)
      ≤ #{i, j} := by
        refine card_le_card fun k hk => ?_
        rw [mem_filter] at hk
        by_contra hmem
        simp only [mem_insert, mem_singleton, not_or] at hmem
        exact hk.2 (by simp [Function.update, hmem.1, hmem.2])
    _ ≤ 2 := card_le_two

end RadiusCriterion

/-! ### Exercise 7.17(a): 3-query length-`O(n)` PCPP for `IP_n` -/

section InnerProductPCPP

/-- **3-query, length-`(2 * m + 1)` PCPP tester for `IP_{2m}`**
[O'Donnell, Exercise 7.17(a), p. 197][ODonnell2014]. A proof `pf : Fin m ⊕ Fin (m + 1) → Bool`
stores the coordinate products `p i = x_i ∧ y_i` (`Sum.inl i`) and the running XOR prefix sums
`s k = ⊕_{j < k} p j` (`Sum.inr k`). On a uniformly random coin in `Fin m ⊕ Fin m ⊕ Bool`
(`2 * m + 2` checks), the tester checks one product, one prefix-sum step, `s 0 = false`, or
`s m = true`. -/
@[expose] def ipPcppTest (m : ℕ) :
    LocalTest (Fin (m + m) ⊕ (Fin m ⊕ Fin (m + 1))) (Fin m ⊕ Fin m ⊕ Bool) (Fin 3) Bool where
  query
    | Sum.inl i => ![Sum.inl (Fin.castAdd m i), Sum.inl (i.addNat m), Sum.inr (Sum.inl i)]
    | Sum.inr (Sum.inl i) =>
        ![Sum.inr (Sum.inr i.castSucc), Sum.inr (Sum.inl i), Sum.inr (Sum.inr i.succ)]
    | Sum.inr (Sum.inr false) =>
        ![Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 0)]
    | Sum.inr (Sum.inr true) =>
        ![Sum.inr (Sum.inr (Fin.last m)), Sum.inr (Sum.inr (Fin.last m)),
          Sum.inr (Sum.inr (Fin.last m))]
  Accepts
    | Sum.inl _, a => (a 0 && a 1) = a 2
    | Sum.inr (Sum.inl _), a => xor (a 0) (a 1) = a 2
    | Sum.inr (Sum.inr false), a => a 0 = false
    | Sum.inr (Sum.inr true), a => a 0 = true

/-- Prefix XOR sum `⊕_{j < k} (fstBits w j ∧ sndBits w j)` for the honest `IP_{2m}` proof. -/
private def ipPrefixSum {m : ℕ} (w : BitString (m + m)) (k : Fin (m + 1)) : Bool :=
  ∑ j ∈ univ.filter (fun j : Fin m => j.val < k.val), fstBits w j * sndBits w j

private theorem ipPrefixSum_zero {m : ℕ} (w : BitString (m + m)) :
    ipPrefixSum w 0 = false := by
  simp [ipPrefixSum, Bool.zero_eq_false]

private theorem ipPrefixSum_succ {m : ℕ} (w : BitString (m + m)) (i : Fin m) :
    ipPrefixSum w i.succ = xor (ipPrefixSum w i.castSucc) (fstBits w i && sndBits w i) := by
  unfold ipPrefixSum
  have hflt : (univ.filter fun j : Fin m => j.val < i.succ.val) =
      insert i (univ.filter fun j : Fin m => j.val < i.castSucc.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ, Fin.val_castSucc,
      Fin.ext_iff]
    omega
  have hnotmem : i ∉ univ.filter (fun j : Fin m => j.val < i.castSucc.val) := by
    simp
  rw [hflt, sum_insert hnotmem, Bool.add_eq_xor, Bool.mul_eq_and, Bool.xor_comm]

private theorem ipPrefixSum_last {m : ℕ} (w : BitString (m + m)) :
    ipPrefixSum w (Fin.last m) = fstBits w ⬝ᵥ sndBits w := by
  unfold ipPrefixSum dotProduct
  congr 1
  ext j
  simp

private theorem ipPcppTest_complete {m : ℕ} (w : BitString (m + m))
    (hw : w ∈ (dotProductOneSet m : Set (BitString (m + m)))) :
    ∃ pf : Fin m ⊕ Fin (m + 1) → Bool, ∀ r, (ipPcppTest m).Passes (Sum.elim w pf) r := by
  refine ⟨Sum.elim (fun i => fstBits w i && sndBits w i) (ipPrefixSum w), fun r => ?_⟩
  rcases r with i | i | b
  · simp [LocalTest.Passes, ipPcppTest, fstBits, sndBits]
  · simp only [LocalTest.Passes, ipPcppTest, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Sum.elim_inr]
    exact (ipPrefixSum_succ w i).symm
  · cases b
    · simpa [LocalTest.Passes, ipPcppTest] using ipPrefixSum_zero w
    · have hdot : fstBits w ⬝ᵥ sndBits w = true := (mem_filter.1 hw).2
      simpa [LocalTest.Passes, ipPcppTest, ipPrefixSum_last] using hdot

private theorem ipPcppTest_exact {m : ℕ} (w : BitString (m + m))
    (h : ∃ pf : Fin m ⊕ Fin (m + 1) → Bool, ∀ r, (ipPcppTest m).Passes (Sum.elim w pf) r) :
    w ∈ (dotProductOneSet m : Set (BitString (m + m))) := by
  obtain ⟨pf, hpf⟩ := h
  have hprod (i : Fin m) : pf (Sum.inl i) = (fstBits w i && sndBits w i) := by
    simpa [LocalTest.Passes, ipPcppTest, fstBits, sndBits] using (hpf (Sum.inl i)).symm
  have hpref : ∀ k : Fin (m + 1), pf (Sum.inr k) = ipPrefixSum w k := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [ipPrefixSum_zero]
      exact hpf (Sum.inr (Sum.inr false))
    | succ i ih =>
      rw [ipPrefixSum_succ, ← ih, ← hprod i]
      exact (hpf (Sum.inr (Sum.inl i))).symm
  have hlast : pf (Sum.inr (Fin.last m)) = true := hpf (Sum.inr (Sum.inr true))
  rw [hpref (Fin.last m), ipPrefixSum_last] at hlast
  exact mem_filter.2 ⟨mem_univ w, hlast⟩

/-- Updating the first pair `(0, m)` flips the inner product `IP_{2m}` while changing at most `2`
bits: every `2m`-bit string (`1 ≤ m`) is within Hamming distance `2` of `dotProductOneSet m`. -/
theorem exists_mem_dotProductOneSet_hammingDist_le {m : ℕ} (hm : 1 ≤ m) (w : BitString (m + m)) :
    ∃ w' ∈ (dotProductOneSet m : Set (BitString (m + m))), hammingDist w w' ≤ 2 := by
  by_cases hw : w ∈ (dotProductOneSet m : Set (BitString (m + m)))
  · exact ⟨w, hw, by simp⟩
  · have hdot0 : fstBits w ⬝ᵥ sndBits w = false := by
      cases h : fstBits w ⬝ᵥ sndBits w
      · rfl
      · exact absurd (mem_filter.2 ⟨mem_univ w, h⟩) hw
    let i0 : Fin m := ⟨0, hm⟩
    let u0 : Fin (m + m) := Fin.castAdd m i0
    let v0 : Fin (m + m) := i0.addNat m
    have huv : u0 ≠ v0 := fun h => by
      have hv := congrArg Fin.val h
      simp only [u0, v0, Fin.val_castAdd, Fin.val_addNat, i0] at hv
      omega
    let b : Bool := !(fstBits w i0 && sndBits w i0)
    let w' : BitString (m + m) := Function.update (Function.update w u0 b) v0 b
    have hrest (j : Fin m) (hj : j ≠ i0) :
        fstBits w' j * sndBits w' j = fstBits w j * sndBits w j := by
      have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hju : Fin.castAdd m j ≠ u0 := fun h =>
        hjv (by simpa [u0, i0] using congrArg Fin.val h)
      have hjv1 : Fin.castAdd m j ≠ v0 := fun h => by
        have hv := congrArg Fin.val h
        simp only [v0, i0, Fin.val_castAdd, Fin.val_addNat] at hv
        omega
      have hju2 : j.addNat m ≠ u0 := fun h => by
        have hv := congrArg Fin.val h
        simp only [u0, i0, Fin.val_castAdd, Fin.val_addNat] at hv
        omega
      have hjv2 : j.addNat m ≠ v0 := fun h => hjv (by
        have hv := congrArg Fin.val h
        simp only [v0, i0, Fin.val_addNat] at hv
        omega)
      simp [w', fstBits, sndBits, Function.update, hju, hjv1, hju2, hjv2]
    have h0' : fstBits w' i0 * sndBits w' i0 = !(fstBits w i0 * sndBits w i0) := by
      simp [w', fstBits, sndBits, u0, v0, Function.update, huv, b, Bool.mul_eq_and]
    have hdot' : fstBits w' ⬝ᵥ sndBits w' = true := by
      have hsum : fstBits w' ⬝ᵥ sndBits w' =
          fstBits w' i0 * sndBits w' i0 + ∑ j ∈ univ.erase i0, fstBits w' j * sndBits w' j :=
        (add_sum_erase _ _ (mem_univ i0)).symm
      have hsum0 : fstBits w ⬝ᵥ sndBits w =
          fstBits w i0 * sndBits w i0 + ∑ j ∈ univ.erase i0, fstBits w j * sndBits w j :=
        (add_sum_erase _ _ (mem_univ i0)).symm
      have heq : ∑ j ∈ univ.erase i0, fstBits w' j * sndBits w' j =
          ∑ j ∈ univ.erase i0, fstBits w j * sndBits w j :=
        sum_congr rfl fun j hj => hrest j (ne_of_mem_erase hj)
      rw [hsum, h0', heq]
      rw [hsum0] at hdot0
      revert hdot0
      cases fstBits w i0 * sndBits w i0 <;>
        cases ∑ j ∈ univ.erase i0, fstBits w j * sndBits w j <;>
        simp [Bool.add_eq_xor]
    exact ⟨w', mem_filter.2 ⟨mem_univ w', hdot'⟩, hammingDist_update_update_le w u0 v0 b b⟩

/-- **Exercise 7.17(a)** [O'Donnell, Exercise 7.17(a), p. 197][ODonnell2014]: for every `m ≥ 1`,
`ipPcppTest m` is a 3-query, proof-length-`(2 * m + 1)` PCPP system for
`{w ∈ 𝔽₂^(2m) : IP_{2m}(w) = 1}` (`dotProductOneSet m`) with universal rejection rate `1 / 4`. -/
theorem isPCPP_ipPcppTest {m : ℕ} (hm : 1 ≤ m) :
    (ipPcppTest m).IsPCPP (dotProductOneSet m : Set (BitString (m + m))) (1 / 4) := by
  refine isPCPP_of_exact_of_radius (d := (2 : ℝ) / (m + m : ℕ)) (by norm_num)
    ipPcppTest_complete ipPcppTest_exact ?_ ?_
  · intro w
    obtain ⟨w', hw', hdist⟩ := exists_mem_dotProductOneSet_hammingDist_le hm w
    refine ⟨w', hw', ?_⟩
    rw [Fintype.card_fin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdist) (Nat.cast_nonneg _)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Nat.cast_add, Nat.cast_ofNat]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end InnerProductPCPP

/-! ### Exercise 7.17(b): 3-query length-`O(n)` PCPP for `CQ_n` -/

section CompleteQuadraticPCPP

/-- The accepting set `{w : BitString n | completeQuadratic n w = true}` of `CQ_n`. -/
@[expose] def completeQuadraticOneSet (n : ℕ) : Set (BitString n) :=
  {w | completeQuadratic n w = true}

/-- `CQ_n w = true` iff the Hamming weight of `w` satisfies `w % 4 ∈ {2, 3}` (equivalently
`2 ≤ w % 4`). -/
theorem completeQuadratic_eq_true_iff (n : ℕ) (w : BitString n) :
    completeQuadratic n w = true ↔ 2 ≤ #{i : Fin n | w i = true} % 4 := by
  rw [completeQuadratic_apply, decide_eq_true_eq]
  set k := #{i : Fin n | w i = true}
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
  set q := k / 4
  set r := k % 4
  interval_cases r <;> rw [hdiv]
  · simp only [add_zero, Nat.not_odd_iff_even, show ¬ (2 ≤ 0) by omega, iff_false]
    rcases q with _ | q
    · exact ⟨0, rfl⟩
    · refine ⟨(q + 1) * (4 * (q + 1) - 1), ?_⟩
      have h1 : 4 * (q + 1) * (4 * (q + 1) - 1) = 2 * (2 * (q + 1) * (4 * (q + 1) - 1)) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]
      ring
  · simp only [Nat.not_odd_iff_even, show ¬ (2 ≤ 1) by omega, iff_false]
    have h1 : (4 * q + 1) * (4 * q + 1 - 1) = 2 * ((4 * q + 1) * (2 * q)) := by
      rw [Nat.add_sub_cancel]
      ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨(4 * q + 1) * q, by ring⟩
  · simp only [show (2 ≤ 2) by omega, iff_true]
    have h1 : (4 * q + 2) * (4 * q + 2 - 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by
      rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega]
      ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨4 * q ^ 2 + 3 * q, by ring⟩
  · simp only [show (2 ≤ 3) by omega, iff_true]
    have h1 : (4 * q + 3) * (4 * q + 3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by
      rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega]
      ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨4 * q ^ 2 + 5 * q + 1, by ring⟩

/-- **3-query, length-`(3 * n + 2)` PCPP tester for `CQ_n`**
[O'Donnell, Exercise 7.17(b), p. 197][ODonnell2014]. A proof
`pf : (Fin (n + 1) ⊕ Fin (n + 1)) ⊕ Fin n → Bool` stores a 2-bit running mod-4 Hamming-weight
counter `(b k, a k)` (`Sum.inl (Sum.inl k)` for the low bit, `Sum.inl (Sum.inr k)` for the high
bit) and the carry bits `c i = b i ∧ w i` (`Sum.inr i`). On a uniformly random coin in
`(Fin n ⊕ Fin n ⊕ Fin n) ⊕ Fin 3` (`3 * n + 3` checks), the tester checks one low-bit step, one
carry bit, one high-bit step, `b 0 = false`, `a 0 = false`, or `a n = true`. -/
@[expose] def cqPcppTest (n : ℕ) :
    LocalTest (Fin n ⊕ ((Fin (n + 1) ⊕ Fin (n + 1)) ⊕ Fin n))
      ((Fin n ⊕ Fin n ⊕ Fin n) ⊕ Fin 3) (Fin 3) Bool where
  query
    | Sum.inl (Sum.inl i) =>
        ![Sum.inr (Sum.inl (Sum.inl i.castSucc)), Sum.inl i, Sum.inr (Sum.inl (Sum.inl i.succ))]
    | Sum.inl (Sum.inr (Sum.inl i)) =>
        ![Sum.inr (Sum.inl (Sum.inl i.castSucc)), Sum.inl i, Sum.inr (Sum.inr i)]
    | Sum.inl (Sum.inr (Sum.inr i)) =>
        ![Sum.inr (Sum.inl (Sum.inr i.castSucc)), Sum.inr (Sum.inr i),
          Sum.inr (Sum.inl (Sum.inr i.succ))]
    | Sum.inr 0 =>
        ![Sum.inr (Sum.inl (Sum.inl 0)), Sum.inr (Sum.inl (Sum.inl 0)),
          Sum.inr (Sum.inl (Sum.inl 0))]
    | Sum.inr 1 =>
        ![Sum.inr (Sum.inl (Sum.inr 0)), Sum.inr (Sum.inl (Sum.inr 0)),
          Sum.inr (Sum.inl (Sum.inr 0))]
    | Sum.inr 2 =>
        ![Sum.inr (Sum.inl (Sum.inr (Fin.last n))), Sum.inr (Sum.inl (Sum.inr (Fin.last n))),
          Sum.inr (Sum.inl (Sum.inr (Fin.last n)))]
  Accepts
    | Sum.inl (Sum.inl _), a => xor (a 0) (a 1) = a 2
    | Sum.inl (Sum.inr (Sum.inl _)), a => (a 0 && a 1) = a 2
    | Sum.inl (Sum.inr (Sum.inr _)), a => xor (a 0) (a 1) = a 2
    | Sum.inr 0, a => a 0 = false
    | Sum.inr 1, a => a 0 = false
    | Sum.inr 2, a => a 0 = true

/-- Prefix Hamming weight `#{j < k | w j = true}` for the honest `CQ_n` counter proof. -/
private def cqPrefixWeight {n : ℕ} (w : BitString n) (k : Fin (n + 1)) : ℕ :=
  #{j ∈ univ | j.val < k.val ∧ w j = true}

private theorem cqPrefixWeight_zero {n : ℕ} (w : BitString n) :
    cqPrefixWeight w 0 = 0 := by
  simp [cqPrefixWeight]

private theorem cqPrefixWeight_succ {n : ℕ} (w : BitString n) (i : Fin n) :
    cqPrefixWeight w i.succ = cqPrefixWeight w i.castSucc + if w i = true then 1 else 0 := by
  unfold cqPrefixWeight
  have hnotmem : i ∉ univ.filter (fun j : Fin n => j.val < i.castSucc.val ∧ w j = true) := by
    simp
  by_cases hwi : w i = true
  · have hflt : (univ.filter fun j : Fin n => j.val < i.succ.val ∧ w j = true) =
        insert i (univ.filter fun j : Fin n => j.val < i.castSucc.val ∧ w j = true) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ, Fin.val_castSucc,
        Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hwj⟩
        by_cases hji : j.val = i.val
        · exact Or.inl hji
        · exact Or.inr ⟨by omega, hwj⟩
      · rintro (hji | ⟨hlt, hwj⟩)
        · have hjeq : j = i := Fin.ext hji
          exact ⟨by omega, hjeq ▸ hwi⟩
        · exact ⟨by omega, hwj⟩
    rw [hflt, card_insert_of_notMem hnotmem]
    simp [hwi]
  · have hflt : (univ.filter fun j : Fin n => j.val < i.succ.val ∧ w j = true) =
        univ.filter fun j : Fin n => j.val < i.castSucc.val ∧ w j = true := by
      ext j
      simp only [mem_filter, mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
      constructor
      · rintro ⟨hlt, hwj⟩
        refine ⟨?_, hwj⟩
        by_contra hge
        have hji : j = i := Fin.ext (by omega)
        exact hwi (hji ▸ hwj)
      · rintro ⟨hlt, hwj⟩
        exact ⟨by omega, hwj⟩
    rw [hflt]
    simp [hwi]

private theorem cqPrefixWeight_last {n : ℕ} (w : BitString n) :
    cqPrefixWeight w (Fin.last n) = #{i : Fin n | w i = true} := by
  unfold cqPrefixWeight
  congr 1
  ext j
  simp

private theorem cqPcppTest_complete {n : ℕ} (w : BitString n)
    (hw : w ∈ completeQuadraticOneSet n) :
    ∃ pf : (Fin (n + 1) ⊕ Fin (n + 1)) ⊕ Fin n → Bool,
      ∀ r, (cqPcppTest n).Passes (Sum.elim w pf) r := by
  let b : Fin (n + 1) → Bool := fun k => decide (cqPrefixWeight w k % 2 = 1)
  let a : Fin (n + 1) → Bool := fun k => decide (2 ≤ cqPrefixWeight w k % 4)
  let c : Fin n → Bool := fun i => b i.castSucc && w i
  refine ⟨Sum.elim (Sum.elim b a) c, fun r => ?_⟩
  rcases r with (i | i | i) | r
  · have hsucc := cqPrefixWeight_succ w i
    simp only [LocalTest.Passes, cqPcppTest, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr, b]
    rw [hsucc]
    set m := cqPrefixWeight w i.castSucc
    cases w i <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;>
      by_cases hm : m % 2 = 1 <;> simp [hm] <;> omega
  · simp [LocalTest.Passes, cqPcppTest, c]
  · have hsucc := cqPrefixWeight_succ w i
    simp only [LocalTest.Passes, cqPcppTest, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr, a, b, c]
    rw [hsucc]
    set m := cqPrefixWeight w i.castSucc
    cases w i <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero,
      Bool.and_false, Bool.and_true, Bool.xor_false]
    by_cases hm2 : m % 2 = 1 <;> by_cases hm4 : 2 ≤ m % 4 <;> simp [hm2, hm4] <;> omega
  · fin_cases r
    · simp [LocalTest.Passes, cqPcppTest, b, cqPrefixWeight_zero]
    · simp [LocalTest.Passes, cqPcppTest, a, cqPrefixWeight_zero]
    · have h2 : 2 ≤ #{i : Fin n | w i = true} % 4 := (completeQuadratic_eq_true_iff n w).1 hw
      simpa [LocalTest.Passes, cqPcppTest, a, cqPrefixWeight_last] using h2

private theorem cqPcppTest_exact {n : ℕ} (w : BitString n)
    (h : ∃ pf : (Fin (n + 1) ⊕ Fin (n + 1)) ⊕ Fin n → Bool,
      ∀ r, (cqPcppTest n).Passes (Sum.elim w pf) r) :
    w ∈ completeQuadraticOneSet n := by
  obtain ⟨pf, hpf⟩ := h
  let b (k : Fin (n + 1)) : Bool := pf (Sum.inl (Sum.inl k))
  let a (k : Fin (n + 1)) : Bool := pf (Sum.inl (Sum.inr k))
  let c (i : Fin n) : Bool := pf (Sum.inr i)
  have hinv : ∀ k : Fin (n + 1),
      (if a k then 2 else 0) + (if b k then 1 else 0) = cqPrefixWeight w k % 4 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have hb0 : b 0 = false := hpf (Sum.inr 0)
      have ha0 : a 0 = false := hpf (Sum.inr 1)
      simp [hb0, ha0, cqPrefixWeight_zero]
    | succ i ih =>
      have hb : xor (b i.castSucc) (w i) = b i.succ := hpf (Sum.inl (Sum.inl i))
      have hc : (b i.castSucc && w i) = c i := hpf (Sum.inl (Sum.inr (Sum.inl i)))
      have ha : xor (a i.castSucc) (c i) = a i.succ := hpf (Sum.inl (Sum.inr (Sum.inr i)))
      rw [cqPrefixWeight_succ, ← hb, ← ha, ← hc]
      cases hbi : b i.castSucc <;> cases hai : a i.castSucc <;> cases hwi : w i <;>
        simp [hbi, hai] at ih ⊢ <;> omega
  have hlast : a (Fin.last n) = true := hpf (Sum.inr 2)
  have hmod := hinv (Fin.last n)
  rw [hlast, cqPrefixWeight_last] at hmod
  exact (completeQuadratic_eq_true_iff n w).2 (by cases b (Fin.last n) <;> simp at hmod <;> omega)

/-- Turning a `true` bit to `false` decreases the Hamming weight by `1`. -/
private theorem card_filter_update_false {n : ℕ} (w : BitString n) (i : Fin n)
    (hwi : w i = true) :
    #{j : Fin n | Function.update w i false j = true} = #{j : Fin n | w j = true} - 1 := by
  have hflt : (univ.filter fun j : Fin n => Function.update w i false j = true) =
      (univ.filter fun j : Fin n => w j = true).erase i := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Function.update, hji]
  rw [hflt, card_erase_of_mem (mem_filter.2 ⟨mem_univ i, hwi⟩)]

/-- Turning a `false` bit to `true` increases the Hamming weight by `1`. -/
private theorem card_filter_update_true {n : ℕ} (w : BitString n) (i : Fin n)
    (hwi : w i = false) :
    #{j : Fin n | Function.update w i true j = true} = #{j : Fin n | w j = true} + 1 := by
  have hflt : (univ.filter fun j : Fin n => Function.update w i true j = true) =
      insert i (univ.filter fun j : Fin n => w j = true) := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Function.update, hji]
  rw [hflt, card_insert_of_notMem (by simp [hwi])]

/-- Every `n`-bit string (`2 ≤ n`) lies within Hamming distance at most `2` of
`completeQuadraticOneSet n`. -/
theorem exists_mem_completeQuadraticOneSet_hammingDist_le {n : ℕ} (hn : 2 ≤ n)
    (w : BitString n) :
    ∃ w' ∈ completeQuadraticOneSet n, hammingDist w w' ≤ 2 := by
  set wt := #{j : Fin n | w j = true}
  by_cases hge : 2 ≤ wt % 4
  · exact ⟨w, (completeQuadratic_eq_true_iff n w).2 hge, by simp⟩
  · have hmod : wt % 4 = 0 ∨ wt % 4 = 1 := by omega
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := fun h => by simpa [i0, i1] using congrArg Fin.val h
    rcases hmod with h0 | h1
    · by_cases hpos : 0 < wt
      · obtain ⟨i, hi⟩ := card_pos.1 hpos
        refine ⟨Function.update w i false, (completeQuadratic_eq_true_iff n _).2 ?_,
          (hammingDist_update_update_le w i i false false).trans' (by simp)⟩
        rw [card_filter_update_false w i (mem_filter.1 hi).2]
        omega
      · have hzero : ∀ j : Fin n, w j = false := fun j => by
          by_contra hj
          have hwt : 0 < wt :=
            card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ j, by cases h : w j <;> simp_all⟩⟩
          exact hpos hwt
        let w1 := Function.update w i0 true
        refine ⟨Function.update w1 i1 true, (completeQuadratic_eq_true_iff n _).2 ?_,
          hammingDist_update_update_le w i0 i1 true true⟩
        rw [card_filter_update_true w1 i1 (by simp [w1, hne.symm, hzero i1]),
          card_filter_update_true w i0 (hzero i0)]
        omega
    · by_cases hlt : wt < n
      · have hex : ∃ i : Fin n, w i = false := by
          by_contra hall
          push Not at hall
          have hfull : (univ.filter fun j : Fin n => w j = true) = univ :=
            filter_eq_self.2 fun j _ => by cases h : w j <;> simp_all
          have : wt = n := by simp [wt, hfull]
          omega
        obtain ⟨i, hwi⟩ := hex
        refine ⟨Function.update w i true, (completeQuadratic_eq_true_iff n _).2 ?_,
          (hammingDist_update_update_le w i i true true).trans' (by simp)⟩
        rw [card_filter_update_true w i hwi]
        omega
      · have hfull : ∀ j : Fin n, w j = true := fun j => by
          have heq : (univ.filter fun j : Fin n => w j = true) = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by simpa [Fintype.card_fin] using hlt)
          have hmem : j ∈ univ.filter (fun j : Fin n => w j = true) := by
            rw [heq]
            exact mem_univ j
          exact (mem_filter.1 hmem).2
        let w1 := Function.update w i0 false
        refine ⟨Function.update w1 i1 false, (completeQuadratic_eq_true_iff n _).2 ?_,
          hammingDist_update_update_le w i0 i1 false false⟩
        rw [card_filter_update_false w1 i1 (by simp [w1, hne.symm, hfull i1]),
          card_filter_update_false w i0 (hfull i0)]
        have hle : wt ≤ n := by
          simpa [Fintype.card_fin] using card_filter_le univ (fun j : Fin n => w j = true)
        omega

/-- **Exercise 7.17(b)** [O'Donnell, Exercise 7.17(b), p. 197][ODonnell2014]: for every `n ≥ 2`,
`cqPcppTest n` is a 3-query, proof-length-`(3 * n + 2)` PCPP system for
`{w ∈ 𝔽₂^n : CQ_n(w) = 1}` (`completeQuadraticOneSet n`) with universal rejection rate `1 / 9`. -/
theorem isPCPP_cqPcppTest {n : ℕ} (hn : 2 ≤ n) :
    (cqPcppTest n).IsPCPP (completeQuadraticOneSet n) (1 / 9) := by
  refine isPCPP_of_exact_of_radius (d := (2 : ℝ) / n) (by norm_num)
    cqPcppTest_complete cqPcppTest_exact ?_ ?_
  · intro w
    obtain ⟨w', hw', hdist⟩ := exists_mem_completeQuadraticOneSet_hammingDist_le hn w
    refine ⟨w', hw', ?_⟩
    rw [Fintype.card_fin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdist) (Nat.cast_nonneg _)
  · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end CompleteQuadraticPCPP

end Cslib.BitString
