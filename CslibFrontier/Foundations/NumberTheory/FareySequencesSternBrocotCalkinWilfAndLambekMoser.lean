/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Lemma

/-!
# Farey Sequences, Ford Circles, Stern–Brocot, Calkin–Wilf, and Lambek–Moser / Beatty / Wythoff

Strictly computable (`0 noncomputable`), zero-`Real`, and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) Diophantine, tree-enumeration, and complementary-sequence number
theory over `ℕ`, `ℤ`, and `ℚ` (historical paper years are noted below; exact paper locators not
verified offline):

1. **Farey sequences, Cauchy neighbors, Ford circles, and Dirichlet–Farey approximation:**
   computable sorted Farey sequence `fareyList n` of order `n ≥ 1`, exact cardinality
   `1 + ∑_{k = 1}^n φ(k)`, A.-L. Cauchy's 1816 proof of J. Farey's 1816 two-way unimodular
   neighbor theorem (`iff`) and consecutive-triple mediant law, L. R. Ford's 1938 zero-`Real`
   horocycle disjointness inequality and unimodular tangency equivalence (`iff`), and P. G. L.
   Dirichlet's 1842 coprime `1 / (N + 1)` rational approximation theorem for `x : ℚ`.
2. **Stern–Brocot tree, Stern's diatomic sequence, and the Calkin–Wilf–Newman bijection:**
   computable `SL_2(ℕ)` path matrices `sternBrocotMat`, explicit computable bijection
   `sternBrocotEquiv : List Bool ≃ PosRat` of M. A. Stern (1858) and A. Brocot (1861) and its
   exact binary-tree in-order isomorphism, Stern's diatomic `sternFusc` sequence, consecutive
   coprimality, exact hyperbinary representation count `|HyperbinaryRep n| = sternFusc (n + 1)`,
   N. Calkin and H. S. Wilf's 2000 computable bijection `calkinWilfEquiv : ℕ ≃ PosRat`
   (`n ↦ sternFusc (n + 1) / sternFusc (n + 2)`), and M. Newman's 2003 one-step closed recurrence
   `q ↦ (2 ⌊q⌋ + 1 - q)⁻¹` enumerating every positive rational without repetition.
3. **Lambek–Moser complementary sequences and zero-`Real` Beatty–Rayleigh / Wythoff partitions:**
   computable Galois adjoints `lambekDual` and `lambekUnboundedDual`, J. Lambek and L. Moser's
   1954 exact partition, counting, and involution theorems, zero-`Real` Lord Rayleigh (1894) and
   S. Beatty (1926) partitions for every non-square `D ≥ 2` (with explicit `(√2, 2 + √2)` and
   `(√3, (3 + √3) / 2)` theorems), and W. A. Wythoff's 1907 golden pair
   `a_n = (n + Nat.sqrt (5 * n ^ 2)) / 2`, `b_n = a_n + n` with exact disjoint partition and
   minimum-excluded (`mex`) characterization.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.FareySternBrocotAndCalkinWilf

open scoped BigOperators

/-! ### 1. Farey sequences (1816), Cauchy neighbors, Ford circles (1938), & Dirichlet–Farey -/

/-- Computable finite set of reduced rationals `q ∈ [0, 1]` with denominator `q.den ≤ n`. -/
@[expose] def fareyFinset (n : ℕ) : Finset ℚ :=
  (Finset.Icc 1 n).biUnion fun b =>
    ((Finset.range (b + 1)).filter fun a => Nat.Coprime a b).image fun (a : ℕ) => (a : ℚ) / (b : ℚ)

/-- Computable strictly increasing Farey sequence `F_n : List ℚ` of order `n`. -/
@[expose] def fareyList (n : ℕ) : List ℚ :=
  (fareyFinset n).sort (· ≤ ·)

private def ratOfCoprime (a : ℤ) (b : ℕ) (hb : b ≠ 0) (hcop : Nat.Coprime a.natAbs b) : ℚ :=
  { num := a, den := b, den_nz := hb, reduced := hcop }

private lemma ratOfCoprime_eq_div (a : ℤ) (b : ℕ) (hb : b ≠ 0) (hcop : Nat.Coprime a.natAbs b) :
    ratOfCoprime a b hb hcop = (a : ℚ) / (b : ℚ) :=
  (Rat.num_div_den (ratOfCoprime a b hb hcop)).symm

private lemma rat_num_div_of_coprime {a b : ℕ} (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    (((a : ℚ) / (b : ℚ)).num = (a : ℤ)) ∧ (((a : ℚ) / (b : ℚ)).den = b) := by
  have hcop' : Nat.Coprime (a : ℤ).natAbs b := by simpa only [Int.natAbs_natCast] using hcop
  have hEq : (a : ℚ) / (b : ℚ) = ratOfCoprime (a : ℤ) b hb hcop' := by
    rw [ratOfCoprime_eq_div, Int.cast_natCast]
  rw [hEq]
  exact ⟨rfl, rfl⟩

private lemma rat_num_le_den_of_le_one {q : ℚ} (hq1 : q ≤ 1) : q.num ≤ (q.den : ℤ) := by
  have h1 : (q.num : ℚ) / (q.den : ℚ) ≤ 1 := by
    rw [Rat.num_div_den]
    exact hq1
  have hdq : (0 : ℚ) < (q.den : ℚ) := by positivity
  exact_mod_cast (div_le_one hdq).mp h1

private lemma mem_fareyFinset_iff {n : ℕ} {q : ℚ} :
    q ∈ fareyFinset n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n := by
  constructor
  · intro hq
    simp only [fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨b, ⟨hb1, hbn⟩, a, ⟨hab, hcop⟩, rfl⟩
    have hb0 : b ≠ 0 := by omega
    have hnd := rat_num_div_of_coprime hb0 hcop
    refine ⟨?_, ?_, ?_⟩
    · positivity
    · have hbq : (0 : ℚ) < (b : ℚ) := by positivity
      rw [div_le_one hbq]
      exact_mod_cast Nat.lt_succ_iff.mp hab
    · rw [hnd.right]
      exact hbn
  · rintro ⟨hq0, hq1, hqden⟩
    simp only [fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_filter, Finset.mem_range]
    have hden_pos : 0 < q.den := q.den_pos
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
    have hnum_le_den : q.num ≤ (q.den : ℤ) := rat_num_le_den_of_le_one hq1
    have hnat : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nonneg
    refine ⟨q.den, ⟨hden_pos, hqden⟩, q.num.natAbs, ⟨?_, q.reduced⟩, ?_⟩
    · omega
    · have hcast : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
        rw [← Int.cast_natCast, hnat]
      rw [hcast, Rat.num_div_den]

private lemma fareyFinset_card {n : ℕ} (hn : 1 ≤ n) :
    (fareyFinset n).card = 1 + ∑ k ∈ Finset.Icc 1 n, Nat.totient k := by
  unfold fareyFinset
  rw [Finset.card_biUnion]
  · have hterm : ∀ b ∈ Finset.Icc 1 n,
        (((Finset.range (b + 1)).filter fun a => Nat.Coprime a b).image
          fun (a : ℕ) => (a : ℚ) / (b : ℚ)).card =
        if b = 1 then 1 + Nat.totient 1 else Nat.totient b := by
      intro b hb
      simp only [Finset.mem_Icc] at hb
      have hb0 : b ≠ 0 := by omega
      rw [Finset.card_image_of_injOn]
      · split_ifs with hb1
        · subst hb1
          decide
        · have hnot : ¬ Nat.Coprime b b := by
            rw [Nat.coprime_self]
            exact hb1
          have hfilt : (Finset.range (b + 1)).filter (fun a => Nat.Coprime a b) =
              (Finset.range b).filter (fun a => Nat.Coprime b a) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
            constructor
            · rintro ⟨ha, hcop⟩
              refine ⟨?_, hcop⟩
              by_contra hge
              have hab : a = b := by omega
              subst hab
              exact hnot hcop
            · rintro ⟨ha, hcop⟩
              exact ⟨by omega, hcop⟩
          rw [hfilt, Nat.totient_eq_card_coprime]
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
        dsimp only at heq
        have h1 := (rat_num_div_of_coprime hb0 ha₁.right).left
        have h2 := (rat_num_div_of_coprime hb0 ha₂.right).left
        have hnum : (a₁ : ℤ) = (a₂ : ℤ) := by rw [← h1, heq, h2]
        exact_mod_cast hnum
    rw [Finset.sum_congr rfl hterm]
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ (fun k => Nat.totient k) h1mem]
    have hrest :
        ∑ x ∈ (Finset.Icc 1 n).erase 1, (if x = 1 then 1 + Nat.totient 1 else Nat.totient x) =
        ∑ x ∈ (Finset.Icc 1 n).erase 1, Nat.totient x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.ne_of_mem_erase hx, ↓reduceIte]
    rw [hrest]
    simp only [↓reduceIte]
    omega
  · intro b₁ hb₁ b₂ hb₂ hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hq₁ hq₂
    rcases hq₁ with ⟨a₁, ⟨_, hc₁⟩, rfl⟩
    rcases hq₂ with ⟨a₂, ⟨_, hc₂⟩, heq⟩
    have hd₁ := (rat_num_div_of_coprime (by omega) hc₁).right
    have hd₂ := (rat_num_div_of_coprime (by omega) hc₂).right
    have : b₁ = b₂ := by rw [← hd₁, ← heq, hd₂]
    exact hne this

/-- **Farey Sequence Membership, Strict Sorting, & Exact Euler-Totient Cardinality:** for every
`n ≥ 1`, `fareyList n` is strictly increasing, consists of all `q : ℚ` with `0 ≤ q ≤ 1` and
`q.den ≤ n`, contains `0` and `1`, and has exact length `1 + ∑_{k = 1}^n Nat.totient k`. -/
theorem fareyList_sorted_mem_and_card {n : ℕ} (hn : 1 ≤ n) :
    (fareyList n).Pairwise (· < ·) ∧
      (∀ q : ℚ, q ∈ fareyList n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n) ∧
      0 ∈ fareyList n ∧
      1 ∈ fareyList n ∧
      (fareyList n).length = 1 + ∑ k ∈ Finset.Icc 1 n, Nat.totient k := by
  have hmem : ∀ x : ℚ, x ∈ fareyList n ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ n := fun x => by
    rw [fareyList, Finset.mem_sort, mem_fareyFinset_iff]
  refine ⟨?_, hmem, ?_, ?_, ?_⟩
  · exact (Finset.sortedLT_sort (fareyFinset n)).pairwise
  · rw [hmem]
    exact ⟨le_rfl, zero_le_one, by simpa only [Rat.den_zero] using hn⟩
  · rw [hmem]
    exact ⟨zero_le_one, le_rfl, by simpa only [Rat.den_one] using hn⟩
  · rw [fareyList, Finset.length_sort, fareyFinset_card hn]

/-- Consecutive-neighbor predicate for `p < q` in `fareyList n`. -/
@[expose] def IsFareyAdjacent (n : ℕ) (p q : ℚ) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < (fareyList n).length),
    (fareyList n)[i] = p ∧ (fareyList n)[i + 1] = q

private lemma farey_gap_exclusion {p q r : ℚ}
    (hdet : q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1) (hpr : p < r) (hrq : r < q) :
    p.den + q.den ≤ r.den := by
  have hu : 1 ≤ r.num * (p.den : ℤ) - p.num * (r.den : ℤ) := by
    rw [Rat.lt_iff] at hpr
    omega
  have hv : 1 ≤ q.num * (r.den : ℤ) - r.num * (q.den : ℤ) := by
    rw [Rat.lt_iff] at hrq
    omega
  have hid :
      (q.den : ℤ) * (r.num * (p.den : ℤ) - p.num * (r.den : ℤ)) +
        (p.den : ℤ) * (q.num * (r.den : ℤ) - r.num * (q.den : ℤ)) =
      (r.den : ℤ) * (q.num * (p.den : ℤ) - p.num * (q.den : ℤ)) := by
    ring
  rw [hdet, mul_one] at hid
  have h1 : (q.den : ℤ) ≤ (q.den : ℤ) * (r.num * (p.den : ℤ) - p.num * (r.den : ℤ)) := by
    nlinarith [q.den_pos]
  have h2 : (p.den : ℤ) ≤ (p.den : ℤ) * (q.num * (r.den : ℤ) - r.num * (q.den : ℤ)) := by
    nlinarith [p.den_pos]
  have hsum : (p.den : ℤ) + (q.den : ℤ) ≤ (r.den : ℤ) := by linarith
  exact_mod_cast hsum

private lemma isFareyAdjacent_iff_no_between {n : ℕ} {p q : ℚ}
    (hp : p ∈ fareyList n) (hq : q ∈ fareyList n) (hpq : p < q) :
    IsFareyAdjacent n p q ↔ ∀ r ∈ fareyList n, ¬ (p < r ∧ r < q) := by
  have hpw : (fareyList n).Pairwise (· < ·) := (Finset.sortedLT_sort (fareyFinset n)).pairwise
  have hget : ∀ (a b : ℕ) (ha : a < (fareyList n).length) (hb : b < (fareyList n).length),
      a < b → (fareyList n)[a] < (fareyList n)[b] := by
    intro a b ha hb hab
    exact List.pairwise_iff_getElem.mp hpw a b ha hb hab
  constructor
  · rintro ⟨i, hi, hip, hiq⟩ r hr ⟨hpr, hrq⟩
    rcases List.getElem_of_mem hr with ⟨j, hj, rfl⟩
    by_cases hji : j ≤ i
    · have hle : (fareyList n)[j] ≤ (fareyList n)[i] := by
        rcases eq_or_lt_of_le hji with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hget j i hj (by omega) hlt)
      rw [hip] at hle
      exact not_lt_of_ge hle hpr
    · have hi1j : i + 1 ≤ j := by omega
      have hle : (fareyList n)[i + 1] ≤ (fareyList n)[j] := by
        rcases eq_or_lt_of_le hi1j with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hget (i + 1) j hi hj hlt)
      rw [hiq] at hle
      exact not_lt_of_ge hle hrq
  · intro hno
    rcases List.getElem_of_mem hp with ⟨i, hi, hip⟩
    rcases List.getElem_of_mem hq with ⟨j, hj, hjq⟩
    have hij : i < j := by
      by_contra hge
      have hle : (fareyList n)[j] ≤ (fareyList n)[i] := by
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hget j i hj hi hlt)
      rw [hip, hjq] at hle
      exact not_lt_of_ge hle hpq
    have hjeq : j = i + 1 := by
      by_contra hne
      have hi1j : i + 1 < j := by omega
      have hmid_mem : (fareyList n)[i + 1] ∈ fareyList n := List.getElem_mem (by omega)
      have h1 : p < (fareyList n)[i + 1] := by
        rw [← hip]
        exact hget i (i + 1) hi (by omega) (Nat.lt_succ_self i)
      have h2 : (fareyList n)[i + 1] < q := by
        rw [← hjq]
        exact hget (i + 1) j (by omega) hj hi1j
      exact hno _ hmid_mem ⟨h1, h2⟩
    subst hjeq
    exact ⟨i, hj, hip, hjq⟩

private lemma cauchy_farey_neighbor_forward :
    ∀ n : ℕ, 1 ≤ n → ∀ p q : ℚ, p ∈ fareyList n → q ∈ fareyList n → p < q →
      (∀ r ∈ fareyList n, ¬ (p < r ∧ r < q)) →
      q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1 ∧ n < p.den + q.den := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _ p q hp hq hpq hno
    cases k with
    | zero =>
      rcases (mem_fareyFinset_iff.mp ((Finset.mem_sort (· ≤ ·)).mp hp)) with ⟨hp0, hp1, hpden⟩
      rcases (mem_fareyFinset_iff.mp ((Finset.mem_sort (· ≤ ·)).mp hq)) with ⟨hq0, hq1, hqden⟩
      have hbin : ∀ x : ℚ, 0 ≤ x → x ≤ 1 → x.den ≤ 1 → x = 0 ∨ x = 1 := by
        intro x hx0 hx1 hxden
        have hden1 : x.den = 1 := by have := x.den_pos; omega
        have hnum0 : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
        have hnum1 : x.num ≤ 1 := by
          have hx : (x.num : ℚ) / (1 : ℚ) ≤ 1 := by
            have := Rat.num_div_den x
            rw [hden1, Nat.cast_one] at this
            linarith
          exact_mod_cast (by simpa only [div_one] using hx : (x.num : ℚ) ≤ 1)
        have hcas : x.num = 0 ∨ x.num = 1 := by omega
        rcases hcas with h0 | h1
        · left
          rw [← Rat.num_div_den x, h0, Int.cast_zero, zero_div]
        · right
          rw [← Rat.num_div_den x, h1, hden1, Int.cast_one, Nat.cast_one, div_one]
      rcases hbin p hp0 hp1 hpden with rfl | rfl <;>
        rcases hbin q hq0 hq1 hqden with rfl | rfl
      · exact absurd hpq (lt_irrefl _)
      · norm_num
      · exact absurd hpq (by norm_num)
      · exact absurd hpq (lt_irrefl _)
    | succ m =>
      have hn : 1 ≤ m + 1 := by omega
      have hmem_n : ∀ x : ℚ, x ∈ fareyList (m + 1) ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ m + 1 :=
        fun x => by rw [fareyList, Finset.mem_sort, mem_fareyFinset_iff]
      have hmem_succ : ∀ x : ℚ, x ∈ fareyList (m + 2) ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ m + 2 :=
        fun x => by rw [fareyList, Finset.mem_sort, mem_fareyFinset_iff]
      have hsub : ∀ x : ℚ, x ∈ fareyList (m + 1) → x ∈ fareyList (m + 2) := fun x hx => by
        rcases (hmem_n x).mp hx with ⟨hx0, hx1, hxden⟩
        exact (hmem_succ x).mpr ⟨hx0, hx1, by omega⟩
      rcases (hmem_succ p).mp hp with ⟨hp0, hp1, _⟩
      rcases (hmem_succ q).mp hq with ⟨_, hq1, _⟩
      let S : Finset ℚ := (fareyFinset (m + 1)).filter (· ≤ p)
      have hS : S.Nonempty := by
        refine ⟨0, Finset.mem_filter.mpr ⟨?_, hp0⟩⟩
        rw [mem_fareyFinset_iff]
        exact ⟨le_rfl, zero_le_one, by simpa only [Rat.den_zero] using hn⟩
      let p₀ : ℚ := S.max' hS
      have hp₀_mem_S : p₀ ∈ S := Finset.max'_mem S hS
      have hp₀_fin : p₀ ∈ fareyFinset (m + 1) := (Finset.mem_filter.mp hp₀_mem_S).left
      have hp₀_mem : p₀ ∈ fareyList (m + 1) := by rw [fareyList, Finset.mem_sort]; exact hp₀_fin
      have hp₀_le_p : p₀ ≤ p := (Finset.mem_filter.mp hp₀_mem_S).right
      let T : Finset ℚ := (fareyFinset (m + 1)).filter (q ≤ ·)
      have hT : T.Nonempty := by
        refine ⟨1, Finset.mem_filter.mpr ⟨?_, hq1⟩⟩
        rw [mem_fareyFinset_iff]
        exact ⟨zero_le_one, le_rfl, by simpa only [Rat.den_one] using hn⟩
      let q₀ : ℚ := T.min' hT
      have hq₀_mem_T : q₀ ∈ T := Finset.min'_mem T hT
      have hq₀_fin : q₀ ∈ fareyFinset (m + 1) := (Finset.mem_filter.mp hq₀_mem_T).left
      have hq₀_mem : q₀ ∈ fareyList (m + 1) := by rw [fareyList, Finset.mem_sort]; exact hq₀_fin
      have hq_le_q₀ : q ≤ q₀ := (Finset.mem_filter.mp hq₀_mem_T).right
      have hp₀q₀ : p₀ < q₀ := lt_of_le_of_lt hp₀_le_p (lt_of_lt_of_le hpq hq_le_q₀)
      have hno₀ : ∀ r ∈ fareyList (m + 1), ¬ (p₀ < r ∧ r < q₀) := by
        intro r hr ⟨h1, h2⟩
        have hr_fin : r ∈ fareyFinset (m + 1) := by rwa [fareyList, Finset.mem_sort] at hr
        have hpr : p < r := by
          by_contra hle
          have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hr_fin, not_lt.mp hle⟩
          exact not_lt_of_ge (Finset.le_max' S r hrS) h1
        have hrq : r < q := by
          by_contra hge
          have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hr_fin, not_lt.mp hge⟩
          exact not_lt_of_ge (Finset.min'_le T r hrT) h2
        exact hno r (hsub r hr) ⟨hpr, hrq⟩
      rcases ih hn p₀ q₀ hp₀_mem hq₀_mem hp₀q₀ hno₀ with ⟨hIH_det, hIH_sum⟩
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hIH_sum) with hgt | heq
      · have hno_all : ∀ r ∈ fareyList (m + 2), ¬ (p₀ < r ∧ r < q₀) := by
          intro r hr ⟨h1, h2⟩
          rcases (hmem_succ r).mp hr with ⟨_, _, hrden⟩
          have hge := farey_gap_exclusion hIH_det h1 h2
          omega
        have hp_eq : p = p₀ := by
          rcases eq_or_lt_of_le hp₀_le_p with h | h
          · exact h.symm
          · exact absurd ⟨h, lt_of_lt_of_le hpq hq_le_q₀⟩ (hno_all p hp)
        have hq_eq : q = q₀ := by
          rcases eq_or_lt_of_le hq_le_q₀ with h | h
          · exact h
          · exact absurd ⟨lt_of_le_of_lt hp₀_le_p hpq, h⟩ (hno_all q hq)
        rw [hp_eq, hq_eq]
        exact ⟨hIH_det, hgt⟩
      · have hsum_eq : p₀.den + q₀.den = m + 2 := heq.symm
        let a : ℤ := p₀.num + q₀.num
        let b : ℕ := p₀.den + q₀.den
        have hdetL : a * (p₀.den : ℤ) - p₀.num * (b : ℤ) = 1 := by
          dsimp only [a, b]; push_cast; linarith
        have hdetR : q₀.num * (b : ℤ) - a * (q₀.den : ℤ) = 1 := by
          dsimp only [a, b]; push_cast; linarith
        have hcop : Nat.Coprime a.natAbs b := by
          rw [Nat.coprime_iff_gcd_eq_one]
          set g := Nat.gcd a.natAbs b
          have hga : (g : ℤ) ∣ a := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
          have hgb : (g : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
          have hg1 : (g : ℤ) ∣ 1 := by
            rw [← hdetL]
            exact dvd_sub (dvd_mul_of_dvd_left hga _) (dvd_mul_of_dvd_right hgb _)
          exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hg1)
        let med : ℚ := ratOfCoprime a b (by omega) hcop
        have hmed_num : med.num = a := rfl
        have hmed_den : med.den = b := rfl
        rcases (hmem_n p₀).mp hp₀_mem with ⟨hp₀0, hp₀1, _⟩
        rcases (hmem_n q₀).mp hq₀_mem with ⟨hq₀0, hq₀1, _⟩
        have hp₀_nn : 0 ≤ p₀.num := Rat.num_nonneg.mpr hp₀0
        have hq₀_nn : 0 ≤ q₀.num := Rat.num_nonneg.mpr hq₀0
        have hp₀_le1 : p₀.num ≤ (p₀.den : ℤ) := rat_num_le_den_of_le_one hp₀1
        have hq₀_le1 : q₀.num ≤ (q₀.den : ℤ) := rat_num_le_den_of_le_one hq₀1
        have hmed_mem : med ∈ fareyList (m + 2) := by
          rw [hmem_succ]
          refine ⟨?_, ?_, by omega⟩
          · rw [← Rat.num_div_den med, hmed_num, hmed_den]
            have ha0 : (0 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ a)
            positivity
          · rw [← Rat.num_div_den med, hmed_num, hmed_den]
            have hbq : (0 : ℚ) < (b : ℚ) := by positivity
            rw [div_le_one hbq]
            exact_mod_cast (by dsimp only [a, b]; omega : a ≤ (b : ℤ))
        have hp₀_lt_med : p₀ < med := by
          rw [Rat.lt_iff, hmed_num, hmed_den]
          linarith
        have hmed_lt_q₀ : med < q₀ := by
          rw [Rat.lt_iff, hmed_num, hmed_den]
          linarith
        have hnoL : ∀ r ∈ fareyList (m + 2), ¬ (p₀ < r ∧ r < med) := by
          intro r hr ⟨h1, h2⟩
          rcases (hmem_succ r).mp hr with ⟨_, _, hrden⟩
          have hge := farey_gap_exclusion (by rw [hmed_num, hmed_den]; exact hdetL) h1 h2
          have := p₀.den_pos
          omega
        have hnoR : ∀ r ∈ fareyList (m + 2), ¬ (med < r ∧ r < q₀) := by
          intro r hr ⟨h1, h2⟩
          rcases (hmem_succ r).mp hr with ⟨_, _, hrden⟩
          have hge := farey_gap_exclusion (by rw [hmed_num, hmed_den]; exact hdetR) h1 h2
          have := q₀.den_pos
          omega
        have htrich : ∀ r ∈ fareyList (m + 2), p₀ ≤ r → r ≤ q₀ →
            r = p₀ ∨ r = med ∨ r = q₀ := by
          intro r hr h1 h2
          rcases eq_or_lt_of_le h1 with rfl | h1'
          · exact Or.inl rfl
          · rcases lt_trichotomy r med with hlt | rfl | hgt
            · exact absurd ⟨h1', hlt⟩ (hnoL r hr)
            · exact Or.inr (Or.inl rfl)
            · rcases eq_or_lt_of_le h2 with rfl | h2'
              · exact Or.inr (Or.inr rfl)
              · exact absurd ⟨hgt, h2'⟩ (hnoR r hr)
        have hp_cases := htrich p hp hp₀_le_p (le_of_lt (lt_of_lt_of_le hpq hq_le_q₀))
        have hq_cases := htrich q hq (le_of_lt (lt_of_le_of_lt hp₀_le_p hpq)) hq_le_q₀
        rcases hp_cases with hpE | hpE | hpE <;> rcases hq_cases with hqE | hqE | hqE
        · rw [hpE, hqE] at hpq; exact absurd hpq (lt_irrefl _)
        · rw [hpE, hqE, hmed_num, hmed_den]
          exact ⟨hdetL, by have := p₀.den_pos; omega⟩
        · rw [hpE, hqE] at hno
          exact absurd ⟨hp₀_lt_med, hmed_lt_q₀⟩ (hno med hmed_mem)
        · rw [hpE, hqE] at hpq; exact absurd hpq (not_lt_of_gt hp₀_lt_med)
        · rw [hpE, hqE] at hpq; exact absurd hpq (lt_irrefl _)
        · rw [hpE, hqE, hmed_num, hmed_den]
          exact ⟨hdetR, by have := q₀.den_pos; omega⟩
        · rw [hpE, hqE] at hpq; exact absurd hpq (not_lt_of_gt hp₀q₀)
        · rw [hpE, hqE] at hpq; exact absurd hpq (not_lt_of_gt hmed_lt_q₀)
        · rw [hpE, hqE] at hpq; exact absurd hpq (lt_irrefl _)

/-- **A.-L. Cauchy's Unimodular Farey Neighbor Theorem (1816, `iff`):** for every `n ≥ 1` and every
`p, q ∈ fareyList n` with `p < q`, `p` and `q` are adjacent in `fareyList n` iff
`q.num * p.den - p.num * q.den = 1` and `n < p.den + q.den`. -/
theorem cauchy_farey_neighbor_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℚ}
    (hp : p ∈ fareyList n) (hq : q ∈ fareyList n) (hpq : p < q) :
    IsFareyAdjacent n p q ↔
      q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1 ∧ n < p.den + q.den := by
  rw [isFareyAdjacent_iff_no_between hp hq hpq]
  constructor
  · exact cauchy_farey_neighbor_forward n hn p q hp hq hpq
  · rintro ⟨hdet, hsum⟩ r hr ⟨hpr, hrq⟩
    rcases mem_fareyFinset_iff.mp ((Finset.mem_sort (· ≤ ·)).mp hr) with ⟨_, _, hrden⟩
    have hge := farey_gap_exclusion hdet hpr hrq
    omega

/-- **J. Farey (1816) & A.-L. Cauchy's (1816) Mediant Law:** for every consecutive triple
`p < q < r` in `fareyList n` (`n ≥ 1`), `q = (p.num + r.num) / (p.den + r.den)`. -/
theorem farey_mediant_law {n i : ℕ} (hn : 1 ≤ n) (hi : i + 2 < (fareyList n).length) :
    let p := (fareyList n)[i]
    let q := (fareyList n)[i + 1]
    let r := (fareyList n)[i + 2]
    p < q ∧ q < r ∧ q = ((p.num + r.num : ℤ) : ℚ) / ((p.den + r.den : ℕ) : ℚ) := by
  dsimp only
  set p := (fareyList n)[i]
  set q := (fareyList n)[i + 1]
  set r := (fareyList n)[i + 2]
  have hpw : (fareyList n).Pairwise (· < ·) := (Finset.sortedLT_sort (fareyFinset n)).pairwise
  have hpq : p < q :=
    List.pairwise_iff_getElem.mp hpw i (i + 1) (by omega) (by omega) (Nat.lt_succ_self i)
  have hqr : q < r :=
    List.pairwise_iff_getElem.mp hpw (i + 1) (i + 2) (by omega) hi (Nat.lt_succ_self (i + 1))
  have hp_mem : p ∈ fareyList n := List.getElem_mem (by omega)
  have hq_mem : q ∈ fareyList n := List.getElem_mem (by omega)
  have hr_mem : r ∈ fareyList n := List.getElem_mem hi
  have hadj1 : IsFareyAdjacent n p q := ⟨i, by omega, rfl, rfl⟩
  have hadj2 : IsFareyAdjacent n q r := ⟨i + 1, hi, rfl, rfl⟩
  have hd1 := ((cauchy_farey_neighbor_iff hn hp_mem hq_mem hpq).mp hadj1).left
  have hd2 := ((cauchy_farey_neighbor_iff hn hq_mem hr_mem hqr).mp hadj2).left
  refine ⟨hpq, hqr, ?_⟩
  have hcross : q.num * ((p.den : ℤ) + (r.den : ℤ)) = (p.num + r.num) * (q.den : ℤ) := by
    linarith
  have hden_pos : (0 : ℚ) < ((p.den + r.den : ℕ) : ℚ) := by
    have := p.den_pos
    positivity
  have hqden_pos : (0 : ℚ) < (q.den : ℚ) := by
    have := q.den_pos
    positivity
  rw [← Rat.num_div_den q, div_eq_div_iff (ne_of_gt hqden_pos) (ne_of_gt hden_pos)]
  exact_mod_cast hcross

/-- Radius `1 / (2 q.den ^ 2)` of L. R. Ford's (1938) horocycle centered at `(q, r_q)`. -/
@[expose] def fordCircleRadius (q : ℚ) : ℚ :=
  1 / (2 * (q.den : ℚ) ^ 2)

/-- **L. R. Ford's Zero-`Real` Circle Disjointness & Tangency Theorem (1938, `iff`):** for every
pair of distinct rationals `p ≠ q`, the squared center distance `(p - q)^2 + (r_p - r_q)^2` is at
least `(r_p + r_q)^2`, with equality (external tangency) iff
`|p.num * q.den - q.num * p.den| = 1`. -/
theorem ford_circle_disjoint_and_tangent_iff {p q : ℚ} (hpq : p ≠ q) :
    (fordCircleRadius p + fordCircleRadius q) ^ 2 ≤
        (p - q) ^ 2 + (fordCircleRadius p - fordCircleRadius q) ^ 2 ∧
      ((p - q) ^ 2 + (fordCircleRadius p - fordCircleRadius q) ^ 2 =
          (fordCircleRadius p + fordCircleRadius q) ^ 2 ↔
        |p.num * (q.den : ℤ) - q.num * (p.den : ℤ)| = 1) := by
  set Δ : ℤ := p.num * (q.den : ℤ) - q.num * (p.den : ℤ)
  have hp_pos : (0 : ℚ) < (p.den : ℚ) := by exact_mod_cast p.den_pos
  have hq_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hp_ne : (p.den : ℚ) ≠ 0 := ne_of_gt hp_pos
  have hq_ne : (q.den : ℚ) ≠ 0 := ne_of_gt hq_pos
  have hdiff :
      (p - q) ^ 2 + (fordCircleRadius p - fordCircleRadius q) ^ 2 -
        (fordCircleRadius p + fordCircleRadius q) ^ 2 =
      ((Δ : ℚ) ^ 2 - 1) / ((p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2) := by
    have hsub : p - q = (Δ : ℚ) / ((p.den : ℚ) * (q.den : ℚ)) := by
      have hΔ_eq : (Δ : ℚ) = (p.num : ℚ) * (q.den : ℚ) - (q.num : ℚ) * (p.den : ℚ) := by
        dsimp only [Δ]; push_cast; ring
      rw [hΔ_eq]
      conv_lhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
      field_simp
    rw [hsub, fordCircleRadius, fordCircleRadius]
    field_simp
    ring
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    apply hpq
    rw [← Rat.num_div_den p, ← Rat.num_div_den q, div_eq_div_iff hp_ne hq_ne]
    have : p.num * (q.den : ℤ) = q.num * (p.den : ℤ) := sub_eq_zero.mp h0
    exact_mod_cast this
  have hΔ_sq_ge : (1 : ℤ) ≤ Δ ^ 2 := by
    have : 1 ≤ |Δ| := Int.one_le_abs hΔ_ne
    nlinarith [sq_abs Δ]
  have hden_pos : (0 : ℚ) < (p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hnn : (0 : ℚ) ≤ ((Δ : ℚ) ^ 2 - 1) / ((p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2) := by
      have h1 : (1 : ℚ) ≤ (Δ : ℚ) ^ 2 := by exact_mod_cast hΔ_sq_ge
      exact div_nonneg (sub_nonneg.mpr h1) (le_of_lt hden_pos)
    linarith
  · rw [← sub_eq_zero, hdiff, div_eq_zero_iff]
    constructor
    · intro h
      have h0 : (Δ : ℚ) ^ 2 - 1 = 0 := h.resolve_right (ne_of_gt hden_pos)
      have hsq : Δ ^ 2 = 1 := by
        have hq1 : (Δ : ℚ) ^ 2 = 1 := sub_eq_zero.mp h0
        exact_mod_cast hq1
      have habs_sq : |Δ| ^ 2 = 1 := by rwa [sq_abs]
      nlinarith [abs_nonneg Δ]
    · intro habs
      left
      have hsq : Δ ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
      have hq1 : (Δ : ℚ) ^ 2 = 1 := by exact_mod_cast hsq
      linarith

/-- **Dirichlet–Farey Coprime Rational Approximation Theorem (1842, Zero-`Real`):** for EVERY
rational `x : ℚ` and EVERY `N ≥ 1`, there exist coprime `a : ℤ` and `1 ≤ b ≤ N` such that
`|b * x - a| * (N + 1) ≤ 1`. -/
theorem dirichlet_farey_rational_approx (x : ℚ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (a : ℤ) (b : ℕ),
      1 ≤ b ∧ b ≤ N ∧ Nat.Coprime a.natAbs b ∧
        |(b : ℚ) * x - (a : ℚ)| * ((N + 1 : ℕ) : ℚ) ≤ 1 := by
  set k : ℤ := ⌊x⌋
  set y : ℚ := x - (k : ℚ)
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Int.floor_le x)
  have hy1 : y < 1 := by
    have := Int.lt_floor_add_one x
    linarith
  let S : Finset ℚ := (fareyFinset N).filter (· ≤ y)
  have hS : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, hy0⟩⟩
    rw [mem_fareyFinset_iff]
    exact ⟨le_rfl, zero_le_one, by simpa only [Rat.den_zero] using hN⟩
  let p : ℚ := S.max' hS
  have hp_mem_S : p ∈ S := Finset.max'_mem S hS
  have hp_fin : p ∈ fareyFinset N := (Finset.mem_filter.mp hp_mem_S).left
  have hp_mem : p ∈ fareyList N := by rw [fareyList, Finset.mem_sort]; exact hp_fin
  have hp_le_y : p ≤ y := (Finset.mem_filter.mp hp_mem_S).right
  let T : Finset ℚ := (fareyFinset N).filter (y < ·)
  have hT : T.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨?_, hy1⟩⟩
    rw [mem_fareyFinset_iff]
    exact ⟨zero_le_one, le_rfl, by simpa only [Rat.den_one] using hN⟩
  let q : ℚ := T.min' hT
  have hq_mem_T : q ∈ T := Finset.min'_mem T hT
  have hq_fin : q ∈ fareyFinset N := (Finset.mem_filter.mp hq_mem_T).left
  have hq_mem : q ∈ fareyList N := by rw [fareyList, Finset.mem_sort]; exact hq_fin
  have hy_lt_q : y < q := (Finset.mem_filter.mp hq_mem_T).right
  have hpq : p < q := lt_of_le_of_lt hp_le_y hy_lt_q
  have hno : ∀ r ∈ fareyList N, ¬ (p < r ∧ r < q) := by
    intro r hr ⟨h1, h2⟩
    have hr_fin : r ∈ fareyFinset N := by rwa [fareyList, Finset.mem_sort] at hr
    by_cases hry : r ≤ y
    · exact not_lt_of_ge (Finset.le_max' S r (Finset.mem_filter.mpr ⟨hr_fin, hry⟩)) h1
    · exact not_lt_of_ge (Finset.min'_le T r (Finset.mem_filter.mpr ⟨hr_fin, not_le.mp hry⟩)) h2
  have hadj : IsFareyAdjacent N p q :=
    (isFareyAdjacent_iff_no_between hp_mem hq_mem hpq).mpr hno
  rcases (cauchy_farey_neighbor_iff hN hp_mem hq_mem hpq).mp hadj with ⟨hdet, hsum_lt⟩
  have hNsum : ((N + 1 : ℕ) : ℚ) ≤ ((p.den + q.den : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_le_of_lt hsum_lt
  have hcop_shift : ∀ (r : ℚ), Nat.Coprime (r.num + (r.den : ℤ) * k).natAbs r.den := by
    intro r
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (r.num + (r.den : ℤ) * k).natAbs r.den
    have hg1 : (g : ℤ) ∣ r.num + (r.den : ℤ) * k :=
      Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
    have hg2 : (g : ℤ) ∣ (r.den : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hgn : (g : ℤ) ∣ r.num := by
      have := dvd_sub hg1 (dvd_mul_of_dvd_left hg2 k)
      simpa only [add_sub_cancel_right] using this
    have hg_nat : g ∣ r.num.natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hgn)
    have hgd : g ∣ r.den := Nat.gcd_dvd_right _ _
    have hgg : g ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hg_nat hgd
    rw [r.reduced.gcd_eq_one] at hgg
    exact Nat.dvd_one.mp hgg
  let med : ℚ := ((p.num + q.num : ℤ) : ℚ) / ((p.den + q.den : ℕ) : ℚ)
  have hsum_pos : (0 : ℚ) < ((p.den + q.den : ℕ) : ℚ) := by
    have := p.den_pos; positivity
  have hdet_q : (q.num : ℚ) * (p.den : ℚ) - (p.num : ℚ) * (q.den : ℚ) = 1 := by
    exact_mod_cast hdet
  rcases mem_fareyFinset_iff.mp hp_fin with ⟨_, _, hpden⟩
  rcases mem_fareyFinset_iff.mp hq_fin with ⟨_, _, hqden⟩
  have hfinish : ∀ (r : ℚ), r.den ≤ N →
      |(r.den : ℚ) * y - (r.num : ℚ)| * ((p.den + q.den : ℕ) : ℚ) ≤ 1 →
      ∃ (a : ℤ) (b : ℕ),
        1 ≤ b ∧ b ≤ N ∧ Nat.Coprime a.natAbs b ∧
          |(b : ℚ) * x - (a : ℚ)| * ((N + 1 : ℕ) : ℚ) ≤ 1 := by
    intro r hrden hbd
    refine ⟨r.num + (r.den : ℤ) * k, r.den, r.den_pos, hrden, hcop_shift r, ?_⟩
    have hrew : (r.den : ℚ) * x - ((r.num + (r.den : ℤ) * k : ℤ) : ℚ) =
        (r.den : ℚ) * y - (r.num : ℚ) := by
      dsimp only [y]; push_cast; ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hNsum (abs_nonneg ((r.den : ℚ) * y - (r.num : ℚ)))
    linarith
  by_cases hym : y ≤ med
  · refine hfinish p hpden ?_
    have hp_pos : (0 : ℚ) < (p.den : ℚ) := by exact_mod_cast p.den_pos
    have hnn : 0 ≤ (p.den : ℚ) * y - (p.num : ℚ) := by
      rw [← Rat.den_mul_eq_num p]; nlinarith
    rw [abs_of_nonneg hnn]
    have h1 : (p.den : ℚ) * y ≤ (p.den : ℚ) * med :=
      mul_le_mul_of_nonneg_left hym (le_of_lt hp_pos)
    have h2 : ((p.den : ℚ) * med - (p.num : ℚ)) * ((p.den + q.den : ℕ) : ℚ) = 1 := by
      dsimp only [med]
      have hne : ((p.den + q.den : ℕ) : ℚ) ≠ 0 := ne_of_gt hsum_pos
      field_simp
      push_cast
      linarith
    nlinarith
  · refine hfinish q hqden ?_
    have hq_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
    have hnp : (q.den : ℚ) * y - (q.num : ℚ) ≤ 0 := by
      rw [← Rat.den_mul_eq_num q]; nlinarith
    rw [abs_of_nonpos hnp]
    have hmy : med ≤ y := le_of_lt (not_le.mp hym)
    have h1 : (q.den : ℚ) * med ≤ (q.den : ℚ) * y :=
      mul_le_mul_of_nonneg_left hmy (le_of_lt hq_pos)
    have h2 : ((q.num : ℚ) - (q.den : ℚ) * med) * ((p.den + q.den : ℕ) : ℚ) = 1 := by
      dsimp only [med]
      have hne : ((p.den + q.den : ℕ) : ℚ) ≠ 0 := ne_of_gt hsum_pos
      field_simp
      push_cast
      linarith
    nlinarith

/-! ### 2. Stern–Brocot tree (1858/1861), Stern `fusc`, & Calkin–Wilf–Newman (2000/2003) -/

/-- Type of strictly positive rational numbers `{q : ℚ // 0 < q}`. -/
@[expose] def PosRat : Type :=
  {q : ℚ // 0 < q}

/-- Computable `DecidableEq` on `PosRat`. -/
instance instDecidableEqPosRat : DecidableEq PosRat :=
  fun p q => decidable_of_iff (p.val = q.val) Subtype.ext_iff.symm

/-- Elementary `SL_2(ℕ)` Stern–Brocot step matrix: `false ↦ L = !![1, 1; 0, 1]`,
`true ↦ R = !![1, 0; 1, 1]`. -/
@[expose] def sternBrocotStepMat (step : Bool) : Matrix (Fin 2) (Fin 2) ℕ :=
  if step then !![1, 0; 1, 1] else !![1, 1; 0, 1]

/-- Computable `SL_2(ℕ)` path matrix `∏ step ∈ path, sternBrocotStepMat step`. -/
@[expose] def sternBrocotMat (path : List Bool) : Matrix (Fin 2) (Fin 2) ℕ :=
  (path.map sternBrocotStepMat).prod

private lemma sternBrocotMat_cons (b : Bool) (u : List Bool) :
    sternBrocotMat (b :: u) = sternBrocotStepMat b * sternBrocotMat u := by
  simp only [sternBrocotMat, List.map_cons, List.prod_cons]

private lemma sternBrocotMat_mul_false (M : Matrix (Fin 2) (Fin 2) ℕ) :
    let N := sternBrocotStepMat false * M
    N 0 0 = M 0 0 + M 1 0 ∧ N 0 1 = M 0 1 + M 1 1 ∧ N 1 0 = M 1 0 ∧ N 1 1 = M 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [sternBrocotStepMat, Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add]

private lemma sternBrocotMat_mul_true (M : Matrix (Fin 2) (Fin 2) ℕ) :
    let N := sternBrocotStepMat true * M
    N 0 0 = M 0 0 ∧ N 0 1 = M 0 1 ∧ N 1 0 = M 0 0 + M 1 0 ∧ N 1 1 = M 0 1 + M 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [sternBrocotStepMat, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]

private lemma sternBrocotMat_det_and_pos (u : List Bool) :
    let M := sternBrocotMat u
    (M.map (Nat.cast : ℕ → ℤ)).det = 1 ∧ 1 ≤ M 0 0 + M 0 1 ∧ 1 ≤ M 1 0 + M 1 1 := by
  induction u with
  | nil =>
    simp only [sternBrocotMat, List.map_nil, List.prod_nil, Matrix.det_fin_two,
      Matrix.map_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Nat.cast_one, Nat.cast_zero,
      mul_one, mul_zero, sub_zero, add_zero, zero_add, le_refl, and_self]
  | cons b u ih =>
    rcases ih with ⟨hdet, hd, hn⟩
    rw [Matrix.det_fin_two, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
      Matrix.map_apply] at hdet
    dsimp only
    rw [sternBrocotMat_cons, Matrix.det_fin_two, Matrix.map_apply, Matrix.map_apply,
      Matrix.map_apply, Matrix.map_apply]
    cases b with
    | false =>
      rcases sternBrocotMat_mul_false (sternBrocotMat u) with ⟨h00, h01, h10, h11⟩
      rw [h00, h01, h10, h11]
      refine ⟨?_, by omega, by omega⟩
      push_cast
      linarith
    | true =>
      rcases sternBrocotMat_mul_true (sternBrocotMat u) with ⟨h00, h01, h10, h11⟩
      rw [h00, h01, h10, h11]
      refine ⟨?_, by omega, by omega⟩
      push_cast
      linarith

/-- Monoid homomorphism law, unimodularity `det = 1`, row-sum positivity, and reduced-fraction
coprimality of `sternBrocotMat path` for every `path : List Bool`. -/
theorem sternBrocotMat_unimodular_and_coprime (u v : List Bool) :
    let M := sternBrocotMat u
    sternBrocotMat [] = 1 ∧
      sternBrocotMat (u ++ v) = sternBrocotMat u * sternBrocotMat v ∧
      (M.map (Nat.cast : ℕ → ℤ)).det = 1 ∧
      1 ≤ M 0 0 + M 0 1 ∧
      1 ≤ M 1 0 + M 1 1 ∧
      Nat.Coprime (M 1 0 + M 1 1) (M 0 0 + M 0 1) := by
  dsimp only
  rcases sternBrocotMat_det_and_pos u with ⟨hdet, hd, hn⟩
  refine ⟨?_, ?_, hdet, hd, hn, ?_⟩
  · simp only [sternBrocotMat, List.map_nil, List.prod_nil]
  · simp only [sternBrocotMat, List.map_append, List.prod_append]
  · set M := sternBrocotMat u
    rw [Matrix.det_fin_two, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
      Matrix.map_apply] at hdet
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (M 1 0 + M 1 1) (M 0 0 + M 0 1)
    have hgn : (g : ℤ) ∣ ((M 1 0 + M 1 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hgd : (g : ℤ) ∣ ((M 0 0 + M 0 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hbez :
        ((M 0 0 + M 0 1 : ℕ) : ℤ) * (M 1 1 : ℤ) - ((M 1 0 + M 1 1 : ℕ) : ℤ) * (M 0 1 : ℤ) = 1 := by
      push_cast
      linarith
    have hg1 : (g : ℤ) ∣ 1 := by
      rw [← hbez]
      exact dvd_sub (dvd_mul_of_dvd_left hgd _) (dvd_mul_of_dvd_left hgn _)
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hg1)

private lemma sternBrocotMat_row_pos (u : List Bool) :
    1 ≤ sternBrocotMat u 0 0 + sternBrocotMat u 0 1 ∧
      1 ≤ sternBrocotMat u 1 0 + sternBrocotMat u 1 1 := by
  rcases sternBrocotMat_det_and_pos u with ⟨_, hd, hn⟩
  exact ⟨hd, hn⟩

private lemma sternBrocotMat_coprime (u : List Bool) :
    Nat.Coprime (sternBrocotMat u 1 0 + sternBrocotMat u 1 1)
      (sternBrocotMat u 0 0 + sternBrocotMat u 0 1) := by
  rcases sternBrocotMat_unimodular_and_coprime u [] with ⟨_, _, _, _, _, hcop⟩
  exact hcop

private def sbEncode (u : List Bool) : PosRat :=
  let M := sternBrocotMat u
  let hd : M 0 0 + M 0 1 ≠ 0 := Nat.ne_of_gt (sternBrocotMat_row_pos u).left
  let hcop : Nat.Coprime (((M 1 0 + M 1 1 : ℕ) : ℤ).natAbs) (M 0 0 + M 0 1) := by
    simpa only [Int.natAbs_natCast] using sternBrocotMat_coprime u
  let q : ℚ := ratOfCoprime ((M 1 0 + M 1 1 : ℕ) : ℤ) (M 0 0 + M 0 1) hd hcop
  ⟨q, by
    have hq : q = ((M 1 0 + M 1 1 : ℕ) : ℚ) / ((M 0 0 + M 0 1 : ℕ) : ℚ) := by
      dsimp only [q]
      rw [ratOfCoprime_eq_div, Int.cast_natCast]
    rw [hq]
    have h1 : 1 ≤ M 1 0 + M 1 1 := (sternBrocotMat_row_pos u).right
    have h2 : 1 ≤ M 0 0 + M 0 1 := (sternBrocotMat_row_pos u).left
    positivity⟩

private def sbDecode (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) : List Bool :=
  if hEq : c = d then []
  else if hLt : c < d then false :: sbDecode c (d - c) hc (by omega)
  else true :: sbDecode (c - d) d (by omega) hd
termination_by c + d
decreasing_by all_goals omega

private lemma sbDecode_left_inv (u : List Bool) :
    sbDecode (sbEncode u).val.num.natAbs (sbEncode u).val.den
      (by
        have h := (sternBrocotMat_row_pos u).right
        simpa only [sbEncode, ratOfCoprime, Int.natAbs_natCast] using h)
      (sbEncode u).val.den_pos = u := by
  induction u with
  | nil =>
    have hnum : (sbEncode []).val.num.natAbs = 1 := by
      simp only [sbEncode, ratOfCoprime, sternBrocotMat, List.map_nil, List.prod_nil,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add,
        Int.natAbs_natCast]
    have hden : (sbEncode []).val.den = 1 := by
      simp only [sbEncode, ratOfCoprime, sternBrocotMat, List.map_nil, List.prod_nil,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
    unfold sbDecode
    simp only [hnum, hden, ↓reduceDIte]
  | cons b u ih =>
    set M := sternBrocotMat u
    have hnu : (sbEncode u).val.num.natAbs = M 1 0 + M 1 1 := by
      simp only [sbEncode, ratOfCoprime, Int.natAbs_natCast, M]
    have hdu : (sbEncode u).val.den = M 0 0 + M 0 1 := rfl
    have hden_pos : 1 ≤ M 0 0 + M 0 1 := (sternBrocotMat_row_pos u).left
    have hnum_pos : 1 ≤ M 1 0 + M 1 1 := (sternBrocotMat_row_pos u).right
    cases b with
    | false =>
      rcases sternBrocotMat_mul_false M with ⟨h00, h01, h10, h11⟩
      have hnc : (sbEncode (false :: u)).val.num.natAbs = M 1 0 + M 1 1 := by
        simp only [sbEncode, ratOfCoprime, Int.natAbs_natCast, sternBrocotMat_cons, M, h10, h11]
      have hdc : (sbEncode (false :: u)).val.den = (M 0 0 + M 0 1) + (M 1 0 + M 1 1) := by
        simp only [sbEncode, ratOfCoprime, sternBrocotMat_cons, M, h00, h01]
        omega
      rw [sbDecode]
      have hne : ¬ (sbEncode (false :: u)).val.num.natAbs = (sbEncode (false :: u)).val.den := by
        omega
      have hlt : (sbEncode (false :: u)).val.num.natAbs < (sbEncode (false :: u)).val.den := by
        omega
      simp only [hne, hlt, ↓reduceDIte]
      congr 1
      have hnum_eq : (sbEncode (false :: u)).val.num.natAbs = (sbEncode u).val.num.natAbs := by
        omega
      have hsub : (sbEncode (false :: u)).val.den - (sbEncode u).val.num.natAbs =
          (sbEncode u).val.den := by omega
      simp only [hnum_eq, hsub]
      exact ih
    | true =>
      rcases sternBrocotMat_mul_true M with ⟨h00, h01, h10, h11⟩
      have hnc : (sbEncode (true :: u)).val.num.natAbs = (M 0 0 + M 0 1) + (M 1 0 + M 1 1) := by
        simp only [sbEncode, ratOfCoprime, Int.natAbs_natCast, sternBrocotMat_cons, M, h10, h11]
        omega
      have hdc : (sbEncode (true :: u)).val.den = M 0 0 + M 0 1 := by
        simp only [sbEncode, ratOfCoprime, sternBrocotMat_cons, M, h00, h01]
      rw [sbDecode]
      have hne : ¬ (sbEncode (true :: u)).val.num.natAbs = (sbEncode (true :: u)).val.den := by
        omega
      have hnlt : ¬ (sbEncode (true :: u)).val.num.natAbs < (sbEncode (true :: u)).val.den := by
        omega
      simp only [hne, hnlt, ↓reduceDIte]
      congr 1
      have hden_eq : (sbEncode (true :: u)).val.den = (sbEncode u).val.den := by omega
      have hsub : (sbEncode (true :: u)).val.num.natAbs - (sbEncode u).val.den =
          (sbEncode u).val.num.natAbs := by omega
      simp only [hden_eq, hsub]
      exact ih

private lemma sbDecode_right_inv (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (hcop : Nat.Coprime c d) :
    let u := sbDecode c d hc hd
    let M := sternBrocotMat u
    M 1 0 + M 1 1 = c ∧ M 0 0 + M 0 1 = d := by
  rw [sbDecode]
  split_ifs with hEq hLt
  · subst hEq
    have hc1 : c = 1 := by rwa [Nat.coprime_self] at hcop
    subst hc1
    simp only [sternBrocotMat, List.map_nil, List.prod_nil, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add, add_zero, and_self]
  · have hcop' : Nat.Coprime c (d - c) := by
      have hadd : c + (d - c) = d := by omega
      rw [← hadd] at hcop
      exact Nat.coprime_self_add_right.mp hcop
    have ih := sbDecode_right_inv c (d - c) hc (by omega) hcop'
    dsimp only at ih ⊢
    rw [sternBrocotMat_cons]
    rcases sternBrocotMat_mul_false (sternBrocotMat (sbDecode c (d - c) hc (by omega))) with
      ⟨h00, h01, h10, h11⟩
    rw [h00, h01, h10, h11]
    omega
  · have hcop' : Nat.Coprime (c - d) d := by
      have hadd : d + (c - d) = c := by omega
      rw [← hadd] at hcop
      exact (Nat.coprime_self_add_right.mp hcop.symm).symm
    have ih := sbDecode_right_inv (c - d) d (by omega) hd hcop'
    dsimp only at ih ⊢
    rw [sternBrocotMat_cons]
    rcases sternBrocotMat_mul_true (sternBrocotMat (sbDecode (c - d) d (by omega) hd)) with
      ⟨h00, h01, h10, h11⟩
    rw [h00, h01, h10, h11]
    omega
termination_by c + d
decreasing_by all_goals omega

/-- **M. A. Stern (1858) & A. Brocot's (1861) Computable Tree Bijection `List Bool ≃ PosRat`**
sending `path` to `(M 1 0 + M 1 1) / (M 0 0 + M 0 1)` where `M = sternBrocotMat path`. -/
def sternBrocotEquiv : List Bool ≃ PosRat where
  toFun := sbEncode
  invFun q :=
    sbDecode q.val.num.natAbs q.val.den
      (by
        have hpos : 0 < q.val.num := Rat.num_pos.mpr q.property
        omega)
      q.val.den_pos
  left_inv u := sbDecode_left_inv u
  right_inv q := by
    apply Subtype.ext
    have hpos : 0 < q.val.num := Rat.num_pos.mpr q.property
    have hnum_ge : 1 ≤ q.val.num.natAbs := by omega
    have hinv := sbDecode_right_inv q.val.num.natAbs q.val.den hnum_ge q.val.den_pos q.val.reduced
    dsimp only at hinv
    have hnat : ((q.val.num.natAbs : ℕ) : ℤ) = q.val.num := Int.natAbs_of_nonneg (le_of_lt hpos)
    apply Rat.ext
    · change (((sternBrocotMat _ 1 0 + sternBrocotMat _ 1 1 : ℕ) : ℤ)) = q.val.num
      rw [hinv.left, hnat]
    · change sternBrocotMat _ 0 0 + sternBrocotMat _ 0 1 = q.val.den
      exact hinv.right

/-- Computable binary-tree in-order strict comparison on `List Bool` (`false < [] < true`). -/
@[expose] def sternBrocotInOrderLt : List Bool → List Bool → Bool
  | [], [] => false
  | [], b :: _ => b
  | b :: _, [] => !b
  | a :: u, b :: v => if a == b then sternBrocotInOrderLt u v else (!a) && b

private lemma sbEncode_val_eq_div (u : List Bool) :
    let M := sternBrocotMat u
    (sternBrocotEquiv u).val = ((M 1 0 + M 1 1 : ℕ) : ℚ) / ((M 0 0 + M 0 1 : ℕ) : ℚ) := by
  change (sbEncode u).val = _
  dsimp only [sbEncode]
  rw [ratOfCoprime_eq_div, Int.cast_natCast]

private lemma sbEncode_false_lt_one (u : List Bool) : (sternBrocotEquiv (false :: u)).val < 1 := by
  rw [sbEncode_val_eq_div, sternBrocotMat_cons]
  rcases sternBrocotMat_mul_false (sternBrocotMat u) with ⟨h00, h01, h10, h11⟩
  rw [h00, h01, h10, h11]
  have hd_pos := (sternBrocotMat_row_pos u).left
  have hsum_pos : 1 ≤ sternBrocotMat u 0 0 + sternBrocotMat u 1 0 +
      (sternBrocotMat u 0 1 + sternBrocotMat u 1 1) := by omega
  exact (div_lt_one (by positivity : (0 : ℚ) < _)).mpr (by exact_mod_cast (by omega :
    sternBrocotMat u 1 0 + sternBrocotMat u 1 1 <
      sternBrocotMat u 0 0 + sternBrocotMat u 1 0 +
      (sternBrocotMat u 0 1 + sternBrocotMat u 1 1)))

private lemma one_lt_sbEncode_true (u : List Bool) : 1 < (sternBrocotEquiv (true :: u)).val := by
  rw [sbEncode_val_eq_div, sternBrocotMat_cons]
  rcases sternBrocotMat_mul_true (sternBrocotMat u) with ⟨h00, h01, h10, h11⟩
  rw [h00, h01, h10, h11]
  rcases sternBrocotMat_row_pos u with ⟨hd_pos, hn_pos⟩
  exact (one_lt_div (by positivity : (0 : ℚ) < _)).mpr (by exact_mod_cast (by omega :
    sternBrocotMat u 0 0 + sternBrocotMat u 0 1 <
      sternBrocotMat u 0 0 + sternBrocotMat u 1 0 +
      (sternBrocotMat u 0 1 + sternBrocotMat u 1 1)))

private lemma sbEncode_cons_lt_iff (a : Bool) (u v : List Bool) :
    (sternBrocotEquiv (a :: u)).val < (sternBrocotEquiv (a :: v)).val ↔
      (sternBrocotEquiv u).val < (sternBrocotEquiv v).val := by
  rw [Rat.lt_iff, Rat.lt_iff]
  change (((sternBrocotMat (a :: u) 1 0 + sternBrocotMat (a :: u) 1 1 : ℕ) : ℤ) *
      ((sternBrocotMat (a :: v) 0 0 + sternBrocotMat (a :: v) 0 1 : ℕ) : ℤ) <
      ((sternBrocotMat (a :: v) 1 0 + sternBrocotMat (a :: v) 1 1 : ℕ) : ℤ) *
      ((sternBrocotMat (a :: u) 0 0 + sternBrocotMat (a :: u) 0 1 : ℕ) : ℤ)) ↔
    (((sternBrocotMat u 1 0 + sternBrocotMat u 1 1 : ℕ) : ℤ) *
      ((sternBrocotMat v 0 0 + sternBrocotMat v 0 1 : ℕ) : ℤ) <
      ((sternBrocotMat v 1 0 + sternBrocotMat v 1 1 : ℕ) : ℤ) *
      ((sternBrocotMat u 0 0 + sternBrocotMat u 0 1 : ℕ) : ℤ))
  rw [sternBrocotMat_cons, sternBrocotMat_cons]
  cases a with
  | false =>
    rcases sternBrocotMat_mul_false (sternBrocotMat u) with ⟨u00, u01, u10, u11⟩
    rcases sternBrocotMat_mul_false (sternBrocotMat v) with ⟨v00, v01, v10, v11⟩
    rw [u00, u01, u10, u11, v00, v01, v10, v11]
    push_cast
    constructor <;> intro h <;> nlinarith
  | true =>
    rcases sternBrocotMat_mul_true (sternBrocotMat u) with ⟨u00, u01, u10, u11⟩
    rcases sternBrocotMat_mul_true (sternBrocotMat v) with ⟨v00, v01, v10, v11⟩
    rw [u00, u01, u10, u11, v00, v01, v10, v11]
    push_cast
    constructor <;> intro h <;> nlinarith

private lemma sternBrocotEquiv_nil_val : (sternBrocotEquiv []).val = 1 := by
  rw [sbEncode_val_eq_div]
  simp only [sternBrocotMat, List.map_nil, List.prod_nil, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add, add_zero, Nat.cast_one, div_one]

private lemma sternBrocotInOrderLt_iff (u v : List Bool) :
    sternBrocotInOrderLt u v = true ↔ (sternBrocotEquiv u).val < (sternBrocotEquiv v).val := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp only [sternBrocotInOrderLt, Bool.false_eq_true, lt_self_iff_false]
    | cons b v =>
      rw [sternBrocotInOrderLt, sternBrocotEquiv_nil_val]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, false_iff]
        exact not_lt_of_gt (sbEncode_false_lt_one v)
      | true =>
        simp only [true_iff]
        exact one_lt_sbEncode_true v
  | cons a u ih =>
    cases v with
    | nil =>
      rw [sternBrocotInOrderLt, sternBrocotEquiv_nil_val]
      cases a with
      | false =>
        simp only [Bool.not_false, true_iff]
        exact sbEncode_false_lt_one u
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, false_iff]
        exact not_lt_of_gt (one_lt_sbEncode_true u)
    | cons b v =>
      rw [sternBrocotInOrderLt]
      cases a <;> cases b
      · simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih v, sbEncode_cons_lt_iff]
      · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, Bool.and_self, true_iff]
        exact lt_trans (sbEncode_false_lt_one u) (one_lt_sbEncode_true v)
      · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
          Bool.and_self, false_iff]
        exact not_lt_of_gt (lt_trans (sbEncode_false_lt_one v) (one_lt_sbEncode_true u))
      · simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih v, sbEncode_cons_lt_iff]

/-- **Stern–Brocot Reduced-Fraction Law & Strict Binary-Tree In-Order Isomorphism (`iff`):**
`sternBrocotEquiv path` has exact reduced numerator `M 1 0 + M 1 1` and denominator
`M 0 0 + M 0 1`, maps `[] ↦ 1`, and is a strict order-isomorphism from
`(List Bool, sternBrocotInOrderLt)` onto `(PosRat, <)`. -/
theorem sternBrocotEquiv_reduced_and_inorder_iff (u : List Bool) :
    let M := sternBrocotMat u
    (sternBrocotEquiv u).val.num = ((M 1 0 + M 1 1 : ℕ) : ℤ) ∧
      (sternBrocotEquiv u).val.den = M 0 0 + M 0 1 ∧
      (sternBrocotEquiv []).val = 1 ∧
      ∀ v : List Bool,
        sternBrocotInOrderLt u v = true ↔ (sternBrocotEquiv u).val < (sternBrocotEquiv v).val :=
  ⟨rfl, rfl, sternBrocotEquiv_nil_val, fun v => sternBrocotInOrderLt_iff u v⟩

/-- **M. A. Stern's (1858) Computable Diatomic Sequence `sternFusc : ℕ → ℕ`:**
`sternFusc 0 = 0`, `sternFusc 1 = 1`, `sternFusc (2 n) = sternFusc n`,
`sternFusc (2 n + 1) = sternFusc n + sternFusc (n + 1)`. -/
def sternFusc (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else if n % 2 = 0 then sternFusc (n / 2)
  else sternFusc (n / 2) + sternFusc (n / 2 + 1)
termination_by n
decreasing_by all_goals omega

private lemma sternFusc_zero : sternFusc 0 = 0 := by rw [sternFusc]; decide
private lemma sternFusc_one : sternFusc 1 = 1 := by rw [sternFusc]; decide

private lemma sternFusc_two_mul (n : ℕ) : sternFusc (2 * n) = sternFusc n := by
  cases n with
  | zero => simp only [mul_zero]
  | succ k =>
    rw [sternFusc]
    have h1 : ¬ 2 * (k + 1) ≤ 1 := by omega
    have h2 : (2 * (k + 1)) % 2 = 0 := by omega
    have h3 : (2 * (k + 1)) / 2 = k + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]

private lemma sternFusc_two_mul_add_one (n : ℕ) :
    sternFusc (2 * n + 1) = sternFusc n + sternFusc (n + 1) := by
  cases n with
  | zero =>
    simp only [mul_zero, zero_add, sternFusc_zero, sternFusc_one]
  | succ k =>
    rw [sternFusc]
    have h1 : ¬ 2 * (k + 1) + 1 ≤ 1 := by omega
    have h2 : ¬ (2 * (k + 1) + 1) % 2 = 0 := by omega
    have h3 : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]

private lemma sternFusc_pos_and_coprime :
    ∀ n : ℕ, 1 ≤ sternFusc (n + 1) ∧ Nat.Coprime (sternFusc n) (sternFusc (n + 1)) := by
  intro n
  refine Nat.strongRecOn n fun m ih => ?_
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · cases k with
    | zero =>
      simp only [mul_zero, zero_add, sternFusc_zero, sternFusc_one, le_refl,
        Nat.coprime_zero_left, and_self]
    | succ j =>
      have hlt : j + 1 < 2 * (j + 1) := by omega
      have hprev := ih (j + 1) hlt
      have hlt0 : j < 2 * (j + 1) := by omega
      have hprev0 := ih j hlt0
      rw [sternFusc_two_mul, sternFusc_two_mul_add_one]
      refine ⟨by omega, ?_⟩
      exact Nat.coprime_self_add_right.mpr hprev.right
  · have hlt : k < 2 * k + 1 := by omega
    have hprev := ih k hlt
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h2, sternFusc_two_mul_add_one, sternFusc_two_mul]
    refine ⟨hprev.left, ?_⟩
    exact (Nat.coprime_add_self_right.mpr hprev.right.symm).symm

/-- Defining binary recurrences, strict positivity for `n ≥ 1`, and consecutive coprimality
`Nat.Coprime (sternFusc n) (sternFusc (n + 1))` of Stern's diatomic sequence. -/
theorem sternFusc_recurrence_and_coprime (n : ℕ) :
    sternFusc 0 = 0 ∧
      sternFusc 1 = 1 ∧
      sternFusc (2 * n) = sternFusc n ∧
      sternFusc (2 * n + 1) = sternFusc n + sternFusc (n + 1) ∧
      1 ≤ sternFusc (n + 1) ∧
      Nat.Coprime (sternFusc n) (sternFusc (n + 1)) :=
  ⟨sternFusc_zero, sternFusc_one, sternFusc_two_mul n, sternFusc_two_mul_add_one n,
    (sternFusc_pos_and_coprime n).left, (sternFusc_pos_and_coprime n).right⟩

/-- Little-endian base-`2` evaluation `∑_i d_i 2^i` of a hyperbinary digit list
with digits `d_i ∈ {0, 1, 2}`. -/
@[expose] def hyperbinaryEval : List (Fin 3) → ℕ
  | [] => 0
  | d :: ds => d.val + 2 * hyperbinaryEval ds

/-- Canonical (no trailing zero) hyperbinary representations `n = ∑_i d_i 2^i`
with digits `d_i ∈ Fin 3`. -/
@[expose] def HyperbinaryRep (n : ℕ) : Type :=
  {ds : List (Fin 3) // hyperbinaryEval ds = n ∧ ∀ h : ds ≠ [], ds.getLast h ≠ 0}

/-- Computable `DecidableEq` on `HyperbinaryRep n`. -/
instance instDecidableEqHyperbinaryRep (n : ℕ) : DecidableEq (HyperbinaryRep n) :=
  fun x y => decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

private lemma hyperbinaryEval_append (xs ys : List (Fin 3)) :
    hyperbinaryEval (xs ++ ys) = hyperbinaryEval xs + 2 ^ xs.length * hyperbinaryEval ys := by
  induction xs with
  | nil => simp only [List.nil_append, hyperbinaryEval, List.length_nil, pow_zero, one_mul,
      zero_add]
  | cons d xs ih =>
    simp only [List.cons_append, hyperbinaryEval, List.length_cons, pow_succ, ih]
    ring

private lemma hyperbinaryRep_length_le {n : ℕ} {ds : List (Fin 3)}
    (heval : hyperbinaryEval ds = n) (hlast : ∀ h : ds ≠ [], ds.getLast h ≠ 0) :
    ds.length ≤ n := by
  cases ds with
  | nil => simp only [List.length_nil, Nat.zero_le]
  | cons d rest =>
    have hne : d :: rest ≠ [] := List.cons_ne_nil d rest
    have hsplit : d :: rest = (d :: rest).dropLast ++ [(d :: rest).getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    have hdl : ((d :: rest).dropLast).length + 1 = (d :: rest).length := by
      rw [List.length_dropLast]
      simp only [List.length_cons]
      omega
    have hlast_ne : (d :: rest).getLast hne ≠ 0 := hlast hne
    have hlast_pos : 1 ≤ ((d :: rest).getLast hne).val := by
      by_contra h0
      have hv : ((d :: rest).getLast hne).val = 0 := by omega
      exact hlast_ne (Fin.ext hv)
    have hge : 2 ^ ((d :: rest).dropLast).length ≤ hyperbinaryEval (d :: rest) := by
      conv_rhs => rw [hsplit, hyperbinaryEval_append]
      have hsing : hyperbinaryEval [(d :: rest).getLast hne] = ((d :: rest).getLast hne).val := by
        simp only [hyperbinaryEval, mul_zero, add_zero]
      rw [hsing]
      nlinarith [Nat.one_le_two_pow (n := ((d :: rest).dropLast).length)]
    have hpow : ((d :: rest).dropLast).length < 2 ^ ((d :: rest).dropLast).length :=
      Nat.lt_two_pow_self
    omega

private lemma getLast_ne_zero_iff_getLast? (ds : List (Fin 3)) :
    (∀ h : ds ≠ [], ds.getLast h ≠ 0) ↔ ds.getLast? ≠ some 0 := by
  cases ds with
  | nil => simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, List.getLast?_nil,
      reduceCtorEq, not_false_eq_true]
  | cons d rest =>
    have hne : d :: rest ≠ [] := List.cons_ne_nil d rest
    rw [List.getLast?_eq_some_getLast hne]
    constructor
    · intro h heq
      exact h hne (Option.some.inj heq)
    · intro h _ heq
      exact h (congrArg some heq)

/-- Computable `Fintype` structure on `HyperbinaryRep n` (via length bound `ds.length ≤ n`). -/
instance instFintypeHyperbinaryRep (n : ℕ) : Fintype (HyperbinaryRep n) :=
  let allLists : Finset (List (Fin 3)) :=
    (Finset.univ : Finset (Σ len : Fin (n + 1), Fin len.val → Fin 3)).image
      fun p => List.ofFn p.snd
  let validLists : Finset (List (Fin 3)) :=
    allLists.filter fun ds => hyperbinaryEval ds = n ∧ ds.getLast? ≠ some 0
  Fintype.subtype validLists fun ds => by
    simp only [validLists, allLists, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, getLast_ne_zero_iff_getLast?]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · rintro ⟨heval, hlast⟩
      refine ⟨?_, heval, hlast⟩
      have hlen : ds.length < n + 1 :=
        Nat.lt_succ_of_le (hyperbinaryRep_length_le heval
          ((getLast_ne_zero_iff_getLast? ds).mpr hlast))
      refine ⟨⟨⟨ds.length, hlen⟩, fun i => ds[i.val]⟩, ?_⟩
      exact List.ofFn_getElem

private def hyperbinaryRepZeroEquiv : HyperbinaryRep 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], rfl, fun h => absurd rfl h⟩
  left_inv x := by
    apply Subtype.ext
    have hlen := hyperbinaryRep_length_le x.property.left x.property.right
    exact (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)).symm
  right_inv _ := rfl

private lemma getLast_cons_ne_zero (d : Fin 3) (hd : d ≠ 0) (ds : List (Fin 3))
    (hlast : ∀ h : ds ≠ [], ds.getLast h ≠ 0) :
    ∀ h : d :: ds ≠ [], (d :: ds).getLast h ≠ 0 := by
  intro _
  cases ds with
  | nil => exact hd
  | cons a rest =>
    have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
    rw [List.getLast_cons hne]
    exact hlast hne

private def hyperbinaryRepOddEquiv (k : ℕ) : HyperbinaryRep (2 * k + 1) ≃ HyperbinaryRep k where
  toFun
    | ⟨[], h⟩ => absurd h.left (by simp only [hyperbinaryEval]; omega)
    | ⟨d :: ds, h⟩ =>
      ⟨ds, by
        have hev := h.left
        rw [hyperbinaryEval] at hev
        have hdlt : d.val < 3 := d.isLt
        omega,
        fun hne => by
          have hl := h.right (List.cons_ne_nil d ds)
          rwa [List.getLast_cons hne] at hl⟩
  invFun y :=
    ⟨(1 : Fin 3) :: y.val, by
      simp only [hyperbinaryEval, Fin.val_one, y.property.left]
      omega,
      getLast_cons_ne_zero 1 (by decide) y.val y.property.right⟩
  left_inv
    | ⟨[], h⟩ => absurd h.left (by simp only [hyperbinaryEval]; omega)
    | ⟨d :: ds, h⟩ => by
      apply Subtype.ext
      have hev := h.left
      rw [hyperbinaryEval] at hev
      have hdlt : d.val < 3 := d.isLt
      have hd1 : d = 1 := Fin.ext (by omega)
      subst hd1
      rfl
  right_inv y := by
    apply Subtype.ext
    rfl

private def hyperbinaryRepEvenSuccEquiv (k : ℕ) :
    HyperbinaryRep (2 * (k + 1)) ≃ HyperbinaryRep (k + 1) ⊕ HyperbinaryRep k where
  toFun
    | ⟨[], h⟩ => absurd h.left (by simp only [hyperbinaryEval]; omega)
    | ⟨d :: ds, h⟩ =>
      if hd0 : d.val = 0 then
        Sum.inl ⟨ds, by
          have hev := h.left
          rw [hyperbinaryEval, hd0] at hev
          omega,
          fun hne => by
            have hl := h.right (List.cons_ne_nil d ds)
            rwa [List.getLast_cons hne] at hl⟩
      else
        Sum.inr ⟨ds, by
          have hev := h.left
          rw [hyperbinaryEval] at hev
          have hdlt : d.val < 3 := d.isLt
          omega,
          fun hne => by
            have hl := h.right (List.cons_ne_nil d ds)
            rwa [List.getLast_cons hne] at hl⟩
  invFun
    | Sum.inl y =>
      ⟨(0 : Fin 3) :: y.val, by
        simp only [hyperbinaryEval, Fin.val_zero, zero_add, y.property.left],
        fun _ => by
          have hne : y.val ≠ [] := by
            intro hnil
            have hev := y.property.left
            rw [hnil, hyperbinaryEval] at hev
            omega
          rw [List.getLast_cons hne]
          exact y.property.right hne⟩
    | Sum.inr y =>
      ⟨(2 : Fin 3) :: y.val, by
        simp only [hyperbinaryEval, y.property.left]
        change 2 + 2 * k = 2 * (k + 1)
        omega,
        getLast_cons_ne_zero 2 (by decide) y.val y.property.right⟩
  left_inv
    | ⟨[], h⟩ => absurd h.left (by simp only [hyperbinaryEval]; omega)
    | ⟨d :: ds, h⟩ => by
      apply Subtype.ext
      have hev := h.left
      rw [hyperbinaryEval] at hev
      have hdlt : d.val < 3 := d.isLt
      by_cases hd0 : d.val = 0
      · have hdeq : d = 0 := Fin.ext hd0
        subst hdeq
        rfl
      · have hdeq : d = 2 := Fin.ext (by omega)
        subst hdeq
        rfl
  right_inv
    | Sum.inl ⟨l, hl⟩ => rfl
    | Sum.inr ⟨l, hl⟩ => rfl

private lemma card_hyperbinaryRep (n : ℕ) :
    Fintype.card (HyperbinaryRep n) = sternFusc (n + 1) := by
  refine Nat.strongRecOn n fun m ih => ?_
  cases m with
  | zero =>
    rw [Fintype.card_congr hyperbinaryRepZeroEquiv, Fintype.card_unique, sternFusc_one]
  | succ r =>
    rcases Nat.even_or_odd' (r + 1) with ⟨k, hk | hk⟩
    · cases k with
      | zero => omega
      | succ j =>
        have hm : r + 1 = 2 * (j + 1) := hk
        rw [hm, Fintype.card_congr (hyperbinaryRepEvenSuccEquiv j), Fintype.card_sum,
          ih (j + 1) (by omega), ih j (by omega), sternFusc_two_mul_add_one]
        omega
    · have hm : r + 1 = 2 * k + 1 := hk
      have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [hm, h2, Fintype.card_congr (hyperbinaryRepOddEquiv k), ih k (by omega),
        sternFusc_two_mul]

/-- **Hyperbinary Representation Theorem:** for every `n : ℕ`, the exact number of canonical
hyperbinary representations of `n` equals `sternFusc (n + 1)`. -/
theorem sternFusc_eq_card_hyperbinaryRep (n : ℕ) :
    Fintype.card (HyperbinaryRep n) = sternFusc (n + 1) :=
  card_hyperbinaryRep n

private def cwEncode (n : ℕ) : PosRat :=
  let h2 : sternFusc (n + 2) ≠ 0 := Nat.ne_of_gt (sternFusc_pos_and_coprime (n + 1)).left
  let hcop : Nat.Coprime ((sternFusc (n + 1) : ℤ).natAbs) (sternFusc (n + 2)) := by
    simpa only [Int.natAbs_natCast] using (sternFusc_pos_and_coprime (n + 1)).right
  let q : ℚ := ratOfCoprime (sternFusc (n + 1) : ℤ) (sternFusc (n + 2)) h2 hcop
  ⟨q, by
    have hq : q = (sternFusc (n + 1) : ℚ) / (sternFusc (n + 2) : ℚ) := by
      dsimp only [q]
      rw [ratOfCoprime_eq_div, Int.cast_natCast]
    rw [hq]
    have h1 : 1 ≤ sternFusc (n + 1) := (sternFusc_pos_and_coprime n).left
    have h2' : 1 ≤ sternFusc (n + 2) := (sternFusc_pos_and_coprime (n + 1)).left
    positivity⟩

private def cwDecode (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : ℕ :=
  if hEq : a = b then 0
  else if hLt : a < b then 2 * cwDecode a (b - a) ha (by omega) + 1
  else 2 * cwDecode (a - b) b (by omega) hb + 2
termination_by a + b
decreasing_by all_goals omega

private lemma sternFusc_two : sternFusc 2 = 1 := by
  change sternFusc (2 * 1) = 1
  rw [sternFusc_two_mul, sternFusc_one]

private lemma sternFusc_succ_cast_ne_zero (n : ℕ) : (sternFusc (n + 1) : ℚ) ≠ 0 := by
  have := (sternFusc_pos_and_coprime n).left
  positivity

private lemma cwDecode_left_inv (n : ℕ) :
    cwDecode (sternFusc (n + 1)) (sternFusc (n + 2))
      (sternFusc_pos_and_coprime n).left (sternFusc_pos_and_coprime (n + 1)).left = n := by
  refine Nat.strongRecOn n fun m ih => ?_
  cases m with
  | zero =>
    rw [cwDecode]
    have h1 : sternFusc (0 + 1) = 1 := sternFusc_one
    have h2 : sternFusc (0 + 2) = 1 := sternFusc_two
    simp only [h1, h2, ↓reduceDIte]
  | succ r =>
    rcases Nat.even_or_odd' (r + 1) with ⟨k, hk | hk⟩
    · cases k with
      | zero => omega
      | succ j =>
        have ha : sternFusc (r + 1 + 1) = sternFusc (j + 1) + sternFusc (j + 2) := by
          have : r + 1 + 1 = 2 * (j + 1) + 1 := by omega
          rw [this, sternFusc_two_mul_add_one]
        have hb : sternFusc (r + 1 + 2) = sternFusc (j + 2) := by
          have : r + 1 + 2 = 2 * (j + 2) := by omega
          rw [this, sternFusc_two_mul]
        have h1 : 1 ≤ sternFusc (j + 1) := (sternFusc_pos_and_coprime j).left
        have h2 : 1 ≤ sternFusc (j + 2) := (sternFusc_pos_and_coprime (j + 1)).left
        rw [cwDecode]
        have hne : ¬ sternFusc (r + 1 + 1) = sternFusc (r + 1 + 2) := by omega
        have hnlt : ¬ sternFusc (r + 1 + 1) < sternFusc (r + 1 + 2) := by omega
        simp only [hne, hnlt, ↓reduceDIte]
        have hsub : sternFusc (r + 1 + 1) - sternFusc (j + 2) = sternFusc (j + 1) := by omega
        simp only [hb, hsub]
        rw [ih j (by omega)]
        omega
    · have ha : sternFusc (r + 1 + 1) = sternFusc (k + 1) := by
        have : r + 1 + 1 = 2 * (k + 1) := by omega
        rw [this, sternFusc_two_mul]
      have hb : sternFusc (r + 1 + 2) = sternFusc (k + 1) + sternFusc (k + 2) := by
        have : r + 1 + 2 = 2 * (k + 1) + 1 := by omega
        rw [this, sternFusc_two_mul_add_one]
      have h1 : 1 ≤ sternFusc (k + 1) := (sternFusc_pos_and_coprime k).left
      have h2 : 1 ≤ sternFusc (k + 2) := (sternFusc_pos_and_coprime (k + 1)).left
      rw [cwDecode]
      have hne : ¬ sternFusc (r + 1 + 1) = sternFusc (r + 1 + 2) := by omega
      have hlt : sternFusc (r + 1 + 1) < sternFusc (r + 1 + 2) := by omega
      simp only [hne, hlt, ↓reduceDIte]
      have hsub : sternFusc (r + 1 + 2) - sternFusc (k + 1) = sternFusc (k + 2) := by omega
      simp only [ha, hsub]
      rw [ih k (by omega)]
      omega

private lemma cwDecode_right_inv (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    let n := cwDecode a b ha hb
    sternFusc (n + 1) = a ∧ sternFusc (n + 2) = b := by
  rw [cwDecode]
  split_ifs with hEq hLt
  · subst hEq
    have ha1 : a = 1 := by rwa [Nat.coprime_self] at hcop
    subst ha1
    refine ⟨sternFusc_one, ?_⟩
    change sternFusc (2 * 1) = 1
    rw [sternFusc_two_mul, sternFusc_one]
  · have hcop' : Nat.Coprime a (b - a) := by
      have hadd : a + (b - a) = b := by omega
      rw [← hadd] at hcop
      exact Nat.coprime_self_add_right.mp hcop
    have ih := cwDecode_right_inv a (b - a) ha (by omega) hcop'
    dsimp only at ih ⊢
    set k := cwDecode a (b - a) ha (by omega)
    have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have h2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    rw [h1, h2, sternFusc_two_mul, sternFusc_two_mul_add_one, ih.left, ih.right]
    omega
  · have hcop' : Nat.Coprime (a - b) b := by
      have hadd : b + (a - b) = a := by omega
      rw [← hadd] at hcop
      exact (Nat.coprime_self_add_right.mp hcop.symm).symm
    have ih := cwDecode_right_inv (a - b) b (by omega) hb hcop'
    dsimp only at ih ⊢
    set k := cwDecode (a - b) b (by omega) hb
    have h1 : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by omega
    have h2 : 2 * k + 2 + 2 = 2 * (k + 2) := by omega
    rw [h1, h2, sternFusc_two_mul_add_one, sternFusc_two_mul, ih.left, ih.right]
    omega
termination_by a + b
decreasing_by all_goals omega

/-- **N. Calkin & H. S. Wilf's (2000) Computable Bijection `ℕ ≃ PosRat`** sending `n` to the
reduced fraction `sternFusc (n + 1) / sternFusc (n + 2)`. -/
def calkinWilfEquiv : ℕ ≃ PosRat where
  toFun := cwEncode
  invFun q :=
    cwDecode q.val.num.natAbs q.val.den
      (by
        have hpos : 0 < q.val.num := Rat.num_pos.mpr q.property
        omega)
      q.val.den_pos
  left_inv n := by
    have hnum : (cwEncode n).val.num.natAbs = sternFusc (n + 1) := by
      simp only [cwEncode, ratOfCoprime, Int.natAbs_natCast]
    have hden : (cwEncode n).val.den = sternFusc (n + 2) := rfl
    simp only [hnum, hden]
    exact cwDecode_left_inv n
  right_inv q := by
    apply Subtype.ext
    have hpos : 0 < q.val.num := Rat.num_pos.mpr q.property
    have hnum_ge : 1 ≤ q.val.num.natAbs := by omega
    have hinv := cwDecode_right_inv q.val.num.natAbs q.val.den hnum_ge q.val.den_pos q.val.reduced
    dsimp only at hinv
    have hnat : ((q.val.num.natAbs : ℕ) : ℤ) = q.val.num := Int.natAbs_of_nonneg (le_of_lt hpos)
    apply Rat.ext
    · change (sternFusc (cwDecode q.val.num.natAbs q.val.den _ q.val.den_pos + 1) : ℤ) = q.val.num
      rw [hinv.left, hnat]
    · change sternFusc (cwDecode q.val.num.natAbs q.val.den _ q.val.den_pos + 2) = q.val.den
      exact hinv.right

/-- M. Newman's (2003) closed one-step rational map `q ↦ (2 * (⌊q⌋ : ℚ) + 1 - q)⁻¹`. -/
@[expose] def calkinWilfStep (q : ℚ) : ℚ :=
  (2 * (⌊q⌋ : ℚ) + 1 - q)⁻¹

/-- Computable restriction of M. Newman's (2003) one-step map to `PosRat → PosRat`. -/
@[expose] def calkinWilfNext (q : PosRat) : PosRat :=
  ⟨calkinWilfStep q.val, by
    rw [calkinWilfStep, inv_pos]
    have h0 : (0 : ℤ) ≤ ⌊q.val⌋ := Int.floor_nonneg.mpr (le_of_lt q.property)
    have h0q : (0 : ℚ) ≤ (⌊q.val⌋ : ℚ) := by exact_mod_cast h0
    have hlt : q.val < (⌊q.val⌋ : ℚ) + 1 := Int.lt_floor_add_one q.val
    linarith⟩

private lemma calkinWilfEquiv_val_eq_div (n : ℕ) :
    (calkinWilfEquiv n).val = (sternFusc (n + 1) : ℚ) / (sternFusc (n + 2) : ℚ) := by
  change (cwEncode n).val = _
  dsimp only [cwEncode]
  rw [ratOfCoprime_eq_div, Int.cast_natCast]

private lemma calkinWilf_newman_step (n : ℕ) :
    (calkinWilfEquiv (n + 1)).val = calkinWilfStep (calkinWilfEquiv n).val := by
  refine Nat.strongRecOn n fun m ih => ?_
  cases m with
  | zero =>
    rw [calkinWilfEquiv_val_eq_div, calkinWilfEquiv_val_eq_div, calkinWilfStep]
    have hf3 : sternFusc 3 = 2 := by
      change sternFusc (2 * 1 + 1) = 2
      rw [sternFusc_two_mul_add_one, sternFusc_one, sternFusc_two]
    rw [sternFusc_one, sternFusc_two, hf3]
    norm_num
  | succ r =>
    rcases Nat.even_or_odd' (r + 1) with ⟨k, hk | hk⟩
    · cases k with
      | zero => omega
      | succ j =>
        have hm : r + 1 = 2 * j + 2 := by omega
        have hcw_eq : (calkinWilfEquiv (r + 1)).val = (calkinWilfEquiv j).val + 1 := by
          rw [calkinWilfEquiv_val_eq_div, calkinWilfEquiv_val_eq_div]
          have h1 : r + 1 + 1 = 2 * (j + 1) + 1 := by omega
          have h2 : r + 1 + 2 = 2 * (j + 2) := by omega
          rw [h1, h2, sternFusc_two_mul_add_one, sternFusc_two_mul]
          have hb : (sternFusc (j + 2) : ℚ) ≠ 0 := sternFusc_succ_cast_ne_zero (j + 1)
          push_cast
          field_simp
        have hfl : ⌊(calkinWilfEquiv (r + 1)).val⌋ = ⌊(calkinWilfEquiv j).val⌋ + 1 := by
          rw [hcw_eq, Int.floor_add_one]
        have hih := ih j (by omega)
        rw [calkinWilfStep] at hih ⊢
        rw [hfl, hcw_eq]
        have hden_pos : (0 : ℚ) < 2 * (⌊(calkinWilfEquiv j).val⌋ : ℚ) + 1 -
            (calkinWilfEquiv j).val := by
          have h0 : (0 : ℤ) ≤ ⌊(calkinWilfEquiv j).val⌋ :=
            Int.floor_nonneg.mpr (le_of_lt (calkinWilfEquiv j).property)
          have h0q : (0 : ℚ) ≤ (⌊(calkinWilfEquiv j).val⌋ : ℚ) := by exact_mod_cast h0
          have hlt := Int.lt_floor_add_one (calkinWilfEquiv j).val
          linarith
        have hrew : 2 * ((⌊(calkinWilfEquiv j).val⌋ + 1 : ℤ) : ℚ) + 1 -
            ((calkinWilfEquiv j).val + 1) =
            1 + (calkinWilfEquiv (j + 1)).val⁻¹ := by
          rw [hih, inv_inv]
          push_cast
          ring
        rw [hrew, calkinWilfEquiv_val_eq_div, calkinWilfEquiv_val_eq_div]
        have h1 : r + 1 + 1 + 1 = 2 * (j + 2) := by omega
        have h2 : r + 1 + 1 + 2 = 2 * (j + 2) + 1 := by omega
        rw [h1, h2, sternFusc_two_mul, sternFusc_two_mul_add_one]
        have ha : (sternFusc (j + 2) : ℚ) ≠ 0 := sternFusc_succ_cast_ne_zero (j + 1)
        have hb : (sternFusc (j + 3) : ℚ) ≠ 0 := sternFusc_succ_cast_ne_zero (j + 2)
        have hab : (sternFusc (j + 2) : ℚ) + (sternFusc (j + 3) : ℚ) ≠ 0 := by
          have := (sternFusc_pos_and_coprime (j + 1)).left
          positivity
        push_cast
        field_simp
    · have hm : r + 1 = 2 * k + 1 := hk
      have hlt1 : (calkinWilfEquiv (r + 1)).val < 1 := by
        rw [calkinWilfEquiv_val_eq_div]
        have h1 : r + 1 + 1 = 2 * (k + 1) := by omega
        have h2 : r + 1 + 2 = 2 * (k + 1) + 1 := by omega
        rw [h1, h2, sternFusc_two_mul, sternFusc_two_mul_add_one]
        have ha : 1 ≤ sternFusc (k + 1) := (sternFusc_pos_and_coprime k).left
        have hb : 1 ≤ sternFusc (k + 2) := (sternFusc_pos_and_coprime (k + 1)).left
        have hden : (0 : ℚ) < ((sternFusc (k + 1) + sternFusc (k + 2) : ℕ) : ℚ) := by positivity
        rw [div_lt_one hden]
        exact_mod_cast (by omega : sternFusc (k + 1) < sternFusc (k + 1) + sternFusc (k + 2))
      have hfl0 : ⌊(calkinWilfEquiv (r + 1)).val⌋ = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨le_of_lt (calkinWilfEquiv (r + 1)).property, hlt1⟩
      rw [calkinWilfStep, hfl0, Int.cast_zero, mul_zero, zero_add,
        calkinWilfEquiv_val_eq_div, calkinWilfEquiv_val_eq_div]
      have h3 : r + 1 + 1 + 2 = 2 * (k + 2) := by omega
      have h1 : r + 1 + 1 = 2 * (k + 1) := by omega
      have h2 : r + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [h3, h1, h2, sternFusc_two_mul, sternFusc_two_mul_add_one, sternFusc_two_mul]
      have hab : (sternFusc (k + 1) : ℚ) + (sternFusc (k + 2) : ℚ) ≠ 0 := by
        have := (sternFusc_pos_and_coprime k).left
        positivity
      push_cast
      rw [one_sub_div hab, add_sub_cancel_left, inv_div]

/-- **Calkin–Wilf Reduced-Fraction Law (2000) & M. Newman's Closed One-Step Enumeration (2003):**
`(calkinWilfEquiv n).val = sternFusc (n + 1) / sternFusc (n + 2)` in lowest terms,
`calkinWilfEquiv (n + 1) = calkinWilfNext (calkinWilfEquiv n)`, and iterating `calkinWilfNext`
(or `calkinWilfStep`) from `1` enumerates EVERY positive rational `q > 0` WITHOUT repetition. -/
theorem calkinWilf_and_newman_next_spec :
    (∀ n : ℕ,
      (calkinWilfEquiv n).val = (sternFusc (n + 1) : ℚ) / (sternFusc (n + 2) : ℚ) ∧
        (calkinWilfEquiv n).val.num = (sternFusc (n + 1) : ℤ) ∧
        (calkinWilfEquiv n).val.den = sternFusc (n + 2) ∧
        calkinWilfEquiv (n + 1) = calkinWilfNext (calkinWilfEquiv n) ∧
        calkinWilfEquiv n = calkinWilfNext^[n] ⟨1, zero_lt_one⟩ ∧
        (calkinWilfEquiv n).val = calkinWilfStep^[n] 1) ∧
      Function.Bijective (fun k : ℕ => calkinWilfNext^[k] ⟨1, zero_lt_one⟩) ∧
      ∀ q : PosRat, ∃! k : ℕ, calkinWilfStep^[k] 1 = q.val := by
  have hstep : ∀ k : ℕ, calkinWilfEquiv (k + 1) = calkinWilfNext (calkinWilfEquiv k) := fun k =>
    Subtype.ext (calkinWilf_newman_step k)
  let onePos : PosRat := ⟨1, zero_lt_one⟩
  have h0 : calkinWilfEquiv 0 = onePos := by
    apply Subtype.ext
    rw [calkinWilfEquiv_val_eq_div, sternFusc_one, sternFusc_two]
    norm_num
  have hiter : ∀ k : ℕ, calkinWilfEquiv k = calkinWilfNext^[k] onePos := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [hstep k, ih]
      exact (Function.iterate_succ_apply' calkinWilfNext k onePos).symm
  have hiter_val : ∀ k : ℕ, (calkinWilfEquiv k).val = calkinWilfStep^[k] 1 := by
    intro k
    induction k with
    | zero =>
      rw [h0]
      rfl
    | succ k ih =>
      rw [calkinWilf_newman_step k, ih, Function.iterate_succ_apply']
  have hbij : Function.Bijective (fun k : ℕ => calkinWilfNext^[k] onePos) := by
    have hfun : (fun k : ℕ => calkinWilfNext^[k] onePos) = calkinWilfEquiv := by
      ext k
      exact (hiter k).symm
    rw [hfun]
    exact calkinWilfEquiv.bijective
  refine ⟨fun n => ⟨calkinWilfEquiv_val_eq_div n, rfl, rfl, hstep n, hiter n, hiter_val n⟩,
    hbij, fun q => ?_⟩
  refine ⟨calkinWilfEquiv.symm q, ?_, ?_⟩
  · dsimp only
    rw [← hiter_val, calkinWilfEquiv.apply_symm_apply]
  · intro k hk
    have hq : calkinWilfEquiv k = q := Subtype.ext (by rw [hiter_val, hk])
    exact calkinWilfEquiv.injective (hq.trans (calkinWilfEquiv.apply_symm_apply q).symm)

/-! ### 3. Lambek–Moser (1954) & zero-`Real` Beatty–Rayleigh (1894/1926) / Wythoff (1907) -/

/-- Exact disjoint-partition predicate on `ℕ_{≥ 1}` for two `1`-indexed sequences `A, B : ℕ → ℕ`:
both take values in `ℕ_{≥ 1}`, are strictly increasing on `n ≥ 1`, have disjoint images, and cover
every `N ≥ 1` (hence at a unique index of a unique sequence). -/
@[expose] def IsComplementaryPosNatPartition (A B : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 1 ≤ A n) ∧
    (∀ m : ℕ, 1 ≤ m → 1 ≤ B m) ∧
    (∀ n₁ n₂ : ℕ, 1 ≤ n₁ → n₁ < n₂ → A n₁ < A n₂) ∧
    (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ < m₂ → B m₁ < B m₂) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → A n ≠ B m) ∧
    ∀ N : ℕ, 1 ≤ N → (∃! n : ℕ, 1 ≤ n ∧ A n = N) ∨ (∃! m : ℕ, 1 ≤ m ∧ B m = N)

/-- Computable range-`m` J. Lambek–L. Moser (1954) Galois adjoint `#{k < m | f (k + 1) < m}`
(exact whenever `∀ k, k ≤ f (k + 1)`). -/
@[expose] def lambekDual (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k => f (k + 1) < m).card

/-- Fully general computable J. Lambek–L. Moser (1954) Galois adjoint `#{n ≥ 1 | f n < m}` for ANY
monotone unbounded sequence `f : ℕ → ℕ` (including sublinear sequences with `f n < n - 1`). -/
def lambekUnboundedDual (f : ℕ → ℕ) (hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ f (B + 1)) (m : ℕ) : ℕ :=
  ((Finset.range (Nat.find (hunb m))).filter fun k => f (k + 1) < m).card

private lemma finset_eq_range_card_of_downward {S : Finset ℕ}
    (hdown : ∀ a b : ℕ, a < b → b ∈ S → a ∈ S) :
    S = Finset.range S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Finset.range_zero]
  · set m := S.max' hne
    have hEq : S = Finset.range (m + 1) := by
      ext x
      simp only [Finset.mem_range]
      constructor
      · intro hx
        exact Nat.lt_succ_of_le (Finset.le_max' S x hx)
      · intro hx
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with rfl | hlt
        · exact Finset.max'_mem S hne
        · exact hdown x m hlt (Finset.max'_mem S hne)
    rw [hEq, Finset.card_range]

private lemma finset_eq_Icc_one_card_of_downward {S : Finset ℕ} {N : ℕ}
    (hsub : S ⊆ Finset.Icc 1 N) (hdown : ∀ a b : ℕ, 1 ≤ a → a < b → b ∈ S → a ∈ S) :
    S = Finset.Icc 1 S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1)]
  · set m := S.max' hne
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hsub (Finset.max'_mem S hne))).left
    have hEq : S = Finset.Icc 1 m := by
      ext x
      simp only [Finset.mem_Icc]
      constructor
      · intro hx
        exact ⟨(Finset.mem_Icc.mp (hsub hx)).left, Finset.le_max' S x hx⟩
      · rintro ⟨hx1, hxm⟩
        rcases eq_or_lt_of_le hxm with rfl | hlt
        · exact Finset.max'_mem S hne
        · exact hdown x m hx1 hlt (Finset.max'_mem S hne)
    have hcard : S.card = m := by
      rw [hEq, Nat.card_Icc]
      omega
    rw [hcard]
    exact hEq

private lemma isComplementaryPosNatPartition_symm {A B : ℕ → ℕ}
    (h : IsComplementaryPosNatPartition A B) :
    IsComplementaryPosNatPartition B A := by
  rcases h with ⟨hA1, hB1, hA, hB, hdisj, hcov⟩
  refine ⟨hB1, hA1, hB, hA, fun n m hn hm heq => hdisj m n hm hn heq.symm,
    fun N hN => (hcov N hN).symm⟩

private lemma isComplementaryPosNatPartition_congr {A₁ A₂ B₁ B₂ : ℕ → ℕ}
    (hA : ∀ n, 1 ≤ n → A₁ n = A₂ n) (hB : ∀ m, 1 ≤ m → B₁ m = B₂ m)
    (h : IsComplementaryPosNatPartition A₁ B₁) :
    IsComplementaryPosNatPartition A₂ B₂ := by
  rcases h with ⟨hA1, hB1, hAinc, hBinc, hdisj, hcov⟩
  refine ⟨fun n hn => ?_, fun m hm => ?_, fun n₁ n₂ hn₁ hlt => ?_, fun m₁ m₂ hm₁ hlt => ?_,
    fun n m hn hm => ?_, fun N hN => ?_⟩
  · rw [← hA n hn]
    exact hA1 n hn
  · rw [← hB m hm]
    exact hB1 m hm
  · rw [← hA n₁ hn₁, ← hA n₂ (by omega)]
    exact hAinc n₁ n₂ hn₁ hlt
  · rw [← hB m₁ hm₁, ← hB m₂ (by omega)]
    exact hBinc m₁ m₂ hm₁ hlt
  · rw [← hA n hn, ← hB m hm]
    exact hdisj n m hn hm
  · rcases hcov N hN with ⟨n, ⟨hn, hAn⟩, huniq⟩ | ⟨m, ⟨hm, hBm⟩, huniq⟩
    · left
      refine ⟨n, ⟨hn, by rw [← hA n hn, hAn]⟩, fun k ⟨hk, hAk⟩ => ?_⟩
      exact huniq k ⟨hk, by rw [hA k hk, hAk]⟩
    · right
      refine ⟨m, ⟨hm, by rw [← hB m hm, hBm]⟩, fun k ⟨hk, hBk⟩ => ?_⟩
      exact huniq k ⟨hk, by rw [hB k hk, hBk]⟩

private lemma lambekUnboundedDual_lt_iff {f : ℕ → ℕ} (hmono : Monotone f)
    (hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ f (B + 1)) (k m : ℕ) :
    f (k + 1) < m ↔ k < lambekUnboundedDual f hunb m := by
  set B := Nat.find (hunb m)
  have hB : m ≤ f (B + 1) := Nat.find_spec (hunb m)
  set S := (Finset.range B).filter fun j => f (j + 1) < m
  have hS_eq : S = Finset.range (lambekUnboundedDual f hunb m) := by
    refine finset_eq_range_card_of_downward fun a b hab hb => ?_
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨lt_trans hab hb.left, lt_of_le_of_lt (hmono (Nat.succ_le_succ (le_of_lt hab))) hb.right⟩
  constructor
  · intro hlt
    have hkB : k < B := by
      by_contra hge
      have hle : f (B + 1) ≤ f (k + 1) := hmono (by omega)
      omega
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkB, hlt⟩
    rw [hS_eq, Finset.mem_range] at hkS
    exact hkS
  · intro hlt
    have hkS : k ∈ S := by rw [hS_eq, Finset.mem_range]; exact hlt
    exact (Finset.mem_filter.mp hkS).right

/-- **J. Lambek & L. Moser's Full Galois-Duality, Involution, & Partition Theorem (1954, All
Monotone Unbounded Sequences):** for EVERY monotone unbounded `f : ℕ → ℕ`, setting
`f* := lambekUnboundedDual f hunb`, `f*` is monotone and unbounded, obeys `f n < m ↔ n ≤ f* m`,
is an exact involution `(f*)* n = f n` for `n ≥ 1`, reduces to `lambekDual f m` whenever
`∀ k, k ≤ f (k + 1)`, satisfies the exact counting law `#{n ≤ N | f n + n ≤ N} +
#{m ≤ N | f* m + m ≤ N} = N`, and partitions `ℕ_{≥ 1}` disjointly into `{f n + n}` and
`{f* m + m}`. -/
theorem lambek_moser_unbounded_involution_and_partition {f : ℕ → ℕ} (hmono : Monotone f)
    (hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ f (B + 1)) :
    let fStar := lambekUnboundedDual f hunb
    Monotone fStar ∧
      (∀ n : ℕ, ∃ B : ℕ, n ≤ fStar (B + 1)) ∧
      (∀ n m : ℕ, 1 ≤ n → (f n < m ↔ n ≤ fStar m)) ∧
      (∀ (hunb' : ∀ n : ℕ, ∃ B : ℕ, n ≤ fStar (B + 1)) (n : ℕ),
        1 ≤ n → lambekUnboundedDual fStar hunb' n = f n) ∧
      ((∀ k : ℕ, k ≤ f (k + 1)) → ∀ m : ℕ, fStar m = lambekDual f m) ∧
      (∀ N : ℕ,
        ((Finset.Icc 1 N).filter fun n => f n + n ≤ N).card +
          ((Finset.Icc 1 N).filter fun m => fStar m + m ≤ N).card = N) ∧
      IsComplementaryPosNatPartition (fun n => f n + n) (fun m => fStar m + m) := by
  dsimp only
  set fStar := lambekUnboundedDual f hunb
  have hlt_iff : ∀ k m : ℕ, f (k + 1) < m ↔ k < fStar m :=
    lambekUnboundedDual_lt_iff hmono hunb
  have hgal : ∀ n m : ℕ, 1 ≤ n → (f n < m ↔ n ≤ fStar m) := by
    intro n m hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hlt_iff k m]
    omega
  have hfStar_mono : Monotone fStar := by
    intro m₁ m₂ hm
    by_contra hlt
    have hk : fStar m₂ < fStar m₁ := Nat.lt_of_not_ge hlt
    have h1 : f (fStar m₂ + 1) < m₁ := (hlt_iff (fStar m₂) m₁).mpr hk
    have h2 : f (fStar m₂ + 1) < m₂ := lt_of_lt_of_le h1 hm
    exact lt_irrefl (fStar m₂) ((hlt_iff (fStar m₂) m₂).mp h2)
  have hfStar_unb : ∀ n : ℕ, ∃ B : ℕ, n ≤ fStar (B + 1) := by
    intro n
    cases n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k =>
      refine ⟨f (k + 1), ?_⟩
      exact (hgal (k + 1) (f (k + 1) + 1) (by omega)).mp (Nat.lt_succ_self _)
  have hinv : ∀ (hunb' : ∀ n : ℕ, ∃ B : ℕ, n ≤ fStar (B + 1)) (n : ℕ),
      1 ≤ n → lambekUnboundedDual fStar hunb' n = f n := by
    intro hunb' n hn
    have hiff : ∀ k : ℕ, k < lambekUnboundedDual fStar hunb' n ↔ k < f n := by
      intro k
      rw [← lambekUnboundedDual_lt_iff hfStar_mono hunb' k n]
      have hg := hgal n (k + 1) hn
      omega
    rcases lt_trichotomy (lambekUnboundedDual fStar hunb' n) (f n) with hlt | heq | hgt
    · exact absurd ((hiff _).mpr hlt) (lt_irrefl _)
    · exact heq
    · exact absurd ((hiff _).mp hgt) (lt_irrefl _)
  have hdual_eq : (∀ k : ℕ, k ≤ f (k + 1)) → ∀ m : ℕ, fStar m = lambekDual f m := by
    intro hgrow m
    have hS : (Finset.range m).filter (fun k => f (k + 1) < m) = Finset.range (fStar m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, ← hlt_iff]
      constructor
      · intro h; exact h.right
      · intro h; exact ⟨lt_of_le_of_lt (hgrow k) h, h⟩
    rw [lambekDual, hS, Finset.card_range]
  have hcount : ∀ N : ℕ,
      ((Finset.Icc 1 N).filter fun n => f n + n ≤ N).card +
        ((Finset.Icc 1 N).filter fun m => fStar m + m ≤ N).card = N := by
    intro N
    set AN := (Finset.Icc 1 N).filter fun n => f n + n ≤ N
    set BN := (Finset.Icc 1 N).filter fun m => fStar m + m ≤ N
    set a := AN.card
    set b := BN.card
    have hAN_eq : AN = Finset.Icc 1 a := by
      refine finset_eq_Icc_one_card_of_downward (Finset.filter_subset _ _) fun x y hx1 hxy hy => ?_
      simp only [AN, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      have hfx : f x ≤ f y := hmono (le_of_lt hxy)
      exact ⟨⟨hx1, by omega⟩, by omega⟩
    have hBN_eq : BN = Finset.Icc 1 b := by
      refine finset_eq_Icc_one_card_of_downward (Finset.filter_subset _ _) fun x y hx1 hxy hy => ?_
      simp only [BN, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
      have hfx : fStar x ≤ fStar y := hfStar_mono (le_of_lt hxy)
      exact ⟨⟨hx1, by omega⟩, by omega⟩
    have haN : a ≤ N := by
      have hsub : AN.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at hsub
      omega
    have hbN : b ≤ N := by
      have hsub : BN.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at hsub
      omega
    have hle : a + b ≤ N := by
      by_contra hgt
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have ha_mem : a ∈ AN := by rw [hAN_eq, Finset.mem_Icc]; exact ⟨ha1, le_rfl⟩
      have hb_mem : b ∈ BN := by rw [hBN_eq, Finset.mem_Icc]; exact ⟨hb1, le_rfl⟩
      have hfa : f a + a ≤ N := (Finset.mem_filter.mp ha_mem).right
      have hfb : fStar b + b ≤ N := (Finset.mem_filter.mp hb_mem).right
      have hlt_ab : f a < b := by omega
      have hle_ab : a ≤ fStar b := (hgal a b ha1).mp hlt_ab
      omega
    have hge : N ≤ a + b := by
      by_contra hlt
      have ha1_le : a + 1 ≤ N := by omega
      have hb1_le : b + 1 ≤ N := by omega
      have ha1_not : a + 1 ∉ AN := by
        rw [hAN_eq, Finset.mem_Icc]
        omega
      have hb1_not : b + 1 ∉ BN := by
        rw [hBN_eq, Finset.mem_Icc]
        omega
      have hfa : ¬ (f (a + 1) + (a + 1) ≤ N) := by
        intro hle'
        exact ha1_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha1_le⟩, hle'⟩)
      have hfb : ¬ (fStar (b + 1) + (b + 1) ≤ N) := by
        intro hle'
        exact hb1_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb1_le⟩, hle'⟩)
      have h1 : b + 1 ≤ f (a + 1) := by omega
      have h2 : a + 1 ≤ fStar (b + 1) := by omega
      have h3 : f (a + 1) < b + 1 := (hgal (a + 1) (b + 1) (by omega)).mpr h2
      omega
    omega
  have hpart : IsComplementaryPosNatPartition (fun n => f n + n) (fun m => fStar m + m) := by
    have hA_inc : ∀ n₁ n₂ : ℕ, 1 ≤ n₁ → n₁ < n₂ → f n₁ + n₁ < f n₂ + n₂ := fun n₁ n₂ _ hlt => by
      have := hmono (le_of_lt hlt); omega
    have hB_inc : ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ < m₂ → fStar m₁ + m₁ < fStar m₂ + m₂ :=
      fun m₁ m₂ _ hlt => by
        have := hfStar_mono (le_of_lt hlt); omega
    refine ⟨fun n hn => by dsimp only; omega, fun m hm => by dsimp only; omega,
      hA_inc, hB_inc, ?_, ?_⟩
    · intro n m hn hm heq
      dsimp only at heq
      by_cases hlt : f n < m
      · have := (hgal n m hn).mp hlt
        omega
      · have hge : m ≤ f n := Nat.le_of_not_lt hlt
        have hlt' : fStar m < n := by
          by_contra hge'
          exact hlt ((hgal n m hn).mpr (Nat.le_of_not_lt hge'))
        omega
    · intro N hN
      set AN := (Finset.Icc 1 N).filter fun n => f n + n ≤ N
      set BN := (Finset.Icc 1 N).filter fun m => fStar m + m ≤ N
      set AN' := (Finset.Icc 1 (N - 1)).filter fun n => f n + n ≤ N - 1
      set BN' := (Finset.Icc 1 (N - 1)).filter fun m => fStar m + m ≤ N - 1
      have hA_sub : AN' ⊆ AN := by
        intro x hx
        simp only [AN', AN, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        exact ⟨⟨hx.left.left, by omega⟩, by omega⟩
      have hB_sub : BN' ⊆ BN := by
        intro x hx
        simp only [BN', BN, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        exact ⟨⟨hx.left.left, by omega⟩, by omega⟩
      have hA_le : AN'.card ≤ AN.card := Finset.card_le_card hA_sub
      have hB_le : BN'.card ≤ BN.card := Finset.card_le_card hB_sub
      have hcN : AN.card + BN.card = N := hcount N
      have hcN' : AN'.card + BN'.card = N - 1 := hcount (N - 1)
      have hjump : AN'.card < AN.card ∨ BN'.card < BN.card := by omega
      have huniq_jump : ∀ (g : ℕ → ℕ), Monotone g →
          ((Finset.Icc 1 (N - 1)).filter fun x => g x + x ≤ N - 1).card <
            ((Finset.Icc 1 N).filter fun x => g x + x ≤ N).card →
          ∃! x : ℕ, 1 ≤ x ∧ g x + x = N := by
        intro g hg hlt_card
        set S := (Finset.Icc 1 N).filter fun x => g x + x ≤ N
        set S' := (Finset.Icc 1 (N - 1)).filter fun x => g x + x ≤ N - 1
        have hS_eq : S = Finset.Icc 1 S.card := by
          refine finset_eq_Icc_one_card_of_downward (Finset.filter_subset _ _)
            fun x y hx1 hxy hy => ?_
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
          have := hg (le_of_lt hxy)
          exact ⟨⟨hx1, by omega⟩, by omega⟩
        have hS'_eq : S' = Finset.Icc 1 S'.card := by
          refine finset_eq_Icc_one_card_of_downward (Finset.filter_subset _ _)
            fun x y hx1 hxy hy => ?_
          simp only [S', Finset.mem_filter, Finset.mem_Icc] at hy ⊢
          have := hg (le_of_lt hxy)
          exact ⟨⟨hx1, by omega⟩, by omega⟩
        set x := S.card
        have hx1 : 1 ≤ x := by omega
        have hx_mem : x ∈ S := by rw [hS_eq, Finset.mem_Icc]; exact ⟨hx1, le_rfl⟩
        have hx_not : x ∉ S' := by rw [hS'_eq, Finset.mem_Icc]; omega
        have hx_le : g x + x ≤ N := (Finset.mem_filter.mp hx_mem).right
        have hx_eq : g x + x = N := by
          by_contra hne
          have hle' : g x + x ≤ N - 1 := by omega
          exact hx_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, by omega⟩, hle'⟩)
        refine ⟨x, ⟨hx1, hx_eq⟩, fun k ⟨_, hk_eq⟩ => ?_⟩
        rcases lt_trichotomy k x with hlt | heq | hgt
        · have := hg (le_of_lt hlt); omega
        · exact heq
        · have := hg (le_of_lt hgt); omega
      rcases hjump with hAj | hBj
      · exact Or.inl (huniq_jump f hmono hAj)
      · exact Or.inr (huniq_jump fStar hfStar_mono hBj)
  exact ⟨hfStar_mono, hfStar_unb, hgal, hinv, hdual_eq, hcount, hpart⟩

/-- **J. Lambek & L. Moser's Complementary Sequence Theorem (1954, Range-`m` Form):** for every
monotone `f : ℕ → ℕ` satisfying `∀ k, k ≤ f (k + 1)`, the sequences `n ↦ f n + n` and
`m ↦ lambekDual f m + m` form an exact strictly increasing disjoint partition of `ℕ_{≥ 1}`. -/
theorem lambek_moser_partition {f : ℕ → ℕ} (hmono : Monotone f)
    (hgrow : ∀ k : ℕ, k ≤ f (k + 1)) :
    (∀ n m : ℕ, 1 ≤ n → (f n < m ↔ n ≤ lambekDual f m)) ∧
      IsComplementaryPosNatPartition (fun n => f n + n) (fun m => lambekDual f m + m) := by
  have hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ f (B + 1) := fun m => ⟨m, hgrow m⟩
  rcases lambek_moser_unbounded_involution_and_partition hmono hunb with
    ⟨_, _, hgal, _, hdual, _, hpart⟩
  have heq : ∀ m : ℕ, lambekUnboundedDual f hunb m = lambekDual f m := hdual hgrow
  refine ⟨fun n m hn => by rw [← heq m]; exact hgal n m hn, ?_⟩
  exact isComplementaryPosNatPartition_congr (fun _ _ => rfl) (fun m _ => by rw [heq m]) hpart

/-- Computable lower quadratic Beatty–Rayleigh sequence `⌊n √D⌋ := Nat.sqrt (D * n ^ 2)`. -/
@[expose] def beattySqrtA (D n : ℕ) : ℕ :=
  Nat.sqrt (D * n ^ 2)

/-- Computable conjugate quadratic Beatty–Rayleigh sequence
`⌊m (D + √D) / (D - 1)⌋ := (D * m + Nat.sqrt (D * m ^ 2)) / (D - 1)` (corresponding to
`1 / √D + (D - 1) / (D + √D) = 1`, zero `Real`!). -/
@[expose] def beattySqrtB (D m : ℕ) : ℕ :=
  (D * m + Nat.sqrt (D * m ^ 2)) / (D - 1)

private lemma not_isSquare_mul_sq {D n : ℕ} (hnsq : ¬ IsSquare D) (hn : 1 ≤ n) :
    ¬ IsSquare (D * n ^ 2) := by
  rintro ⟨s, hs⟩
  have hsq : D * n ^ 2 = s ^ 2 := by rw [hs, sq]
  have hdvd_sq : n ^ 2 ∣ s ^ 2 := ⟨D, by rw [← hsq, mul_comm]⟩
  have hdvd : n ∣ s := by
    set g := Nat.gcd n s
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s (by omega)
    set n' := n / g
    set s' := s / g
    have hn_eq : g * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n s)
    have hs_eq : g * s' = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right n s)
    have hcop : Nat.Coprime n' s' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hcop_sq : Nat.Coprime (n' ^ 2) (s' ^ 2) := (hcop.pow_left 2).pow_right 2
    rcases hdvd_sq with ⟨q, hq⟩
    have hq' : g ^ 2 * s' ^ 2 = g ^ 2 * (n' ^ 2 * q) := by
      calc
        g ^ 2 * s' ^ 2 = (g * s') ^ 2 := by ring
        _ = s ^ 2 := by rw [hs_eq]
        _ = n ^ 2 * q := hq
        _ = (g * n') ^ 2 * q := by rw [hn_eq]
        _ = g ^ 2 * (n' ^ 2 * q) := by ring
    have hns_dvd : n' ^ 2 ∣ s' ^ 2 :=
      ⟨q, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g ^ 2) hq'⟩
    have hn'1 : n' ^ 2 = 1 := Nat.dvd_one.mp (hcop_sq.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hns_dvd)
    have hn'_eq : n' = 1 := by nlinarith
    have hgn : g = n := by rw [← hn_eq, hn'_eq, mul_one]
    rw [← hgn]
    exact Nat.gcd_dvd_right n s
  rcases hdvd with ⟨k, rfl⟩
  have hD : D = k * k := by
    have h1 : D * n ^ 2 = k * k * n ^ 2 := by rw [hsq]; ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < n ^ 2) h1
  exact hnsq ⟨k, hD⟩

private lemma sqrt_mul_sq_bounds {D n : ℕ} (hnsq : ¬ IsSquare D) (hn : 1 ≤ n) :
    (Nat.sqrt (D * n ^ 2)) ^ 2 < D * n ^ 2 ∧ D * n ^ 2 < (Nat.sqrt (D * n ^ 2) + 1) ^ 2 := by
  have hns := not_isSquare_mul_sq hnsq hn
  have hle : (Nat.sqrt (D * n ^ 2)) ^ 2 ≤ D * n ^ 2 :=
    (sq (Nat.sqrt (D * n ^ 2))).symm ▸ Nat.sqrt_le (D * n ^ 2)
  have hne : (Nat.sqrt (D * n ^ 2)) ^ 2 ≠ D * n ^ 2 := by
    intro heq
    exact hns ⟨Nat.sqrt (D * n ^ 2), by rw [← sq, heq]⟩
  have hlt : D * n ^ 2 < (Nat.sqrt (D * n ^ 2) + 1) ^ 2 :=
    (sq (Nat.sqrt (D * n ^ 2) + 1)).symm ▸ Nat.lt_succ_sqrt (D * n ^ 2)
  exact ⟨lt_of_le_of_ne hle hne, hlt⟩

private lemma sqrt_mul_sq_lt_iff {D n t : ℕ} (hnsq : ¬ IsSquare D) (hn : 1 ≤ n) :
    Nat.sqrt (D * n ^ 2) < t ↔ D * n ^ 2 < t ^ 2 := by
  rcases sqrt_mul_sq_bounds hnsq hn with ⟨hlo, hhi⟩
  constructor
  · intro hlt
    have h1 : Nat.sqrt (D * n ^ 2) + 1 ≤ t := hlt
    have h2 : (Nat.sqrt (D * n ^ 2) + 1) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left h1 2
    exact lt_of_lt_of_le hhi h2
  · intro hlt
    by_contra hge
    have h1 : t ^ 2 ≤ (Nat.sqrt (D * n ^ 2)) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
    omega

private lemma le_sqrt_mul_sq_iff {D n t : ℕ} (hnsq : ¬ IsSquare D) (hn : 1 ≤ n) :
    t ≤ Nat.sqrt (D * n ^ 2) ↔ t ^ 2 < D * n ^ 2 := by
  rcases sqrt_mul_sq_bounds hnsq hn with ⟨hlo, hhi⟩
  constructor
  · intro hle
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hle 2) hlo
  · intro hlt
    by_contra hgt
    have h1 : (Nat.sqrt (D * n ^ 2) + 1) ^ 2 ≤ t ^ 2 :=
      Nat.pow_le_pow_left (Nat.lt_of_not_ge hgt) 2
    omega

private lemma nat_mul_sq_lt_sub_sq_iff_int {D a b : ℕ} (hba : b ≤ a) :
    D * b ^ 2 < (a - b) ^ 2 ↔ (D : ℤ) * (b : ℤ) ^ 2 < ((a : ℤ) - (b : ℤ)) ^ 2 := by
  have hcast : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := Nat.cast_sub hba
  constructor
  · intro h
    have hz : ((D * b ^ 2 : ℕ) : ℤ) < (((a - b) ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_pow, hcast] at hz
    simpa only [Nat.cast_mul, Nat.cast_pow] using hz
  · intro hz
    have hnat : ((D * b ^ 2 : ℕ) : ℤ) < (((a - b) ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, hcast]
      simpa only [Nat.cast_mul, Nat.cast_pow] using hz
    exact_mod_cast hnat

private lemma beatty_dual_formula {D : ℕ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    let g : ℕ → ℕ := fun m => (m + Nat.sqrt (D * m ^ 2)) / (D - 1)
    Monotone g ∧
      (∃ hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ g (B + 1),
        ∀ n : ℕ, 1 ≤ n → lambekUnboundedDual g hunb n + n = beattySqrtA D n) ∧
      ∀ m : ℕ, g m + m = beattySqrtB D m := by
  dsimp only
  set g : ℕ → ℕ := fun m => (m + Nat.sqrt (D * m ^ 2)) / (D - 1)
  have hmono : Monotone g := by
    intro a b hab
    apply Nat.div_le_div_right
    have hsq : D * a ^ 2 ≤ D * b ^ 2 := Nat.mul_le_mul_left D (Nat.pow_le_pow_left hab 2)
    have hrt : Nat.sqrt (D * a ^ 2) ≤ Nat.sqrt (D * b ^ 2) := Nat.sqrt_le_sqrt hsq
    omega
  have hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ g (B + 1) := by
    intro m
    refine ⟨(D - 1) * m, ?_⟩
    dsimp only [g]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < D - 1)]
    have hcomm : m * (D - 1) = (D - 1) * m := mul_comm m (D - 1)
    omega
  have hB_eq : ∀ m : ℕ, g m + m = beattySqrtB D m := by
    intro m
    dsimp only [g, beattySqrtB]
    rw [← Nat.add_mul_div_right _ _ (by omega : 0 < D - 1)]
    congr 1
    have h1 : m + m * (D - 1) = D * m := by
      have : 1 + (D - 1) = D := by omega
      calc
        m + m * (D - 1) = m * (1 + (D - 1)) := by ring
        _ = m * D := by rw [this]
        _ = D * m := mul_comm m D
    omega
  have hgal_char : ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      (g k < n ↔ k + n ≤ Nat.sqrt (D * n ^ 2)) := by
    intro k n hk hn
    dsimp only [g]
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < D - 1)]
    constructor
    · intro hlt
      have hk_lt : k < n * (D - 1) := by omega
      have hrt : Nat.sqrt (D * k ^ 2) < n * (D - 1) - k := by omega
      have hsq : D * k ^ 2 < (n * (D - 1) - k) ^ 2 := (sqrt_mul_sq_lt_iff hnsq hk).mp hrt
      have hsq_z : (D : ℤ) * (k : ℤ) ^ 2 < ((D - 1 : ℤ) * (n : ℤ) - (k : ℤ)) ^ 2 := by
        have hz := (nat_mul_sq_lt_sub_sq_iff_int (le_of_lt hk_lt)).mp hsq
        have hmul : ((n * (D - 1) : ℕ) : ℤ) = (D - 1 : ℤ) * (n : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ D)]; push_cast; ring
        rwa [hmul] at hz
      have hid :
          ((D - 1 : ℤ) * (n : ℤ) - (k : ℤ)) ^ 2 - (D : ℤ) * (k : ℤ) ^ 2 =
          ((D : ℤ) - 1) * ((D : ℤ) * (n : ℤ) ^ 2 - ((k : ℤ) + (n : ℤ)) ^ 2) := by
        ring
      have hD1 : (0 : ℤ) < (D : ℤ) - 1 := by omega
      have hpos : (0 : ℤ) < (D : ℤ) * (n : ℤ) ^ 2 - ((k : ℤ) + (n : ℤ)) ^ 2 := by nlinarith
      have hkn_sq : (k + n) ^ 2 < D * n ^ 2 := by
        have : ((k + n : ℕ) : ℤ) ^ 2 < ((D * n ^ 2 : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      exact (le_sqrt_mul_sq_iff hnsq hn).mpr hkn_sq
    · intro hle
      have hkn_sq : (k + n) ^ 2 < D * n ^ 2 := (le_sqrt_mul_sq_iff hnsq hn).mp hle
      have hk_lt : k < n * (D - 1) := by
        by_contra hge
        have hge' : D * n ≤ k + n := by
          have : n * (D - 1) + n = D * n := by
            have : (D - 1) + 1 = D := by omega
            calc
              n * (D - 1) + n = n * ((D - 1) + 1) := by ring
              _ = n * D := by rw [this]
              _ = D * n := mul_comm n D
          omega
        have hsq_ge : (D * n) ^ 2 ≤ (k + n) ^ 2 := Nat.pow_le_pow_left hge' 2
        have hDn : D * n ^ 2 < (D * n) ^ 2 := by
          have hn2 : 0 < n ^ 2 := by positivity
          have : (D * n) ^ 2 = D * (D * n ^ 2) := by ring
          rw [this]
          nlinarith
        omega
      have hkn_z : ((k : ℤ) + (n : ℤ)) ^ 2 < (D : ℤ) * (n : ℤ) ^ 2 := by
        have : ((k + n : ℕ) : ℤ) ^ 2 < ((D * n ^ 2 : ℕ) : ℤ) := by exact_mod_cast hkn_sq
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using this
      have hid :
          ((D - 1 : ℤ) * (n : ℤ) - (k : ℤ)) ^ 2 - (D : ℤ) * (k : ℤ) ^ 2 =
          ((D : ℤ) - 1) * ((D : ℤ) * (n : ℤ) ^ 2 - ((k : ℤ) + (n : ℤ)) ^ 2) := by
        ring
      have hD1 : (0 : ℤ) < (D : ℤ) - 1 := by omega
      have hsq_z : (D : ℤ) * (k : ℤ) ^ 2 < ((D - 1 : ℤ) * (n : ℤ) - (k : ℤ)) ^ 2 := by nlinarith
      have hsq : D * k ^ 2 < (n * (D - 1) - k) ^ 2 := by
        apply (nat_mul_sq_lt_sub_sq_iff_int (le_of_lt hk_lt)).mpr
        have hmul : ((n * (D - 1) : ℕ) : ℤ) = (D - 1 : ℤ) * (n : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ D)]; push_cast; ring
        rwa [hmul]
      have hrt : Nat.sqrt (D * k ^ 2) < n * (D - 1) - k := (sqrt_mul_sq_lt_iff hnsq hk).mpr hsq
      omega
  refine ⟨hmono, ⟨hunb, fun n hn => ?_⟩, hB_eq⟩
  have hn_le_rt : n ≤ Nat.sqrt (D * n ^ 2) := by
    have : n ^ 2 ≤ D * n ^ 2 := by nlinarith
    exact Nat.le_sqrt.mpr (by simpa only [sq] using this)
  have hstar_eq : lambekUnboundedDual g hunb n = Nat.sqrt (D * n ^ 2) - n := by
    have hiff : ∀ k : ℕ, k < lambekUnboundedDual g hunb n ↔ k < Nat.sqrt (D * n ^ 2) - n := by
      intro k
      rw [← lambekUnboundedDual_lt_iff hmono hunb k n, hgal_char (k + 1) n (by omega) hn]
      omega
    rcases lt_trichotomy (lambekUnboundedDual g hunb n) (Nat.sqrt (D * n ^ 2) - n) with
      hlt | heq | hgt
    · exact absurd ((hiff _).mpr hlt) (lt_irrefl _)
    · exact heq
    · exact absurd ((hiff _).mp hgt) (lt_irrefl _)
  rw [hstar_eq, beattySqrtA]
  omega

/-- **Zero-`Real` Quadratic Beatty–Rayleigh Theorem (Lord Rayleigh 1894 / S. Beatty 1926, All
Non-Square `D ≥ 2`):** for EVERY integer `D ≥ 2` that is not a perfect square, `beattySqrtA D`
and `beattySqrtB D` form an exact strictly increasing disjoint partition of `ℕ_{≥ 1}`. -/
theorem beatty_rayleigh_nonsquare_partition {D : ℕ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    IsComplementaryPosNatPartition (beattySqrtA D) (beattySqrtB D) := by
  rcases beatty_dual_formula hD hnsq with ⟨hmono, ⟨hunb, hA⟩, hB⟩
  rcases lambek_moser_unbounded_involution_and_partition hmono hunb with
    ⟨_, _, _, _, _, _, hpart⟩
  exact isComplementaryPosNatPartition_symm
    (isComplementaryPosNatPartition_congr (fun m _ => hB m) hA hpart)

private lemma not_isSquare_two : ¬ IsSquare (2 : ℕ) := by
  rintro ⟨k, hk⟩
  have : k ≤ 1 ∨ 2 ≤ k := by omega
  rcases this with h | h <;> nlinarith

private lemma not_isSquare_three : ¬ IsSquare (3 : ℕ) := by
  rintro ⟨k, hk⟩
  have : k ≤ 1 ∨ 2 ≤ k := by omega
  rcases this with h | h <;> nlinarith

private lemma not_isSquare_five : ¬ IsSquare (5 : ℕ) := by
  rintro ⟨k, hk⟩
  have : k ≤ 2 ∨ 3 ≤ k := by omega
  rcases this with h | h <;> nlinarith

/-- **Classical `(√2, 2 + √2)` and `(√3, (3 + √3) / 2)` Beatty–Rayleigh Partitions (Zero-`Real`):**
both `(n ↦ Nat.sqrt (2 * n ^ 2), m ↦ 2 * m + Nat.sqrt (2 * m ^ 2))` and
`(n ↦ Nat.sqrt (3 * n ^ 2), m ↦ (3 * m + Nat.sqrt (3 * m ^ 2)) / 2)` partition `ℕ_{≥ 1}`
disjointly and satisfy exact range-`n` Lambek–Moser duality. -/
theorem beatty_rayleigh_sqrt2_and_sqrt3 (n : ℕ) (hn : 1 ≤ n) :
    lambekDual (fun m => m + Nat.sqrt (2 * m ^ 2)) n + n = Nat.sqrt (2 * n ^ 2) ∧
      lambekDual (fun m => (m + Nat.sqrt (3 * m ^ 2)) / 2) n + n = Nat.sqrt (3 * n ^ 2) ∧
      IsComplementaryPosNatPartition
        (fun k => Nat.sqrt (2 * k ^ 2)) (fun m => 2 * m + Nat.sqrt (2 * m ^ 2)) ∧
      IsComplementaryPosNatPartition
        (fun k => Nat.sqrt (3 * k ^ 2)) (fun m => (3 * m + Nat.sqrt (3 * m ^ 2)) / 2) := by
  rcases beatty_dual_formula (by decide : 2 ≤ 2) not_isSquare_two with ⟨hmono2, ⟨hunb2, hA2⟩, _⟩
  rcases beatty_dual_formula (by decide : 2 ≤ 3) not_isSquare_three with ⟨hmono3, ⟨hunb3, hA3⟩, _⟩
  have hg2_eq : (fun m => (m + Nat.sqrt (2 * m ^ 2)) / (2 - 1)) =
      (fun m => m + Nat.sqrt (2 * m ^ 2)) := by
    ext m; simp only [Nat.reduceSub, Nat.div_one]
  have hgrow2 : ∀ k : ℕ, k ≤ ((k + 1) + Nat.sqrt (2 * (k + 1) ^ 2)) / (2 - 1) := fun k => by
    simp only [Nat.reduceSub, Nat.div_one]; omega
  have hgrow3 : ∀ k : ℕ, k ≤ ((k + 1) + Nat.sqrt (3 * (k + 1) ^ 2)) / (3 - 1) := fun k => by
    have hrt : k + 1 ≤ Nat.sqrt (3 * (k + 1) ^ 2) := by
      apply Nat.le_sqrt.mpr
      nlinarith
    simp only [Nat.reduceSub]
    omega
  rcases lambek_moser_unbounded_involution_and_partition hmono2 hunb2 with
    ⟨_, _, _, _, hd2_all, _, _⟩
  rcases lambek_moser_unbounded_involution_and_partition hmono3 hunb3 with
    ⟨_, _, _, _, hd3_all, _, _⟩
  have hd2 := hd2_all hgrow2 n
  have hd3 := hd3_all hgrow3 n
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := hA2 n hn
    rw [hd2, hg2_eq] at h1
    exact h1
  · have h1 := hA3 n hn
    rw [hd3] at h1
    exact h1
  · exact isComplementaryPosNatPartition_congr (fun _ _ => rfl)
      (fun m _ => by simp only [beattySqrtB, Nat.reduceSub, Nat.div_one])
      (beatty_rayleigh_nonsquare_partition (by decide : 2 ≤ 2) not_isSquare_two)
  · exact isComplementaryPosNatPartition_congr (fun _ _ => rfl)
      (fun m _ => by simp only [beattySqrtB, Nat.reduceSub])
      (beatty_rayleigh_nonsquare_partition (by decide : 2 ≤ 3) not_isSquare_three)

/-- W. A. Wythoff's (1907) lower golden sequence `a_n = ⌊n φ⌋ := (n + Nat.sqrt (5 * n ^ 2)) / 2`. -/
@[expose] def wythoffGoldA (n : ℕ) : ℕ :=
  (n + Nat.sqrt (5 * n ^ 2)) / 2

/-- W. A. Wythoff's (1907) upper golden sequence `b_n = ⌊n φ²⌋ := wythoffGoldA n + n`. -/
@[expose] def wythoffGoldB (n : ℕ) : ℕ :=
  wythoffGoldA n + n

/-- **W. A. Wythoff's Golden-Ratio Partition, Exact `⌊n φ⌋` Certificate, Self-Duality, & `mex`
Theorem (1907, Zero-`Real`):** `wythoffGoldA` and `wythoffGoldB` obey the exact algebraic floor
inequalities `(2 a_n - n)^2 < 5 n^2 < (2 a_n + 2 - n)^2`, `b_n = (3 n + Nat.sqrt (5 n^2)) / 2`,
and self-dual identity `lambekDual wythoffGoldA n + n = wythoffGoldA n`, partition `ℕ_{≥ 1}`
disjointly, and satisfy Wythoff's recursive rule that `a_n` is the minimum positive integer
excluded from `{a_i, b_i | 1 ≤ i < n}`. -/
theorem wythoff_golden_pair_partition_and_mex {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 * wythoffGoldA n ∧
      (2 * wythoffGoldA n - n) ^ 2 < 5 * n ^ 2 ∧
      5 * n ^ 2 < (2 * wythoffGoldA n + 2 - n) ^ 2 ∧
      wythoffGoldB n = (3 * n + Nat.sqrt (5 * n ^ 2)) / 2 ∧
      lambekDual wythoffGoldA n + n = wythoffGoldA n ∧
      IsComplementaryPosNatPartition wythoffGoldA wythoffGoldB ∧
      (∀ i : ℕ, 1 ≤ i → i < n →
        wythoffGoldA i ≠ wythoffGoldA n ∧ wythoffGoldB i ≠ wythoffGoldA n) ∧
      ∀ k : ℕ, 1 ≤ k → k < wythoffGoldA n →
        ∃ i : ℕ, 1 ≤ i ∧ i < n ∧ (wythoffGoldA i = k ∨ wythoffGoldB i = k) := by
  have hmono : Monotone wythoffGoldA := by
    intro a b hab
    apply Nat.div_le_div_right
    have hsq : 5 * a ^ 2 ≤ 5 * b ^ 2 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hab 2)
    have hrt : Nat.sqrt (5 * a ^ 2) ≤ Nat.sqrt (5 * b ^ 2) := Nat.sqrt_le_sqrt hsq
    omega
  have hrt_ge : ∀ m : ℕ, 2 * m ≤ Nat.sqrt (5 * m ^ 2) := fun m => by
    apply Nat.le_sqrt.mpr
    nlinarith
  have hgrow : ∀ k : ℕ, k ≤ wythoffGoldA (k + 1) := fun k => by
    dsimp only [wythoffGoldA]
    have := hrt_ge (k + 1)
    omega
  have hlm := lambek_moser_partition hmono hgrow
  have hdual_all : ∀ m : ℕ, 1 ≤ m → lambekDual wythoffGoldA m + m = wythoffGoldA m := by
    intro m hm
    have hle_m : m ≤ wythoffGoldA m := by
      dsimp only [wythoffGoldA]
      have := hrt_ge m
      omega
    have hchar : ∀ k : ℕ, 1 ≤ k → (wythoffGoldA k < m ↔ k ≤ wythoffGoldA m - m) := by
      intro k hk
      dsimp only [wythoffGoldA]
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      constructor
      · intro hlt
        have hk_lt : k < m * 2 := by omega
        have hrt : Nat.sqrt (5 * k ^ 2) < m * 2 - k := by omega
        have hsq : 5 * k ^ 2 < (m * 2 - k) ^ 2 := (sqrt_mul_sq_lt_iff not_isSquare_five hk).mp hrt
        have hsq_z : (5 : ℤ) * (k : ℤ) ^ 2 < (2 * (m : ℤ) - (k : ℤ)) ^ 2 := by
          have hz := (nat_mul_sq_lt_sub_sq_iff_int (le_of_lt hk_lt)).mp hsq
          push_cast at hz
          nlinarith
        have h2kn_sq : (2 * k + m) ^ 2 < 5 * m ^ 2 := by
          have h2kn_z : (2 * (k : ℤ) + (m : ℤ)) ^ 2 < 5 * (m : ℤ) ^ 2 := by nlinarith
          have : ((2 * k + m : ℕ) : ℤ) ^ 2 < ((5 * m ^ 2 : ℕ) : ℤ) := by
            push_cast; linarith
          exact_mod_cast this
        have h2kn_le : 2 * k + m ≤ Nat.sqrt (5 * m ^ 2) :=
          (le_sqrt_mul_sq_iff not_isSquare_five hm).mpr h2kn_sq
        omega
      · intro hle
        have h2kn_le : 2 * k + m ≤ Nat.sqrt (5 * m ^ 2) := by omega
        have h2kn_sq : (2 * k + m) ^ 2 < 5 * m ^ 2 :=
          (le_sqrt_mul_sq_iff not_isSquare_five hm).mp h2kn_le
        have hk_lt : k < m * 2 := by
          by_contra hge
          have : 5 * m ≤ 2 * k + m := by omega
          have : (5 * m) ^ 2 ≤ (2 * k + m) ^ 2 := Nat.pow_le_pow_left this 2
          nlinarith
        have h2kn_z : (2 * (k : ℤ) + (m : ℤ)) ^ 2 < 5 * (m : ℤ) ^ 2 := by
          have : ((2 * k + m : ℕ) : ℤ) ^ 2 < ((5 * m ^ 2 : ℕ) : ℤ) := by exact_mod_cast h2kn_sq
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
        have hsq : 5 * k ^ 2 < (m * 2 - k) ^ 2 := by
          apply (nat_mul_sq_lt_sub_sq_iff_int (le_of_lt hk_lt)).mpr
          push_cast
          nlinarith
        have hrt : Nat.sqrt (5 * k ^ 2) < m * 2 - k :=
          (sqrt_mul_sq_lt_iff not_isSquare_five hk).mpr hsq
        omega
    have hdual_eq : lambekDual wythoffGoldA m = wythoffGoldA m - m := by
      have hiff : ∀ k : ℕ, k < lambekDual wythoffGoldA m ↔ k < wythoffGoldA m - m := by
        intro k
        have h1 := hlm.left (k + 1) m (by omega)
        have h2 := hchar (k + 1) (by omega)
        omega
      rcases lt_trichotomy (lambekDual wythoffGoldA m) (wythoffGoldA m - m) with
        hlt | heq | hgt
      · exact absurd ((hiff _).mpr hlt) (lt_irrefl _)
      · exact heq
      · exact absurd ((hiff _).mp hgt) (lt_irrefl _)
    omega
  have hpart : IsComplementaryPosNatPartition wythoffGoldA wythoffGoldB := by
    exact isComplementaryPosNatPartition_symm
      (isComplementaryPosNatPartition_congr (fun _ _ => rfl) hdual_all hlm.right)
  rcases sqrt_mul_sq_bounds not_isSquare_five hn with ⟨hlo, hhi⟩
  have h2a_le : 2 * wythoffGoldA n ≤ n + Nat.sqrt (5 * n ^ 2) := by
    dsimp only [wythoffGoldA]; omega
  have h2a_ge : n + Nat.sqrt (5 * n ^ 2) ≤ 2 * wythoffGoldA n + 1 := by
    dsimp only [wythoffGoldA]; omega
  have hrt_n : 2 * n ≤ Nat.sqrt (5 * n ^ 2) := hrt_ge n
  have hn_le_2a : n ≤ 2 * wythoffGoldA n := by omega
  have hsq_lo : (2 * wythoffGoldA n - n) ^ 2 < 5 * n ^ 2 := by
    have h1 : 2 * wythoffGoldA n - n ≤ Nat.sqrt (5 * n ^ 2) := by omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_left h1 2) hlo
  have hsq_hi : 5 * n ^ 2 < (2 * wythoffGoldA n + 2 - n) ^ 2 := by
    have h1 : Nat.sqrt (5 * n ^ 2) + 1 ≤ 2 * wythoffGoldA n + 2 - n := by omega
    exact lt_of_lt_of_le hhi (Nat.pow_le_pow_left h1 2)
  have hB_eq : wythoffGoldB n = (3 * n + Nat.sqrt (5 * n ^ 2)) / 2 := by
    dsimp only [wythoffGoldB, wythoffGoldA]
    rw [← Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
    congr 1
    omega
  rcases hpart with ⟨hA1, hB1, hA_inc, hB_inc, hdisj, hcov⟩
  refine ⟨hn_le_2a, hsq_lo, hsq_hi, hB_eq, hdual_all n hn,
    ⟨hA1, hB1, hA_inc, hB_inc, hdisj, hcov⟩, ?_, ?_⟩
  · intro i hi hin
    exact ⟨ne_of_lt (hA_inc i n hi hin), fun heq => hdisj n i hn hi heq.symm⟩
  · intro k hk hlt
    rcases hcov k hk with ⟨i, ⟨hi, hAi⟩, _⟩ | ⟨i, ⟨hi, hBi⟩, _⟩
    · have hin : i < n := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hni
        · omega
        · have := hA_inc n i hn hni
          omega
      exact ⟨i, hi, hin, Or.inl hAi⟩
    · have hin : i < n := by
        by_contra hge
        have hAi_lt : wythoffGoldA i < wythoffGoldA n := by
          dsimp only [wythoffGoldB] at hBi
          omega
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hni
        · omega
        · have := hA_inc n i hn hni
          omega
      exact ⟨i, hi, hin, Or.inr hBi⟩

end Cslib.NumberTheory.FareySternBrocotAndCalkinWilf
