/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamming balls, the Hamming bound and the Gilbert–Varshamov bound

The words `∀ i, β i` at Hamming distance exactly `r` from a word `x` are obtained by choosing the
`r` positions where they differ and a different letter at each, so there are
`∑_{|S| = r} ∏_{i ∈ S} (|β i| - 1)` of them, whatever `x` is
(`Cslib.Code.card_filter_hammingDist_eq`); over an alphabet of `q` letters at each of `n` positions
this is `C(n, r) (q - 1) ^ r` (`Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow`). Balls of
radius `r` around the words of a code of minimum distance `Cslib.Code.minDist` more than `2 r` are
disjoint, so the code has at most `q ^ n / V` words, where `V` is the size of a ball: the
**Hamming bound** (`Cslib.Code.card_mul_card_filter_hammingDist_le_le_prod`,
`Cslib.Code.card_mul_sum_choose_le_of_two_mul_lt_minDist`) [Hamming1950],
[MacWilliams and Sloane, Chapter 1, Theorem 6][MacWilliamsSloane1977]. Equality holds exactly
when every word is within distance `r` of a codeword, that is, when the code is perfect
(`Cslib.Code.card_mul_card_filter_hammingDist_le_eq_prod_iff`). Conversely, the balls of
radius `d - 1` around a largest code of minimum distance at least `d` cover every word, so some
code of minimum distance at least `d` has at least `q ^ n / V` words, where `V` is the size of a
ball of radius `d - 1`: the **Gilbert–Varshamov bound**
(`Cslib.Code.exists_le_minDist_and_prod_le_card_mul_card_filter_hammingDist_lt`,
`Cslib.Code.exists_le_minDist_and_pow_le_card_mul_sum_choose`) [Gilbert1952], by Gilbert's greedy
argument; Varshamov proved the same bound for linear codes [Varshamov1957]. The same greedy argument
covers any finite set of words by the balls of radius `r` around a subset whose words are pairwise
more than `r` apart (`Cslib.Code.exists_subset_pairwise_lt_hammingDist_forall_exists_le`). Over
`16` letters the
balls of radius less than `⌈L / 2⌉` have at most `8 ^ L` words, so some code of length `L` has
`2 ^ L` words any two of which differ in at least half of the positions
(`Cslib.Code.exists_two_pow_le_card_and_le_two_mul_hammingDist`).

## Main results

* `Cslib.Code.card_filter_hammingDist_eq`: the size of a Hamming sphere.
* `Cslib.Code.card_filter_hammingDist_le_eq_sum`: the size of a Hamming ball, as a sum of sphere
  sizes.
* `Cslib.Code.card_filter_hammingDist_le_le_pow`: a Hamming ball of radius `r` over `q` letters at
  `n` positions has at most `(n (q - 1) + 1) ^ r` words.
* `Cslib.Code.card_mul_card_filter_hammingDist_le_le_prod`: the Hamming bound.
* `Cslib.Code.card_mul_sum_choose_le_of_two_mul_lt_minDist`: the Hamming bound over a `q`-letter
  alphabet.
* `Cslib.Code.card_mul_card_filter_hammingDist_le_eq_prod_iff`: equality in the Hamming bound holds
  exactly when the balls of radius `r` around the codewords cover every word.
* `Cslib.Code.exists_subset_pairwise_lt_hammingDist_forall_exists_le`: a finite set of words is
  covered by the balls of radius `r` around a subset of words pairwise more than `r` apart.
* `Cslib.Code.exists_le_minDist_and_prod_le_card_mul_card_filter_hammingDist_lt`: the
  Gilbert–Varshamov bound.
* `Cslib.Code.exists_le_minDist_and_pow_le_card_mul_sum_choose`: the Gilbert–Varshamov bound over a
  `q`-letter alphabet.
* `Cslib.Code.exists_two_pow_le_card_and_le_two_mul_hammingDist`: `2 ^ L` words of length `L` over
  `16` letters, any two differing in at least half of the positions.
* `Cslib.Code.c_mul_sum_choose_mul_le`: binary Hamming-ball volume bound
  `c * ((∑ i ≤ K / 16, C(K, i)) * N) ≤ 2 ^ K` when `c ^ 4 ≤ 2 ^ K` and `N ^ 4 ≤ 2 ^ K`.

## References

* [R. W. Hamming, *Error detecting and error correcting codes*][Hamming1950]
* [E. N. Gilbert, *A comparison of signalling alphabets*][Gilbert1952]
* [R. R. Varshamov, *Estimate of the number of signals in error correcting codes*][Varshamov1957]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
  [∀ i, DecidableEq (β i)]

/-- The words differing from `x` exactly at the positions `S`: a different letter at each position
of `S`. -/
theorem card_filter_filter_ne_eq (x : ∀ i, β i) (S : Finset ι) :
    #{y : ∀ i, β i | ({i | x i ≠ y i} : Finset ι) = S} = ∏ i ∈ S, (Fintype.card (β i) - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr ((Equiv.subtypeEquivRight fun y => by
        simp [Finset.ext_iff, iff_comm]).trans
      (Equiv.subtypePiEquivPi (p := fun i b => i ∈ S ↔ x i ≠ b))),
    Fintype.card_pi, ← prod_subset (subset_univ S) fun i _ hi => by simp [hi]]
  exact prod_congr rfl fun i hi => by simp [hi, Fintype.card_subtype_compl]

/-- **The size of a Hamming sphere**: the words at distance `r` from `x`. It does not depend on
`x`. -/
theorem card_filter_hammingDist_eq (x : ∀ i, β i) (r : ℕ) :
    #{y : ∀ i, β i | hammingDist x y = r} =
      ∑ S ∈ powersetCard r (univ : Finset ι), ∏ i ∈ S, (Fintype.card (β i) - 1) := by
  rw [← sum_congr rfl fun S _ => card_filter_filter_ne_eq x S, ← card_biUnion fun S _ T _ hST =>
    disjoint_left.2 fun _ hS hT => hST ((mem_filter.1 hS).2.symm.trans (mem_filter.1 hT).2)]
  exact congrArg card (Finset.ext fun _ => by simp [hammingDist, mem_powersetCard])

/-- Over an alphabet of `q` letters at each of `n` positions, a Hamming sphere of radius `r` has
`C(n, r) (q - 1) ^ r` words. -/
theorem card_filter_hammingDist_eq_choose_mul_pow {q : ℕ} (hq : ∀ i, Fintype.card (β i) = q)
    (x : ∀ i, β i) (r : ℕ) :
    #{y : ∀ i, β i | hammingDist x y = r} = (Fintype.card ι).choose r * (q - 1) ^ r := by
  rw [card_filter_hammingDist_eq, ← card_univ, ← card_powersetCard, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun S hS => by simp [hq, (mem_powersetCard.1 hS).2]

/-- **The size of a Hamming ball** is the sum of the sizes of the spheres. -/
theorem card_filter_hammingDist_le_eq_sum (x : ∀ i, β i) (r : ℕ) :
    #{y : ∀ i, β i | hammingDist x y ≤ r} =
      ∑ j ∈ range (r + 1), #{y : ∀ i, β i | hammingDist x y = j} := by
  rw [← card_biUnion fun i _ j _ hij => disjoint_left.2 fun y hi hj =>
    hij ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)]
  exact congrArg card (Finset.ext fun y => by simp)

/-- A radius-one Hamming ball consists of its center and all single-symbol changes. -/
theorem card_filter_hammingDist_le_one {q : ℕ} (hq : ∀ i, Fintype.card (β i) = q)
    (x : ∀ i, β i) :
    #{y : ∀ i, β i | hammingDist x y ≤ 1} = Fintype.card ι * (q - 1) + 1 := by
  simp [card_filter_hammingDist_le_eq_sum, sum_range_succ,
    card_filter_hammingDist_eq_choose_mul_pow hq, add_comm]

/-- Over an alphabet of `q` letters at each of `n` positions, a Hamming ball of radius `r` has at
most `(n (q - 1) + 1) ^ r` words: by the binomial theorem this dominates
`∑_{j ≤ r} C(n, j) (q - 1) ^ j`. -/
theorem card_filter_hammingDist_le_le_pow {q : ℕ} (hq : ∀ i, Fintype.card (β i) = q)
    (x : ∀ i, β i) (r : ℕ) :
    #{y : ∀ i, β i | hammingDist x y ≤ r} ≤ (Fintype.card ι * (q - 1) + 1) ^ r := by
  rw [card_filter_hammingDist_le_eq_sum]
  refine (sum_le_sum fun j _ => ?_).trans (sum_range_pow_le_add_one_pow _ r)
  rw [card_filter_hammingDist_eq_choose_mul_pow hq, mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ j)

/-- The balls of radius `r` around the words of a code of minimum distance more than `2 r` are
disjoint and have the same size, so together they have `#C` times the size of one ball. -/
private theorem card_mul_card_filter_hammingDist_le_eq_card_biUnion {C : Finset (∀ i, β i)}
    {r : ℕ} (hC : 2 * (r : ℕ∞) < minDist (C : Set (∀ i, β i))) (x₀ : ∀ i, β i) :
    #C * #{y : ∀ i, β i | hammingDist x₀ y ≤ r} =
      #(C.biUnion fun x => {y : ∀ i, β i | hammingDist x y ≤ r}) := by
  rw [card_biUnion (t := fun x => {y : ∀ i, β i | hammingDist x y ≤ r}) fun _ hx _ hy hxy =>
      disjoint_left.2 fun _ hzx hzy => hxy (eq_of_hammingDist_le_of_two_mul_lt_minDist hC hx hy
        (mem_filter.1 hzx).2 (mem_filter.1 hzy).2),
    sum_congr rfl (g := fun _ => #{y : ∀ i, β i | hammingDist x₀ y ≤ r}) fun _ _ => by
      simp only [card_filter_hammingDist_le_eq_sum, card_filter_hammingDist_eq],
    sum_const, smul_eq_mul]

/-- **The Hamming bound**: a code of minimum distance more than `2 r` has at most `∏ i, |β i|`
words in all of its balls of radius `r` together. -/
theorem card_mul_card_filter_hammingDist_le_le_prod {C : Finset (∀ i, β i)} {r : ℕ}
    (hC : 2 * (r : ℕ∞) < minDist (C : Set (∀ i, β i))) (x₀ : ∀ i, β i) :
    #C * #{y : ∀ i, β i | hammingDist x₀ y ≤ r} ≤ ∏ i, Fintype.card (β i) := by
  rw [card_mul_card_filter_hammingDist_le_eq_card_biUnion hC x₀, ← Fintype.card_pi]
  exact card_le_univ _

/-- **Equality in the Hamming bound**: a code of minimum distance more than `2 r` attains the
Hamming bound exactly when every word lies within distance `r` of a codeword, that is, when the
balls of radius `r` around the codewords partition the space. Codes with this property are called
*perfect*. -/
theorem card_mul_card_filter_hammingDist_le_eq_prod_iff {C : Finset (∀ i, β i)} {r : ℕ}
    (hC : 2 * (r : ℕ∞) < minDist (C : Set (∀ i, β i))) (x₀ : ∀ i, β i) :
    #C * #{y : ∀ i, β i | hammingDist x₀ y ≤ r} = ∏ i, Fintype.card (β i) ↔
      ∀ y : ∀ i, β i, ∃ x ∈ C, hammingDist x y ≤ r := by
  simp only [card_mul_card_filter_hammingDist_le_eq_card_biUnion hC x₀, ← Fintype.card_pi,
    card_eq_iff_eq_univ, eq_univ_iff_forall, mem_biUnion, mem_filter, mem_univ, true_and]

omit [DecidableEq ι] in
/-- **The Hamming bound** [Hamming1950] over a `q`-letter alphabet at each of `n` positions: a code
of minimum distance more than `2 r` has at most `q ^ n / V` words, where
`V = ∑_{j ≤ r} C(n, j) (q - 1) ^ j` is the size of a ball of radius `r`. -/
theorem card_mul_sum_choose_le_of_two_mul_lt_minDist {q : ℕ}
    (hq : ∀ i, Fintype.card (β i) = q) {C : Finset (∀ i, β i)} {r : ℕ}
    (hC : 2 * (r : ℕ∞) < minDist (C : Set (∀ i, β i))) :
    #C * ∑ j ∈ range (r + 1), (Fintype.card ι).choose j * (q - 1) ^ j ≤ q ^ Fintype.card ι := by
  classical
  exact C.eq_empty_or_nonempty.elim (fun h => by simp [h]) fun ⟨x₀, _⟩ => by
    simpa [card_filter_hammingDist_le_eq_sum, card_filter_hammingDist_eq_choose_mul_pow hq, hq]
      using card_mul_card_filter_hammingDist_le_le_prod hC x₀

/-- The balls of radius less than `d ≥ 1` all have the size of the ball of radius `d - 1`. -/
private theorem card_filter_hammingDist_lt_eq_sum {d : ℕ} (hd : 0 < d) (x : ∀ i, β i) :
    #{y : ∀ i, β i | hammingDist x y < d} =
      ∑ j ∈ range d, #{y : ∀ i, β i | hammingDist x y = j} := by
  simp only [Nat.lt_iff_le_pred hd, card_filter_hammingDist_le_eq_sum, Nat.sub_add_cancel hd]

omit [DecidableEq ι] [∀ i, Fintype (β i)] in
/-- **Covering by a maximal separated subset**: every finite set `L` of words contains a subset
`C` of words pairwise more than `r` apart such that every word of `L` lies within distance `r` of
a word of `C`. A largest such subset works: a word of `L` farther than `r` from all of it could
be added to it. -/
theorem exists_subset_pairwise_lt_hammingDist_forall_exists_le (L : Finset (∀ i, β i)) (r : ℕ) :
    ∃ C ⊆ L, (C : Set (∀ i, β i)).Pairwise (fun x y => r < hammingDist x y) ∧
      ∀ y ∈ L, ∃ x ∈ C, hammingDist x y ≤ r := by
  classical
  obtain ⟨C, hC, hmax⟩ := exists_max_image
    (L.powerset.filter fun C : Finset (∀ i, β i) =>
      (C : Set (∀ i, β i)).Pairwise (r < hammingDist · ·)) card ⟨∅, by simp⟩
  obtain ⟨hCL, hCr⟩ := mem_filter.1 hC
  refine ⟨C, mem_powerset.1 hCL, hCr, fun y hy => by_contra fun h => ?_⟩
  push Not at h
  exact (Nat.lt_add_one #C).not_ge <| card_insert_of_notMem (fun hC => (h y hC).not_ge (by simp)) ▸
    hmax (insert y C) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hy (mem_powerset.1 hCL)),
      coe_insert y C ▸ hCr.insert fun x hx _ => ⟨hammingDist_comm x y ▸ h x hx, h x hx⟩⟩)

/-- **The Gilbert–Varshamov bound** [Gilbert1952]: for `d ≥ 1` there is a code of minimum distance
at least `d` which has at least `∏ i, |β i| / V` words, where `V` is the size of a ball of radius
`d - 1`. A largest such code works: its balls of radius `d - 1` cover every word, since a word at
distance at least `d` from every codeword could be added to it. -/
theorem exists_le_minDist_and_prod_le_card_mul_card_filter_hammingDist_lt {d : ℕ} (hd : 0 < d)
    (x₀ : ∀ i, β i) :
    ∃ C : Finset (∀ i, β i), (d : ℕ∞) ≤ minDist (C : Set (∀ i, β i)) ∧
      ∏ i, Fintype.card (β i) ≤ #C * #{y : ∀ i, β i | hammingDist x₀ y < d} := by
  classical
  obtain ⟨C, -, hCd, hcov⟩ :=
    exists_subset_pairwise_lt_hammingDist_forall_exists_le (univ : Finset (∀ i, β i)) (d - 1)
  exact ⟨C, le_minDist_iff.2 fun _ hx _ hy h => Nat.cast_le.2 (Nat.le_of_pred_lt (hCd hx hy h)),
    (Fintype.card_pi.symm.trans card_univ.symm).trans_le <|
    (card_le_card (t := C.biUnion fun x => {y | hammingDist x y < d}) fun y _ =>
      (hcov y (mem_univ y)).elim fun x ⟨hx, hxy⟩ =>
        mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ y, (Nat.lt_iff_le_pred hd).2 hxy⟩⟩).trans
    (card_biUnion_le_card_mul _ _ _ fun _ _ => by
      simp only [card_filter_hammingDist_lt_eq_sum hd, card_filter_hammingDist_eq, le_refl])⟩

omit [DecidableEq ι] in
/-- **The Gilbert–Varshamov bound** [Gilbert1952] over a `q`-letter alphabet at each of `n`
positions: for `d ≥ 1` some code of minimum distance at least `d` has at least `q ^ n / V` words,
where `V = ∑_{j < d} C(n, j) (q - 1) ^ j` is the size of a ball of radius `d - 1`. -/
theorem exists_le_minDist_and_pow_le_card_mul_sum_choose {q : ℕ}
    (hq : ∀ i, Fintype.card (β i) = q) {d : ℕ} (hd : 0 < d) :
    ∃ C : Finset (∀ i, β i), (d : ℕ∞) ≤ minDist (C : Set (∀ i, β i)) ∧
      q ^ Fintype.card ι ≤ #C * ∑ j ∈ range d, (Fintype.card ι).choose j * (q - 1) ^ j := by
  classical
  rcases isEmpty_or_nonempty (∀ i, β i) with _ | ⟨⟨x₀⟩⟩
  · exact ⟨∅, by simp, (by simpa [hq] using
      (Fintype.card_pi (α := β)).symm.trans Fintype.card_eq_zero : q ^ _ = 0) ▸ Nat.zero_le _⟩
  obtain ⟨C, hCd, hC⟩ := exists_le_minDist_and_prod_le_card_mul_card_filter_hammingDist_lt hd x₀
  exact ⟨C, hCd, by simpa [card_filter_hammingDist_lt_eq_sum hd,
    card_filter_hammingDist_eq_choose_mul_pow hq, hq] using hC⟩

/-- Over `16` letters, the balls of radius less than `⌈L / 2⌉` have at most `8 ^ L` words: each
sphere of radius `j < ⌈L / 2⌉` has `C(L, j) 15 ^ j ≤ C(L, j) 4 ^ L` words. -/
private theorem sum_range_choose_mul_fifteen_pow_le (L : ℕ) :
    ∑ j ∈ range ((L + 1) / 2), L.choose j * 15 ^ j ≤ 8 ^ L :=
  (sum_le_sum fun j hj => Nat.mul_le_mul_left _ <|
    (Nat.pow_le_pow_left (by decide : 15 ≤ 4 ^ 2) j).trans <| (pow_mul 4 2 j).symm ▸
      Nat.pow_le_pow_right (by decide : 1 ≤ 4)
        ((fun _ : j < (L + 1) / 2 => (by omega : 2 * j ≤ L)) (mem_range.1 hj))).trans <|
  (sum_mul (range ((L + 1) / 2)) L.choose (4 ^ L) ▸ (Nat.mul_le_mul_right (4 ^ L)
    (sum_le_sum_of_subset ((range_subset_range (n := (L + 1) / 2) (m := L + 1)).2
      (by omega)))).trans_eq (by rw [Nat.sum_range_choose, ← mul_pow, show 2 * 4 = 8 from rfl]))

/-- **A code of rate `1 / 4` and relative distance `1 / 2`**: some code of length `L` over `16`
letters has at least `2 ^ L` words, any two of which differ in at least half of the positions. By
the Gilbert–Varshamov bound, since the balls of radius less than `⌈L / 2⌉` have at most `8 ^ L`
words. -/
theorem exists_two_pow_le_card_and_le_two_mul_hammingDist (L : ℕ) :
    ∃ C : Finset (Fin L → Fin 16), 2 ^ L ≤ #C ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → L ≤ 2 * hammingDist x y := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨{Fin.elim0}, by simp, by simp⟩
  obtain ⟨C, hCd, hC⟩ := exists_le_minDist_and_pow_le_card_mul_sum_choose
    (ι := Fin L) (β := fun _ => Fin 16) (fun _ => Fintype.card_fin 16) (d := (L + 1) / 2) (by omega)
  exact ⟨C, Nat.le_of_mul_le_mul_right ((mul_pow 2 8 L).symm.trans_le <|
      (Fintype.card_fin L ▸ hC).trans (Nat.mul_le_mul_left #C
        (sum_range_choose_mul_fifteen_pow_le L))) (by positivity),
    fun x hx y hy hxy => (fun _ : (L + 1) / 2 ≤ hammingDist x y => by omega)
      (Nat.cast_le.1 (le_minDist_iff.1 hCd x hx y hy hxy))⟩

/-- Binary Hamming-ball volume bound:
`c * ((∑_{i ≤ K / 16} C(K, i)) * N) ≤ 2 ^ K` whenever `c ^ 4 ≤ 2 ^ K` and `N ^ 4 ≤ 2 ^ K`. -/
theorem c_mul_sum_choose_mul_le {c K N : ℕ}
    (hc : c ^ 4 ≤ 2 ^ K) (hN : N ^ 4 ≤ 2 ^ K) :
    c * ((∑ i ∈ range (K / 16 + 1), K.choose i) * N) ≤ 2 ^ K := by
  have h16 : (16 : ℕ) ^ K = (2 ^ K) ^ 4 := by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul, mul_comm, pow_mul]
  have hV : ((∑ i ∈ range (K / 16 + 1), K.choose i) * (2 ^ K) ^ 4) ^ 4 ≤ (2 ^ K) ^ 18 :=
    (Nat.pow_le_pow_left (h16 ▸ sum_range_choose_mul_pow_le 16 K (K / 16)) 4).trans <|
    (mul_pow ..).trans_le <| (Nat.mul_le_mul
      (by simpa only [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul] using
        Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 4 * (K / 16) * 4 ≤ K))
      (by simpa only [← pow_mul, mul_comm K] using
        Nat.pow_le_pow_left (by norm_num : 17 ^ 4 ≤ 2 ^ 17) K)).trans_eq (by ring)
  refine (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).1 <|
    Nat.le_of_mul_le_mul_right (c := (2 ^ K) ^ 16) ?_ (by positivity : 0 < (2 ^ K) ^ 16)
  exact (by ring : (c * ((∑ i ∈ range (K / 16 + 1), K.choose i) * N)) ^ 4 * (2 ^ K) ^ 16 =
      c ^ 4 * ((∑ i ∈ range (K / 16 + 1), K.choose i) * (2 ^ K) ^ 4) ^ 4 * N ^ 4).trans_le <|
    (Nat.mul_le_mul (Nat.mul_le_mul hc hV) hN).trans_eq (by ring)

end Cslib.Code
