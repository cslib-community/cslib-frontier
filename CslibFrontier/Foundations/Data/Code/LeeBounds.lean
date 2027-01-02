/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LeeAlternantCode
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sphere packing and the Gilbert–Varshamov bound in the Lee metric

Balls for the Lee distance over `ZMod q` are translates of one ball, and for a radius below
`q / 2` the residues in the ball correspond to short integer vectors, so that the size of the ball
is a sum of products of binomial coefficients. Disjoint balls around the codewords give the
sphere-packing bound, and the codes that attain it are the perfect codes. Two families of perfect
codes are given: Berlekamp codes of designed distance three and full length, and codes of length
two over `ZMod (2 t ^ 2 + 2 t + 1)`.

For the Gilbert–Varshamov bound a code is extended by one dimension at a time. A word is a bad
choice if one of its nonzero multiples is congruent to a short word. The pairs `(a, w)` and
`(-a, -w)` of a scalar and a short word exclude the same class, which saves a factor of two over
the argument for the Hamming metric.

## Main definitions

* `Cslib.Code.leeBall`: the words within a given Lee distance of a center.

## Main results

* `Cslib.Code.card_leeBall`: the size of a ball of radius less than `q / 2`.
* `Cslib.Code.card_mul_card_leeBall_le`: the sphere-packing bound.
* `Cslib.Code.card_mul_card_leeBall_eq_iff`: perfect codes are the codes whose balls cover.
* `Cslib.Code.card_mul_card_leeBall_berlekampCode`, `Cslib.Code.card_mul_card_leeBall_pair`: two
  families of perfect codes.
* `Cslib.Code.exists_linearCode_le_minLeeDist`: the Gilbert–Varshamov bound.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §10.7, pp. 316–320][Roth2006]
-/

public section

namespace Cslib.Code

open Finset

section Ball

variable {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]

/-- The words at Lee distance at most `t` from `c`. -/
@[expose] def leeBall [DecidableEq ι] (c : ι → ZMod q) (t : ℕ) : Finset (ι → ZMod q) :=
  {y | leeDist y c ≤ t}

variable [DecidableEq ι]

@[simp]
theorem mem_leeBall {c y : ι → ZMod q} {t : ℕ} : y ∈ leeBall c t ↔ leeDist y c ≤ t := by
  simp [leeBall]

/-- All balls of the same radius have the same size. -/
theorem card_leeBall_eq (c : ι → ZMod q) (t : ℕ) : #(leeBall c t) = #(leeBall (0 : ι → ZMod q) t) :=
  card_bij (fun y _ => y - c) (fun y hy => by simpa [leeDist] using hy)
    (fun y _ z _ h => sub_left_injective h)
    fun y hy => ⟨y + c, by simpa [leeDist] using hy, add_sub_cancel_right y c⟩

private theorem sum_Icc_natAbs (g : ℕ → ℕ) (t : ℕ) :
    ∑ k ∈ Icc (-(t : ℤ)) t, g k.natAbs = g 0 + 2 * ∑ s ∈ range t, g (s + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : Icc (-((t + 1 : ℕ) : ℤ)) (t + 1 : ℕ) =
        insert (-((t : ℤ) + 1)) (insert ((t : ℤ) + 1) (Icc (-(t : ℤ)) t)) := by
      ext k
      simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    rw [h, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ]
    have h1 : (-((t : ℤ) + 1)).natAbs = t + 1 := by omega
    have h2 : ((t : ℤ) + 1).natAbs = t + 1 := by omega
    rw [h1, h2]
    ring

private theorem sum_valMinAbs (g : ℕ → ℕ) {t : ℕ} (ht : 2 * t < q) (hg : ∀ s, t < s → g s = 0) :
    ∑ a : ZMod q, g a.valMinAbs.natAbs = g 0 + 2 * ∑ s ∈ range t, g (s + 1) := by
  rw [← sum_Icc_natAbs]
  have hval (k : ℤ) (hk : k ∈ Icc (-(t : ℤ)) t) : ((k : ZMod q)).valMinAbs = k := by
    rw [mem_Icc] at hk
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> omega
  refine (sum_of_injOn (fun k : ℤ => (k : ZMod q)) (fun k hk l hl h => ?_)
    (fun _ _ => mem_coe.2 (mem_univ _)) (fun a _ ha => hg _ ?_) fun k hk => ?_).symm
  · rw [← hval k hk, ← hval l hl]
    exact congrArg ZMod.valMinAbs h
  · by_contra! hle
    exact ha ⟨a.valMinAbs, mem_coe.2 (mem_Icc.2 (by omega)), ZMod.coe_valMinAbs a⟩
  · simp only [hval k hk]

private theorem sum_range_choose_right (t i : ℕ) :
    ∑ s ∈ range t, s.choose i = t.choose (i + 1) := by
  cases t with
  | zero => simp
  | succ t =>
    rw [← Nat.sum_Icc_choose]
    refine (sum_subset (fun s hs => ?_) fun s hs h => Nat.choose_eq_zero_of_lt ?_).symm <;>
      simp only [mem_Icc, mem_range] at * <;> omega

private theorem card_leeBall_fin (n : ℕ) {t : ℕ} (ht : 2 * t < q) :
    #(leeBall (0 : Fin n → ZMod q) t) =
      ∑ i ∈ range (n + 1), 2 ^ i * n.choose i * t.choose i := by
  induction n generalizing t with
  | zero =>
    have h : leeBall (0 : Fin 0 → ZMod q) t = univ := by
      ext y
      simp only [mem_leeBall, mem_univ, iff_true]
      rw [Subsingleton.elim y 0, leeDist_self]
      exact Nat.zero_le t
    rw [h, card_univ, Fintype.card_unique]
    simp
  | succ n ih =>
    set V : ℕ → ℕ := fun s => ∑ i ∈ range (n + 1), 2 ^ i * n.choose i * s.choose i with hV
    -- split off the first entry
    have h1 : #(leeBall (0 : Fin (n + 1) → ZMod q) t) =
        ∑ a : ZMod q, if a.valMinAbs.natAbs ≤ t then V (t - a.valMinAbs.natAbs) else 0 := by
      have h : ∀ y : Fin (n + 1) → ZMod q,
          leeNorm y = (y 0).valMinAbs.natAbs + leeNorm (Fin.tail y) := fun y =>
        Fin.sum_univ_succ _
      rw [leeBall, card_filter, ← (Fin.consEquiv fun _ : Fin (n + 1) => ZMod q).sum_comp,
        Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      simp only [leeDist_zero_right, h, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons]
      split_ifs with ha
      · simp only [hV]
        rw [← ih (by omega), leeBall, card_filter]
        refine sum_congr rfl fun y _ => ?_
        rw [leeDist_zero_right]
        congr 1
        exact propext (by omega)
      · exact sum_eq_zero fun y _ => ite_eq_right (by omega)
    rw [h1, sum_valMinAbs (fun s => if s ≤ t then V (t - s) else 0) ht
      fun s hs => ite_eq_right (not_le.2 hs)]
    have h2 : ∑ s ∈ range t, (if s + 1 ≤ t then V (t - (s + 1)) else 0) = ∑ s ∈ range t, V s := by
      rw [← sum_range_reflect V t]
      refine sum_congr rfl fun s hs => ?_
      rw [mem_range] at hs
      rw [ite_eq_left (by omega), show t - 1 - s = t - (s + 1) by omega]
    have h3 : ∑ s ∈ range t, V s =
        ∑ i ∈ range (n + 1), 2 ^ i * n.choose i * t.choose (i + 1) := by
      rw [hV, sum_comm]
      exact sum_congr rfl fun i _ => by rw [← mul_sum, sum_range_choose_right]
    rw [h2, h3, ite_eq_left (Nat.zero_le t), Nat.sub_zero, sum_range_succ' _ (n + 1)]
    have h4 : V t = ∑ i ∈ range (n + 1), 2 ^ (i + 1) * n.choose (i + 1) * t.choose (i + 1) + 1 := by
      have h := sum_range_succ' (fun i => 2 ^ i * n.choose i * t.choose i) (n + 1)
      rw [sum_range_succ, Nat.choose_succ_self, mul_zero, zero_mul, add_zero] at h
      simpa using h
    rw [h4, mul_sum]
    simp only [Nat.choose_succ_succ' n, pow_zero, Nat.choose_zero_right, mul_one]
    rw [add_right_comm, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- **Size of a Lee ball** [Roth2006], Proposition 10.10, p. 318: for a radius `t < q / 2` the
ball has `∑ i, 2 ^ i * (n choose i) * (t choose i)` elements, where `n` is the length. -/
theorem card_leeBall (c : ι → ZMod q) {t : ℕ} (ht : 2 * t < q) :
    #(leeBall c t) = ∑ i ∈ range (Fintype.card ι + 1),
      2 ^ i * (Fintype.card ι).choose i * t.choose i := by
  rw [card_leeBall_eq, ← card_leeBall_fin (Fintype.card ι) ht]
  refine card_equiv ((Fintype.equivFin ι).arrowCongr (.refl _)) fun y => ?_
  rw [mem_leeBall, mem_leeBall, leeDist_zero_right, leeDist_zero_right]
  have h : leeNorm ((Fintype.equivFin ι).arrowCongr (.refl (ZMod q)) y) = leeNorm y :=
    (Fintype.equivFin ι).symm.sum_comp fun i => (y i).valMinAbs.natAbs
  rw [h]

/-! ### Sphere packing -/

private theorem pairwiseDisjoint_leeBall {C : Finset (ι → ZMod q)} {t : ℕ}
    (hC : 2 * (t : ℕ∞) < minLeeDist (C : Set (ι → ZMod q))) :
    (C : Set (ι → ZMod q)).PairwiseDisjoint fun c => leeBall c t := fun x hx y hy hxy =>
  disjoint_left.2 fun w hw hw' => hxy <| by
    rw [mem_leeBall, leeDist_comm] at hw hw'
    exact eq_of_leeDist_le_of_two_mul_lt_minLeeDist hC hx hy hw hw'

/-- **The sphere-packing bound in the Lee metric** [Roth2006], Theorem 10.11, p. 318: if `2 t` is
less than the minimum Lee distance, the code size times the size of a ball of radius `t` is at most
the number of words. -/
theorem card_mul_card_leeBall_le {C : Finset (ι → ZMod q)} {t : ℕ}
    (hC : 2 * (t : ℕ∞) < minLeeDist (C : Set (ι → ZMod q))) :
    #C * #(leeBall (0 : ι → ZMod q) t) ≤ q ^ Fintype.card ι := by
  have h := card_le_univ (C.biUnion fun c => leeBall c t)
  rw [card_biUnion (pairwiseDisjoint_leeBall hC), sum_congr rfl fun c _ => card_leeBall_eq c t,
    sum_const, smul_eq_mul, Fintype.card_fun, ZMod.card] at h
  exact h

/-- A code attains the sphere-packing bound, which makes it *perfect*, exactly when every word is
within Lee distance `t` of a codeword. -/
theorem card_mul_card_leeBall_eq_iff {C : Finset (ι → ZMod q)} {t : ℕ}
    (hC : 2 * (t : ℕ∞) < minLeeDist (C : Set (ι → ZMod q))) :
    #C * #(leeBall (0 : ι → ZMod q) t) = q ^ Fintype.card ι ↔
      ∀ y : ι → ZMod q, ∃ c ∈ C, leeDist y c ≤ t := by
  have h : #(C.biUnion fun c => leeBall c t) = #C * #(leeBall (0 : ι → ZMod q) t) := by
    rw [card_biUnion (pairwiseDisjoint_leeBall hC), sum_congr rfl fun c _ => card_leeBall_eq c t,
      sum_const, smul_eq_mul]
  rw [← h, show q ^ Fintype.card ι = Fintype.card (ι → ZMod q) by
    rw [Fintype.card_fun, ZMod.card], card_eq_iff_eq_univ, eq_univ_iff_forall]
  simp

end Ball

/-! ### Perfect codes -/

/-- **Perfect Berlekamp codes** [Roth2006], Example 10.4, p. 319: if `β` consists of one element of
each pair `{b, -b}` of nonzero elements of a finite extension of `ZMod p`, then the Berlekamp code
with `τ = 1` has minimum Lee distance at least three and attains the sphere-packing bound with
radius one. The condition on the cardinalities
implies that `p` is odd. -/
theorem card_mul_card_leeBall_berlekampCode {p : ℕ} [Fact p.Prime] {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [Field E] [Fintype E] [Algebra (ZMod p) E] {β : ι → E}
    (hβ : Function.Injective β) (h0 : ∀ j, β j ≠ 0) (hneg : ∀ i j, i ≠ j → β i + β j ≠ 0)
    (hcard : 2 * Fintype.card ι + 1 = Fintype.card E) :
    ((3 : ℕ) : ℕ∞) ≤ minLeeDist (berlekampCode p β 1 : Set (ι → ZMod p)) ∧
      Nat.card (berlekampCode p β 1) * #(leeBall (0 : ι → ZMod p) 1) = p ^ Fintype.card ι := by
  classical
  have hp : p ≠ 2 := by
    rintro rfl
    have h : 2 ∣ Fintype.card E := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := E), ZMod.card]
      exact dvd_pow_self 2 Module.finrank_pos.ne'
    omega
  have hp3 : 2 * 1 < p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hthree := two_mul_add_one_le_minLeeDist_berlekampCode hβ h0 hneg (τ := 1) hp3
  refine ⟨hthree, ?_⟩
  set C : Finset (ι → ZMod p) := (berlekampCode p β 1 : Set (ι → ZMod p)).toFinset with hCdef
  have hCcard : Nat.card (berlekampCode p β 1) = #C := by
    rw [hCdef, Set.toFinset_card, ← Nat.card_eq_fintype_card]; rfl
  have hdist : 2 * ((1 : ℕ) : ℕ∞) < minLeeDist (C : Set (ι → ZMod p)) := by
    rw [hCdef, Set.coe_toFinset]
    exact lt_of_lt_of_le (by norm_num) hthree
  have hball : #(leeBall (0 : ι → ZMod p) 1) = Fintype.card E := by
    rw [card_leeBall _ hp3, ← hcard]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · simp [h]
    · rw [← sum_subset (range_subset_range.2 (by omega : 2 ≤ Fintype.card ι + 1)) fun i _ hi => by
        rw [Nat.choose_eq_zero_of_lt (n := 1) (by simpa using hi), mul_zero]]
      simp [sum_range_succ]
      ring
  rw [hCcard]
  refine le_antisymm (card_mul_card_leeBall_le hdist) ?_
  -- the code is the kernel of a map into `E`
  let f : (ι → ZMod p) →ₗ[ZMod p] E := ∑ j, (LinearMap.proj j).smulRight (β j)
  have hker : LinearMap.ker f = berlekampCode p β 1 := by
    ext c
    rw [LinearMap.mem_ker, mem_berlekampCode_iff]
    simp [f, Algebra.smul_def]
  have hq := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  have hle : Nat.card ((ι → ZMod p) ⧸ LinearMap.ker f) ≤ Fintype.card E := by
    rw [Nat.card_congr f.quotKerEquivRange.toEquiv, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, hker, hCcard] at hq
  rw [hq, hball]
  calc _ ≤ _ := Nat.mul_le_mul_left _ (hker ▸ hle)
    _ = _ := by ring

/-- **Perfect codes of length two** [Roth2006], Example 10.5, pp. 319–320: over `ZMod q` with
`q = 2 t ^ 2 + 2 t + 1` the multiples of `(1, 2 t + 1)` have minimum Lee distance at least
`2 t + 1`, and they attain the sphere-packing bound with radius `t`. -/
theorem card_mul_card_leeBall_pair {t q : ℕ} [NeZero q]
    (hq : q = 2 * t ^ 2 + 2 * t + 1) :
    ((2 * t + 1 : ℕ) : ℕ∞) ≤ minLeeDist
        (Submodule.span (ZMod q) {![1, 2 * (t : ZMod q) + 1]} : Set (Fin 2 → ZMod q)) ∧
      Nat.card (Submodule.span (ZMod q) {![1, 2 * (t : ZMod q) + 1]}) *
        #(leeBall (0 : Fin 2 → ZMod q) t) = q ^ 2 := by
  have hq0 : (2 : ZMod q) * t ^ 2 + 2 * t + 1 = 0 := by
    have h : ((2 * t ^ 2 + 2 * t + 1 : ℕ) : ZMod q) = 0 := by rw [← hq]; exact ZMod.natCast_self q
    exact_mod_cast h
  -- a nonzero codeword with a first entry of absolute value at most `t` is long
  have key (a b : ℤ) (ha0 : a ≠ 0) (ha : a.natAbs ≤ t)
      (hab : (b : ZMod q) = (2 * t + 1) * a) : 2 * t + 1 ≤ a.natAbs + b.natAbs := by
    wlog hpos : 0 < a generalizing a b with H
    · simpa using H (-a) (-b) (by omega) (by omega) (by push_cast; rw [hab]; ring) (by omega)
    have hdvd : (q : ℤ) ∣ (2 * t + 1) * a - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hab, sub_self]
    obtain ⟨k, hk⟩ := hdvd
    have hqz : (q : ℤ) = 2 * t ^ 2 + 2 * t + 1 := by exact_mod_cast hq
    have hat : a ≤ t := by omega
    have hb : b = (2 * t + 1) * a - q * k := by linarith
    by_contra! hlt
    have hb1 : -(2 * t : ℤ) + a ≤ b := by omega
    have hb2 : b ≤ 2 * t - a := by omega
    have ht' : (0 : ℤ) < t := by omega
    have hk1 : 0 < k := by
      by_contra! hk1
      have : (q : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hk1
      nlinarith
    have hk2 : (q : ℤ) * 1 ≤ q * k := mul_le_mul_of_nonneg_left hk1 (by positivity)
    nlinarith
  have hdist : ((2 * t + 1 : ℕ) : ℕ∞) ≤ minLeeDist
      (Submodule.span (ZMod q) {![1, 2 * (t : ZMod q) + 1]} : Set (Fin 2 → ZMod q)) := by
    rw [le_minLeeDist_iff_leeNorm]
    intro x hx hx0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hc : c ≠ 0 := by rintro rfl; simp at hx0
    rw [Nat.cast_le, leeNorm, Fin.sum_univ_two]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    set d : ZMod q := c * (2 * t + 1) with hd
    have hdc : -c = (2 * t + 1) * d := by rw [hd]; linear_combination (-2 * c) * hq0
    have hd0 : d ≠ 0 := fun h => hc (by rw [h, mul_zero, neg_eq_zero] at hdc; exact hdc)
    by_contra! hlt
    rcases le_or_gt c.valMinAbs.natAbs t with h | h
    · have := key c.valMinAbs d.valMinAbs (by simpa using hc) h (by simp [hd, mul_comm])
      omega
    · have := key d.valMinAbs (-c.valMinAbs) (by simpa using hd0) (by omega) (by simpa using hdc)
      omega
  refine ⟨hdist, ?_⟩
  have h2t : 2 * t < q := by nlinarith
  have hball : #(leeBall (0 : Fin 2 → ZMod q) t) = q := by
    rw [card_leeBall _ h2t, Fintype.card_fin]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self]
    have h' : 2 * t.choose 2 = t * (t - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd]
    rw [hq]
    rcases t with _ | s
    · simp
    · simp only [Nat.add_sub_cancel] at h'
      nlinarith
  have hcard : Nat.card (Submodule.span (ZMod q) {![1, 2 * (t : ZMod q) + 1]}) = q := by
    have hinj : Function.Injective fun c : ZMod q =>
        (⟨c • ![1, 2 * (t : ZMod q) + 1], Submodule.mem_span_singleton.2 ⟨c, rfl⟩⟩ :
          Submodule.span (ZMod q) {![1, 2 * (t : ZMod q) + 1]}) := fun a b h => by
      simpa using congrFun (congrArg Subtype.val h) 0
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, fun ⟨x, hx⟩ => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
      exact ⟨c, Subtype.ext hc⟩⟩), Nat.card_eq_fintype_card, ZMod.card]
  rw [hball, hcard, sq]

/-! ### The Gilbert–Varshamov bound -/

section GilbertVarshamov

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One step: a code of codimension `s` and minimum Lee distance at least `d + 1` is contained in a
code with one more dimension and the same bound on the distance. -/
private theorem exists_extension (hp : p ≠ 2) {C : Submodule (ZMod p) (ι → ZMod p)} {d s : ℕ}
    (hC : ((d + 1 : ℕ) : ℕ∞) ≤ minLeeDist (C : Set (ι → ZMod p)))
    (hs : Module.finrank (ZMod p) C + s = Fintype.card ι)
    (hcard : (p - 1) * (#(leeBall (0 : ι → ZMod p) d) - 1) < 2 * (p ^ s - 1)) :
    ∃ C' : Submodule (ZMod p) (ι → ZMod p),
      Module.finrank (ZMod p) C' = Module.finrank (ZMod p) C + 1 ∧
        ((d + 1 : ℕ) : ℕ∞) ≤ minLeeDist (C' : Set (ι → ZMod p)) := by
  classical
  let Q := (ι → ZMod p) ⧸ C
  have hQ : Nat.card Q = p ^ s := by
    have h := Submodule.card_eq_card_quotient_mul_card C
    have hCc : Nat.card C = p ^ Module.finrank (ZMod p) C := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, hCc, ← hs, pow_add] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _) h.symm
  have : Fintype Q := Fintype.ofFinite Q
  let S : Finset ((ZMod p)ˣ × (ι → ZMod p)) :=
    univ ×ˢ (leeBall (0 : ι → ZMod p) d).erase 0
  let f : (ZMod p)ˣ × (ι → ZMod p) → Q := fun z => z.1 • C.mkQ z.2
  have hS : #S = (p - 1) * (#(leeBall (0 : ι → ZMod p) d) - 1) := by
    rw [card_product, card_univ, ZMod.card_units, card_erase_of_mem (by simp [leeDist])]
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  -- `(a, w)` and `(-a, -w)` have the same image
  have himage : 2 * #(S.image f) ≤ #S := by
    refine mul_card_image_le_card _ _ fun u hu => ?_
    obtain ⟨⟨a, w⟩, hz, rfl⟩ := mem_image.1 hu
    have hz' : (-a, -w) ∈ S := by
      simpa [S, leeDist] using hz
    have hne : ((a, w) : (ZMod p)ˣ × (ι → ZMod p)) ≠ (-a, -w) := fun h => by
      have h := congrArg Units.val (congrArg Prod.fst h)
      rw [Units.val_neg, eq_neg_iff_add_eq_zero, ← two_mul] at h
      exact mul_ne_zero h2 a.ne_zero h
    rw [← card_pair hne]
    refine card_le_card fun z hz0 => ?_
    rw [mem_insert, mem_singleton] at hz0
    rcases hz0 with rfl | rfl
    · exact mem_filter.2 ⟨hz, rfl⟩
    · exact mem_filter.2 ⟨hz', by simp [f]⟩
  obtain ⟨u, hu0, hu⟩ : ∃ u : Q, u ≠ 0 ∧ u ∉ S.image f := by
    by_contra! hall
    have h : #((univ : Finset Q).erase 0) ≤ #(S.image f) :=
      card_le_card fun u hu => hall u (ne_of_mem_erase hu)
    rw [card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card, hQ] at h
    omega
  obtain ⟨e, rfl⟩ := C.mkQ_surjective u
  have he : e ∉ C := fun h => hu0 ((Submodule.Quotient.mk_eq_zero C).2 h)
  refine ⟨C ⊔ Submodule.span (ZMod p) {e}, le_antisymm ?_ ?_, ?_⟩
  · refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
    exact (finrank_span_le_card _).trans (by simp)
  · refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h => he ?_)
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)
  · rw [le_minLeeDist_iff_leeNorm]
    intro x hx hx0
    obtain ⟨c, hc, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_smul, add_zero] at hx0 ⊢
      exact (le_minLeeDist_iff_leeNorm C).1 hC c hc hx0
    · rw [Nat.cast_le]
      by_contra! hlt
      refine hu (mem_image.2 ⟨((Units.mk0 a ha)⁻¹, c + a • e), ?_, ?_⟩)
      · simpa [S, hx0] using Nat.lt_succ_iff.1 hlt
      · have hc' : C.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero C).2 hc
        simp only [f, map_add, hc', zero_add, map_smul]
        rw [Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0,
          inv_mul_cancel₀ ha, one_smul]

/-- **The Gilbert–Varshamov bound in the Lee metric** [Roth2006], Theorem 10.12, p. 320. Let `p`
be an odd prime, let `1 ≤ k ≤ n` and let `d ≥ 1`. If
`(V - 1) / 2 < (p ^ (n - k + 1) - 1) / (p - 1)`, where `V` is the size of a Lee ball of radius
`d - 1`, then there is a linear code over `ZMod p` of length `n`, dimension `k` and minimum Lee
distance at least `d`. The hypothesis is written without division. -/
theorem exists_linearCode_le_minLeeDist (hp : p ≠ 2) {k d : ℕ} (hk : k ≤ Fintype.card ι)
    (hd : 0 < d)
    (h : (p - 1) * (#(leeBall (0 : ι → ZMod p) (d - 1)) - 1) <
      2 * (p ^ (Fintype.card ι - k + 1) - 1)) :
    ∃ C : Submodule (ZMod p) (ι → ZMod p), Module.finrank (ZMod p) C = k ∧
      (d : ℕ∞) ≤ minLeeDist (C : Set (ι → ZMod p)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h
  have step (i : ℕ) (hi : i ≤ k) : ∃ C : Submodule (ZMod p) (ι → ZMod p),
      Module.finrank (ZMod p) C = i ∧ ((d + 1 : ℕ) : ℕ∞) ≤ minLeeDist (C : Set (ι → ZMod p)) := by
    induction i with
    | zero =>
      refine ⟨⊥, finrank_bot _ _, (le_minLeeDist_iff_leeNorm _).2 fun x hx hx0 => ?_⟩
      exact absurd ((Submodule.mem_bot _).1 hx) hx0
    | succ i ih =>
      obtain ⟨C, hC, hdist⟩ := ih (by omega)
      obtain ⟨C', hC', hdist'⟩ := exists_extension hp hdist (s := Fintype.card ι - i) (by omega)
        (h.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
          (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)) _)))
      exact ⟨C', by rw [hC', hC], hdist'⟩
  exact step k le_rfl

end GilbertVarshamov

end Cslib.Code
