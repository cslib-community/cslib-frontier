/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelation
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Polynomials of low degree over `F₂` do not approximate majority

For `n ≠ 0` and `16 d² ≤ n`, a function of `n` bits of degree at most `d` over `ZMod 2` differs
from the majority of the bits on at least a quarter of the inputs
(`two_pow_le_four_mul_card_ne_majority`). This is Lemma 40 of
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, p. 70:27], with majority true on ties
(`Cslib.majority`); at `n = 0` majority is constantly true and the bound fails.

At an odd length this follows from the correlation bound for the exclusive or of majorities on
blocks (`abs_expect_signVal_xorMajority_mul_signVal_le`) with a single block: the correlation is
at most `2 d / √n`. At an even length `2 m` and for `d ≠ 0`, a function `Q` extends to a function
of `2 m + 1` bits, of degree at most `d`, which is `Q x` if the new bit is `true` and `1 + Q (¬x)`
if it is `false`, and which differs from majority on at most twice as many inputs as `Q`. A
function of degree `0` differs from majority on a quarter of all inputs already among those whose
last bit is `false`, since at length `2 m - 1` it has no correlation with majority.

## Main results

* `Cslib.BitString.two_pow_le_four_mul_card_ne_majority`: the lower bound on the number of inputs
  on which a function of low degree differs from majority.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-- At an odd length `n`, a function of degree at most `d` over `ZMod 2` has correlation at most
`2 d / √n` with majority, stated as a count of the inputs on which the two differ. -/
private theorem one_sub_mul_two_pow_le_two_mul_card_ne_majority {n d : ℕ} (hn : Odd n)
    {Q : BitString n → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) d) :
    (1 - 2 * (d : ℝ) / √n) * 2 ^ n ≤ 2 * #{x | Q x ≠ bitVal (ZMod 2) (majority n x)} := by
  -- `Q` as a Boolean function `P`, and `P` on a single block of `n` bits
  let P : BooleanFunction n := fun y => bitEquiv (Q y)
  have hbit (y : BitString n) : bitVal (ZMod 2) (P y) = Q y :=
    (bitEquiv_symm_apply _).symm.trans (bitEquiv.symm_apply_apply _)
  have hP : (fun x : BitString (1 * n) => bitVal (ZMod 2) (P (block x 0))) ∈
      lowDegree (ZMod 2) (Fin (1 * n)) d := by
    simp only [hbit]
    exact comp_mem_lowDegree (φ := fun x => block x 0) (fun i => bitVal_mem_lowDegree _) hQ
  have hcorr := abs_expect_signVal_xorMajority_mul_signVal_le (k := 1) hn hP
  have htransport : 𝔼 x : BitString (1 * n),
      (signVal (xorMajority 1 n x) : ℝ) * signVal (P (block x 0)) =
      𝔼 y, (signVal (majority n y) : ℝ) * signVal (P y) :=
    Fintype.expect_equiv (blocksEquiv.trans (Equiv.funUnique (Fin 1) _)) _ _ fun x => by
      have h : xorMajority 1 n x = majority n (block x 0) := by
        simp [xorMajority, parity, parityOn_eq_sum]
      rw [h]
      rfl
  rw [htransport, expect_signVal_mul_signVal, pow_one, Fintype.card_fin] at hcorr
  have hdist : hammingDist (majority n) P = #{x | Q x ≠ bitVal (ZMod 2) (majority n x)} :=
    congrArg card <| filter_congr fun x _ => by
      rw [← hbit x, bitVal_zmod_two_injective.ne_iff, ne_comm]
  have h := (le_abs_self _).trans hcorr
  rw [hdist, sub_le_comm, le_div_iff₀ (by positivity)] at h
  exact_mod_cast h

/-- The bound of `two_pow_le_four_mul_card_ne_majority` at odd lengths, where the correlation
bound `2 d / √n` is at most `1 / 2`. -/
private theorem two_pow_le_four_mul_card_ne_majority_of_odd {n d : ℕ} (hn : Odd n)
    (hd : 16 * d ^ 2 ≤ n) {Q : BitString n → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) d) :
    2 ^ n ≤ 4 * #{x | Q x ≠ bitVal (ZMod 2) (majority n x)} := by
  have hsqrt : 2 * (d : ℝ) / √n ≤ 1 / 2 := by
    have h4 : 4 * (d : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by
      rw [mul_pow]
      exact_mod_cast (show 4 ^ 2 * d ^ 2 ≤ n by omega))
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hn.pos))]
    linarith
  have h := one_sub_mul_two_pow_le_two_mul_card_ne_majority hn hQ
  have hhalf : (1 / 2 : ℝ) * 2 ^ n ≤ (1 - 2 * (d : ℝ) / √n) * 2 ^ n :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hreal : (2 : ℝ) ^ n ≤ 4 * #{x | Q x ≠ bitVal (ZMod 2) (majority n x)} := by linarith
  exact_mod_cast hreal

/-- The bound of `two_pow_le_four_mul_card_ne_majority` for degree `0` at an even length `r + 1`:
at the odd length `r` a constant has no correlation with majority, and fixing the last bit to
`false` leaves the majority of the other bits. -/
private theorem two_pow_le_four_mul_card_ne_majority_of_degree_zero {r : ℕ} (hr : Odd r)
    {Q : BitString (r + 1) → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) (Fin (r + 1)) 0) :
    2 ^ (r + 1) ≤ 4 * #{x | Q x ≠ bitVal (ZMod 2) (majority (r + 1) x)} := by
  have hmaj (y : BitString r) : majority (r + 1) (Fin.snoc y false) = majority r y := by
    have ht : (r + 1 + 1) / 2 = (r + 1) / 2 := by
      obtain ⟨m, rfl⟩ := hr
      omega
    rw [Bool.eq_iff_iff, majority_eq_true_iff, majority_eq_true_iff, weight_snoc, ht]
    simp
  have hQ' : (fun y : BitString r => Q (Fin.snoc y false)) ∈ lowDegree (ZMod 2) (Fin r) 0 := by
    refine comp_mem_lowDegree (φ := fun y : BitString r => (Fin.snoc y false : BitString (r + 1)))
      (fun i => ?_) hQ
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, bitVal_false] using const_mem_lowDegree 1 0
    | cast i => simpa only [Fin.snoc_castSucc] using bitVal_mem_lowDegree i
  have h := one_sub_mul_two_pow_le_two_mul_card_ne_majority hr hQ'
  rw [Nat.cast_zero, mul_zero, zero_div, sub_zero, one_mul] at h
  have hodd : 2 ^ r ≤
      2 * #{y : BitString r | Q (Fin.snoc y false) ≠ bitVal (ZMod 2) (majority r y)} := by
    exact_mod_cast h
  have hle : #{y : BitString r | Q (Fin.snoc y false) ≠ bitVal (ZMod 2) (majority r y)} ≤
      #{x | Q x ≠ bitVal (ZMod 2) (majority (r + 1) x)} :=
    card_le_card_of_injOn (fun y => Fin.snoc y false) (fun y hy => by simpa [hmaj] using hy)
      (Fin.snoc_left_injective (α := fun _ => Bool) false).injOn
  rw [pow_succ]
  omega

/-- Over `ZMod 2`, the function of one more bit which is `Q x` if that bit is `true` and
`1 + Q (¬x)` if it is `false` has degree at most `d` if `Q` does and `d ≠ 0`. -/
private theorem cond_comp_not_mem_lowDegree {r d : ℕ} (hd : d ≠ 0) {Q : BitString r → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin r) d) :
    (fun z : BitString (r + 1) =>
      bif z (Fin.last r) then Q (Fin.init z) else 1 + Q fun i => !Fin.init z i) ∈
      lowDegree (ZMod 2) (Fin (r + 1)) d := by
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd
  have hinit {e : ℕ} {f : BitString r → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) (Fin r) e) :
      (fun z : BitString (r + 1) => f (Fin.init z)) ∈ lowDegree (ZMod 2) (Fin (r + 1)) e :=
    comp_mem_lowDegree (φ := fun z : BitString (r + 1) => (Fin.init z : BitString r))
      (fun i => bitVal_mem_lowDegree i.castSucc) hf
  have hb := bitVal_mem_lowDegree (R := ZMod 2) (Fin.last r)
  have hmul := mul_mem_lowDegree hb (hinit (add_comp_not_mem_lowDegree hQ))
  rw [Nat.add_sub_cancel' hd1] at hmul
  have h := add_mem (add_mem (add_mem (one_mem_lowDegree d) (lowDegree_mono hd1 hb))
    (hinit (comp_not_mem_lowDegree hQ))) hmul
  convert h using 1
  funext z
  have key (b : Bool) (u v : ZMod 2) : (bif b then u else 1 + v) =
      1 + bitVal (ZMod 2) b + v + bitVal (ZMod 2) b * (u + v) := by
    revert b u v; decide
  exact key _ _ _

/-- The majority of `2 m + 1` bits is that of the first `2 m` if the last bit is `true`, and the
negation of that of their negations if it is `false`. -/
private theorem majority_snoc_two_mul {m : ℕ} (x : BitString (2 * m)) (b : Bool) :
    majority (2 * m + 1) (Fin.snoc x b) =
      bif b then majority (2 * m) x else !majority (2 * m) fun i => !x i := by
  have h : strictMajority (2 * m) x = !majority (2 * m) fun i => !x i := by
    simpa using strictMajority_not fun i => !x i
  rw [← h, Bool.eq_iff_iff, majority_eq_true_iff, weight_snoc]
  cases b
  · rw [Bool.cond_false, strictMajority_eq_true_iff, Bool.toNat_false]
    omega
  · rw [Bool.cond_true, majority_eq_true_iff, Bool.toNat_true]
    omega

/-- The bound of `two_pow_le_four_mul_card_ne_majority` for degree `d ≠ 0` at an even length
`2 m`, from the odd length `2 m + 1`: the extension of `Q` by one bit differs from majority on at
most twice as many inputs as `Q`. -/
private theorem two_pow_le_four_mul_card_ne_majority_of_even {m d : ℕ} (hd0 : d ≠ 0)
    (hd : 16 * d ^ 2 ≤ 2 * m) {Q : BitString (2 * m) → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin (2 * m)) d) :
    2 ^ (2 * m) ≤ 4 * #{x | Q x ≠ bitVal (ZMod 2) (majority (2 * m) x)} := by
  let Q' (z : BitString (2 * m + 1)) : ZMod 2 :=
    bif z (Fin.last (2 * m)) then Q (Fin.init z) else 1 + Q fun i => !Fin.init z i
  let E : Finset (BitString (2 * m)) := {x | Q x ≠ bitVal (ZMod 2) (majority (2 * m) x)}
  have h := two_pow_le_four_mul_card_ne_majority_of_odd (odd_two_mul_add_one m)
    (hd.trans (Nat.le_succ _)) (show Q' ∈ _ from cond_comp_not_mem_lowDegree hd0 hQ)
  have hsub : ({z | Q' z ≠ bitVal (ZMod 2) (majority (2 * m + 1) z)} : Finset _) ⊆
      E.image (fun x => (Fin.snoc x true : BitString (2 * m + 1))) ∪
        E.image fun x => (Fin.snoc (fun i => !x i) false : BitString (2 * m + 1)) := by
    intro z hz
    obtain ⟨x, b, rfl⟩ : ∃ (x : BitString (2 * m)) (b : Bool), Fin.snoc x b = z :=
      ⟨Fin.init z, z (Fin.last _), Fin.snoc_init_self z⟩
    simp only [mem_filter, mem_univ, true_and, Q', Fin.snoc_last, Fin.init_snoc,
      majority_snoc_two_mul] at hz
    cases b
    · have key (a : ZMod 2) (v : Bool) :
          1 + a ≠ bitVal (ZMod 2) (!v) → a ≠ bitVal (ZMod 2) v := by revert a v; decide
      refine mem_union_right _ (mem_image.2 ⟨fun i => !x i, ?_, by simp⟩)
      exact mem_filter.2 ⟨mem_univ _, key _ _ hz⟩
    · exact mem_union_left _ (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩)
  have hle := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  change 2 ^ (2 * m) ≤ 4 * #E
  rw [pow_succ] at h
  omega

/-- **Low degree polynomials over `F₂` do not approximate majority.** For `n ≠ 0`, a function of
degree at most `d` over `ZMod 2` with `16 d² ≤ n`, that is `d ≤ √n / 4`, differs from the
majority of `n` bits on at least a quarter of the inputs
[Chen et al., Lemma 40][ChenHiraharaOliveiraPichRajgopalSanthanam2020]. -/
theorem two_pow_le_four_mul_card_ne_majority {n d : ℕ} (hn : n ≠ 0) (hd : 16 * d ^ 2 ≤ n)
    {Q : BitString n → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) (Fin n) d) :
    2 ^ n ≤ 4 * #{x | Q x ≠ bitVal (ZMod 2) (majority n x)} := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  swap
  · exact two_pow_le_four_mul_card_ne_majority_of_odd (odd_two_mul_add_one m) hd hQ
  by_cases hd0 : d = 0
  swap
  · exact two_pow_le_four_mul_card_ne_majority_of_even hd0 hd hQ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  subst hd0
  exact two_pow_le_four_mul_card_ne_majority_of_degree_zero (r := 2 * k + 1)
    (odd_two_mul_add_one k) hQ

end Cslib.BitString
