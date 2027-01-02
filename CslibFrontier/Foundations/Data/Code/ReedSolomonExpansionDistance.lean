/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonCode
public import CslibFrontier.Foundations.Data.Code.LinearConcatenation
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.Linear

/-!
# Symbol expansion of Reed–Solomon codes at all nonzero field elements

Let the locators be all nonzero elements of a field `E` with `Q` elements, and expand every symbol
of a Reed–Solomon codeword in coordinates over `F`. This is a concatenated code whose inner code is
the whole space. Its minimum distance depends on the powers of the locators in the generator
matrix. If the code consists of the evaluations of polynomials `v` with `deg v < K`, constant words
are codewords and the distance can be as small as the length of the outer code.

If instead it consists of the evaluations of `x * v (x)`, then a nonzero symbol occurs at most `K`
times and zero at most `K - 1` times. So the symbols of a codeword, with one extra zero, take every
value at most `K` times among `Q` positions. The smallest possible weight is reached when the
vectors of smallest weight are used `K` times each, which gives the lower bound
`K * ∑ i ≤ t, i * C(m, i) * (q - 1) ^ i` whenever `K` times the volume of the ball of radius `t` is
at most `Q`.

Roth takes `F = GF(2)`, `E = GF(2 ^ m)` and the locators `1, α, α ^ 2, …` for a primitive element
`α`.

## Main results

* `Cslib.Code.card_filter_eval_eq_zero_le_pred`, `Cslib.Code.exists_card_filter_eval_eq_zero`,
  `Cslib.Code.card_filter_eval_C_eq`: multiplicities of symbols for the evaluations of `v`.
* `Cslib.Code.card_filter_mul_eval_eq_zero_le`, `Cslib.Code.card_filter_mul_eval_eq_le`,
  `Cslib.Code.exists_card_filter_mul_eval_eq`: multiplicities for the evaluations of `x * v (x)`.
* `Cslib.Code.minDist_expansion_reedSolomon_one`: the distance for constant polynomials.
* `Cslib.Code.le_minDist_expansion`: the lower bound on the minimum distance.
* `Cslib.Code.le_minDist_expansion_one`, `Cslib.Code.le_minDist_expansion_two`: the binary cases
  of dimension one and two.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 12.5, pp. 385–386][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial

section Multiplicity

variable {E ι : Type*} [Field E] [DecidableEq E] [Fintype ι] {x : ι → E} {K : ℕ} {v : E[X]}

/-- [Roth2006], Problem 12.5(1), p. 385: a nonzero polynomial of degree less than `K` vanishes at
no more than `K - 1` locators. -/
theorem card_filter_eval_eq_zero_le_pred (hx : Function.Injective x) (hv : v ≠ 0)
    (hK : v.degree < K) : #{i | v.eval (x i) = 0} ≤ K - 1 :=
  (card_filter_eval_eq_zero_le hx hv).trans
    (Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt hv).mpr hK))

omit [DecidableEq E] [Fintype ι] in
private theorem eval_prod_X_sub_C_eq_zero_iff (hx : Function.Injective x) (T : Finset ι) (i : ι) :
    (∏ j ∈ T, (X - C (x j))).eval (x i) = 0 ↔ i ∈ T := by
  rw [eval_prod, prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
    exact hx h ▸ hj
  · exact fun h => ⟨i, h, by simp⟩

omit [DecidableEq E] [Fintype ι] in
private theorem natDegree_prod_X_sub_C (T : Finset ι) :
    (∏ j ∈ T, (X - C (x j))).natDegree = #T := by
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
  simp

/-- [Roth2006], Problem 12.5(1), p. 385: the bound `K - 1` on the number of zeros is attained. -/
theorem exists_card_filter_eval_eq_zero (hx : Function.Injective x) (hK : 1 ≤ K)
    (hKn : K ≤ Fintype.card ι) :
    ∃ v : E[X], v ≠ 0 ∧ v.degree < K ∧ #{i | v.eval (x i) = 0} = K - 1 := by
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := K - 1)
    (by rw [card_univ]; omega)
  have hm : (∏ j ∈ T, (X - C (x j))).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  refine ⟨_, hm.ne_zero, (natDegree_lt_iff_degree_lt hm.ne_zero).mp ?_, ?_⟩
  · rw [natDegree_prod_X_sub_C, hT]
    omega
  · rw [← hT]
    congr 1
    ext i
    simp [eval_prod_X_sub_C_eq_zero_iff hx]

/-- [Roth2006], Problem 12.5(2), p. 385: for evaluations of `v` with `deg v < K` and `K ≥ 1`, no
bound on the number of occurrences of a nonzero symbol `β` is better than the length, because the
constant polynomial `β` takes the value `β` everywhere. -/
theorem card_filter_eval_C_eq (x : ι → E) (β : E) :
    #{i | (C β : E[X]).eval (x i) = β} = Fintype.card ι := by
  simp

/-- [Roth2006], Problem 12.5(3), p. 385: if the locators are nonzero and `v ≠ 0` has degree less
than `K`, then `x * v (x)` vanishes at no more than `K - 1` locators. -/
theorem card_filter_mul_eval_eq_zero_le (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hv : v ≠ 0) (hK : v.degree < K) : #{i | x i * v.eval (x i) = 0} ≤ K - 1 := by
  simpa only [mul_eq_zero, hx0, false_or] using card_filter_eval_eq_zero_le_pred hx hv hK

/-- [Roth2006], Problem 12.5(3), p. 385: `x * v (x)` with `deg v < K` takes a nonzero value `β` at
no more than `K` locators. -/
theorem card_filter_mul_eval_eq_le (hx : Function.Injective x) {β : E} (hβ : β ≠ 0)
    (hK : v.degree < K) : #{i | x i * v.eval (x i) = β} ≤ K := by
  have hp : X * v - C β ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    simp [hβ] at h0
  have h := card_filter_eval_eq_zero_le hx hp
  simp only [eval_sub, eval_mul, eval_X, eval_C, sub_eq_zero] at h
  refine h.trans (natDegree_sub_C.le.trans ?_)
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [natDegree_X_mul hv]
    exact (natDegree_lt_iff_degree_lt hv).mpr hK

/-- [Roth2006], Problem 12.5(3), p. 385: both bounds for `x * v (x)` are attained, the one for the
symbol zero by a polynomial with `K - 1` of the locators as roots, and the one for nonzero symbols
by subtracting its constant term from a polynomial with `K` of the locators as roots. -/
theorem exists_card_filter_mul_eval_eq (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hK : 1 ≤ K) (hKn : K ≤ Fintype.card ι) :
    (∃ v : E[X], v ≠ 0 ∧ v.degree < K ∧ #{i | x i * v.eval (x i) = 0} = K - 1) ∧
      ∃ v : E[X], ∃ β, β ≠ 0 ∧ v ≠ 0 ∧ v.degree < K ∧ #{i | x i * v.eval (x i) = β} = K := by
  constructor
  · obtain ⟨v, hv, hd, hc⟩ := exists_card_filter_eval_eq_zero hx hK hKn
    exact ⟨v, hv, hd, by simpa only [mul_eq_zero, hx0, false_or] using hc⟩
  · obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := K)
      (by rwa [card_univ])
    let p : E[X] := ∏ j ∈ T, (X - C (x j))
    have hm : p.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have hpK : p.natDegree = K := (natDegree_prod_X_sub_C T).trans hT
    have hp0 : p.eval 0 ≠ 0 := by
      rw [eval_prod, prod_ne_zero_iff]
      intro j _
      simpa using hx0 j
    have hdiv : X * p.divX + C (p.coeff 0) = p := X_mul_divX_add p
    have hdeg : p.divX.natDegree = K - 1 := by rw [natDegree_divX_eq_natDegree_tsub_one, hpK]
    have hv0 : p.divX ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_add] at hdiv
      have := congrArg natDegree hdiv
      rw [natDegree_C, hpK] at this
      omega
    refine ⟨p.divX, -p.eval 0, neg_ne_zero.mpr hp0, hv0,
      (natDegree_lt_iff_degree_lt hv0).mp (by omega), ?_⟩
    rw [← hT]
    congr 1
    ext i
    rw [mem_filter, ← eval_prod_X_sub_C_eq_zero_iff hx T i]
    change _ ↔ p.eval (x i) = 0
    conv_rhs => rw [← hdiv]
    rw [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero, eq_neg_iff_add_eq_zero]
    simp

end Multiplicity

section Weight

/-- The weights of vectors of weight at most `t`, added up. -/
private theorem sum_hammingNorm_ball {F : Type*} [Zero F] [Fintype F] [DecidableEq F] (m t : ℕ) :
    ∑ y : Fin m → F with hammingNorm y ≤ t, hammingNorm y =
      ∑ i ∈ range (t + 1), i * (m.choose i * (Fintype.card F - 1) ^ i) := by
  rw [← sum_fiberwise_of_maps_to (g := hammingNorm) (t := range (t + 1)) fun y hy =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hy).2)]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h := card_filter_hammingDist_eq_choose_mul_pow (β := fun _ : Fin m => F) (fun _ => rfl) 0 i
  simp only [hammingDist_zero_left, Fintype.card_fin] at h
  rw [filter_filter, sum_congr (filter_congr fun y _ => show
      (hammingNorm y ≤ t ∧ hammingNorm y = i) ↔ hammingNorm y = i from
        ⟨And.right, fun h => ⟨h ▸ hi', h⟩⟩) fun y hy => (rfl : hammingNorm y = hammingNorm y),
    sum_congr rfl fun y hy => (mem_filter.mp hy).2, sum_const, h, smul_eq_mul, mul_comm]

/-- A family of at least `K * |{y | w y ≤ t}|` elements in which no value is used more than `K`
times has total weight at least that of the values of weight at most `t`, each used `K` times. -/
private theorem mul_sum_le_sum_of_card_fiber_le {ι Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] (w : Y → ℕ) (f : ι → Y) {K t : ℕ} (hf : ∀ y, #{i | f i = y} ≤ K)
    (hcard : K * #{y | w y ≤ t} ≤ Fintype.card ι) :
    K * ∑ y with w y ≤ t, w y ≤ ∑ i, w (f i) := by
  have hsum : ∑ i, w (f i) = ∑ y, #{i | f i = y} * w y := by
    rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], sum_const, smul_eq_mul]
  have hcount : Fintype.card ι = ∑ y, #{i | f i = y} := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  -- Move every use of a value to weight `t`.
  have hterm (y : Y) : (if w y ≤ t then (K : ℤ) * w y - K * t else 0) + #{i | f i = y} * t ≤
      #{i | f i = y} * w y := by
    have h1 : (#{i | f i = y} : ℤ) ≤ K := by exact_mod_cast hf y
    have h0 : (0 : ℤ) ≤ #{i | f i = y} := Nat.cast_nonneg _
    split_ifs with h
    · have h' : (w y : ℤ) ≤ t := by exact_mod_cast h
      nlinarith
    · have h' : (t : ℤ) ≤ w y := by exact_mod_cast (not_le.mp h).le
      nlinarith
  have h := sum_le_sum fun y (_ : y ∈ univ) => hterm y
  rw [sum_add_distrib, ← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← sum_mul] at h
  have hcard' : (K : ℤ) * #{y | w y ≤ t} ≤ ∑ y, (#{i | f i = y} : ℤ) := by
    exact_mod_cast hcount ▸ hcard
  have ht := mul_le_mul_of_nonneg_right hcard' (Nat.cast_nonneg (α := ℤ) t)
  have hz : (K : ℤ) * ∑ y with w y ≤ t, (w y : ℤ) ≤ ∑ y, (#{i | f i = y} : ℤ) * w y := by
    linarith
  rw [hsum]
  exact_mod_cast hz

end Weight

section Distance

variable {F E ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E]
  [DecidableEq E] [Algebra F E] [Fintype ι] {x : ι → E} {m K t : ℕ}

omit [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E] in
/-- [Roth2006], Problem 12.5(4), p. 386: the expanded code has dimension `m * K`. The multipliers
`x i ^ a` cover the generator matrix that starts at the power `a`. -/
theorem finrank_expansion_reedSolomon (enc : E ≃ₗ[F] (Fin m → F)) (hx : Function.Injective x)
    (hx0 : ∀ i, x i ≠ 0) (hK : K ≤ Fintype.card ι) (a : ℕ) :
    Module.finrank F (linearConcatCode (fun _ : ι => enc.toLinearMap)
      (generalizedReedSolomon x (fun i => x i ^ a) K)) = m * K := by
  have hE : Module.finrank F E = m := by rw [enc.finrank_eq, Module.finrank_fin_fun]
  have hinj : Function.Injective
      (LinearMap.pi fun i => x i ^ a • LinearMap.proj (R := E) (φ := fun _ : ι => E) i) := by
    intro c c' h
    funext i
    exact mul_left_cancel₀ (pow_ne_zero a (hx0 i)) (congrFun h i)
  rw [finrank_linearConcatCode (fun _ => enc.injective), hE, generalizedReedSolomon,
    ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, finrank_reedSolomon hx hK]

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- [Roth2006], Problem 12.5(5), p. 386: for constant polynomials the minimum distance of the
expanded code is the length of the outer code, attained by repeating a vector of weight one. -/
theorem minDist_expansion_reedSolomon_one [Nonempty ι] (enc : E ≃ₗ[F] (Fin m → F)) :
    minDist (linearConcatCode (fun _ : ι => enc.toLinearMap) (reedSolomon x 1) :
      Set (ι × Fin m → F)) = Fintype.card ι := by
  have hconst {c : ι → E} (hc : c ∈ reedSolomon x 1) : ∃ β, c = fun _ => β := by
    obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hc
    have hp' := eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.mp (by exact_mod_cast hp))
    exact ⟨p.coeff 0, funext fun i => by rw [hp', eval_C, coeff_C_zero]⟩
  have hwt (β : E) : hammingNorm (linearConcat (fun _ : ι => enc.toLinearMap) fun _ => β) =
      Fintype.card ι * hammingNorm (enc β) := by
    simp only [hammingNorm, card_filter, Fintype.sum_prod_type]
    rw [← card_univ, ← smul_eq_mul, ← sum_const]
    rfl
  refine le_antisymm ?_ ((le_minDist_iff_hammingNorm _).mpr ?_)
  · have hm : 0 < m := by
      have h := enc.finrank_eq
      rw [Module.finrank_fin_fun] at h
      refine Nat.pos_of_ne_zero fun h0 => ?_
      subst h0
      exact one_ne_zero (enc.injective (Subsingleton.elim (enc (1 : E)) (enc 0)))
    have hβ : hammingNorm (enc (enc.symm (Pi.single ⟨0, hm⟩ 1))) = 1 := by
      rw [enc.apply_symm_apply, hammingNorm, card_eq_one]
      refine ⟨⟨0, hm⟩, ext fun i => ?_⟩
      simp [Pi.single_apply]
    set β := enc.symm (Pi.single ⟨0, hm⟩ 1)
    have hmem : (fun _ : ι => β) ∈ reedSolomon x 1 := by
      refine mem_reedSolomon.mpr ⟨C β, ?_, funext fun _ => eval_C⟩
      exact degree_C_le.trans_lt (by exact_mod_cast Nat.one_pos)
    have h := (le_minDist_iff_hammingNorm (linearConcatCode (fun _ : ι => enc.toLinearMap)
      (reedSolomon x 1))).mp le_rfl
      (linearConcat (fun _ : ι => enc.toLinearMap) fun _ => β) ⟨_, hmem, rfl⟩ (by
        rw [← hammingNorm_ne_zero_iff, hwt, hβ]
        exact (Nat.mul_pos Fintype.card_pos one_pos).ne')
    rwa [hwt, hβ, mul_one] at h
  · rintro _ ⟨c, hc, rfl⟩ hc0
    obtain ⟨β, rfl⟩ := hconst hc
    rw [hwt]
    have hβ : enc β ≠ 0 := by
      intro h
      refine hc0 (funext fun i => ?_)
      change enc β i.2 = 0
      rw [h]
      rfl
    exact_mod_cast Nat.le_mul_of_pos_right _ (hammingNorm_pos_iff.mpr hβ)

omit [DecidableEq E] in
/-- [Roth2006], Problem 12.5(6), p. 386. Let the locators be all nonzero elements of a field with
`q ^ m` elements and let the outer code consist of the evaluations of `x * v (x)` with `deg v < K`.
If `K * V ≤ q ^ m`, where `V` is the volume of the ball of radius `t` in `F ^ m`, then the expanded
code has minimum distance at least `K * ∑ i ≤ t, i * C(m, i) * (q - 1) ^ i`. Roth takes `q = 2`. -/
theorem le_minDist_expansion (enc : E ≃ₗ[F] (Fin m → F)) (hx : Function.Injective x)
    (hx0 : ∀ i, x i ≠ 0) (hcard : Fintype.card ι + 1 = Fintype.card E)
    (hK : K * ∑ i ∈ range (t + 1), m.choose i * (Fintype.card F - 1) ^ i ≤ Fintype.card E) :
    ((K * ∑ i ∈ range (t + 1), i * (m.choose i * (Fintype.card F - 1) ^ i) : ℕ) : ℕ∞) ≤
      minDist (linearConcatCode (fun _ : ι => enc.toLinearMap) (generalizedReedSolomon x x K) :
        Set (ι × Fin m → F)) := by
  classical
  rw [le_minDist_iff_hammingNorm]
  rintro _ ⟨c, hc, rfl⟩ hc0
  obtain ⟨y, hy, rfl⟩ := mem_generalizedReedSolomon.mp hc
  obtain ⟨v, hv, rfl⟩ := mem_reedSolomon.mp hy
  have hv0 : v ≠ 0 := by
    rintro rfl
    refine hc0 ?_
    rw [show (fun i => x i * eval (x i) (0 : E[X])) = 0 from funext fun i => by simp, map_zero]
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 fun h =>
    hv0 (degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 (by simpa [h] using hv)))
  -- Add one zero symbol, so that there are as many symbols as field elements.
  let f : Option ι → Fin m → F := fun i => i.elim 0 fun i => enc (x i * v.eval (x i))
  have hf (z : Fin m → F) : #{i | f i = z} ≤ K := by
    rw [card_filter, Fintype.sum_option]
    have hsum : (∑ i, if f (some i) = z then 1 else 0) =
        #{i | x i * v.eval (x i) = enc.symm z} := by
      rw [card_filter]
      refine sum_congr rfl fun i _ => ?_
      simp only [f, Option.elim_some, ← LinearEquiv.eq_symm_apply]
    rw [hsum]
    by_cases hz : z = 0
    · subst hz
      have h := card_filter_mul_eval_eq_zero_le hx hx0 hv0 hv
      rw [map_zero]
      simp only [f, Option.elim_none, ite_true]
      omega
    · have h := card_filter_mul_eval_eq_le hx (enc.symm.map_ne_zero_iff.mpr hz) hv
      simp only [f, Option.elim_none, Ne.symm hz, ite_false]
      omega
  have hball := card_filter_hammingDist_le_eq_sum_choose_mul_pow (β := fun _ : Fin m => F)
    (fun _ => rfl) 0 t
  simp only [hammingDist_zero_left, Fintype.card_fin] at hball
  have h := mul_sum_le_sum_of_card_fiber_le hammingNorm f hf (t := t)
    (by rwa [hball, Fintype.card_option, hcard])
  rw [sum_hammingNorm_ball, Fintype.sum_option] at h
  have hw : hammingNorm (linearConcat (fun _ : ι => enc.toLinearMap)
      fun i => x i * v.eval (x i)) = ∑ i, hammingNorm (f (some i)) := by
    simp only [hammingNorm, card_filter, Fintype.sum_prod_type]
    rfl
  rw [show hammingNorm (f none) = 0 from hammingNorm_zero, zero_add, ← hw] at h
  exact_mod_cast h

/-- The identity `∑ i ≤ t, i * C(m, i) = m * ∑ i < t, C(m - 1, i)` in [Roth2006], Problem 12.5(6),
p. 386. -/
theorem sum_mul_choose_eq (m t : ℕ) :
    ∑ i ∈ range (t + 1), i * m.choose i = m * ∑ i ∈ range t, (m - 1).choose i := by
  rw [sum_range_succ', zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases m with _ | m
  · simp
  · rw [mul_comm, Nat.add_sub_cancel, Nat.add_one_mul_choose_eq]

variable (hq : Fintype.card F = 2)
include hq

omit [DecidableEq F] [DecidableEq E] in
private theorem card_eq_two_pow (enc : E ≃ₗ[F] (Fin m → F)) : Fintype.card E = 2 ^ m := by
  rw [Fintype.card_congr enc.toEquiv, Fintype.card_fun, Fintype.card_fin, hq]

omit [DecidableEq E] in
/-- [Roth2006], Problem 12.5(7), p. 386: over the binary field with `K = 1`, the code of the words
`x ↦ β * x` has minimum distance at least `m * 2 ^ (m - 1)` after expansion. -/
theorem le_minDist_expansion_one (enc : E ≃ₗ[F] (Fin m → F)) (hx : Function.Injective x)
    (hx0 : ∀ i, x i ≠ 0) (hcard : Fintype.card ι + 1 = Fintype.card E) :
    ((m * 2 ^ (m - 1) : ℕ) : ℕ∞) ≤
      minDist (linearConcatCode (fun _ : ι => enc.toLinearMap) (generalizedReedSolomon x x 1) :
        Set (ι × Fin m → F)) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => by
    have h1 := Fintype.one_lt_card (α := E)
    rw [card_eq_two_pow hq enc, h, pow_zero] at h1
    exact h1.false
  have h := le_minDist_expansion (t := m) (K := 1) enc hx hx0 hcard (by
    simp only [hq, Nat.add_one_sub_one, one_pow, mul_one, one_mul, Nat.sum_range_choose]
    exact (card_eq_two_pow hq enc).ge)
  simp only [hq, Nat.add_one_sub_one, one_pow, mul_one, one_mul] at h
  have hrow := Nat.sum_range_choose (m - 1)
  rw [Nat.sub_add_cancel hm] at hrow
  rwa [sum_mul_choose_eq, hrow] at h

omit [DecidableEq E] in
/-- [Roth2006], Problem 12.5(8), p. 386: over the binary field with `K = 2` and odd `m`, the
expanded code has minimum distance at least `m * (2 ^ (m - 1) - C(m - 1, (m - 1) / 2))`. -/
theorem le_minDist_expansion_two (enc : E ≃ₗ[F] (Fin m → F)) (hx : Function.Injective x)
    (hx0 : ∀ i, x i ≠ 0) (hcard : Fintype.card ι + 1 = Fintype.card E) (hm : Odd m) :
    ((m * (2 ^ (m - 1) - (m - 1).choose ((m - 1) / 2)) : ℕ) : ℕ∞) ≤
      minDist (linearConcatCode (fun _ : ι => enc.toLinearMap) (generalizedReedSolomon x x 2) :
        Set (ι × Fin m → F)) := by
  obtain ⟨s, rfl⟩ := hm
  have h := le_minDist_expansion (t := s) (K := 2) enc hx hx0 hcard (by
    simp only [hq, Nat.add_one_sub_one, one_pow, mul_one, Nat.sum_range_choose_halfway]
    rw [card_eq_two_pow hq enc, pow_succ, pow_mul, mul_comm]
    norm_num)
  simp only [hq, Nat.add_one_sub_one, one_pow, mul_one] at h
  refine le_of_eq_of_le ?_ h
  rw [sum_mul_choose_eq, Nat.add_sub_cancel, Nat.mul_div_cancel_left s two_pos]
  have hrow := Nat.sum_range_choose (2 * s)
  have hsym : ∑ i ∈ range s, (2 * s).choose (s + 1 + i) = ∑ i ∈ range s, (2 * s).choose i := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [← Nat.choose_symm (by omega)]
    congr 1
    omega
  rw [show 2 * s + 1 = s + 1 + s by omega, sum_range_add, hsym, sum_range_succ] at hrow
  have h2 : 2 ^ (2 * s) - (2 * s).choose s = 2 * ∑ i ∈ range s, (2 * s).choose i := by omega
  rw [h2]
  congr 1
  ring

end Distance

end Cslib.Code
