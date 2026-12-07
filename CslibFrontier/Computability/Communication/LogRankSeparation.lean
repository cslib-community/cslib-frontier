/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.QueryComplexity.DegreeSeparation
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul

import CslibFrontier.Computability.Communication.Discrepancy
import CslibFrontier.Computability.Communication.Lifting.BitStringLifting
import CslibFrontier.Computability.Communication.Lifting.Complexity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superlinear `log₃ 6` communication complexity vs. log-rank separation

This module proves the **Nisan–Wigderson (1995)** / **Kushilevitz (1994)** superlinear separation
between deterministic communication complexity and the logarithm of the real communication-matrix
rank ([NisanWigderson1995], Section 2, Theorem 1 and p. 560, footnote 1). Whereas Nisan and
Wigderson lifted `kushilevitzIter` via two-bit `AND`/`DISJ` gadgets, this module lifts
`QueryComplexity.kushilevitzIter`
(`CslibFrontier/Computability/QueryComplexity/DegreeSeparation.lean`) with the inner-product
gadget `x ⬝ᵥ y` via deterministic discrepancy lifting
(`CslibFrontier/Computability/Communication/Lifting/Complexity.lean`):

1. **General lifted-polynomial rank upper bound (`rank_communicationMatrix_lift_le`):**
   Over any field `R`, if `f : (ι → Bool) → Bool` lies in `BitString.lowDegree R ι D` and a gadget
   `g : X → Y → Bool` has `(communicationMatrix R g).rank ≤ r` (`1 ≤ r`), then the composed
   function `F(x, y) = f(g(x₁, y₁), …, g(xₙ, yₙ))` satisfies
   `rank (communicationMatrix R F) ≤ ((|ι| + 1) * r) ^ D`.
   For the `b`-bit inner-product gadget (`rank_communicationMatrix_lift_dotProduct_le`), this gives
   `rank (communicationMatrix R F) ≤ ((n + 1) * 2 ^ b) ^ D`.
2. **Inner-product deterministic lifting (`complexity_mul_bits_le_ecomplexityFun_dotProduct`):**
   Combining `discrepancy_dotProduct_sq_mul_two_pow_le` (`disc(IP_b) ≤ 2 ^ (-b / 2)`) with
   `Lifting.complexity_mul_bits_le_ecomplexityFun` yields
   `DecisionTree.complexity f * b ≤ 768 * D(f ∘ IP_b^n)` whenever
   `2048 * log n ≤ b * log 2`.
3. **Lifted Kushilevitz family (`liftedKushilevitz t`):**
   Setting `n = 6 ^ t`, `D = 3 ^ t`, and `b = 6144 * t` gives
   `D(liftedKushilevitz t) ≥ 8 * t * 6 ^ t` (`ecomplexityFun_liftedKushilevitz_ge`) while
   `rank (communicationMatrix ℝ (liftedKushilevitz t)) ≤ 2 ^ (6148 * t * 3 ^ t)`
   (`rank_liftedKushilevitz_le`), hence `log₂ rank ≤ 6148 * t * 3 ^ t`.
4. **Superlinear `log₃ 6 ≈ 1.6309` log-rank separations:**
   * `exists_logRank_separation_rpow`: for every real `α < Real.logb 3 6` and every constant
     `C : ℝ`, there is a finite Boolean function `F` whose communication complexity exceeds
     `C * (log₂ rank M_F + 1) ^ α`.
   * `exists_logRank_separation_eight_fifths`: concrete pure-`ℕ` exponent `8 / 5 = 1.6`
     (`C * (Nat.log 2 (rank M_F) + 1) ^ 8 < p.depth ^ 5`).
   * `not_linear_logRank_bound`: direct refutation of the linear `O(log rank)` strengthening
     (exponent `1`, arbitrary constant `c : ℕ`) of `LogRankConjecture`
     (`CslibFrontier/Computability/Communication/Rank.lean`).

## Main definitions

* `Cslib.Communication.liftedKushilevitz`: the `t`-fold iterated Kushilevitz function lifted with
  the `(6144 * t)`-bit inner-product gadget.

## Main results

* `Cslib.Communication.rank_communicationMatrix_lift_le`: general rank bound for lifted low-degree
  Boolean functions over any field `R`.
* `Cslib.Communication.rank_communicationMatrix_lift_dotProduct_le`: specialization to the
  inner-product gadget.
* `Cslib.Communication.complexity_mul_bits_le_ecomplexityFun_dotProduct`: deterministic
  communication lifting with the inner-product gadget.
* `Cslib.Communication.ecomplexityFun_liftedKushilevitz_ge`,
  `Cslib.Communication.rank_liftedKushilevitz_le`: simultaneous `Ω(t · 6 ^ t)` communication
  complexity lower bound and `2 ^ O(t · 3 ^ t)` rank upper bound.
* `Cslib.Communication.exists_logRank_separation_rpow`: superlinear `α < log₃ 6` log-rank
  separation.
* `Cslib.Communication.exists_logRank_separation_eight_fifths`,
  `Cslib.Communication.not_linear_logRank_bound`: explicit `8 / 5` power separation and linear
  `O(log rank)` refutation.

## References

* [N. Nisan and A. Wigderson, *On Rank vs. Communication Complexity*][NisanWigderson1995]
  (Section 2, Theorem 1 and p. 560, footnote 1)
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
  (Section 2.5 and Chapter 2 Bibliographic Notes)
-/

public section

namespace Cslib.Communication

open Finset BitString QueryComplexity

/-! ### Part 1: Rank upper bound for lifted low-degree Boolean functions -/

section LiftedRank

variable {R : Type*} [Field R]

private theorem rank_monomial_lift_le {ι X Y : Type*} [Finite ι] [Finite Y]
    (g : X → Y → Bool) (S : Finset ι) :
    (Matrix.of fun (x : ι → X) (y : ι → Y) =>
      BitString.monomial R S (fun i => g (x i) (y i))).rank ≤
      (communicationMatrix R g).rank ^ #S := by
  classical
  set r := (communicationMatrix R g).rank
  obtain ⟨U, V, hUV⟩ := Matrix.exists_eq_mul_rank (communicationMatrix R g)
  let A : Matrix (ι → X) (S → Fin r) R :=
    Matrix.of fun x φ => ∏ i : S, U (x i.val) (φ i)
  let B : Matrix (S → Fin r) (ι → Y) R :=
    Matrix.of fun φ y => ∏ i : S, V (φ i) (y i.val)
  have hAB : (Matrix.of fun (x : ι → X) (y : ι → Y) =>
      BitString.monomial R S (fun i => g (x i) (y i))) = A * B := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply, A, B]
    have hprod :
        ∑ φ : S → Fin r, (∏ i : S, U (x i.val) (φ i)) * (∏ i : S, V (φ i) (y i.val)) =
          ∏ i : S, ∑ j : Fin r, U (x i.val) j * V j (y i.val) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [← Finset.prod_mul_distrib]
    rw [hprod]
    have hterm : ∀ i : S, ∑ j : Fin r, U (x i.val) j * V j (y i.val) =
        BitString.bitVal R (g (x i.val) (y i.val)) := fun i => by
      have h := congrFun (congrFun hUV (x i.val)) (y i.val)
      simpa [Matrix.mul_apply, communicationMatrix_apply, BitString.bitVal] using h.symm
    simp_rw [hterm]
    rw [BitString.monomial, Finset.prod_coe_sort S fun i => BitString.bitVal R (g (x i) (y i))]
  rw [hAB]
  calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (S → Fin r) := Matrix.rank_le_card_width A
    _ = r ^ #S := by simp

/-- **General lifted-polynomial rank bound** ([NisanWigderson1995], Section 2):
over any field `R`, if `f : (ι → Bool) → Bool` has multilinear degree at most `D`
(`BitString.lowDegree R ι D`) and a gadget `g : X → Y → Bool` has communication-matrix rank at
most `r` (with `1 ≤ r`), then the composed function `F(x, y) = f(g(x₁, y₁), …, g(xₙ, yₙ))` has
communication-matrix rank at most `((|ι| + 1) * r) ^ D`. -/
theorem rank_communicationMatrix_lift_le {ι X Y : Type*} [Fintype ι] [Finite Y]
    (g : X → Y → Bool) {f : (ι → Bool) → Bool} {D r : ℕ}
    (hf : (fun z => BitString.bitVal R (f z)) ∈ BitString.lowDegree R ι D)
    (hr1 : 1 ≤ r) (hr : (communicationMatrix R g).rank ≤ r) :
    (communicationMatrix R fun (x : ι → X) (y : ι → Y) => f (fun i => g (x i) (y i))).rank ≤
      ((Fintype.card ι + 1) * r) ^ D := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  let s : Finset (Finset ι) := univ.filter fun S : Finset ι => #S ≤ D
  have hf_span : (fun z => BitString.bitVal R (f z)) ∈
      Submodule.span R (Set.range fun S : s => BitString.monomial R S.val) := by
    have hset : BitString.monomial R '' {S : Finset ι | #S ≤ D} =
        Set.range fun S : s => BitString.monomial R S.val := by
      ext h
      simp [s]
    rwa [BitString.lowDegree, hset] at hf
  rw [Submodule.mem_span_range_iff_exists_fun] at hf_span
  obtain ⟨c, hc⟩ := hf_span
  have hmat :
      (communicationMatrix R fun (x : ι → X) (y : ι → Y) => f (fun i => g (x i) (y i))) =
        ∑ S : s, c S • Matrix.of fun (x : ι → X) (y : ι → Y) =>
          BitString.monomial R S.val (fun i => g (x i) (y i)) := by
    ext x y
    have hval := congrFun hc (fun i => g (x i) (y i))
    simp only [communicationMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    simpa [BitString.bitVal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hval.symm
  rw [hmat]
  calc (∑ S : s, c S • Matrix.of fun (x : ι → X) (y : ι → Y) =>
          BitString.monomial R S.val (fun i => g (x i) (y i))).rank
      ≤ ∑ S : s, (c S • Matrix.of fun (x : ι → X) (y : ι → Y) =>
          BitString.monomial R S.val (fun i => g (x i) (y i))).rank :=
        Matrix.rank_finset_sum_le univ _
    _ ≤ ∑ S : s, (Matrix.of fun (x : ι → X) (y : ι → Y) =>
          BitString.monomial R S.val (fun i => g (x i) (y i))).rank :=
        Finset.sum_le_sum fun S _ => Matrix.rank_smul_le _ _
    _ ≤ ∑ S : s, (communicationMatrix R g).rank ^ #S.val :=
        Finset.sum_le_sum fun S _ => rank_monomial_lift_le (R := R) g S.val
    _ ≤ ∑ _S : s, r ^ D := by
        refine Finset.sum_le_sum fun S _ => ?_
        have hSD : #S.val ≤ D := (mem_filter.1 S.property).2
        calc (communicationMatrix R g).rank ^ #S.val
            ≤ r ^ #S.val := Nat.pow_le_pow_left hr _
          _ ≤ r ^ D := Nat.pow_le_pow_right hr1 hSD
    _ = #s * r ^ D := by simp
    _ ≤ (Fintype.card ι + 1) ^ D * r ^ D :=
        Nat.mul_le_mul_right _ (BitString.card_filter_card_le_le_pow (ι := ι) D)
    _ = ((Fintype.card ι + 1) * r) ^ D := by rw [mul_pow]

/-- Specialization of `rank_communicationMatrix_lift_le` to the `b`-bit inner-product gadget
`fun x y : BitString b => x ⬝ᵥ y` over any field `R`. -/
theorem rank_communicationMatrix_lift_dotProduct_le {n b D : ℕ} {f : BitString n → Bool}
    (hf : (fun z => BitString.bitVal R (f z)) ∈ BitString.lowDegree R (Fin n) D) :
    (communicationMatrix R fun (x y : Fin n → BitString b) => f (fun i => x i ⬝ᵥ y i)).rank ≤
      ((n + 1) * 2 ^ b) ^ D := by
  have hrank : (communicationMatrix R fun x y : BitString b => x ⬝ᵥ y).rank ≤ 2 ^ b :=
    (Matrix.rank_le_card_width _).trans_eq (by simp)
  simpa [Fintype.card_fin] using
    rank_communicationMatrix_lift_le (R := R) (g := fun x y : BitString b => x ⬝ᵥ y)
      hf (Nat.one_le_two_pow) hrank

end LiftedRank

/-! ### Part 2: Deterministic communication lifting with the inner-product gadget -/

/-- **Deterministic lifting with the inner-product gadget**: for any `f : BitString n → O` with
`2 ≤ n` and `2048 * log n ≤ b * log 2`,
`DecisionTree.complexity f * b ≤ 768 * D(f ∘ IP_b^n)`. -/
theorem complexity_mul_bits_le_ecomplexityFun_dotProduct {n b : ℕ} {O : Type*}
    (hn : 2 ≤ n) (hb : (2048 : ℕ) * Real.log n ≤ (b : ℝ) * Real.log 2)
    (f : BitString n → O) :
    ((DecisionTree.complexity f * b : ℕ) : ℕ∞) ≤
      (768 : ℕ∞) *
        Protocol.ecomplexityFun (fun x y : Fin n → BitString b => f (fun i => x i ⬝ᵥ y i)) := by
  have hdisc : discrepancy (Probability.PMF.uniformOfFintype (BitString b × BitString b))
      (fun x y => x ⬝ᵥ y) ≤ (2 : ℝ) ^ (-((1 / 2 : ℝ) * b)) := by
    have hmul := discrepancy_dotProduct_sq_mul_two_pow_le b
    have hrhs : ((2 : ℝ) ^ (-((1 / 2 : ℝ) * b))) ^ 2 * (2 : ℝ) ^ b = 1 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_natCast (2 : ℝ) b,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      have hexp : -((1 / 2 : ℝ) * (b : ℝ)) * (2 : ℕ) + (b : ℝ) = 0 := by push_cast; ring
      rw [hexp, Real.rpow_zero]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hrpos : (0 : ℝ) < (2 : ℝ) ^ (-((1 / 2 : ℝ) * b)) := by positivity
    have hsq : discrepancy (Probability.PMF.uniformOfFintype (BitString b × BitString b))
        (fun x y => x ⬝ᵥ y) ^ 2 ≤ ((2 : ℝ) ^ (-((1 / 2 : ℝ) * b))) ^ 2 := by
      nlinarith
    by_contra hlt
    push Not at hlt
    nlinarith
  simpa using Lifting.complexity_mul_bits_le_ecomplexityFun (k := 1) (η := 1 / 2)
    le_rfl (by norm_num) hn (by simpa using hb)
    (fun x y : BitString b => x ⬝ᵥ y) hdisc f

/-! ### Part 3: The lifted Kushilevitz–Nisan–Wigderson family -/

/-- The `t`-fold iterated Kushilevitz hemi-icosahedron function lifted with the `(6144 * t)`-bit
inner-product gadget [NisanWigderson1995]. -/
@[expose] def liftedKushilevitz (t : ℕ) :
    (Fin (6 ^ t) → BitString (6144 * t)) → (Fin (6 ^ t) → BitString (6144 * t)) → Bool :=
  fun x y => kushilevitzIter t (fun i => x i ⬝ᵥ y i)

/-- **Deterministic communication lower bound** for `liftedKushilevitz t`:
for all `1 ≤ t`, `8 * t * 6 ^ t ≤ D(liftedKushilevitz t)`. -/
theorem ecomplexityFun_liftedKushilevitz_ge {t : ℕ} (ht : 1 ≤ t) :
    ((8 * t * 6 ^ t : ℕ) : ℕ∞) ≤ Protocol.ecomplexityFun (liftedKushilevitz t) := by
  have hn : 2 ≤ 6 ^ t := by
    calc 2 ≤ 6 := by decide
      _ = 6 ^ 1 := (pow_one 6).symm
      _ ≤ 6 ^ t := Nat.pow_le_pow_right (by decide) ht
  have hb : (2048 : ℕ) * Real.log (6 ^ t : ℕ) ≤ ((6144 * t : ℕ) : ℝ) * Real.log 2 := by
    have hlog6 : Real.log (6 : ℝ) ≤ 3 * Real.log 2 := by
      have h6le : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
      calc Real.log (6 : ℝ) ≤ Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
            Real.log_le_log (by norm_num) h6le
        _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog : Real.log ((6 ^ t : ℕ) : ℝ) = (t : ℝ) * Real.log 6 := by
      push_cast; rw [Real.log_pow]
    rw [hlog]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
  have hlift := complexity_mul_bits_le_ecomplexityFun_dotProduct hn hb (kushilevitzIter t)
  rw [complexity_kushilevitzIter t] at hlift
  refine Protocol.le_ecomplexityFun_iff.2 fun p hp => ?_
  have hle : ((6 ^ t * (6144 * t) : ℕ) : ℕ∞) ≤ (768 : ℕ∞) * (p.depth : ℕ∞) :=
    hlift.trans (mul_le_mul_of_nonneg_left (Protocol.ecomplexityFun_le_depth hp) zero_le)
  have hnat : 6 ^ t * (6144 * t) ≤ 768 * p.depth := by
    exact_mod_cast hle
  have hmul : 768 * (8 * t * 6 ^ t) = 6 ^ t * (6144 * t) := by ring
  exact_mod_cast (show 8 * t * 6 ^ t ≤ p.depth by omega)

/-- **Rank upper bound** for `liftedKushilevitz t`:
for all `1 ≤ t`, `rank (communicationMatrix ℝ (liftedKushilevitz t)) ≤ 2 ^ (6148 * t * 3 ^ t)`. -/
theorem rank_liftedKushilevitz_le {t : ℕ} (ht : 1 ≤ t) :
    (communicationMatrix ℝ (liftedKushilevitz t)).rank ≤ 2 ^ (6148 * t * 3 ^ t) := by
  have h1 := rank_communicationMatrix_lift_dotProduct_le (R := ℝ) (b := 6144 * t)
    (degree_le_iff_mem_lowDegree.1 (degree_kushilevitzIter t).le)
  have h6le : 6 ^ t + 1 ≤ 2 ^ (3 * t + 1) := by
    have h6 : 6 ^ t ≤ 2 ^ (3 * t) := by
      calc 6 ^ t ≤ 8 ^ t := Nat.pow_le_pow_left (by decide) t
        _ = (2 ^ 3) ^ t := by norm_num
        _ = 2 ^ (3 * t) := by rw [← pow_mul]
    have h1le : 1 ≤ 2 ^ (3 * t) := Nat.one_le_two_pow
    rw [pow_succ']
    omega
  have hbase : (6 ^ t + 1) * 2 ^ (6144 * t) ≤ 2 ^ (6148 * t) := by
    calc (6 ^ t + 1) * 2 ^ (6144 * t)
        ≤ 2 ^ (3 * t + 1) * 2 ^ (6144 * t) := Nat.mul_le_mul_right _ h6le
      _ = 2 ^ (3 * t + 1 + 6144 * t) := by rw [← pow_add]
      _ ≤ 2 ^ (6148 * t) := Nat.pow_le_pow_right (by decide) (by omega)
  calc (communicationMatrix ℝ (liftedKushilevitz t)).rank
      ≤ ((6 ^ t + 1) * 2 ^ (6144 * t)) ^ (3 ^ t) := h1
    _ ≤ (2 ^ (6148 * t)) ^ (3 ^ t) := Nat.pow_le_pow_left hbase (3 ^ t)
    _ = 2 ^ (6148 * t * 3 ^ t) := by rw [← pow_mul]

/-- The communication matrix of `liftedKushilevitz t` is nonzero for `1 ≤ t`, hence has rank at
least `1`. -/
private theorem one_le_rank_liftedKushilevitz {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ (communicationMatrix ℝ (liftedKushilevitz t)).rank := by
  by_contra hlt
  have h0 : (communicationMatrix ℝ (liftedKushilevitz t)).rank = 0 := by omega
  have hmat0 : communicationMatrix ℝ (liftedKushilevitz t) = 0 :=
    Matrix.rank_eq_zero_iff.1 h0
  let i₀ : Fin (6 ^ t) := ⟨0, pow_pos (by decide) t⟩
  let b₀ : Fin (6144 * t) := ⟨0, by omega⟩
  let x : Fin (6 ^ t) → BitString (6144 * t) :=
    fun i j => decide (i = i₀ ∧ j = b₀)
  have hdot : (fun i => x i ⬝ᵥ x i) = Function.update (fun _ => false) i₀ true := by
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self, dotProduct]
      rw [Finset.sum_eq_single b₀]
      · simp only [x, and_self, decide_true]; decide
      · intro j _ hj; simp only [x, hj, and_false, decide_false]; decide
      · intro h; exact absurd (mem_univ b₀) h
    · simp only [Function.update_of_ne hi, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [x, hi, false_and, decide_false]; decide
  have htrue : liftedKushilevitz t x x = true := by
    rw [liftedKushilevitz, hdot, kushilevitzIter_update_true]
  have hentry := congrFun (congrFun hmat0 x) x
  simp [communicationMatrix_apply, htrue] at hentry

/-- Real `log₂` bound on the rank of `liftedKushilevitz t`. -/
private theorem realLogb_rank_liftedKushilevitz_le {t : ℕ} (ht : 1 ≤ t) :
    Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank ≤
      (6148 * t * 3 ^ t : ℕ) := by
  have hr1 : 1 ≤ (communicationMatrix ℝ (liftedKushilevitz t)).rank :=
    one_le_rank_liftedKushilevitz ht
  have hr_pos : (0 : ℝ) < (communicationMatrix ℝ (liftedKushilevitz t)).rank := by
    exact_mod_cast hr1
  have hr_le : ((communicationMatrix ℝ (liftedKushilevitz t)).rank : ℝ) ≤
      (2 : ℝ) ^ (6148 * t * 3 ^ t) := by
    exact_mod_cast rank_liftedKushilevitz_le ht
  calc Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank
      ≤ Real.logb 2 ((2 : ℝ) ^ (6148 * t * 3 ^ t)) :=
        Real.logb_le_logb_of_le (by norm_num) hr_pos hr_le
    _ = (6148 * t * 3 ^ t : ℕ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-! ### Part 4: Superlinear `log₃ 6` log-rank separations and linear refutation -/

/-- Elementary quadratic-vs-exponential bound: for any `δ > 0` and `M : ℝ`, there exists `t ≥ 2`
such that `M * t < (1 + δ) ^ t`. -/
private theorem exists_mul_lt_one_add_pow {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ t : ℕ, 2 ≤ t ∧ M * (t : ℝ) < (1 + δ) ^ t := by
  let t := max 2 (Nat.ceil (2 * max 0 M / δ ^ 2) + 2)
  refine ⟨t, le_max_left _ _, ?_⟩
  have ht2 : 2 ≤ t := le_max_left _ _
  have hchoose : (t.choose 2 : ℝ) * δ ^ 2 ≤ (1 + δ) ^ t := by
    rw [add_comm 1 δ, add_pow]
    simpa [mul_comm] using Finset.single_le_sum
      (f := fun m => δ ^ m * 1 ^ (t - m) * (t.choose m : ℝ))
      (fun _ _ => by positivity) (mem_range.2 (by omega : 2 < t + 1))
  have hch_eq : (2 : ℝ) * (t.choose 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
    have hnat : 2 * t.choose 2 = t * (t - 1) := by
      have := (Nat.descFactorial_eq_factorial_mul_choose t 2).symm
      simpa [Nat.descFactorial_succ, Nat.factorial, mul_comm] using this
    have hcast : ((2 * t.choose 2 : ℕ) : ℝ) = ((t * (t - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      at hcast
  have hceil : 2 * max 0 M / δ ^ 2 < (t : ℝ) - 1 := by
    have ht_ge : (Nat.ceil (2 * max 0 M / δ ^ 2) : ℝ) + 2 ≤ t := by
      exact_mod_cast le_max_right 2 _
    linarith [Nat.le_ceil (2 * max 0 M / δ ^ 2)]
  have hmul_lt : 2 * max 0 M < ((t : ℝ) - 1) * δ ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hδ)).1 hceil
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hMle : M ≤ max 0 M := le_max_right _ _
  nlinarith

/-- **Nisan–Wigderson (1995) / Kushilevitz (1994) superlinear `log₃ 6` log-rank separation**
([NisanWigderson1995], Section 2, Theorem 1 and p. 560, footnote 1):
for every real exponent `α < Real.logb 3 6` (`≈ 1.6309`) and every constant `C : ℝ`, there exist
finite types `X, Y : Type` and a Boolean function `F : X → Y → Bool` such that every deterministic
communication protocol `p` computing `F` satisfies
`C * (Real.logb 2 (communicationMatrix ℝ F).rank + 1) ^ α < p.depth`. -/
theorem exists_logRank_separation_rpow {α : ℝ} (hα : α < Real.logb 3 6) (C : ℝ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool),
      ∀ p : Protocol X Y Bool, p.run = F →
        C * (Real.logb 2 (communicationMatrix ℝ F).rank + 1) ^ α < (p.depth : ℝ) := by
  by_cases hα_le : α ≤ 0
  · let t := max 1 (Nat.ceil (max 0 C) + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    refine ⟨Fin (6 ^ t) → BitString (6144 * t), Fin (6 ^ t) → BitString (6144 * t),
      inferInstance, inferInstance, liftedKushilevitz t, fun p hp => ?_⟩
    have hr1 : 1 ≤ (communicationMatrix ℝ (liftedKushilevitz t)).rank :=
      one_le_rank_liftedKushilevitz ht1
    have hlog_nn : 0 ≤ Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hr1)
    have hrpow_le : (Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank + 1) ^ α ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hα_le
    have hrpow_nn : 0 ≤ (Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank + 1) ^ α :=
      Real.rpow_nonneg (by linarith) α
    have hdepth_ge : ((8 * t * 6 ^ t : ℕ) : ℝ) ≤ (p.depth : ℝ) := by
      exact_mod_cast Protocol.le_ecomplexityFun_iff.1 (ecomplexityFun_liftedKushilevitz_ge ht1) p hp
    have hC_lt : max 0 C < (t : ℝ) := by
      have h2 : (Nat.ceil (max 0 C) : ℝ) + 1 ≤ t := by exact_mod_cast le_max_right 1 _
      linarith [Nat.le_ceil (max 0 C)]
    have h6ge : (1 : ℝ) ≤ (6 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hC_bound : C * (Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank + 1) ^ α ≤
        max 0 C :=
      (mul_le_mul_of_nonneg_right (le_max_right 0 C) hrpow_nn).trans <|
        (mul_le_mul_of_nonneg_left hrpow_le (le_max_left 0 C)).trans_eq (mul_one _)
    push_cast at hdepth_ge
    nlinarith
  · push Not at hα_le
    have hα_lt2 : α < 2 := hα.trans <|
      (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).2 (by norm_num)
    have h3α_lt6 : (3 : ℝ) ^ α < 6 :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).1 hα
    have h3α_pos : (0 : ℝ) < (3 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    set δ := 6 / (3 : ℝ) ^ α - 1
    have hδ : 0 < δ := sub_pos.2 ((one_lt_div h3α_pos).2 h3α_lt6)
    obtain ⟨t, ht2, hgrow⟩ := exists_mul_lt_one_add_pow hδ (max 0 C * (6149 : ℝ) ^ α / 8)
    have ht1 : 1 ≤ t := by omega
    refine ⟨Fin (6 ^ t) → BitString (6144 * t), Fin (6 ^ t) → BitString (6144 * t),
      inferInstance, inferInstance, liftedKushilevitz t, fun p hp => ?_⟩
    have hr1 : 1 ≤ (communicationMatrix ℝ (liftedKushilevitz t)).rank :=
      one_le_rank_liftedKushilevitz ht1
    have hlog_nn : 0 ≤ Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hr1)
    have hlog_le : Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank + 1 ≤
        (6149 : ℝ) * (t : ℝ) * ((3 : ℝ) ^ t) := by
      have h1 := realLogb_rank_liftedKushilevitz_le ht1
      have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      have htge : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      push_cast at h1; nlinarith
    have hrpow_le :
        (Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank + 1) ^ α ≤
          (6149 : ℝ) ^ α * (t : ℝ) ^ 2 * ((3 : ℝ) ^ α) ^ t := by
      have htge : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have htα_le : (t : ℝ) ^ α ≤ (t : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (t : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le htge (by exact_mod_cast hα_lt2.le)
      calc (Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank + 1) ^ α
          ≤ ((6149 : ℝ) * (t : ℝ) * (3 : ℝ) ^ t) ^ α :=
            Real.rpow_le_rpow (by linarith) hlog_le hα_le.le
        _ = (6149 : ℝ) ^ α * (t : ℝ) ^ α * ((3 : ℝ) ^ t) ^ α := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) (by positivity)]
        _ = (6149 : ℝ) ^ α * (t : ℝ) ^ α * ((3 : ℝ) ^ α) ^ t := by
            rw [← Real.rpow_natCast (3 : ℝ) t, ← Real.rpow_mul (by norm_num),
              mul_comm (t : ℝ) α, Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ ≤ (6149 : ℝ) ^ α * (t : ℝ) ^ 2 * ((3 : ℝ) ^ α) ^ t := by gcongr
    have hdepth_ge : (8 : ℝ) * (t : ℝ) * (6 : ℝ) ^ t ≤ (p.depth : ℝ) := by
      have h' : ((8 * t * 6 ^ t : ℕ) : ℝ) ≤ p.depth := by
        exact_mod_cast Protocol.le_ecomplexityFun_iff.1
          (ecomplexityFun_liftedKushilevitz_ge ht1) p hp
      push_cast at h'; exact h'
    rw [show 1 + δ = 6 / (3 : ℝ) ^ α by dsimp only [δ]; ring, div_pow] at hgrow
    have hgrow' : max 0 C * (6149 : ℝ) ^ α * (t : ℝ) * ((3 : ℝ) ^ α) ^ t < 8 * (6 : ℝ) ^ t := by
      linarith [(lt_div_iff₀ (pow_pos h3α_pos t)).1 hgrow]
    have hstrict :
        max 0 C * ((6149 : ℝ) ^ α * (t : ℝ) ^ 2 * ((3 : ℝ) ^ α) ^ t) <
          8 * (t : ℝ) * (6 : ℝ) ^ t := by
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
      linarith [mul_lt_mul_of_pos_right hgrow' ht_pos]
    have hCle :
        C * (Real.logb 2 (communicationMatrix ℝ (liftedKushilevitz t)).rank + 1) ^ α ≤
          max 0 C * ((6149 : ℝ) ^ α * (t : ℝ) ^ 2 * ((3 : ℝ) ^ α) ^ t) :=
      (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.rpow_nonneg (by linarith) α)).trans
        (mul_le_mul_of_nonneg_left hrpow_le (le_max_left 0 C))
    linarith

/-- **Concrete pure-`ℕ` `8 / 5 = 1.6` log-rank separation** (`3 ^ 8 = 6561 < 7776 = 6 ^ 5`):
for every constant `C : ℕ`, there exist finite types `X, Y : Type` and `F : X → Y → Bool` such
that every protocol `p` computing `F` satisfies
`C * (Nat.log 2 (communicationMatrix ℝ F).rank + 1) ^ 8 < p.depth ^ 5`. -/
theorem exists_logRank_separation_eight_fifths (C : ℕ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool),
      ∀ p : Protocol X Y Bool, p.run = F →
        C * (Nat.log 2 (communicationMatrix ℝ F).rank + 1) ^ 8 < p.depth ^ 5 := by
  have hα : (8 / 5 : ℝ) < Real.logb 3 6 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    have hpow : ((3 : ℝ) ^ (8 / 5 : ℝ)) ^ (5 : ℕ) < (6 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hge
    push Not at hge
    have : (6 : ℝ) ^ (5 : ℕ) ≤ ((3 : ℝ) ^ (8 / 5 : ℝ)) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 5
    linarith
  let C' : ℝ := (C : ℝ) ^ ((1 : ℝ) / 5) + 1
  obtain ⟨X, Y, _, _, F, hF⟩ := exists_logRank_separation_rpow hα C'
  refine ⟨X, Y, inferInstance, inferInstance, F, fun p hp => ?_⟩
  have h1 := hF p hp
  have hr_nat : (Nat.log 2 (communicationMatrix ℝ F).rank : ℝ) ≤
      Real.logb 2 (communicationMatrix ℝ F).rank := by
    by_cases h0 : (communicationMatrix ℝ F).rank = 0
    · simp [h0]
    · have hpow : (2 : ℝ) ^ Nat.log 2 (communicationMatrix ℝ F).rank ≤
          ((communicationMatrix ℝ F).rank : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 h0
      have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 (communicationMatrix ℝ F).rank := by positivity
      calc (Nat.log 2 (communicationMatrix ℝ F).rank : ℝ)
          = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (communicationMatrix ℝ F).rank) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 (communicationMatrix ℝ F).rank :=
            Real.logb_le_logb_of_le (by norm_num) hpos hpow
  have hC'_pos : 0 < C' := by dsimp only [C']; positivity
  have hbase_nn : (0 : ℝ) ≤ (Nat.log 2 (communicationMatrix ℝ F).rank : ℝ) + 1 := by positivity
  have hlt :
      C' * ((Nat.log 2 (communicationMatrix ℝ F).rank : ℝ) + 1) ^ (8 / 5 : ℝ) < (p.depth : ℝ) := by
    have hmono :
        ((Nat.log 2 (communicationMatrix ℝ F).rank : ℝ) + 1) ^ (8 / 5 : ℝ) ≤
          (Real.logb 2 (communicationMatrix ℝ F).rank + 1) ^ (8 / 5 : ℝ) :=
      Real.rpow_le_rpow hbase_nn (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hmono hC'_pos.le).trans_lt h1
  have hpow5 :
      (C' * ((Nat.log 2 (communicationMatrix ℝ F).rank : ℝ) + 1) ^ (8 / 5 : ℝ)) ^ (5 : ℕ) <
        (p.depth : ℝ) ^ (5 : ℕ) :=
    pow_lt_pow_left₀ hlt (by positivity) (by decide)
  rw [mul_pow, ← Real.rpow_natCast (_ ^ (8 / 5 : ℝ)) 5,
    ← Real.rpow_mul hbase_nn] at hpow5
  have hexp : (8 / 5 : ℝ) * (5 : ℕ) = (8 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast] at hpow5
  have hC_le : (C : ℝ) ≤ C' ^ (5 : ℕ) := by
    have hle1 : (C : ℝ) ^ ((1 : ℝ) / 5) ≤ C' := by dsimp only [C']; linarith
    have hle5 : ((C : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) ≤ C' ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hle1 5
    rw [← Real.rpow_natCast ((C : ℝ) ^ _) 5, ← Real.rpow_mul (by positivity)] at hle5
    simpa using hle5
  have hreal :
      ((C * (Nat.log 2 (communicationMatrix ℝ F).rank + 1) ^ 8 : ℕ) : ℝ) <
        ((p.depth ^ 5 : ℕ) : ℝ) := by
    push_cast
    exact (mul_le_mul_of_nonneg_right hC_le (by positivity)).trans_lt hpow5
  exact_mod_cast hreal

/-- **Refutation of the linear `O(log rank)` strengthening** (exponent `1`, arbitrary constant
`c : ℕ`) of `LogRankConjecture` (`CslibFrontier/Computability/Communication/Rank.lean`):
there is no constant `c : ℕ` such that `D(f) ≤ c * (Nat.log 2 (rank M_f) + 1)` holds for all
finite Boolean functions `f`. -/
theorem not_linear_logRank_bound :
    ¬ ∃ c : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      Protocol.ecomplexity (fun x y b => f x y = b) Set.univ Set.univ ≤
        ((c * (Nat.log 2 (communicationMatrix ℝ f).rank + 1) : ℕ) : ℕ∞) := by
  rintro ⟨c, hc⟩
  obtain ⟨X, Y, _, _, F, hF⟩ := exists_logRank_separation_eight_fifths (c ^ 5)
  have hle := hc X Y F
  change Protocol.ecomplexityFun F ≤ _ at hle
  obtain ⟨p, hp, hdepth⟩ := Protocol.ecomplexityFun_le_iff.1 hle
  have hstrict := hF p hp
  have hL1 : 1 ≤ Nat.log 2 (communicationMatrix ℝ F).rank + 1 := Nat.succ_pos _
  have hpow5 : p.depth ^ 5 ≤ c ^ 5 * (Nat.log 2 (communicationMatrix ℝ F).rank + 1) ^ 8 := by
    calc p.depth ^ 5
        ≤ (c * (Nat.log 2 (communicationMatrix ℝ F).rank + 1)) ^ 5 := Nat.pow_le_pow_left hdepth 5
      _ = c ^ 5 * (Nat.log 2 (communicationMatrix ℝ F).rank + 1) ^ 5 := by rw [mul_pow]
      _ ≤ c ^ 5 * (Nat.log 2 (communicationMatrix ℝ F).rank + 1) ^ 8 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by decide))
  omega

end Cslib.Communication
