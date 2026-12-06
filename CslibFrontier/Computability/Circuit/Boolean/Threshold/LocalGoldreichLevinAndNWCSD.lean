/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Crypto.Computational.GoldreichLevin.Decoding
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Crypto.Computational.GoldreichLevin.ListDecoding
import CslibFrontier.Crypto.Computational.GoldreichLevin.Nonuniform
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-depth Goldreich–Levin local list decoding and Nisan–Wigderson CSD

This module develops quantitative Fourier list-size bounds for the Hadamard code, constant-depth
local Goldreich–Levin hardcore inverters over any Boolean basis extending `Unbounded.extSignature`
with majority gates, constant-depth Nisan–Wigderson plus Goldreich–Levin circuit-size-depth
(`CSD`) reconstructors, and Trevisan's two-way equivalence between black-box list reconstructors
and combinatorial list decoding.

## Depth convention

All circuit depth bounds in this module use the unweighted `Cslib.Circuits.Circuit.depth`, which
counts **every** gate on a root-to-leaf path, including constant gates and `NOT` gates (in contrast
to negation-free weighted depths such as `Circuit.depthWith Unbounded.andOrCost` or
`Circuit.depthWith Threshold.thresholdCost`). In particular:

* A shared constant bank (`false`, `true`) adds depth `1` and `2` gates.
* Conditional negation adds depth at most `1` and at most `1` gate.
* An odd-arity majority gate adds depth `1` and `1` gate.
* The local Goldreich–Levin word circuit has depth at most `C.depth + 3`, and composing it with a
  depth-`3` DNF synthesis (shared input-negation layer of depth `1`, minterm `AND` layer of depth
  `1`, top `OR` layer of depth `1`) plus one optional output negation for the Nisan–Wigderson
  next-bit hybrid (`D.depth + 4`) yields depth at most `D.depth + 7`.

## Main definitions

* `Cslib.Circuits.Boolean.ipBent`: the inner-product bent function on `2 * m` bits.
* `Cslib.Circuits.Boolean.IsBlackBoxListReconstructor`: black-box list reconstruction of an
  encoded message from an oracle agreeing on at least a `1 / 2 + ε` fraction of coordinates.

## Main results

* `Cslib.Circuits.Boolean.agreement_fourier_and_strict_parseval_bounds`: Fourier identity for
  parity agreement, two-sided `≤ 1 / (4 * ε ^ 2)` Parseval bound, and strict one-sided
  `< 1 / (4 * ε ^ 2)` (hence `≤ ⌈1 / (4 * ε ^ 2)⌉ - 1`) bound for `0 < ε < 1 / 2`.
* `Cslib.Circuits.Boolean.ipBent_unit_exact_and_majority_list_lb`: exact `4 ^ m` two-sided and
  `2 ^ (2 * m - 1) + 2 ^ (m - 1)` one-sided list sizes for `ipBent m`, the central binomial
  inequality `4 ^ (2 * m) ≤ C(2 * m, m) ^ 2 * (4 * m + 1)`, and the `max 1 (⌊1 / (8 * ε ^ 2)⌋ - 1)`
  one-sided list-size lower bound witnessed by odd-arity `Cslib.majority`.
* `Cslib.Circuits.Boolean.exists_glLocalWordCircuit_and_inverter`: depth-`(C.depth + 3)` local
  Goldreich–Levin word circuit and `ε ^ 3 / (10 * n)` hardcore inverter.
* `Cslib.Circuits.Boolean.exists_constDepth_nw_gl_reconstructor`: depth-`(D.depth + 7)`
  Nisan–Wigderson plus Goldreich–Levin reconstructor recovering `f` on at least an
  `ε ^ 3 / (10 * t * M ^ 3)` fraction of inputs.
* `Cslib.Circuits.Boolean.blackBoxListReconstructor_iff_and_hadamard_sandwich`: Trevisan's
  equivalence between black-box list reconstruction and combinatorial list decoding (including
  `L = 0`), specialized to the tight Hadamard list-size sandwich.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
* [E. Kushilevitz, Y. Mansour, *Learning Decision Trees Using the Fourier Spectrum*]
  [KushilevitzMansour1993]
* [N. Nisan, A. Wigderson, *Hardness vs Randomness*][NisanWigderson1994]
* [L. Trevisan, *Extractors and Pseudorandom Generators*][Trevisan2001]
* [R. Shaltiel, E. Viola, *Hardness Amplification Proofs Require Majority*][ShaltielViola2010]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* Constant-depth local Goldreich–Levin and Nisan–Wigderson reconstruction also follows the
  constant-depth list-decoding framework of E. Viola (Computational Complexity, 2005).
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open Cslib.Crypto.GoldreichLevin Cslib.Crypto.PRG.NisanWigderson
open scoped BigOperators

/-! ### Inner-product bent function and Parseval list bounds -/

/-- The inner-product bent function on `2 * m` bits: `(r₀, …, r_{m-1}) ⬝ (r_m, …, r_{2m-1})`. -/
@[expose] def ipBent (m : ℕ) (r : BitString (2 * m)) : Bool :=
  (fun j : Fin m => r ⟨j.val, by omega⟩) ⬝ᵥ (fun j : Fin m => r ⟨m + j.val, by omega⟩)

open scoped Classical in
/-- **Fourier correlation identity and strict one-sided Parseval list bound**
[GoldreichLevin1989], [KushilevitzMansour1993]: for any predictor on `n` bits and `ε > 0`,
`2 * agreement predictor x - 1` is the Fourier coefficient of `signVal ∘ predictor` on the support
of `x`, at most `1 / (4 * ε ^ 2)` strings satisfy `2 * ε ≤ |2 * agreement predictor x - 1|`, and
when `ε < 1 / 2` strictly fewer than `1 / (4 * ε ^ 2)` (hence at most `⌈1 / (4 * ε ^ 2)⌉ - 1`)
strings satisfy the one-sided bound `1 / 2 + ε ≤ agreement predictor x`. -/
theorem agreement_fourier_and_strict_parseval_bounds {n : ℕ}
    (predictor : BitString n → Bool) {ε : ℝ} (hε : 0 < ε) :
    (∀ x, 2 * agreement predictor x - 1 =
      fourierCoeff (fun r => signVal (predictor r)) (univ.filter fun i => x i = true)) ∧
    ((univ.filter fun x => 2 * ε ≤ |2 * agreement predictor x - 1|).card : ℝ) ≤
      1 / (4 * ε ^ 2) ∧
    (ε < 1 / 2 →
      ((univ.filter fun x => 1 / 2 + ε ≤ agreement predictor x).card : ℝ) < 1 / (4 * ε ^ 2) ∧
      (univ.filter fun x => 1 / 2 + ε ≤ agreement predictor x).card ≤
        Nat.ceil (1 / (4 * ε ^ 2)) - 1) := by
  have hfour : ∀ x, 2 * agreement predictor x - 1 =
      fourierCoeff (fun r => signVal (predictor r)) (univ.filter fun i => x i = true) :=
    fun x => (fourierCoeff_signVal_eq_two_mul_agreement_sub_one predictor x).symm
  have htwo :
      ((univ.filter fun x => 2 * ε ≤ |2 * agreement predictor x - 1|).card : ℝ) ≤
        1 / (4 * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      ((univ.filter fun x => 2 * ε ≤ |2 * agreement predictor x - 1|).card : ℝ) * (4 * ε ^ 2)
        = ∑ _x ∈ univ.filter fun x => 2 * ε ≤ |2 * agreement predictor x - 1|, (4 * ε ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter fun x => 2 * ε ≤ |2 * agreement predictor x - 1|,
            (2 * agreement predictor x - 1) ^ 2 := by
            refine sum_le_sum fun x hx => ?_
            simp only [mem_filter, mem_univ, true_and] at hx
            have hsq : (2 * ε) ^ 2 ≤ |2 * agreement predictor x - 1| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hx 2
            rw [sq_abs] at hsq
            linarith
      _ ≤ ∑ x : BitString n, (2 * agreement predictor x - 1) ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = 1 := sum_two_mul_agreement_sub_one_sq predictor
  refine ⟨hfour, htwo, fun hεhalf => ?_⟩
  set T : Finset (BitString n) := univ.filter fun x => 1 / 2 + ε ≤ agreement predictor x
  have hle : (T.card : ℝ) ≤ 1 / (4 * ε ^ 2) := card_filter_agreement_ge_le predictor hε
  have hlt : (T.card : ℝ) < 1 / (4 * ε ^ 2) := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hmul : (T.card : ℝ) * (4 * ε ^ 2) = 1 := by
      rw [heq, one_div_mul_cancel (by positivity)]
    have hsum_all : ∑ x : BitString n, (2 * agreement predictor x - 1) ^ 2 = 1 :=
      sum_two_mul_agreement_sub_one_sq predictor
    have hsq_ge : ∀ y ∈ T, 4 * ε ^ 2 ≤ (2 * agreement predictor y - 1) ^ 2 := fun y hy => by
      have hy' : 1 / 2 + ε ≤ agreement predictor y := (mem_filter.1 hy).2
      have hsq : (2 * ε) ^ 2 ≤ (2 * agreement predictor y - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    have hsum_T : ∑ x ∈ T, (2 * agreement predictor x - 1) ^ 2 = (T.card : ℝ) * (4 * ε ^ 2) := by
      have hge : (T.card : ℝ) * (4 * ε ^ 2) ≤ ∑ x ∈ T, (2 * agreement predictor x - 1) ^ 2 := by
        calc (T.card : ℝ) * (4 * ε ^ 2)
            = ∑ _x ∈ T, (4 * ε ^ 2) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ T, (2 * agreement predictor x - 1) ^ 2 := sum_le_sum hsq_ge
      have hle' : ∑ x ∈ T, (2 * agreement predictor x - 1) ^ 2 ≤ 1 :=
        (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq hsum_all
      linarith
    have hcompl_zero : ∑ x ∈ Tᶜ, (2 * agreement predictor x - 1) ^ 2 = 0 := by
      have hsplit := sum_add_sum_compl T (fun x => (2 * agreement predictor x - 1) ^ 2)
      linarith
    have hout : ∀ x ∉ T, 2 * agreement predictor x - 1 = 0 := fun x hx => by
      have hsq : (2 * agreement predictor x - 1) ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hcompl_zero x (mem_compl.2 hx)
      exact sq_eq_zero_iff.1 hsq
    have hin : ∀ x ∈ T, 2 * agreement predictor x - 1 = 2 * ε := fun x hx => by
      have hdiff_sum : ∑ y ∈ T, ((2 * agreement predictor y - 1) ^ 2 - 4 * ε ^ 2) = 0 := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsum_T, sub_self]
      have hterm_nonneg : ∀ y ∈ T, 0 ≤ (2 * agreement predictor y - 1) ^ 2 - 4 * ε ^ 2 :=
        fun y hy => sub_nonneg.2 (hsq_ge y hy)
      have hzero := (sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hdiff_sum x hx
      have hx' : 1 / 2 + ε ≤ agreement predictor x := (mem_filter.1 hx).2
      nlinarith
    have heval0 :
        signVal (predictor 0) = ∑ x : BitString n, (2 * agreement predictor x - 1) := by
      have hexp := (sum_fourierCoeff_mul_chi (fun r => signVal (predictor r)) 0).symm
      simp only [chi_zero, mul_one] at hexp
      rw [hexp, ← Equiv.sum_comp BitString.supportEquiv]
      refine sum_congr rfl fun x _ => ?_
      rw [BitString.supportEquiv_apply, fourierCoeff_signVal_eq_two_mul_agreement_sub_one]
    have hsum_val :
        ∑ x : BitString n, (2 * agreement predictor x - 1) = (T.card : ℝ) * (2 * ε) := by
      rw [← sum_add_sum_compl T]
      have h1 : ∑ x ∈ T, (2 * agreement predictor x - 1) = (T.card : ℝ) * (2 * ε) := by
        rw [sum_congr rfl fun x hx => hin x hx, sum_const, nsmul_eq_mul]
      have h2 : ∑ x ∈ Tᶜ, (2 * agreement predictor x - 1) = 0 :=
        sum_eq_zero fun x hx => hout x (mem_compl.1 hx)
      linarith
    have hsign_le : signVal (predictor 0) ≤ 1 := by
      cases predictor 0 <;> norm_num [signVal]
    have hbig : 1 < (T.card : ℝ) * (2 * ε) := by
      have hrel : (T.card : ℝ) * (2 * ε) * (2 * ε) = 1 := by linarith
      nlinarith
    linarith
  refine ⟨hlt, ?_⟩
  have hceil : (T.card : ℝ) < (Nat.ceil (1 / (4 * ε ^ 2)) : ℝ) :=
    lt_of_lt_of_le hlt (Nat.le_ceil _)
  have hlt_nat : T.card < Nat.ceil (1 / (4 * ε ^ 2)) := by exact_mod_cast hceil
  omega

/-! ### Exact inner-product bent correlations and odd-majority list lower bound -/

/-- Split a `2 * m`-bit string into its first and second halves of length `m`. -/
private def splitHalf (m : ℕ) : BitString (2 * m) ≃ BitString m × BitString m where
  toFun r := (fun j => r ⟨j.val, by omega⟩, fun j => r ⟨m + j.val, by omega⟩)
  invFun p i := if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m, by omega⟩
  left_inv r := by
    funext i
    by_cases h : i.val < m
    · simp [h]
    · have hi : m + (i.val - m) = i.val := by omega
      simp [h, hi]
  right_inv p := by
    ext j <;> simp

/-- Exact inner-product bent correlation:
`2 * agreement (ipBent m) x - 1 = signVal (a ⬝ᵥ b) / 2 ^ m` where `(a, b) = splitHalf m x`. -/
private theorem two_mul_agreement_ipBent_sub_one (m : ℕ) (x : BitString (2 * m)) :
    2 * agreement (ipBent m) x - 1 =
      signVal ((splitHalf m x).1 ⬝ᵥ (splitHalf m x).2) / (2 : ℝ) ^ m := by
  rw [← fourierCoeff_signVal_eq_two_mul_agreement_sub_one, fourierCoeff_eq_sum, Fintype.card_fin]
  have hterm : ∀ r : BitString (2 * m),
      signVal (ipBent m r) * chi ℝ {i | x i = true} r =
        signVal (ipBent m r ^^ (x ⬝ᵥ r)) := fun r => by
    rw [chi_eq_signVal_parityOn, ← BitString.dotProduct_eq_parityOn r x,
      dotProduct_comm r x, signVal_xor]
  simp_rw [hterm]
  have hdot : ∀ u v a b : BitString m,
      (splitHalf m).symm (a, b) ⬝ᵥ (splitHalf m).symm (u, v) = ((a ⬝ᵥ u) ^^ (b ⬝ᵥ v)) := by
    intro u v a b
    have hsplit : ∑ i : Fin (2 * m), (splitHalf m).symm (a, b) i * (splitHalf m).symm (u, v) i =
        (∑ j : Fin m, a j * u j) + (∑ j : Fin m, b j * v j) := by
      have heq : 2 * m = m + m := by omega
      let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr heq.symm)
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        have hval : (e (.inl j)).val = j.val := by simp [e]
        simp [splitHalf, hval]
      · refine sum_congr rfl fun j _ => ?_
        have hlt : ¬ (e (.inr j)).val < m := by simp [e]
        have hval : (e (.inr j)).val - m = j.val := by simp [e]
        simp [splitHalf, hlt, hval]
    simpa only [dotProduct, Bool.add_eq_xor] using hsplit
  set a : BitString m := (splitHalf m x).1
  set b : BitString m := (splitHalf m x).2
  have hx : x = (splitHalf m).symm (a, b) := ((splitHalf m).symm_apply_apply x).symm
  have hsum :
      ∑ r : BitString (2 * m), signVal (ipBent m r ^^ (x ⬝ᵥ r)) =
        (2 : ℝ) ^ m * signVal (a ⬝ᵥ b) := by
    rw [← Equiv.sum_comp (splitHalf m).symm, Fintype.sum_prod_type]
    have hip : ∀ u v : BitString m,
        ipBent m ((splitHalf m).symm (u, v)) = u ⬝ᵥ v := fun u v => by
      change (splitHalf m ((splitHalf m).symm (u, v))).1 ⬝ᵥ
          (splitHalf m ((splitHalf m).symm (u, v))).2 = u ⬝ᵥ v
      rw [Equiv.apply_symm_apply]
    have hinner : ∀ u : BitString m,
        ∑ v : BitString m, signVal (ipBent m ((splitHalf m).symm (u, v)) ^^
            (x ⬝ᵥ (splitHalf m).symm (u, v))) =
          signVal (a ⬝ᵥ u) * if u + b = 0 then (2 : ℝ) ^ m else 0 := fun u => by
      have hpt : ∀ v : BitString m,
          signVal (ipBent m ((splitHalf m).symm (u, v)) ^^
              (x ⬝ᵥ (splitHalf m).symm (u, v))) =
            signVal (a ⬝ᵥ u) * (if (u + b) ⬝ᵥ v then (-1 : ℝ) else 1) := fun v => by
        rw [hip u v, hx, hdot u v a b, add_dotProduct, Bool.add_eq_xor]
        have hre : ((u ⬝ᵥ v) ^^ ((a ⬝ᵥ u) ^^ (b ⬝ᵥ v))) =
            ((a ⬝ᵥ u) ^^ ((u ⬝ᵥ v) ^^ (b ⬝ᵥ v))) := by
          cases u ⬝ᵥ v <;> cases a ⬝ᵥ u <;> cases b ⬝ᵥ v <;> rfl
        rw [hre, signVal_xor]
        cases (u ⬝ᵥ v) ^^ (b ⬝ᵥ v) <;> simp [signVal]
      simp_rw [hpt, ← mul_sum]
      simpa only [Fintype.card_fin] using
        congrArg (signVal (a ⬝ᵥ u) * ·) (sum_ite_dotProduct (R := ℝ) (u + b))
    simp_rw [hinner]
    have hcond : ∀ u : BitString m, (u + b = 0) ↔ u = b := fun u => by
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor, Bool.zero_eq_false] at hi
        cases hui : u i <;> cases hbi : b i <;> simp_all
      · rintro rfl
        funext i
        simp [Pi.add_apply, Bool.add_eq_xor, Bool.zero_eq_false]
    simp_rw [hcond]
    rw [sum_eq_single b]
    · simp [mul_comm]
    · intro u _ hub
      simp [hub]
    · intro hb
      exact absurd (mem_univ b) hb
  rw [hsum, show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add, two_mul]]
  field_simp

/-- Central binomial recurrence `(m + 1) * C(2m + 2, m + 1) = 2 * (2m + 1) * C(2m, m)`. -/
private theorem succ_mul_centralBinom_succ (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h1 : (2 * m + 2) * (2 * m + 1).choose m = (2 * m + 2).choose (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (2 * m + 1) m
  have h2 : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (2 * m) m
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have hs := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    simpa only [show 2 * m + 1 - m = m + 1 by omega] using hs
  rw [hsym] at h2
  have h3 : (m + 1) * ((m + 1) * (2 * (m + 1)).choose (m + 1)) =
      (m + 1) * (2 * (2 * m + 1) * (2 * m).choose m) := by
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h2m2]
    nlinarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h3

/-- Central binomial lower bound `4 ^ (2 * m) ≤ C(2 * m, m) ^ 2 * (4 * m + 1)`. -/
private theorem four_pow_two_mul_le_centralBinom_sq (m : ℕ) :
    4 ^ (2 * m) ≤ ((2 * m).choose m) ^ 2 * (4 * m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hrec := succ_mul_centralBinom_succ m
    have hsq : (m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2 =
        4 * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by
      calc (m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2
          = ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by ring
        _ = (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := by rw [hrec]
        _ = 4 * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by ring
    have hpow : 4 ^ (2 * (m + 1)) = 16 * 4 ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
      ring
    have hpoly : 16 * (m + 1) ^ 2 * (4 * m + 1) ≤ 4 * (2 * m + 1) ^ 2 * (4 * (m + 1) + 1) := by
      nlinarith
    have hmul : (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) ≤
        (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (4 * (m + 1) + 1)) := by
      calc (m + 1) ^ 2 * 4 ^ (2 * (m + 1))
          = 16 * (m + 1) ^ 2 * 4 ^ (2 * m) := by rw [hpow]; ring
        _ ≤ 16 * (m + 1) ^ 2 * (((2 * m).choose m) ^ 2 * (4 * m + 1)) :=
            Nat.mul_le_mul_left _ ih
        _ = (16 * (m + 1) ^ 2 * (4 * m + 1)) * ((2 * m).choose m) ^ 2 := by ring
        _ ≤ (4 * (2 * m + 1) ^ 2 * (4 * (m + 1) + 1)) * ((2 * m).choose m) ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = (4 * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2) * (4 * (m + 1) + 1) := by ring
        _ = ((m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2) * (4 * (m + 1) + 1) := by
            rw [← hsq]
        _ = (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (4 * (m + 1) + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Singleton Fourier coefficient of `Cslib.majority (2 * m + 1)` lifted to `BitString n`
for `2 * m + 1 ≤ n`. -/
private theorem agreement_liftedMajority_single {m n : ℕ} (hmn : 2 * m + 1 ≤ n)
    (j : Fin (2 * m + 1)) :
    2 * agreement (fun r : BitString n =>
        Cslib.majority (2 * m + 1) (fun t : Fin (2 * m + 1) => r ⟨t.val, by omega⟩))
      (Pi.single ⟨j.val, by omega⟩ true) - 1 =
      ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
  let jn : Fin n := ⟨j.val, by omega⟩
  rw [← fourierCoeff_signVal_eq_two_mul_agreement_sub_one]
  have hsupp :
      (univ.filter fun i : Fin n => (Pi.single jn true : BitString n) i = true) = {jn} := by
    ext i
    simp [Pi.single_apply]
  rw [hsupp, ← fourierCoeff_signVal_majority_singleton m j, fourierCoeff, fourierCoeff]
  have heq_len : n = (2 * m + 1) + (n - (2 * m + 1)) := by omega
  let e : BitString n ≃ BitString (2 * m + 1) × BitString (n - (2 * m + 1)) :=
    (Equiv.arrowCongr (finCongr heq_len) (Equiv.refl Bool)).trans
      (Fin.appendEquiv (2 * m + 1) (n - (2 * m + 1))).symm
  rw [Fintype.expect_equiv e _ (fun p => signVal (Cslib.majority (2 * m + 1) p.1) *
      chi ℝ {j} p.1)]
  · rw [Fintype.expect_prod_type]
    exact expect_congr rfl fun u _ => by
      dsimp only
      exact expect_const univ_nonempty _
  · intro r
    have hfst : ∀ t : Fin (2 * m + 1), (e r).1 t = r ⟨t.val, by omega⟩ := fun t => by
      change r (Fin.cast heq_len.symm (Fin.castAdd (n - (2 * m + 1)) t)) = r ⟨t.val, by omega⟩
      exact congrArg r (Fin.ext rfl)
    have hmaj : (fun t : Fin (2 * m + 1) => r ⟨t.val, by omega⟩) = (e r).1 :=
      funext fun t => (hfst t).symm
    rw [hmaj, chi_singleton, chi_singleton, hfst j]

open scoped Classical in
/-- **Exact bent list sizes and odd-majority one-sided list lower bound**:
1. `ipBent m` achieves two-sided correlation `1 / 2 ^ m` on all `4 ^ m` parities and one-sided
   agreement `1 / 2 + 1 / 2 ^ (m + 1)` on exactly `2 ^ (2 * m - 1) + 2 ^ (m - 1)` parities
   (`m ≥ 1`).
2. `4 ^ (2 * m) ≤ C(2 * m, m) ^ 2 * (4 * m + 1)` for every `m`.
3. For every `0 < ε ≤ 1 / 4` and `n ≥ ⌊1 / (8 * ε ^ 2) + 1 / 2⌋`, odd-arity `Cslib.majority`
   witnesses at least `max 1 (⌊1 / (8 * ε ^ 2)⌋ - 1)` parities with agreement at least `1 / 2 + ε`.
-/
theorem ipBent_unit_exact_and_majority_list_lb :
    (∀ m, (univ.filter fun x => (1 : ℝ) / 2 ^ m ≤ |2 * agreement (ipBent m) x - 1|).card =
        4 ^ m ∧ (1 ≤ m → (univ.filter fun x =>
          1 / 2 + (1 : ℝ) / 2 ^ (m + 1) ≤ agreement (ipBent m) x).card =
            2 ^ (2 * m - 1) + 2 ^ (m - 1))) ∧
    (∀ m, 4 ^ (2 * m) ≤ ((2 * m).choose m) ^ 2 * (4 * m + 1)) ∧
    ∀ {ε : ℝ} {n : ℕ}, 0 < ε → ε ≤ 1 / 4 → Nat.floor (1 / (8 * ε ^ 2) + 1 / 2) ≤ n →
      ∃ pred : BitString n → Bool, max 1 (Nat.floor (1 / (8 * ε ^ 2)) - 1) ≤
        (univ.filter fun x => 1 / 2 + ε ≤ agreement pred x).card := by
  refine ⟨fun m => ⟨?_, fun hm => ?_⟩, four_pow_two_mul_le_centralBinom_sq,
      fun {ε n} hε0 hε1 hn => ?_⟩
  · have hall : (univ.filter fun x : BitString (2 * m) =>
        (1 : ℝ) / 2 ^ m ≤ |2 * agreement (ipBent m) x - 1|) = univ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, two_mul_agreement_ipBent_sub_one,
        abs_div, abs_signVal, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m), le_refl]
    rw [hall, card_univ, BitString.card, pow_mul]
    norm_num
  · have hpos : (0 : ℝ) < 2 ^ m := by positivity
    have hfilt :
        (univ.filter fun x : BitString (2 * m) =>
          1 / 2 + (1 : ℝ) / 2 ^ (m + 1) ≤ agreement (ipBent m) x) =
        univ.filter fun x : BitString (2 * m) =>
          (splitHalf m x).1 ⬝ᵥ (splitHalf m x).2 = false := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      have hcorr := two_mul_agreement_ipBent_sub_one m x
      have hdiv : 2 * ((1 : ℝ) / 2 ^ (m + 1)) = 1 / (2 : ℝ) ^ m := by
        rw [pow_succ]
        ring
      have hhalf : 1 / 2 + (1 : ℝ) / 2 ^ (m + 1) ≤ agreement (ipBent m) x ↔
          1 / (2 : ℝ) ^ m ≤ 2 * agreement (ipBent m) x - 1 := by
        constructor <;> intro h <;> linarith
      rw [hhalf, hcorr, div_le_div_iff_of_pos_right hpos]
      cases (splitHalf m x).1 ⬝ᵥ (splitHalf m x).2 <;> norm_num [signVal]
    rw [hfilt]
    have hcard_eq :
        (univ.filter fun x : BitString (2 * m) =>
          (splitHalf m x).1 ⬝ᵥ (splitHalf m x).2 = false).card =
        (univ.filter fun q : BitString m × BitString m => q.1 ⬝ᵥ q.2 = false).card :=
      card_equiv (splitHalf m) fun _ => by simp
    rw [hcard_eq]
    have htrue := BitString.two_mul_card_dotProduct_eq_true_add_two_pow (ι := Fin m)
    rw [Fintype.card_fin] at htrue
    have hsplit :
        (univ.filter fun q : BitString m × BitString m => q.1 ⬝ᵥ q.2 = true).card +
          (univ.filter fun q : BitString m × BitString m => q.1 ⬝ᵥ q.2 = false).card =
          2 ^ m * 2 ^ m := by
      have hs := card_filter_add_card_filter_not
        (s := (univ : Finset (BitString m × BitString m))) (fun q => q.1 ⬝ᵥ q.2 = true)
      have hcongr :
          (univ.filter fun q : BitString m × BitString m => ¬ q.1 ⬝ᵥ q.2 = true) =
          univ.filter fun q : BitString m × BitString m => q.1 ⬝ᵥ q.2 = false :=
        filter_congr fun _ _ => Iff.of_eq (Bool.not_eq_true _)
      rw [hcongr, card_univ, Fintype.card_prod, BitString.card] at hs
      convert hs using 2
    have hpow1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
    have hpow2 : 2 ^ m * 2 ^ m = 2 * 2 ^ (2 * m - 1) := by
      rw [← pow_add, ← two_mul]
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * m by omega), pow_succ, mul_comm]
    have htrue' :
        2 * (univ.filter fun q : BitString m × BitString m => q.1 ⬝ᵥ q.2 = true).card +
          2 * 2 ^ (m - 1) = 2 * 2 ^ (2 * m - 1) := by
      rw [hpow2, hpow1] at htrue
      convert htrue using 2
    rw [hpow2] at hsplit
    omega
  · set B : ℝ := 1 / (8 * ε ^ 2)
    have hB : 2 ≤ B := by
      have hsq : 8 * ε ^ 2 ≤ 1 / 2 := by nlinarith
      rw [show B = 1 / (8 * ε ^ 2) from rfl, le_div_iff₀ (by positivity)]
      linarith
    set m : ℕ := Nat.floor (B / 2 - 1 / 4)
    have hm_le : (m : ℝ) ≤ B / 2 - 1 / 4 := Nat.floor_le (by linarith)
    have hm_lt : B / 2 - 1 / 4 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2m1_le : 2 * m + 1 ≤ n := by
      have hle_real : ((2 * m + 1 : ℕ) : ℝ) ≤ B + 1 / 2 := by cast_linarith
      have hle_floor : 2 * m + 1 ≤ Nat.floor (B + 1 / 2) :=
        Nat.le_floor hle_real
      exact hle_floor.trans hn
    have hlb : max 1 (Nat.floor B - 1) ≤ 2 * m + 1 := by
      refine max_le (by omega) ?_
      have hfloor_le : (Nat.floor B : ℝ) ≤ B := Nat.floor_le (by linarith)
      have hreal : (Nat.floor B : ℝ) < (2 * m + 1 : ℕ) + 3 / 2 := by cast_linarith
      have hnat : Nat.floor B ≤ 2 * m + 2 := by
        by_contra hcon
        have hge : 2 * m + 3 ≤ Nat.floor B := by omega
        have hgeR : ((2 * m + 3 : ℕ) : ℝ) ≤ (Nat.floor B : ℝ) := by exact_mod_cast hge
        cast_linarith
      omega
    let pred : BitString n → Bool := fun r =>
      Cslib.majority (2 * m + 1) (fun t : Fin (2 * m + 1) => r ⟨t.val, by omega⟩)
    refine ⟨pred, ?_⟩
    have hcoeff : 2 * ε ≤ ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
      have hcb : (4 : ℝ) ^ (2 * m) ≤ (((2 * m).choose m : ℝ) ^ 2) * (4 * (m : ℝ) + 1) := by
        exact_mod_cast four_pow_two_mul_le_centralBinom_sq m
      have h4m1 : 4 * (m : ℝ) + 1 ≤ 1 / (4 * ε ^ 2) := by
        have h2B : 2 * B = 1 / (4 * ε ^ 2) := by
          dsimp only [B]
          field_simp
          ring
        linarith
      have hsq : (2 * ε) ^ 2 ≤ (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
        rw [div_pow, ← pow_mul, mul_comm m 2, le_div_iff₀ (by positivity)]
        have h1 : (2 * ε) ^ 2 * (4 * (m : ℝ) + 1) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left h4m1 (by positivity : 0 ≤ (2 * ε) ^ 2)
          have hcancel : (2 * ε) ^ 2 * (1 / (4 * ε ^ 2)) = 1 := by
            field_simp
            ring
          linarith
        nlinarith [sq_nonneg ((2 * m).choose m : ℝ)]
      have hrhs_nonneg : 0 ≤ ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by positivity
      nlinarith
    let emb : Fin (2 * m + 1) ↪ BitString n :=
      ⟨fun j => Pi.single ⟨j.val, by omega⟩ true, fun j₁ j₂ h => by
        have hval := congrFun h ⟨j₁.val, by omega⟩
        by_contra hne
        have hne' : (⟨j₁.val, by omega⟩ : Fin n) ≠ ⟨j₂.val, by omega⟩ := fun heq =>
          hne (Fin.ext (congrArg (Fin.val (n := n)) heq))
        simp [Pi.single_eq_of_ne hne'] at hval⟩
    have hsub : univ.map emb ⊆ univ.filter fun x => 1 / 2 + ε ≤ agreement pred x := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_map.1 hx
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hag := agreement_liftedMajority_single h2m1_le j
      change 1 / 2 + ε ≤ agreement
        (fun r : BitString n =>
          Cslib.majority (2 * m + 1) (fun t : Fin (2 * m + 1) => r ⟨t.val, by omega⟩))
        (Pi.single ⟨j.val, by omega⟩ true)
      linarith
    calc max 1 (Nat.floor B - 1)
        ≤ 2 * m + 1 := hlb
      _ = (univ.map emb).card := by simp
      _ ≤ (univ.filter fun x => 1 / 2 + ε ≤ agreement pred x).card := card_le_card hsub

/-! ### Constant-depth local Goldreich–Levin circuits and hardcore inverter -/

section LocalGL

variable {σ : Signature} {I : Interpretation σ Bool}

/-- Optional negation gate over any signature extending `Unbounded.extSignature`. -/
private def negIfExt (φ : extSignature.Hom σ) : Bool → Circuit σ 1 1
  | true => (Circuit.oneGate (σ := extSignature) (.ac .not) id).mapOp φ
  | false => Circuit.id σ 1

private theorem eval_negIfExt (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I] (b : Bool) (y : Fin 1 → Bool) (o : Fin 1) :
    (negIfExt φ b).eval I y o = (b ^^ y 0) := by
  rw [Subsingleton.elim o 0]
  cases b
  · simp [negIfExt]
  · simp [negIfExt, Circuit.eval_mapOp (I := extInterpretation Cslib.majority)]

private theorem size_negIfExt_le (φ : extSignature.Hom σ) (b : Bool) :
    (negIfExt φ b).size ≤ 1 := by
  cases b <;> simp [negIfExt]

private theorem depth_negIfExt_le (φ : extSignature.Hom σ) (b : Bool) :
    (negIfExt φ b).depth ≤ 1 := by
  cases b <;> simp [negIfExt]

/-- Shared constant bank outputting `(ctx, false, true)` on `m` inputs (size `2`, depth `≤ 1`). -/
private def constBankExt (φ : extSignature.Hom σ) (m : ℕ) : Circuit σ m (m + (1 + 1)) :=
  let φAc : Unbounded.signature.Hom σ := φ.comp Unbounded.toExt
  (Circuit.id σ m).append
    ((Unbounded.constCircuit φAc false).append (Unbounded.constCircuit φAc true))

private theorem eval_constBankExt_left (φ : extSignature.Hom σ) {m : ℕ}
    (ctx : BitString m) (a : Fin m) :
    (constBankExt φ m).eval I ctx (Fin.castAdd (1 + 1) a) = ctx a := by
  simp [constBankExt]

private theorem eval_constBankExt_bit (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I] {m : ℕ} (ctx : BitString m)
    (b : Bool) :
    (constBankExt φ m).eval I ctx (Fin.natAdd m (if b then (1 : Fin (1 + 1)) else 0)) = b := by
  have : (φ.comp Unbounded.toExt).Preserves Unbounded.interpretation I :=
    Signature.Hom.Preserves.comp ‹_› (Unbounded.preserves_toExt Cslib.majority)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, constBankExt, Circuit.eval_append, Fin.append_right]
    change Fin.append ((Unbounded.constCircuit (φ.comp Unbounded.toExt) false).eval I ctx)
      ((Unbounded.constCircuit (φ.comp Unbounded.toExt) true).eval I ctx) (Fin.castAdd 1 0) = false
    rw [Fin.append_left, Unbounded.eval_constCircuit]
  · simp only [↓reduceIte, constBankExt, Circuit.eval_append, Fin.append_right]
    change Fin.append ((Unbounded.constCircuit (φ.comp Unbounded.toExt) false).eval I ctx)
      ((Unbounded.constCircuit (φ.comp Unbounded.toExt) true).eval I ctx) (Fin.natAdd 1 0) = true
    rw [Fin.append_right, Unbounded.eval_constCircuit]

private theorem eval_constBankExt_false (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I] {m : ℕ} (ctx : BitString m) :
    (constBankExt φ m).eval I ctx (Fin.natAdd m (0 : Fin (1 + 1))) = false :=
  eval_constBankExt_bit φ ctx false

private theorem eval_constBankExt_true (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I] {m : ℕ} (ctx : BitString m) :
    (constBankExt φ m).eval I ctx (Fin.natAdd m (1 : Fin (1 + 1))) = true :=
  eval_constBankExt_bit φ ctx true

private theorem size_constBankExt (φ : extSignature.Hom σ) (m : ℕ) :
    (constBankExt φ m).size = 2 := by
  simp [constBankExt, Circuit.size_append, Circuit.id, Unbounded.constCircuit]

private theorem depth_constBankExt_le (φ : extSignature.Hom σ) (m : ℕ) :
    (constBankExt φ m).depth ≤ 1 := by
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · simp [Circuit.id]
  · refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_) <;>
      simp [Unbounded.constCircuit]

/-- Local Goldreich–Levin word circuit computing `candidate` in depth `≤ C.depth + 3`. -/
private theorem exists_glLocalWordCircuit (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I]
    {m n k : ℕ} (C : Circuit σ (m + n) 1)
    (masks : Fin k → BitString n) (guess : BitString k) (hk : 1 ≤ k) :
    ∃ W : Circuit σ m n,
      (∀ ctx i, W.eval I ctx i =
        candidate (fun r => C.eval I (Fin.append ctx r) 0) masks guess i) ∧
      W.size ≤ 2 + n * ((2 ^ k - 1) * (C.size + 1) + 1) ∧
      W.depth ≤ C.depth + 3 := by
  classical
  let e : Fin (2 ^ k - 1) ≃ nonemptySubsets k :=
    (Fintype.equivFinOfCardEq
      ((Fintype.card_coe (nonemptySubsets k)).trans (card_nonemptySubsets k))).symm
  let rOf (i : Fin n) (j : Fin (2 ^ k - 1)) : BitString n :=
    Pi.single i 1 + ∑ t ∈ (e j).val, masks t
  let gOf (j : Fin (2 ^ k - 1)) : Bool := ∑ t ∈ (e j).val, guess t
  let wire (i : Fin n) (j : Fin (2 ^ k - 1)) : Fin (m + n) → Fin (m + (1 + 1)) :=
    Fin.addCases (fun a => Fin.castAdd (1 + 1) a)
      (fun b => if rOf i j b then Fin.natAdd m (1 : Fin (1 + 1))
        else Fin.natAdd m (0 : Fin (1 + 1)))
  let voteCirc (i : Fin n) (j : Fin (2 ^ k - 1)) : Circuit σ (m + (1 + 1)) 1 :=
    (negIfExt φ (gOf j)).comp (C.comp (Circuit.wiring σ (wire i j)))
  let majGate : Circuit σ (2 ^ k - 1) 1 :=
    (Circuit.oneGate (σ := extSignature) (.gate (2 ^ k - 1)) id).mapOp φ
  let coordCore (i : Fin n) : Circuit σ (m + (1 + 1)) 1 :=
    majGate.comp (Circuit.pi (voteCirc i))
  let W : Circuit σ m n := (Circuit.pi coordCore).comp (constBankExt φ m)
  refine ⟨W, fun ctx i => ?_, ?_, ?_⟩
  · have hvote (j : Fin (2 ^ k - 1)) :
        (voteCirc i j).eval I ((constBankExt φ m).eval I ctx) 0 =
          vote (fun r => C.eval I (Fin.append ctx r) 0) masks guess i (e j).val := by
      have harg : (Circuit.wiring σ (wire i j)).eval I ((constBankExt φ m).eval I ctx) =
          Fin.append ctx (rOf i j) := by
        funext idx
        induction idx using Fin.addCases with
        | left a =>
          simp only [Circuit.eval_wiring, Function.comp_apply, wire, Fin.addCases_left,
            Fin.append_left, eval_constBankExt_left]
        | right b =>
          simp only [Circuit.eval_wiring, Function.comp_apply, wire, Fin.addCases_right,
            Fin.append_right]
          cases hb : rOf i j b
          · simp only [Bool.false_eq_true, ↓reduceIte, eval_constBankExt_false]
          · simp only [↓reduceIte, eval_constBankExt_true]
      simp only [voteCirc, Circuit.eval_comp, eval_negIfExt, harg, vote, rOf, gOf]
      exact Bool.xor_comm _ _
    have hodd : ∃ q, 2 ^ k - 1 = 2 * q + 1 := by
      refine ⟨2 ^ (k - 1) - 1, ?_⟩
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      omega
    obtain ⟨q, hq⟩ := hodd
    have hmaj : Cslib.majority (2 ^ k - 1) = Cslib.strictMajority (2 ^ k - 1) := by
      rw [hq]
      exact Cslib.majority_eq_strictMajority q
    have hW_eval : W.eval I ctx i =
        Cslib.strictMajority (2 ^ k - 1) (fun j =>
          vote (fun r => C.eval I (Fin.append ctx r) 0) masks guess i (e j).val) := by
      simp only [W, Circuit.eval_comp, Circuit.eval_pi, coordCore, majGate,
        Circuit.eval_mapOp (I := extInterpretation Cslib.majority), Circuit.eval_oneGate,
        extInterpretation_gate, id_eq, hvote, hmaj]
    rw [hW_eval, Cslib.strictMajority_eq_strictMajorityOn, candidate,
      BitString.strictMajorityOn, BitString.strictMajorityOn]
    rw [card_nonemptySubsets, card_univ, Fintype.card_fin]
    congr 2
    have hbij :
        (univ.filter fun j : Fin (2 ^ k - 1) =>
          vote (fun r => C.eval I (Fin.append ctx r) 0) masks guess i (e j).val = true).card =
        ((nonemptySubsets k).filter fun s =>
          vote (fun r => C.eval I (Fin.append ctx r) 0) masks guess i s = true).card := by
      refine Finset.card_bij (fun j _ => (e j).val) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
        (fun s hs => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact ⟨(e j).property, hj⟩
      · exact e.injective (Subtype.ext h)
      · simp only [mem_filter] at hs
        refine ⟨e.symm ⟨s, hs.1⟩, ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply, hs.2]
    exact hbij
  · have hsz_vote (i : Fin n) (j : Fin (2 ^ k - 1)) : (voteCirc i j).size ≤ C.size + 1 := by
      have h1 := size_negIfExt_le φ (gOf j)
      simp only [voteCirc, Circuit.size_comp, Circuit.size_wiring, Nat.zero_add]
      omega
    have hsz_coord (i : Fin n) : (coordCore i).size ≤ (2 ^ k - 1) * (C.size + 1) + 1 := by
      simp only [coordCore, Circuit.size_comp, Circuit.size_pi, majGate, Circuit.size_mapOp,
        Circuit.size_oneGate]
      have hsum : ∑ j : Fin (2 ^ k - 1), (voteCirc i j).size ≤
          (2 ^ k - 1) * (C.size + 1) := by
        calc ∑ j : Fin (2 ^ k - 1), (voteCirc i j).size
            ≤ ∑ _j : Fin (2 ^ k - 1), (C.size + 1) := sum_le_sum fun j _ => hsz_vote i j
          _ = (2 ^ k - 1) * (C.size + 1) := by
              rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    simp only [W, Circuit.size_comp, Circuit.size_pi, size_constBankExt]
    have hsum : ∑ i : Fin n, (coordCore i).size ≤ n * ((2 ^ k - 1) * (C.size + 1) + 1) := by
      calc ∑ i : Fin n, (coordCore i).size
          ≤ ∑ _i : Fin n, ((2 ^ k - 1) * (C.size + 1) + 1) := sum_le_sum fun i _ => hsz_coord i
        _ = n * ((2 ^ k - 1) * (C.size + 1) + 1) := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · have hd_vote (i : Fin n) (j : Fin (2 ^ k - 1)) : (voteCirc i j).depth ≤ C.depth + 1 := by
      have h1 := Circuit.depth_comp_le (negIfExt φ (gOf j)) (C.comp (Circuit.wiring σ (wire i j)))
      have h2 := Circuit.depth_comp_le C (Circuit.wiring σ (wire i j))
      have h3 := depth_negIfExt_le φ (gOf j)
      rw [Circuit.depth_wiring] at h2
      dsimp only [voteCirc]
      omega
    have hd_coord (i : Fin n) : (coordCore i).depth ≤ C.depth + 2 := by
      have h1 := Circuit.depth_comp_le majGate (Circuit.pi (voteCirc i))
      have h2 : majGate.depth = 1 := by simp [majGate]
      have h3 := Circuit.depth_pi_le (voteCirc i) (hd_vote i)
      dsimp only [coordCore]
      omega
    have h1 := Circuit.depth_comp_le (Circuit.pi coordCore) (constBankExt φ m)
    have h2 := Circuit.depth_pi_le coordCore hd_coord
    have h3 := depth_constBankExt_le φ m
    dsimp only [W]
    omega

/-- Direct reverse-Markov averaging on `[0, 1]`: if the average of `g x ≤ 1` over `BitString d` is
at least `1 / 2 + η`, then at least an `η` fraction of `x` satisfy `1 / 2 + η / 2 ≤ g x`. -/
private theorem mul_two_pow_le_card_good_of_sum_le {d : ℕ} (g : BitString d → ℝ)
    (hg1 : ∀ x, g x ≤ 1) {η : ℝ} (hη0 : 0 < η)
    (havg : (1 / 2 + η) * (2 : ℝ) ^ d ≤ ∑ x : BitString d, g x) :
    η * (2 : ℝ) ^ d ≤
      ((univ.filter fun x : BitString d => 1 / 2 + η / 2 ≤ g x).card : ℝ) := by
  classical
  set G : Finset (BitString d) := univ.filter fun x => 1 / 2 + η / 2 ≤ g x
  have hsum_G : ∑ x ∈ G, g x ≤ (G.card : ℝ) := by
    calc ∑ x ∈ G, g x ≤ ∑ _x ∈ G, (1 : ℝ) := sum_le_sum fun x _ => hg1 x
      _ = (G.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hsum_Gc : ∑ x ∈ Gᶜ, g x ≤ (Gᶜ.card : ℝ) * (1 / 2 + η / 2) := by
    calc ∑ x ∈ Gᶜ, g x ≤ ∑ _x ∈ Gᶜ, (1 / 2 + η / 2) := by
          refine sum_le_sum fun x hx => ?_
          have hnot : ¬ (1 / 2 + η / 2 ≤ g x) := by
            simpa [G, mem_compl, mem_filter] using hx
          linarith
      _ = (Gᶜ.card : ℝ) * (1 / 2 + η / 2) := by rw [sum_const, nsmul_eq_mul]
  have hcard : (G.card : ℝ) + (Gᶜ.card : ℝ) = (2 : ℝ) ^ d := by
    have h := card_add_card_compl G
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact_mod_cast h
  have hsplit := sum_add_sum_compl G g
  have hG_nonneg : (0 : ℝ) ≤ (G.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Parameter arithmetic for `k = Nat.clog 2 (Nat.ceil (2 * n / η ^ 2) + 1)`:
`1 ≤ k`, `n ≤ 2 * (η / 2) ^ 2 * (2 ^ k - 1)`, and `2 ^ (k + 1) ≤ 10 * n / η ^ 2`. -/
private theorem gl_clog_params {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    let k := Nat.clog 2 (Nat.ceil (2 * (n : ℝ) / η ^ 2) + 1)
    1 ≤ k ∧ (n : ℝ) ≤ 2 * (η / 2) ^ 2 * (2 ^ k - 1 : ℕ) ∧
      ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 10 * (n : ℝ) / η ^ 2 := by
  intro k
  set c : ℕ := Nat.ceil (2 * (n : ℝ) / η ^ 2)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio_ge : 8 ≤ 2 * (n : ℝ) / η ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hc_ge : 8 ≤ c := by
    have : (8 : ℝ) ≤ (c : ℝ) := hratio_ge.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hk_pos : 1 ≤ k := by
    have hlt : 1 < c + 1 := by omega
    exact Nat.clog_pos (by decide : 1 < 2) hlt
  have hle_pow : c + 1 ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) (c + 1)
  have hpow_pred : 2 ^ (k - 1) < c + 1 :=
    Nat.pow_pred_clog_lt_self 2 (by omega : 1 < c + 1)
  have hpow_le_c : 2 ^ (k - 1) ≤ c := by omega
  have hpow_k_le : 2 ^ (k + 1) ≤ 4 * c := by
    have hsplit : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      have : k + 1 = (k - 1) + 2 := by omega
      rw [this, pow_add]
      ring
    omega
  refine ⟨hk_pos, ?_, ?_⟩
  · have hc_le_sub : (c : ℝ) ≤ ((2 ^ k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show c ≤ 2 ^ k - 1 by omega)
    have hratio_le : 2 * (n : ℝ) / η ^ 2 ≤ ((2 ^ k - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans hc_le_sub
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < η ^ 2)).1 hratio_le
    linarith
  · set R : ℝ := (n : ℝ) / η ^ 2
    have h2R : 2 * (n : ℝ) / η ^ 2 = 2 * R := by dsimp only [R]; ring
    have h10R : 10 * (n : ℝ) / η ^ 2 = 10 * R := by dsimp only [R]; ring
    have hc_lt : (c : ℝ) < 2 * R + 1 := by
      rw [← h2R]
      exact Nat.ceil_lt_add_one (by positivity)
    have h4_le : (4 : ℝ) ≤ R := by
      rw [show R = (n : ℝ) / η ^ 2 from rfl, le_div_iff₀ (by positivity)]
      nlinarith
    have hpowR : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 4 * (c : ℝ) := by exact_mod_cast hpow_k_le
    rw [h10R]
    linarith

/-- General constant-depth local Goldreich–Levin inverter over arbitrary index length `d`, context
map `ctxOf`, and target map `target`. -/
private theorem exists_glInverter_general (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I]
    {m n d : ℕ} (hn : 1 ≤ n)
    (ctxOf : BitString d → BitString m) (target : BitString d → BitString n)
    (C : Circuit σ (m + n) 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hagree : 1 / 2 + η ≤
      ((univ.filter fun p : BitString d × BitString n =>
        C.eval I (Fin.append (ctxOf p.fst) p.snd) 0 = (target p.fst ⬝ᵥ p.snd)).card : ℝ) /
        (2 : ℝ) ^ (d + n)) :
    let k := Nat.clog 2 (Nat.ceil (2 * (n : ℝ) / η ^ 2) + 1)
    ∃ W : Circuit σ m n, W.depth ≤ C.depth + 3 ∧
      W.size ≤ 2 + n * ((2 ^ k - 1) * (C.size + 1) + 1) ∧
      η ^ 3 / (10 * (n : ℝ)) ≤
        ((univ.filter fun x : BitString d => W.eval I (ctxOf x) = target x).card : ℝ) /
          (2 : ℝ) ^ d := by
  classical
  intro k
  let pred : BitString d → BitString n → Bool := fun x r => C.eval I (Fin.append (ctxOf x) r) 0
  have hsum_agree :
      (1 / 2 + η) * (2 : ℝ) ^ d ≤ ∑ x : BitString d, agreement (pred x) (target x) := by
    have hsplit :
        ((univ.filter fun p : BitString d × BitString n =>
          pred p.fst p.snd = (target p.fst ⬝ᵥ p.snd)).card : ℝ) =
        ∑ x : BitString d, ((univ.filter fun r : BitString n =>
          pred x r = (target x ⬝ᵥ r)).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    have hsum_eq :
        ∑ x : BitString d, agreement (pred x) (target x) =
          ((univ.filter fun p : BitString d × BitString n =>
            pred p.fst p.snd = (target p.fst ⬝ᵥ p.snd)).card : ℝ) / (2 : ℝ) ^ n := by
      simp_rw [agreement_eq_card_div, ← sum_div, hsplit]
    rw [hsum_eq, le_div_iff₀ (by positivity)]
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d + n))).1 hagree
    rw [pow_add] at hmul
    linarith
  set good : Finset (BitString d) :=
    univ.filter fun x => 1 / 2 + η / 2 ≤ agreement (pred x) (target x)
  have hgood : η * (2 : ℝ) ^ d ≤ (good.card : ℝ) :=
    mul_two_pow_le_card_good_of_sum_le (fun x => agreement (pred x) (target x))
      (fun x => agreement_le_one (pred x) (target x)) hη0 hsum_agree
  obtain ⟨hk_pos, hsize, h2k1⟩ := gl_clog_params hn hη0 hη1
  obtain ⟨masks, guess, hgl⟩ :=
    exists_card_candidate_eq pred target (η / 2) (by positivity) hk_pos hsize good
      (fun x hx => (mem_filter.1 hx).2)
  obtain ⟨W, hWeval, hWsize, hWdepth⟩ := exists_glLocalWordCircuit (I := I) φ C masks guess hk_pos
  refine ⟨W, hWdepth, hWsize, ?_⟩
  have hfilt_eq :
      (univ.filter fun x : BitString d => W.eval I (ctxOf x) = target x) =
      univ.filter fun x : BitString d => candidate (pred x) masks guess = target x := by
    ext x
    simp only [mem_filter, mem_univ, true_and, funext_iff, hWeval]
    rfl
  rw [hfilt_eq, le_div_iff₀ (by positivity)]
  have hglR : (good.card : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) *
      ((univ.filter fun x : BitString d =>
        candidate (pred x) masks guess = target x).card : ℝ) := by
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).2 hgl
  have hpos_2k1 : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
  have h1 : η ^ 3 / (10 * (n : ℝ)) * ((2 ^ (k + 1) : ℕ) : ℝ) ≤ η := by
    have hmul := mul_le_mul_of_nonneg_left h2k1 (by positivity : 0 ≤ η ^ 3 / (10 * (n : ℝ)))
    have hsimp : η ^ 3 / (10 * (n : ℝ)) * (10 * (n : ℝ) / η ^ 2) = η := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have h2 : η ^ 3 / (10 * (n : ℝ)) * (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ) ≤
      ((2 ^ (k + 1) : ℕ) : ℝ) *
        ((univ.filter fun x : BitString d => candidate (pred x) masks guess = target x).card : ℝ) :=
    calc η ^ 3 / (10 * (n : ℝ)) * (2 : ℝ) ^ d * ((2 ^ (k + 1) : ℕ) : ℝ)
        = (η ^ 3 / (10 * (n : ℝ)) * ((2 ^ (k + 1) : ℕ) : ℝ)) * (2 : ℝ) ^ d := by ring
      _ ≤ η * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (good.card : ℝ) := hgood
      _ ≤ _ := hglR
  nlinarith

open scoped Classical in
/-- **Constant-depth local Goldreich–Levin word circuit and hardcore inverter**
[GoldreichLevin1989]: over any basis extending `Unbounded.extSignature` with majority gates:
1. Any predictor circuit `C : Circuit σ (m + n) 1` compiles with fixed `masks` and `guess`
   (`1 ≤ k`) to an `n`-output word circuit `W : Circuit σ m n` computing `candidate` with
   `W.size ≤ 2 + n * ((2 ^ k - 1) * (C.size + 1) + 1)` and `W.depth ≤ C.depth + 3`
   (counting all gates including constants and negations).
2. Any circuit `C` predicting `x ⬝ᵥ r` from `(f x, r)` with advantage `ε ∈ (0, 1 / 2]` yields an
   inverter `Inv : Circuit σ m n` of depth at most `C.depth + 3` and size at most
   `2 + n * ((2 ^ k - 1) * (C.size + 1) + 1)` recovering `x` on at least an
   `ε ^ 3 / (10 * n)` fraction of inputs. -/
theorem exists_glLocalWordCircuit_and_inverter {σ : Signature} {I : Interpretation σ Bool}
    (φ : extSignature.Hom σ) [φ.Preserves (extInterpretation Cslib.majority) I] :
    (∀ {m n k : ℕ} (C : Cslib.Circuits.Circuit σ (m + n) 1)
      (masks : Fin k → BitString n) (guess : BitString k), 1 ≤ k →
      ∃ W : Cslib.Circuits.Circuit σ m n,
        (∀ ctx i, W.eval I ctx i =
          candidate (fun r => C.eval I (Fin.append ctx r) 0) masks guess i) ∧
        W.size ≤ 2 + n * ((2 ^ k - 1) * (C.size + 1) + 1) ∧
        W.depth ≤ C.depth + 3) ∧
    ∀ {m n : ℕ}, 1 ≤ n → ∀ (f : BitString n → BitString m)
      (C : Cslib.Circuits.Circuit σ (m + n) 1) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      1 / 2 + ε ≤ ((univ.filter fun p : BitString n × BitString n =>
          C.eval I (Fin.append (f p.fst) p.snd) 0 = (p.fst ⬝ᵥ p.snd)).card : ℝ) /
            (2 : ℝ) ^ (2 * n) →
      let k := Nat.clog 2 (Nat.ceil (2 * (n : ℝ) / ε ^ 2) + 1)
      ∃ Inv : Cslib.Circuits.Circuit σ m n, Inv.depth ≤ C.depth + 3 ∧
        Inv.size ≤ 2 + n * ((2 ^ k - 1) * (C.size + 1) + 1) ∧
        ε ^ 3 / (10 * (n : ℝ)) ≤
          ((univ.filter fun x => Inv.eval I (f x) = x).card : ℝ) / (2 : ℝ) ^ n := by
  refine ⟨fun C masks guess hk => exists_glLocalWordCircuit (I := I) φ C masks guess hk,
      fun {m n} hn f C {ε} hε0 hε1 hagree => ?_⟩
  rw [two_mul] at hagree
  exact exists_glInverter_general (I := I) φ hn f id C hε0 hε1 hagree

/-! ### Constant-depth Nisan–Wigderson plus Goldreich–Levin `CSD` reconstructor -/

/-- Shared literal layer outputting `(z, !z)` on `N` inputs (size `N`, depth `≤ 1`). -/
private def litLayerExt (φ : extSignature.Hom σ) (N : ℕ) : Circuit σ N (N + N) :=
  (Circuit.id σ N).append
    (Circuit.pi fun p : Fin N =>
      (Circuit.oneGate (σ := extSignature) (.ac .not) fun _ => p).mapOp φ)

private theorem eval_litLayerExt_left (φ : extSignature.Hom σ) {N : ℕ}
    (z : BitString N) (p : Fin N) :
    (litLayerExt φ N).eval I z (Fin.castAdd N p) = z p := by
  simp [litLayerExt]

private theorem eval_litLayerExt_right (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I] {N : ℕ} (z : BitString N) (p : Fin N) :
    (litLayerExt φ N).eval I z (Fin.natAdd N p) = !z p := by
  simp only [litLayerExt, Circuit.eval_append, Fin.append_right, Circuit.eval_pi,
    Circuit.eval_mapOp (I := extInterpretation Cslib.majority), Circuit.eval_oneGate,
    extInterpretation_ac, interpretation_not]

private theorem size_litLayerExt (φ : extSignature.Hom σ) (N : ℕ) :
    (litLayerExt φ N).size = N := by
  simp [litLayerExt, Circuit.id]

private theorem depth_litLayerExt_le (φ : extSignature.Hom σ) (N : ℕ) :
    (litLayerExt φ N).depth ≤ 1 := by
  refine (Circuit.depth_append_le _ _).trans (max_le (by simp [Circuit.id]) ?_)
  exact Circuit.depth_pi_le _ fun _ => by simp

/-- Depth-`≤ 2` DNF core over the `N + N` positive/negative literal wires computing any Boolean
function `h : BitString N → Bool` depending only on a subset `S` of size at most `a`, using at
most `2 ^ a + 1` gates. -/
private theorem exists_dnfCoreExt (φ : extSignature.Hom σ)
    [φ.Preserves (extInterpretation Cslib.majority) I]
    {N a : ℕ} {h : BitString N → Bool} {S : Finset (Fin N)}
    (hSa : #S ≤ a) (hdep : DependsOn h S) :
    ∃ G : Circuit σ (N + N) 1,
      (∀ z : BitString N, G.eval I ((litLayerExt φ N).eval I z) 0 = h z) ∧
      G.size ≤ 2 ^ a + 1 ∧
      G.depth ≤ 2 := by
  classical
  let eS : Fin #S ↪o Fin N := S.orderEmbOfFin rfl
  let ext (w : BitString #S) : BitString N := fun idx =>
    if hmem : idx ∈ S then w ((S.orderIsoOfFin rfl).symm ⟨idx, hmem⟩) else false
  let trues : Finset (BitString #S) := univ.filter fun w => h (ext w) = true
  let term (q : Fin #trues) : Circuit σ (N + N) 1 :=
    (Circuit.oneGate (σ := extSignature) (.ac (.and #S)) fun k =>
      if (trues.equivFin.symm q).val k then Fin.castAdd N (eS k)
      else Fin.natAdd N (eS k)).mapOp φ
  let topOr : Circuit σ #trues 1 :=
    (Circuit.oneGate (σ := extSignature) (.ac (.or #trues)) id).mapOp φ
  let G : Circuit σ (N + N) 1 := topOr.comp (Circuit.pi term)
  refine ⟨G, fun z => ?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]
    simp only [G, topOr, term, Circuit.eval_comp,
      Circuit.eval_mapOp (I := extInterpretation Cslib.majority),
      Circuit.eval_oneGate, Circuit.eval_pi, extInterpretation_ac, interpretation_or,
      interpretation_and, id_eq, decide_eq_true_eq]
    have hterm (q : Fin #trues) :
        (∀ k : Fin #S,
          (litLayerExt φ N).eval I z
            (if (trues.equivFin.symm q).val k then Fin.castAdd N (eS k)
             else Fin.natAdd N (eS k)) = true) ↔
          (fun k : Fin #S => z (eS k)) = (trues.equivFin.symm q).val := by
      constructor
      · intro hall
        funext k
        have hk := hall k
        cases hq : (trues.equivFin.symm q).val k
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, eval_litLayerExt_right,
            Bool.not_eq_true'] at hk
          exact hk
        · simp only [hq, ↓reduceIte, eval_litLayerExt_left] at hk
          exact hk
      · intro heq k
        cases hq : (trues.equivFin.symm q).val k
        · simp only [Bool.false_eq_true, ↓reduceIte, eval_litLayerExt_right, Bool.not_eq_true']
          exact (congrFun heq k).trans hq
        · simp only [↓reduceIte, eval_litLayerExt_left]
          exact (congrFun heq k).trans hq
    change (∃ q : Fin #trues, ∀ k : Fin #S,
        (litLayerExt φ N).eval I z
          (if (trues.equivFin.symm q).val k then Fin.castAdd N (eS k)
           else Fin.natAdd N (eS k)) = true) ↔ h z = true
    rw [exists_congr hterm]
    have hagree : h (ext (fun k => z (eS k))) = h z := by
      refine hdep fun idx hidx => ?_
      have hmem : idx ∈ S := mem_coe.1 hidx
      simp only [ext, hmem, ↓reduceDIte, eS, ← Finset.coe_orderIsoOfFin_apply,
        OrderIso.apply_symm_apply]
    constructor
    · rintro ⟨q, hq⟩
      have hmem := (mem_filter.1 (trues.equivFin.symm q).property).2
      rw [← hq, hagree] at hmem
      exact hmem
    · intro hhz
      have hmem : (fun k : Fin #S => z (eS k)) ∈ trues :=
        mem_filter.2 ⟨mem_univ _, hagree.trans hhz⟩
      exact ⟨trues.equivFin ⟨fun k => z (eS k), hmem⟩, by simp⟩
  · have htrues_le : #trues ≤ 2 ^ a := by
      calc #trues ≤ #(univ : Finset (BitString #S)) := card_filter_le _ _
        _ = 2 ^ #S := by rw [card_univ, BitString.card]
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hSa
    have hsz : G.size = #trues + 1 := by
      simp [G, topOr, term, Circuit.size_comp, Circuit.size_pi]
    omega
  · have h1 := Circuit.depth_comp_le topOr (Circuit.pi term)
    have h2 : topOr.depth = 1 := by simp [topOr]
    have h3 : (Circuit.pi term).depth ≤ 1 := Circuit.depth_pi_le term fun _ => by simp [term]
    dsimp only [G]
    omega

open scoped Classical in
/-- **Constant-depth Nisan–Wigderson plus Goldreich–Levin `CSD` reconstructor**
[NisanWigderson1994], [GoldreichLevin1989]: over any basis extending `Unbounded.extSignature` with
majority gates, a circuit distinguisher `D : Circuit σ M 1` achieving advantage `ε ∈ (0, 1 / 2]`
against the Nisan–Wigderson generator instantiated with `(x, r) ↦ f x ⬝ᵥ r` yields a circuit
`Rec : Circuit σ n t` of depth at most `D.depth + 7` (counting all gates including constants and
negations) and size at most `2 + t * ((2 ^ k - 1) * (S_nw + 1) + 1)` recovering `f x` on at least
an `ε ^ 3 / (10 * t * M ^ 3)` fraction of inputs. -/
theorem exists_constDepth_nw_gl_reconstructor {σ : Signature} {I : Interpretation σ Bool}
    (φ : extSignature.Hom σ) [φ.Preserves (extInterpretation Cslib.majority) I]
    {ℓ n t a M : ℕ} (ht : 1 ≤ t) (hM : 1 ≤ M) (des : Design ℓ (n + t) a M)
    (f : BitString n → BitString t) (D : Cslib.Circuits.Circuit σ M 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hdist : ε ≤ ((generator des (fun z : BitString (n + t) =>
        f (fun i => z (Fin.castAdd t i)) ⬝ᵥ (fun j => z (Fin.natAdd n j)))).realExperiment
          (fun y => PMF.pure (D.eval I y 0)) true).toReal -
      (Cslib.Crypto.PRG.Generator.idealExperiment
        (fun y => PMF.pure (D.eval I y 0)) true).toReal) :
    let k := Nat.clog 2 (Nat.ceil (2 * (t : ℝ) * (M : ℝ) ^ 2 / ε ^ 2) + 1)
    let S_nw := D.size + (n + t) + M * (2 ^ a + 1) + 2
    ∃ Rec : Cslib.Circuits.Circuit σ n t, Rec.depth ≤ D.depth + 7 ∧
      Rec.size ≤ 2 + t * ((2 ^ k - 1) * (S_nw + 1) + 1) ∧
      ε ^ 3 / (10 * (t : ℝ) * (M : ℝ) ^ 3) ≤
        ((univ.filter fun x => Rec.eval I x = f x).card : ℝ) / (2 : ℝ) ^ n := by
  intro k S_nw
  let g : BitString (n + t) → Bool := fun z =>
    f (fun i => z (Fin.castAdd t i)) ⬝ᵥ (fun j => z (Fin.natAdd n j))
  obtain ⟨i, s, bit, r, u, hscard, hdep, hagree_nw⟩ :=
    exists_dependsOn_half_add_div_le_card_nextBitGuess_eq des g (fun y => D.eval I y 0) hM hdist
  have : (φ.comp Unbounded.toExt).Preserves Unbounded.interpretation I :=
    Signature.Hom.Preserves.comp ‹_› (Unbounded.preserves_toExt Cslib.majority)
  have hinput (j : Fin M) :
      ∃ Cj : Circuit σ ((n + t) + (n + t)) 1,
        (∀ z : BitString (n + t), Cj.eval I ((litLayerExt φ (n + t)).eval I z) 0 =
          if hji : (j : ℕ) < i then bit ⟨j, hji⟩ z else if j = i then r else u j) ∧
        Cj.size ≤ 2 ^ a + 1 ∧ Cj.depth ≤ 2 := by
    by_cases hji : (j : ℕ) < i
    · obtain ⟨Gj, hGje, hGjs, hGjd⟩ :=
        exists_dnfCoreExt (I := I) φ (hscard ⟨j, hji⟩) (hdep ⟨j, hji⟩)
      exact ⟨Gj, fun z => by rw [dite_eq_left hji, hGje z], hGjs, hGjd⟩
    · let b : Bool := if j = i then r else u j
      refine ⟨Unbounded.constCircuit (φ.comp Unbounded.toExt) b, fun z => ?_, ?_, ?_⟩
      · rw [dite_eq_right hji, Unbounded.eval_constCircuit]
      · rw [Unbounded.size_constCircuit]
        exact Nat.le_add_left 1 _
      · exact (Unbounded.depth_constCircuit_le (φ := φ.comp Unbounded.toExt) b).trans (by decide)
  choose inC hinC using hinput
  let Cnw : Circuit σ (n + t) 1 :=
    (negIfExt φ (!r)).comp (D.comp ((Circuit.pi inC).comp (litLayerExt φ (n + t))))
  have hCnw_eval (z : BitString (n + t)) :
      Cnw.eval I z 0 =
        Cslib.Crypto.PRG.nextBitGuess (fun y => D.eval I y 0) i r u (fun j => bit j z) := by
    simp only [Cnw, Circuit.eval_comp, eval_negIfExt, Cslib.Crypto.PRG.nextBitGuess]
    have hin : (Circuit.pi inC).eval I ((litLayerExt φ (n + t)).eval I z) =
        fun j : Fin M =>
          if hji : (j : ℕ) < i then bit ⟨j, hji⟩ z else if j = i then r else u j := by
      funext j
      rw [Circuit.eval_pi]
      exact (hinC j).1 z
    rw [hin]
    cases D.eval I _ 0 <;> cases r <;> rfl
  have hCnw_size : Cnw.size ≤ S_nw := by
    have hsum : ∑ j : Fin M, (inC j).size ≤ M * (2 ^ a + 1) := by
      calc ∑ j : Fin M, (inC j).size
          ≤ ∑ _j : Fin M, (2 ^ a + 1) := sum_le_sum fun j _ => (hinC j).2.1
        _ = M * (2 ^ a + 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hneg := size_negIfExt_le φ (!r)
    have hlit := size_litLayerExt φ (n + t)
    simp only [Cnw, S_nw, Circuit.size_comp, Circuit.size_pi, hlit]
    omega
  have hCnw_depth : Cnw.depth ≤ D.depth + 4 := by
    have h1 := Circuit.depth_comp_le (negIfExt φ (!r))
      (D.comp ((Circuit.pi inC).comp (litLayerExt φ (n + t))))
    have h2 := Circuit.depth_comp_le D ((Circuit.pi inC).comp (litLayerExt φ (n + t)))
    have h3 := Circuit.depth_comp_le (Circuit.pi inC) (litLayerExt φ (n + t))
    have h4 := depth_negIfExt_le φ (!r)
    have h5 := Circuit.depth_pi_le inC fun j => (hinC j).2.2
    have h6 := depth_litLayerExt_le φ (n + t)
    dsimp only [Cnw]
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_le_iff.1 hM)
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hη0 : 0 < ε / (M : ℝ) := div_pos hε0 hM_pos
  have hη1 : ε / (M : ℝ) ≤ 1 / 2 := (div_le_self hε0.le hM_ge).trans hε1
  have hpair_agree : 1 / 2 + ε / (M : ℝ) ≤
      ((univ.filter fun p : BitString n × BitString t =>
        Cnw.eval I (Fin.append p.fst p.snd) 0 = (f p.fst ⬝ᵥ p.snd)).card : ℝ) /
        (2 : ℝ) ^ (n + t) := by
    have hcard_eq :
        (univ.filter fun z : BitString (n + t) =>
          Cslib.Crypto.PRG.nextBitGuess (fun y => D.eval I y 0) i r u (fun j => bit j z) =
            g z).card =
        (univ.filter fun p : BitString n × BitString t =>
          Cnw.eval I (Fin.append p.fst p.snd) 0 = (f p.fst ⬝ᵥ p.snd)).card := by
      refine card_equiv (Fin.appendEquiv n t).symm fun z => ?_
      simp only [mem_filter, mem_univ, true_and, ← hCnw_eval z, g]
      change Cnw.eval I z 0 = _ ↔
        Cnw.eval I (Fin.append (fun i => z (Fin.castAdd t i)) (fun j => z (Fin.natAdd n j))) 0 = _
      rw [Fin.append_castAdd_natAdd]
      rfl
    rwa [← hcard_eq]
  obtain ⟨Rec, hRd, hRs, hRagree⟩ :=
    exists_glInverter_general (I := I) φ ht id f Cnw hη0 hη1 hpair_agree
  have hk_eq :
      Nat.clog 2 (Nat.ceil (2 * (t : ℝ) / (ε / (M : ℝ)) ^ 2) + 1) = k := by
    dsimp only [k]
    congr 2
    field_simp
  have hrate_eq : (ε / (M : ℝ)) ^ 3 / (10 * (t : ℝ)) = ε ^ 3 / (10 * (t : ℝ) * (M : ℝ) ^ 3) := by
    field_simp
  rw [hk_eq] at hRs
  rw [hrate_eq] at hRagree
  refine ⟨Rec, ?_, ?_, hRagree⟩
  · omega
  · have hstep : (2 ^ k - 1) * (Cnw.size + 1) + 1 ≤ (2 ^ k - 1) * (S_nw + 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hCnw_size 1)) 1
    exact hRs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t hstep) 2)

end LocalGL

/-! ### Trevisan black-box list reconstruction and Hadamard list-size sandwich -/

/-- A black-box list reconstructor `Rec` for encoder `Enc` at agreement `1 / 2 + ε` and list size
`L`: whenever an oracle `w : ι → Bool` agrees with `Enc msg` on at least a `1 / 2 + ε` fraction
of coordinates, some index `a : Fin L` recovers `Rec w a = msg`. -/
@[expose] def IsBlackBoxListReconstructor {Msg ι : Type*} [Fintype ι]
    (Enc : Msg → (ι → Bool)) (ε : ℝ) (L : ℕ) (Rec : (ι → Bool) → Fin L → Msg) : Prop :=
  ∀ w msg, 1 / 2 + ε ≤ ((univ.filter fun i => w i = Enc msg i).card : ℝ) /
    (Fintype.card ι : ℝ) → ∃ a : Fin L, Rec w a = msg

/-- Agreement at least `1 / 2 + ε` is equivalent to relative Hamming distance at most `1 / 2 - ε`.
-/
private theorem half_add_le_agree_iff_hammingDist_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (c w : ι → Bool) (ε : ℝ) :
    1 / 2 + ε ≤ ((univ.filter fun i => w i = c i).card : ℝ) / (Fintype.card ι : ℝ) ↔
      (hammingDist c w : ℝ) ≤ (1 / 2 - ε) * (Fintype.card ι : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hsplit : (hammingDist c w : ℝ) + ((univ.filter fun i => w i = c i).card : ℝ) =
      (Fintype.card ι : ℝ) := by
    have hnat : hammingDist c w + (univ.filter fun i => w i = c i).card = Fintype.card ι := by
      have hs := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => c i ≠ w i)
      simp only [ne_eq, not_not, card_univ] at hs
      have heq : (univ.filter fun i => c i = w i) = univ.filter fun i => w i = c i :=
        filter_congr fun _ _ => eq_comm
      rw [heq] at hs
      exact hs
    exact_mod_cast hnat
  rw [le_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Universe-polymorphic equivalence between black-box list reconstruction and combinatorial
`(1 / 2 - ε, L)`-list-decodability (valid for all `L : ℕ`, including `L = 0`). -/
private theorem blackBoxListReconstructor_iff_isListDecodable
    {Msg ι : Type*} [Finite Msg] [Nonempty Msg] [Fintype ι] [Nonempty ι]
    {Enc : Msg → (ι → Bool)} (hEnc : Function.Injective Enc) {ε : ℝ} (L : ℕ) :
    (∃ Rec, IsBlackBoxListReconstructor Enc ε L Rec) ↔
      Code.IsListDecodable (Set.range Enc) (1 / 2 - ε) L := by
  rw [Code.isListDecodable_range_iff_exists_listCode hEnc]
  constructor
  · rintro ⟨Rec, hRec⟩
    refine ⟨⟨Enc, Rec⟩, rfl, fun x w hdist => ?_⟩
    exact hRec w x ((half_add_le_agree_iff_hammingDist_le (Enc x) w ε).2 hdist)
  · rintro ⟨C, rfl, hC⟩
    refine ⟨C.decode, fun w msg hagree => ?_⟩
    exact hC msg w ((half_add_le_agree_iff_hammingDist_le (C.encode msg) w ε).1 hagree)

open scoped Classical in
/-- **Trevisan's two-way black-box list reconstruction equivalence and Hadamard list-size sandwich**
[Trevisan2001]:
1. For any injective encoder `Enc : Msg → (ι → Bool)` on finite nonempty types, `0 < ε < 1 / 2`,
   and every `L : ℕ` (including `L = 0`), existence of a black-box list reconstructor of list size
   `L` is equivalent to combinatorial `(1 / 2 - ε, L)`-list-decodability of `Set.range Enc`.
2. For the Hadamard code `x ↦ (r ↦ x ⬝ᵥ r)` with `0 < ε ≤ 1 / 4` and
   `⌊1 / (8 * ε ^ 2) + 1 / 2⌋ ≤ n`, there exists a black-box list reconstructor of list size
   `⌈1 / (4 * ε ^ 2)⌉ - 1`, and every black-box list reconstructor requires list size at least
   `max 1 (⌊1 / (8 * ε ^ 2)⌋ - 1)`. -/
theorem blackBoxListReconstructor_iff_and_hadamard_sandwich :
    (∀ {Msg ι : Type*} [Fintype Msg] [Nonempty Msg] [Fintype ι] [Nonempty ι]
      {Enc : Msg → (ι → Bool)}, Function.Injective Enc → ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 → ∀ L,
      (∃ Rec, IsBlackBoxListReconstructor Enc ε L Rec) ↔
        Code.IsListDecodable (Set.range Enc) (1 / 2 - ε) L) ∧
    ∀ {n : ℕ} {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 → Nat.floor (1 / (8 * ε ^ 2) + 1 / 2) ≤ n →
      (∃ Rec, IsBlackBoxListReconstructor (fun x r : BitString n => x ⬝ᵥ r) ε
        (Nat.ceil (1 / (4 * ε ^ 2)) - 1) Rec) ∧
      ∀ {L : ℕ} (Rec : (BitString n → Bool) → Fin L → BitString n),
        IsBlackBoxListReconstructor (fun x r : BitString n => x ⬝ᵥ r) ε L Rec →
        max 1 (Nat.floor (1 / (8 * ε ^ 2)) - 1) ≤ L := by
  refine ⟨fun {Msg ι} _ _ _ _ {Enc} hEnc {ε} _ _ L =>
      blackBoxListReconstructor_iff_isListDecodable hEnc L,
      fun {n ε} hε0 hε1 hn => ⟨?_, fun {L} Rec hRec => ?_⟩⟩
  · have hεhalf : ε < 1 / 2 := by linarith
    have hinj : Function.Injective (fun x r : BitString n => x ⬝ᵥ r) :=
      BitString.hadamardCode_injective
    rw [blackBoxListReconstructor_iff_isListDecodable hinj]
    intro w
    let T : Finset (BitString n) := univ.filter fun x => 1 / 2 + ε ≤ agreement w x
    have hsub : {c ∈ Set.range (fun x r : BitString n => x ⬝ᵥ r) |
        (hammingDist c w : ℝ) ≤ (1 / 2 - ε) * Fintype.card (BitString n)} ⊆
        ((T.image fun x r => x ⬝ᵥ r : Finset (BitString n → Bool)) : Set (BitString n → Bool)) := by
      rintro _ ⟨⟨x, rfl⟩, hdist⟩
      refine mem_coe.2 (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ x, ?_⟩, rfl⟩)
      have hagree := (half_add_le_agree_iff_hammingDist_le (fun r => x ⬝ᵥ r) w ε).2 hdist
      simpa only [agreement_eq_card_div, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using hagree
    have hT_le : T.card ≤ Nat.ceil (1 / (4 * ε ^ 2)) - 1 :=
      ((agreement_fourier_and_strict_parseval_bounds w hε0).2.2 hεhalf).2
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact card_image_le.trans hT_le
  · obtain ⟨pred, hpred⟩ := ipBent_unit_exact_and_majority_list_lb.2.2 hε0 hε1 hn
    have hsub :
        (univ.filter fun x : BitString n => 1 / 2 + ε ≤ agreement pred x) ⊆
          (univ : Finset (Fin L)).image (Rec pred) := by
      intro x hx
      have hx' : 1 / 2 + ε ≤ agreement pred x := (mem_filter.1 hx).2
      have hagree : 1 / 2 + ε ≤
          ((univ.filter fun r : BitString n => pred r = x ⬝ᵥ r).card : ℝ) /
            (Fintype.card (BitString n) : ℝ) := by
        simpa only [agreement_eq_card_div, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using hx'
      obtain ⟨a, ha⟩ := hRec pred x hagree
      exact mem_image.2 ⟨a, mem_univ a, ha⟩
    calc max 1 (Nat.floor (1 / (8 * ε ^ 2)) - 1)
        ≤ (univ.filter fun x : BitString n => 1 / 2 + ε ≤ agreement pred x).card := hpred
      _ ≤ ((univ : Finset (Fin L)).image (Rec pred)).card := card_le_card hsub
      _ ≤ (univ : Finset (Fin L)).card := card_image_le
      _ = L := by simp

end Cslib.Circuits.Boolean

end
