/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.DNF.ModelCount
public import CslibFrontier.Probability.Fooling.Sandwiching
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.LMN
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import Mathlib.Algebra.Order.Chebyshev

/-!
# Mansour's DNF Fourier tail and Bazzi–Razborov DNF/CNF gap sandwiches

This module establishes a size-independent high-degree Fourier tail bound for bounded-width DNF
formulas (after Y. Mansour, *An `O(n^{log log n})` learning algorithm for DNF under the uniform
distribution*, 1995; via Håstad's switching lemma [Hastad1986] and the subsampling method of
[Linial, Mansour, and Nisan][LinialMansourNisan1993]) and uses it to construct explicit low-degree
gap-sandwiching polynomials for bounded-width DNFs, general `M`-term DNFs, and general `M`-clause
CNFs (after L. M. J. Bazzi, *Polylogarithmic Independence Can Fool DNF Formulas*, SIAM J. Comput.
38(6), 2220–2272, 2009, and A. A. Razborov, *A simple proof of Bazzi's theorem*, 2009).

1. **Size-independent width-`w` DNF Fourier tail** (`Unbounded.sum_fourierCoeff_sq_dnf_le`):
   every term of length at most `w` has decision tree complexity at most `w < w + 1`, so it is
   `(w + 1)`-shallow under the empty restriction. Applying the single-gate switching bound
   `Unbounded.two_pow_mul_card_filter_not_shallow_le_of_ne_not` with parameter `k = w` (fraction
   `1 / (16 * w + 1)`) and the shared LMN subsampling lemma
   `Unbounded.sum_fourierCoeff_sq_le_of_not_shallow` bounds the Fourier weight of `signVal ∘ φ.eval`
   above degree `t` by `2 / 2 ^ s` whenever `2 * max 8 (2 * s) * (16 * w + 1) ≤ t + 1`,
   independently of the number of terms of `φ`.
2. **Width-`w` DNF gap sandwich** (`Unbounded.razborovWidthDeg`,
   `Unbounded.isGapSandwiched_dnf_of_width_le`): cleaning `φ` via `DNF.clean` and partitioning its
   satisfying assignments by the first satisfied term expresses `bitVal ℝ ∘ ψ.eval` as
   `∑ j, C_j * (1 - E_j)` where `E_j = ψ.take j`. Truncating each `1 - E_j` at degree
   `d₁ = 68 * w * s - 1` (`s = max 4 ⌈log₂(M³ / ε)⌉`) produces zero-energy `L²` approximants `g_ψ`
   (for `ψ`) and `g_j` (for `E_j`), yielding `L = 1 - (1 - g_ψ) ^ 2` and
   `U = ∑ j, C_j * (1 - g_j) ^ 2` of degree at most `3 * w + 2 * d₁ ≤ razborovWidthDeg M w ε` with
   expected gap at most `ε`.
3. **General `M`-term DNF and `M`-clause CNF gap sandwiches** (`Unbounded.razborovDeg`,
   `Unbounded.isGapSandwiched_dnf`, `Unbounded.isGapSandwiched_cnf`): splitting cleaned terms at
   width `w = max 1 ⌊log₂(2 * M / ε)⌋₊`, sandwiching the narrow terms at error `ε / 2`, and
   upper-bounding each wide term by its length-`(w + 1)` prefix gives a degree-`razborovDeg M ε`
   (`O(log²(M / ε))`) gap sandwich for any `M`-term DNF, and `IsGapSandwiched.not_bool` dualizes
   the result via `CNF.eval_negate` to any `M`-clause CNF.

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.razborovWidthDeg`: explicit degree
  `(136 * max 4 ⌈log₂(M³ / ε)⌉ + 3) * w` for width-`w`, `M`-term DNF gap sandwiches.
* `Cslib.Circuits.Boolean.Unbounded.razborovDeg`: explicit `O(log²(M / ε))` degree for general
  `M`-term DNF and `M`-clause CNF gap sandwiches.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_dnf_le`: size-independent high-degree
  Fourier tail `≤ 2 / 2 ^ s` for width-`w` DNFs above degree `2 * max 8 (2 * s) * (16 * w + 1) - 1`.
* `Cslib.Circuits.Boolean.Unbounded.isGapSandwiched_dnf_of_width_le`: degree-`razborovWidthDeg`
  `ε`-gap sandwich for `M`-term DNFs of consistent deduplicated width at most `w`.
* `Cslib.Circuits.Boolean.Unbounded.isGapSandwiched_dnf`: degree-`razborovDeg` `ε`-gap sandwich
  for general `M`-term DNFs.
* `Cslib.Circuits.Boolean.Unbounded.isGapSandwiched_cnf`: degree-`razborovDeg` `ε`-gap sandwich
  for general `M`-clause CNFs.

## References

* L. M. J. Bazzi, *Polylogarithmic Independence Can Fool DNF Formulas*, SIAM J. Comput. 38(6),
  2220–2272, 2009.
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* Y. Mansour, *An `O(n^{log log n})` learning algorithm for DNF under the uniform distribution*,
  1995.
* A. A. Razborov, *A simple proof of Bazzi's theorem*, 2009.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.Logic.PL Finset
open scoped BigOperators

variable {n M w s t : ℕ} {ε : ℝ}

/-! ### Mansour's size-independent width-`w` DNF Fourier tail -/

/-- Every DNF term `c` is computed by a decision tree of depth at most `c.length`. -/
private theorem exists_decisionTree_term (c : Term (Fin n)) :
    ∃ T : Cslib.DecisionTree (Fin n) Bool,
      (∀ x : BitString n, T.eval x = Term.eval x c) ∧ T.depth ≤ c.length := by
  induction c with
  | nil => exact ⟨.leaf true, fun _ => rfl, le_rfl⟩
  | cons l c ih =>
    obtain ⟨T, hTeval, hTdepth⟩ := ih
    exact ⟨.node l.fst (if l.snd then .leaf false else T) (if l.snd then T else .leaf false),
      fun x => by cases hx : x l.fst <;> cases hb : l.snd <;>
        simp [Cslib.DecisionTree.eval, Literal.eval, hx, hb, hTeval],
      by cases l.snd <;> simp [Cslib.DecisionTree.depth] <;> omega⟩

/-- **Size-independent width-`w` DNF high-degree Fourier tail** (after Y. Mansour, 1995; via
Håstad's switching lemma [Hastad1986] and LMN subsampling [LinialMansourNisan1993]): for any DNF
`φ` whose terms have length at most `w`, and any `s, t : ℕ`, the Fourier weight of
`signVal ∘ φ.eval` on sets of more than `t` coordinates is at most `2 / 2 ^ s` whenever
`2 * max 8 (2 * s) * (16 * w + 1) ≤ t + 1`. -/
theorem sum_fourierCoeff_sq_dnf_le (φ : DNF (Fin n)) (hlen : ∀ c ∈ φ, c.length ≤ w)
    (ht : 2 * max 8 (2 * s) * (16 * w + 1) ≤ t + 1) :
    ∑ U with t < #U, fourierCoeff (fun x : BitString n => signVal (φ.eval x)) U ^ 2 ≤
      2 / (2 : ℝ) ^ s := by
  simpa only [Nat.cast_one, mul_one] using
    sum_fourierCoeff_sq_le_of_not_shallow (f := fun x => φ.eval x) (G := 1)
      (Nat.succ_pos _) ht fun hsℓ => by
        have hargs (j : Fin φ.length) :
            Shallow (w + 1) PartialAssignment.empty (fun x : BitString n => Term.eval x φ[j]) := by
          obtain ⟨T, hTeval, hTdepth⟩ := exists_decisionTree_term φ[j]
          exact Nat.lt_succ_of_le <| Cslib.DecisionTree.complexity_le_iff.2
            ⟨T, fun x => by simp [PartialAssignment.fill_empty, hTeval],
              hTdepth.trans (hlen _ (List.getElem_mem j.isLt))⟩
        have hfun : (fun x : BitString n =>
            interpretation (Op.or φ.length) fun j : Fin φ.length => Term.eval x φ[j]) =
            fun x => DNF.eval x φ := funext fun x => by
          rw [interpretation_or, Bool.eq_iff_iff, decide_eq_true_iff, DNF.eval_eq_true_iff]
          exact ⟨fun ⟨j, hj⟩ => ⟨_, List.getElem_mem j.isLt, hj⟩, fun ⟨_, hc, hcx⟩ =>
            (List.mem_iff_getElem.1 hc).elim fun j hj => ⟨⟨j, hj.1⟩, hj.2 ▸ hcx⟩⟩
        simpa only [one_mul, PartialAssignment.withFree, hfun] using
          two_pow_mul_card_filter_not_shallow_le_of_ne_not (s := s)
            (fun h => Op.noConfusion h : (Op.or φ.length : Op) ≠ .not) hargs hsℓ
            (by simpa only [PartialAssignment.free_empty, card_univ, Fintype.card_fin] using
              Nat.mul_div_le n (16 * w + 1))

/-! ### Razborov's degree schedules and DNF/CNF gap-sandwiching polynomials -/

/-- Explicit degree `(136 * max 4 ⌈log₂(M³ / ε)⌉ + 3) * w` for Bazzi–Razborov gap-sandwiching
polynomials of `M`-term DNFs of consistent deduplicated width at most `w`. -/
@[expose] noncomputable def razborovWidthDeg (M w : ℕ) (ε : ℝ) : ℕ :=
  (136 * max 4 (Nat.ceil (Real.logb 2 ((M : ℝ) ^ 3 / ε))) + 3) * w

/-- Explicit `O(log²(M / ε))` degree for Bazzi–Razborov gap-sandwiching polynomials of general
`M`-term DNFs and `M`-clause CNFs. -/
@[expose] noncomputable def razborovDeg (M : ℕ) (ε : ℝ) : ℕ :=
  razborovWidthDeg M (max 1 (Nat.floor (Real.logb 2 (2 * (M : ℝ) / ε)))) (ε / 2)

/-- The `0/1` indicator of a term `c` has degree at most `c.length`. -/
private theorem bitVal_term_eval_mem_lowDegree (c : Term (Fin n)) :
    (fun x : BitString n => bitVal ℝ (Term.eval x c)) ∈ lowDegree ℝ (Fin n) c.length := by
  induction c with
  | nil => simpa using const_mem_lowDegree (R := ℝ) (ι := Fin n) 0 1
  | cons l c ih =>
    have hlit : (fun x : BitString n => bitVal ℝ (Literal.eval x l)) ∈ lowDegree ℝ (Fin n) 1 := by
      cases hb : l.snd
      · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) l.fst) using 1
        exact funext fun x => by cases hx : x l.fst <;> simp [Literal.eval, hb, hx]
      · convert bitVal_mem_lowDegree (R := ℝ) l.fst using 1
        exact funext fun x => by cases hx : x l.fst <;> simp [Literal.eval, hb, hx]
    rw [show (fun x : BitString n => bitVal ℝ (Term.eval x (l :: c))) =
          (fun x => bitVal ℝ (Literal.eval x l)) * (fun x => bitVal ℝ (Term.eval x c)) from
        funext fun x => by
          cases h1 : Literal.eval x l <;> cases h2 : Term.eval x c <;> simp [h1, h2],
      List.length_cons, Nat.add_comm]
    exact mul_mem_lowDegree hlit ih

/-- Pointwise partition of a DNF by its first satisfied term. -/
private theorem bitVal_dnf_eval_eq_sum_first (ψ : DNF (Fin n)) (x : BitString n) :
    bitVal ℝ (DNF.eval x ψ) =
      ∑ j : Fin ψ.length, bitVal ℝ (Term.eval x ψ[j]) * bitVal ℝ (!DNF.eval x (ψ.take j.val)) := by
  induction ψ with
  | nil => simp
  | cons c ψ ih =>
    change bitVal ℝ (DNF.eval x (c :: ψ)) =
      ∑ j : Fin (ψ.length + 1),
        bitVal ℝ (Term.eval x (c :: ψ)[j]) * bitVal ℝ (!DNF.eval x ((c :: ψ).take j.val))
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.take_zero, List.take_succ_cons, DNF.eval_nil, DNF.eval_cons,
      Bool.not_false, bitVal_true, mul_one]
    rw [show ∑ j : Fin ψ.length, bitVal ℝ (Term.eval x ψ[j.val]) *
          bitVal ℝ (!(Term.eval x c || DNF.eval x (ψ.take j.val))) =
        bitVal ℝ (!Term.eval x c) * bitVal ℝ (DNF.eval x ψ) by
      rw [ih, mul_sum]
      exact sum_congr rfl fun j _ => by
        cases Term.eval x c <;> cases DNF.eval x (ψ.take j.val) <;> simp]
    cases Term.eval x c <;> cases DNF.eval x ψ <;> simp

/-- Zero-energy low-degree `L²` approximant for a width-`w` DNF `ψ`: vanishes wherever `ψ` is
`false`, has degree at most `w + (68 * w * s - 1)`, and satisfies
`𝔼[(bitVal ℝ ∘ ψ.eval - g)^2] ≤ ψ.length^2 / 2^(s + 1)`. -/
private theorem exists_zeroEnergy_approx_dnf (ψ : DNF (Fin n)) (hw : 1 ≤ w) (hs : 4 ≤ s)
    (hlen : ∀ c ∈ ψ, c.length ≤ w) :
    ∃ g ∈ lowDegree ℝ (Fin n) (w + (68 * w * s - 1)),
      (∀ x : BitString n, DNF.eval x ψ = false → g x = 0) ∧
      𝔼 x : BitString n, (bitVal ℝ (DNF.eval x ψ) - g x) ^ 2 ≤
        (ψ.length : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1) := by
  set d₁ := 68 * w * s - 1
  have hd₁ : 2 * max 8 (2 * s) * (16 * w + 1) ≤ d₁ + 1 := by
    rw [max_eq_right (by omega : 8 ≤ 2 * s), Nat.sub_add_cancel (by nlinarith)]
    nlinarith
  have hex (k : Fin ψ.length) : ∃ f ∈ lowDegree ℝ (Fin n) d₁,
      𝔼 x : BitString n, (bitVal ℝ (!DNF.eval x (ψ.take k.val)) - f x) ^ 2 ≤
        1 / (2 : ℝ) ^ (s + 1) := by
    obtain ⟨f, hfdeg, hfl2⟩ := exists_mem_lowDegree_expect_sq_bitVal_sub_eq
      (fun x : BitString n => !DNF.eval x (ψ.take k.val)) d₁
    refine ⟨f, hfdeg, hfl2.trans_le ?_⟩
    rw [sum_congr rfl fun U _ => by
      rw [show (fun x : BitString n => signVal (!DNF.eval x (ψ.take k.val))) =
            fun x => (-1 : ℝ) * signVal (DNF.eval x (ψ.take k.val)) from
          funext fun x => by simp [signVal_not], fourierCoeff_const_mul, neg_one_mul, neg_sq]]
    exact (div_le_div_of_nonneg_right
      (sum_fourierCoeff_sq_dnf_le _ (fun c hc => hlen c (List.mem_of_mem_take hc)) hd₁)
      (by norm_num)).trans_eq (by
        rw [pow_succ]
        ring)
  choose f hfdeg hfl2 using hex
  let g : BitString n → ℝ := fun x => ∑ k : Fin ψ.length, bitVal ℝ (Term.eval x ψ[k]) * f k x
  refine ⟨g, ?_, fun x hx => sum_eq_zero fun k _ => ?_, ?_⟩
  · rw [show g = ∑ k : Fin ψ.length, (fun x : BitString n => bitVal ℝ (Term.eval x ψ[k])) * f k
        from funext fun x => by simp [g]]
    exact sum_mem_lowDegree univ fun k _ => mul_mem_lowDegree
      (lowDegree_mono (hlen _ (List.getElem_mem k.isLt))
        (bitVal_term_eval_mem_lowDegree _)) (hfdeg k)
  · cases hval : Term.eval x ψ[k]
    · simp
    · exact Bool.noConfusion
        (((DNF.eval_eq_true_iff x ψ).2 ⟨_, List.getElem_mem k.isLt, hval⟩).symm.trans hx)
  · calc 𝔼 x : BitString n, (bitVal ℝ (DNF.eval x ψ) - g x) ^ 2
        ≤ (ψ.length : ℝ) * ∑ k : Fin ψ.length,
            𝔼 x : BitString n, (bitVal ℝ (!DNF.eval x (ψ.take k.val)) - f k x) ^ 2 := by
          rw [← expect_sum_comm, mul_expect]
          refine expect_le_expect fun x _ => by
            rw [bitVal_dnf_eval_eq_sum_first ψ x, ← sum_sub_distrib,
              sum_congr rfl fun k _ => (mul_sub _ _ _).symm]
            have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin ψ.length)))
              (f := fun k => bitVal ℝ (Term.eval x ψ[k]) *
                (bitVal ℝ (!DNF.eval x (ψ.take k.val)) - f k x))
            rw [card_univ, Fintype.card_fin] at hcs
            refine hcs.trans
              (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (by cases Term.eval x ψ[k] <;> norm_num)
      _ ≤ (ψ.length : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1) :=
          (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hfl2 k) (Nat.cast_nonneg _)).trans_eq
            (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- Replacing a DNF by `DNF.clean φ` preserves gap sandwiching since cleaning preserves
evaluation. -/
private theorem isGapSandwiched_of_clean {D : ℕ} (φ : DNF (Fin n))
    (h : IsGapSandwiched D ε fun x : BitString n => bitVal ℝ (DNF.eval x (DNF.clean φ))) :
    IsGapSandwiched D ε fun x : BitString n => bitVal ℝ (φ.eval x) := by
  rwa [show (fun x : BitString n => bitVal ℝ (DNF.eval x (DNF.clean φ))) =
      fun x => bitVal ℝ (φ.eval x) from funext fun x => by rw [DNF.eval_clean]] at h

/-- **Bazzi–Razborov gap sandwich for bounded-width DNFs** (after L. M. J. Bazzi, 2009, and
A. A. Razborov, 2009): every `M`-term DNF `φ` (`1 ≤ M`) whose consistent terms have deduplicated
length at most `w` (`1 ≤ w`) is `(razborovWidthDeg M w ε, ε)`-gap-sandwiched for every
`ε > 0`. -/
theorem isGapSandwiched_dnf_of_width_le (φ : DNF (Fin n)) (hM : φ.length ≤ M) (hM1 : 1 ≤ M)
    (hw : 1 ≤ w) (hε : 0 < ε) (hwidth : ∀ c ∈ φ, c.consistent = true → c.dedup.length ≤ w) :
    IsGapSandwiched (razborovWidthDeg M w ε) ε (fun x : BitString n => bitVal ℝ (φ.eval x)) := by
  refine isGapSandwiched_of_clean φ ?_
  set ψ : DNF (Fin n) := DNF.clean φ
  have hψ_len : ψ.length ≤ M := (DNF.length_clean_le φ).trans hM
  have hψ_w : ∀ c ∈ ψ, c.length ≤ w := fun _ hc =>
    (List.mem_map.1 hc).elim fun t ⟨ht, h⟩ => h ▸ (List.mem_filter.1 ht).elim (hwidth t)
  set s := max 4 (Nat.ceil (Real.logb 2 ((M : ℝ) ^ 3 / ε)))
  set d₁ := 68 * w * s - 1
  have hdeg_le : 3 * w + 2 * d₁ ≤ razborovWidthDeg M w ε :=
    show 3 * w + 2 * d₁ ≤ (136 * s + 3) * w by nlinarith [Nat.sub_le (68 * w * s) 1]
  obtain ⟨gψ, hgψ_deg, hgψ0, hgψ_l2⟩ :=
    exists_zeroEnergy_approx_dnf (s := s) ψ hw (le_max_left 4 _) hψ_w
  choose gj hgj_deg hgj0 hgj_l2 using fun j : Fin ψ.length =>
    exists_zeroEnergy_approx_dnf (s := s) (ψ.take j.val) hw (le_max_left 4 _)
      fun c hc => hψ_w c (List.mem_of_mem_take hc)
  let C (j : Fin ψ.length) (x : BitString n) : ℝ := bitVal ℝ (Term.eval x ψ[j])
  let F (χ : DNF (Fin n)) (x : BitString n) : ℝ := bitVal ℝ (DNF.eval x χ)
  let L : BitString n → ℝ := fun x => 1 - (1 - gψ x) ^ 2
  let U : BitString n → ℝ := fun x => ∑ j, C j x * (1 - gj j x) ^ 2
  have hsq (b : Bool) (g : ℝ) (hb : b = false → g = 0) :
      bitVal ℝ (!b) ≤ (1 - g) ^ 2 ∧ (1 - g) ^ 2 - bitVal ℝ (!b) = (bitVal ℝ b - g) ^ 2 := by
    cases b <;> simp_all [sq_nonneg]
  refine ⟨L, lowDegree_mono (by omega : 2 * (w + d₁) ≤ razborovWidthDeg M w ε)
      (one_sub_mem_lowDegree (pow_mem_lowDegree (one_sub_mem_lowDegree hgψ_deg) 2)),
    U, ?_, fun x => ⟨by linarith [(hsq _ _ (hgψ0 x)).1, bitVal_not (R := ℝ) (DNF.eval x ψ)], by
      rw [show (fun x => bitVal ℝ (DNF.eval x ψ)) x = _ from bitVal_dnf_eval_eq_sum_first ψ x]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (hsq _ _ (hgj0 j x)).1 (by cases Term.eval x ψ[j] <;> norm_num)⟩, ?_⟩
  · rw [show U = ∑ j, C j * (1 - gj j) ^ 2 from funext fun x => by simp [U]]
    exact lowDegree_mono hdeg_le (sum_mem_lowDegree univ fun j _ =>
      lowDegree_mono (by omega : w + 2 * (w + d₁) ≤ 3 * w + 2 * d₁) (mul_mem_lowDegree
        (lowDegree_mono (hψ_w _ (List.getElem_mem j.isLt)) (bitVal_term_eval_mem_lowDegree _))
        (pow_mem_lowDegree (one_sub_mem_lowDegree (hgj_deg j)) 2)))
  · have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM1
    have hb {k : ℕ} (hk : k ≤ M) :
        (k : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1) ≤ (M : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1) := by gcongr
    calc 𝔼 x : BitString n, (U x - L x)
        ≤ 𝔼 x, (F ψ x - gψ x) ^ 2 +
            ∑ j : Fin ψ.length, 𝔼 x, (F (ψ.take j.val) x - gj j x) ^ 2 := by
          rw [← expect_sum_comm, ← expect_add_distrib]
          refine expect_le_expect fun x _ => by
            rw [show U x - L x = (F ψ x - gψ x) ^ 2 + (U x - F ψ x) by
              linarith [(hsq _ _ (hgψ0 x)).2, bitVal_not (R := ℝ) (DNF.eval x ψ)],
              show F ψ x = _ from bitVal_dnf_eval_eq_sum_first ψ x, ← sum_sub_distrib]
            refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
            rw [← mul_sub, (hsq _ _ (hgj0 j x)).2]
            exact mul_le_of_le_one_left (sq_nonneg _) <|
              show bitVal ℝ _ ≤ 1 by cases Term.eval x ψ[j] <;> norm_num
      _ ≤ (1 + (ψ.length : ℝ)) * ((M : ℝ) ^ 2 / (2 : ℝ) ^ (s + 1)) :=
          (one_add_mul (ψ.length : ℝ) _).symm ▸ add_le_add (hgψ_l2.trans (hb hψ_len)) (by
            simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using
              sum_le_card_nsmul univ _ _ fun j _ => (hgj_l2 j).trans
                (hb ((List.length_take_le j.val ψ).trans (j.isLt.le.trans hψ_len))))
      _ ≤ (M : ℝ) ^ 3 / (2 : ℝ) ^ s := by
          rw [pow_succ (2 : ℝ) s, mul_comm ((2 : ℝ) ^ s) 2, ← div_div, ← mul_div_assoc,
            div_le_div_iff_of_pos_right (by positivity)]
          nlinarith [sq_nonneg (M : ℝ), show (ψ.length : ℝ) ≤ M from Nat.cast_le.2 hψ_len,
            show (1 : ℝ) ≤ M from Nat.one_le_cast.2 hM1]
      _ ≤ ε := (div_le_iff₀ (by positivity)).2 <| mul_comm ((2 : ℝ) ^ s) ε ▸
          (div_le_iff₀ hε).1 <| Real.rpow_natCast (2 : ℝ) s ▸
            (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).1
              ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 4 _)))

/-- A term with duplicate-free variables has uniform acceptance probability at most
`1 / 2 ^ c.length`. -/
private theorem expect_bitVal_term_eval_le (c : Term (Fin n)) (hnd : (c.map Prod.fst).Nodup) :
    𝔼 x : BitString n, bitVal ℝ (Term.eval x c) ≤ 1 / (2 : ℝ) ^ c.length := by
  have hwidth : c.varWidth = c.length := by
    rw [Term.varWidth, List.toFinset_card_of_nodup hnd, List.length_map]
  have hcard : (#{x : BitString n | Term.eval x c = true} : ℝ) ≤ (2 : ℝ) ^ (n - c.length) := by
    exact_mod_cast (by simpa only [Fintype.card_fin, hwidth] using Term.card_filter_eval_le c)
  rw [expect_eq_sum_div_card,
    show (∑ x : BitString n, bitVal ℝ (Term.eval x c)) =
        (#{x : BitString n | Term.eval x c = true} : ℝ) by simp [bitVal],
    card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  refine (div_le_div_of_nonneg_right hcard (by positivity)).trans_eq ?_
  rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - c.length) * (2 : ℝ) ^ c.length by
      rw [← pow_add, Nat.sub_add_cancel (hwidth ▸ (card_le_univ _).trans_eq (Fintype.card_fin n))],
    div_mul_eq_div_div, div_self (by positivity)]

/-- **Bazzi–Razborov `O(log²(M / ε))` gap sandwich for general `M`-term DNFs** (after L. M. J.
Bazzi, 2009, and A. A. Razborov, 2009): every `M`-term DNF `φ` (`1 ≤ M`) is
`(razborovDeg M ε, ε)`-gap-sandwiched for every `ε > 0`. -/
theorem isGapSandwiched_dnf (φ : DNF (Fin n)) (hM : φ.length ≤ M) (hM1 : 1 ≤ M) (hε : 0 < ε) :
    IsGapSandwiched (razborovDeg M ε) ε (fun x : BitString n => bitVal ℝ (φ.eval x)) := by
  refine isGapSandwiched_of_clean φ ?_
  set ψ : DNF (Fin n) := DNF.clean φ
  have hψ_len : ψ.length ≤ M := (DNF.length_clean_le φ).trans hM
  set w := max 1 (Nat.floor (Real.logb 2 (2 * (M : ℝ) / ε)))
  let ψNarrow : DNF (Fin n) := ψ.filter fun c => decide (c.length ≤ w)
  obtain ⟨ψWide, hW⟩ : ∃ l : DNF (Fin n), l = ψ.filter fun c => decide (w < c.length) := ⟨_, rfl⟩
  obtain ⟨L₀, hL₀_deg, U₀, hU₀_deg, hLU₀, hexp₀⟩ := isGapSandwiched_dnf_of_width_le ψNarrow
    ((List.length_filter_le _ _).trans hψ_len) hM1 (le_max_left 1 _) (half_pos hε) fun c hc _ =>
      (List.dedup_sublist c).length_le.trans (of_decide_eq_true (List.mem_filter.1 hc).2)
  have hw1_le_deg : w + 1 ≤ razborovDeg M ε :=
    (by omega : w + 1 ≤ 3 * w).trans (Nat.mul_le_mul_right w (Nat.le_add_left 3 _))
  let tCap (j : Fin ψWide.length) x : ℝ := bitVal ℝ (Term.eval x ((ψWide[j]).take (w + 1)))
  let cap : BitString n → ℝ := fun x => ∑ j : Fin ψWide.length, tCap j x
  have hb0 (b : Bool) : (0 : ℝ) ≤ bitVal ℝ b := by cases b <;> norm_num
  refine ⟨L₀, hL₀_deg, U₀ + cap, Submodule.add_mem _ hU₀_deg ?_, fun x => ⟨?_, ?_⟩, ?_⟩
  · exact (show cap = ∑ j, tCap j from funext fun x => by simp [cap]) ▸
      sum_mem_lowDegree univ fun j _ => lowDegree_mono
        ((List.length_take_le (w + 1) _).trans hw1_le_deg) (bitVal_term_eval_mem_lowDegree _)
  · refine (hLU₀ x).1.trans ?_
    cases hnx : DNF.eval x ψNarrow
    · simpa only [hnx, bitVal_false] using hb0 (DNF.eval x ψ)
    · obtain ⟨c, hc, hcx⟩ := (DNF.eval_eq_true_iff x ψNarrow).1 hnx
      simp only [hnx, (DNF.eval_eq_true_iff x ψ).2 ⟨c, (List.mem_filter.1 hc).1, hcx⟩, le_refl]
  · refine le_trans ?_ (add_le_add (hLU₀ x).2 le_rfl)
    cases hψx : DNF.eval x ψ
    · simpa only [hψx, bitVal_false] using add_nonneg (hb0 _) (sum_nonneg fun _ _ => hb0 _)
    · obtain ⟨c, hc, hcx⟩ := (DNF.eval_eq_true_iff x ψ).1 hψx
      by_cases hcw : c.length ≤ w
      · simpa only [hψx, (DNF.eval_eq_true_iff x ψNarrow).2
            ⟨c, List.mem_filter.2 ⟨hc, decide_eq_true hcw⟩, hcx⟩] using
          le_add_of_nonneg_right (sum_nonneg fun _ _ => hb0 _)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1
          (hW ▸ List.mem_filter.2 ⟨hc, decide_eq_true (Nat.lt_of_not_ge hcw)⟩ : c ∈ ψWide)
        refine le_add_of_nonneg_of_le (hb0 (DNF.eval x ψNarrow)) ?_
        simpa only [hψx, bitVal_true, cap, tCap, Fin.getElem_fin,
          (Term.eval_eq_true_iff x _).2 fun l hl =>
            (Term.eval_eq_true_iff x _).1 hcx l (List.mem_of_mem_take hl)] using
          single_le_sum (f := fun i => tCap i x) (fun _ _ => hb0 _) (mem_univ ⟨j, hj⟩)
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM1
    have hwide : (1 : ℝ) / (2 : ℝ) ^ (w + 1) ≤ ε / (2 * (M : ℝ)) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).2 <| by
        have hrpow : 2 * (M : ℝ) / ε ≤ (2 : ℝ) ^ (w + 1) :=
          Real.rpow_natCast (2 : ℝ) (w + 1) ▸
            (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).1
              ((Nat.lt_floor_add_one _).le.trans <| (Nat.cast_succ (R := ℝ) w).symm ▸
                add_le_add (Nat.cast_le.2 (le_max_right 1 _)) le_rfl)
        linarith [(div_le_iff₀ hε).1 hrpow]
    rw [show (fun x => (U₀ + cap) x - L₀ x) = fun x => (U₀ x - L₀ x) + ∑ j, tCap j x from
        funext fun x => add_sub_right_comm (U₀ x) (cap x) (L₀ x),
      expect_add_distrib, expect_sum_comm]
    refine (add_le_add hexp₀ ?_).trans_eq (add_halves ε)
    refine (sum_le_sum (g := fun _ => ε / (2 * (M : ℝ))) fun j _ => ?_).trans <| by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hlen : (ψWide.length : ℝ) ≤ M :=
        Nat.cast_le.2 (hW.symm ▸ (List.length_filter_le _ _).trans hψ_len)
      exact (mul_le_mul_of_nonneg_right hlen (by positivity)).trans_eq (by field_simp [hMpos.ne'])
    have hj := List.mem_filter.1 ((congrArg (ψWide[j] ∈ ·) hW).mp (List.getElem_mem j.isLt))
    exact (expect_bitVal_term_eval_le _ (((List.take_sublist (w + 1) ψWide[j]).map Prod.fst).nodup
      (DNF.nodup_map_fst_of_mem_clean hj.1))).trans <|
      (List.length_take_of_le (Nat.add_one_le_iff.2 (of_decide_eq_true hj.2))) ▸ hwide

/-- **Bazzi–Razborov `O(log²(M / ε))` gap sandwich for general `M`-clause CNFs** (dual to
`isGapSandwiched_dnf` via `CNF.eval_negate` and `IsGapSandwiched.not_bool`): every `M`-clause CNF
`ψ` (`1 ≤ M`) is `(razborovDeg M ε, ε)`-gap-sandwiched for every `ε > 0`. -/
theorem isGapSandwiched_cnf (ψ : CNF (Fin n)) (hM : ψ.length ≤ M) (hM1 : 1 ≤ M) (hε : 0 < ε) :
    IsGapSandwiched (razborovDeg M ε) ε (fun x : BitString n => bitVal ℝ (ψ.eval x)) := by
  have hdnf := (isGapSandwiched_dnf ψ.negate
    (by simpa only [CNF.negate, List.length_map] using hM) hM1 hε).not_bool
  rwa [show (fun x : BitString n => bitVal ℝ (!ψ.negate.eval x)) = fun x => bitVal ℝ (ψ.eval x) from
    funext fun x => by rw [CNF.eval_negate, Bool.not_not]] at hdnf

end Cslib.Circuits.Boolean.Unbounded

end
