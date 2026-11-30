/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Parallel repetition and error reduction for public-coin games

Error reduction for arbitrary fixed-pattern public-coin games via the multiplicative parallel
repetition of `CslibFrontier.Computability.Complexity.Classes.GameShape`
(`Cslib.Complexity.GameShape.evalRat_repeatShape_prod`).

The majority of `2 k` copies (`Cslib.Complexity.AMGame.majority`) turns a game of value at least
`2 / 3` into one of value at least `1 - (8 / 9) ^ k`, and a game of value at most `1 / 3` into one
of value at most `(8 / 9) ^ k / 2`. The majority indicator is at most
`2 ^ (-(k + 1)) ∏ᵢ (1 + [copy i accepts])`, and the value of this product factors over the copies.
This gives error reduction for every pattern of moves, as for `AM` itself
(`Cslib.Complexity.mem_AM_iff_forall_errorExponent`) [Babai][Babai1985],
[Babai and Moran][BabaiMoran1988].

## Main definitions

* `Cslib.Complexity.AMGame.majority`, `Cslib.Complexity.AMGame.amplifiedVerifier`: majority vote
  over parallel copies.
* `Cslib.Complexity.IsAMGameVerifierWithErrorExponent`: error at most `2 ^ (-e(n))`.

## Main results

* `Cslib.Complexity.AMGame.value_majority_ge`, `Cslib.Complexity.AMGame.value_majority_le`: the
  majority vote amplifies completeness and soundness.
* `Cslib.Complexity.mem_AMGameClass_iff_forall_errorExponent`: **error reduction** for every
  pattern of moves.

## References

* [L. Babai, *Trading group theory for randomness*][Babai1985]
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
-/

@[expose] public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM GameShape

variable {α : Type}

namespace AMGame

/-- Majority of `2 k` parallel copies of a game: more than `k` copies accept. -/
def majority (g : GameShape) (k : ℕ) (W : List Bool → Bool) (w : List Bool) : Bool :=
  decide (k < (List.range (2 * k)).countP fun i => W (copyTranscript (2 * k) i g w))

private theorem prod_one_add_toNat {m : ℕ} (b : Fin m → Bool) :
    ∏ i, (1 + ((b i).toNat : ℚ)) = 2 ^ #{i | b i = true} := by
  have h (i : Fin m) : (1 + ((b i).toNat : ℚ)) = if b i = true then 2 else 1 := by
    cases b i <;> norm_num
  simp only [h, prod_ite, prod_const, one_pow, mul_one]

private theorem majority_toNat_le (g : GameShape) (k : ℕ) (W : List Bool → Bool) (w : List Bool) :
    ((majority g k W w).toNat : ℚ) ≤
      1 / 2 ^ (k + 1) * ∏ i : Fin (2 * k), (1 + ((W (copyTranscript (2 * k) i g w)).toNat : ℚ)) +
        0 := by
  rw [prod_one_add_toNat (fun i : Fin (2 * k) => W (copyTranscript (2 * k) i g w)), add_zero]
  unfold majority
  rw [List.countP_range_eq_card_filter]
  by_cases hk : k < #{i : Fin (2 * k) | W (copyTranscript (2 * k) (↑i) g w) = true}
  · rw [decide_eq_true hk, Bool.toNat_true, Nat.cast_one, one_div,
      ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hk
  · rw [decide_eq_false hk]
    positivity

private theorem not_majority_toNat_le (g : GameShape) (k : ℕ) (W : List Bool → Bool)
    (w : List Bool) :
    ((!majority g k W w).toNat : ℚ) ≤
      1 / 2 ^ k * ∏ i : Fin (2 * k), (1 + ((!W (copyTranscript (2 * k) i g w)).toNat : ℚ)) + 0 := by
  rw [prod_one_add_toNat (fun i : Fin (2 * k) => !W (copyTranscript (2 * k) i g w)), add_zero]
  unfold majority
  rw [List.countP_range_eq_card_filter]
  by_cases hk : k < #{i : Fin (2 * k) | W (copyTranscript (2 * k) (↑i) g w) = true}
  · rw [decide_eq_true hk]
    positivity
  · rw [decide_eq_false hk, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_div,
      ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k))))
      (fun i => W (copyTranscript (2 * k) (↑i) g w) = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true, ← Bool.not_eq_true'] at hsum
    omega

/-- **Soundness of majority repetition.** -/
theorem value_majority_le (g : GameShape) (k : ℕ) (W : List Bool → Bool)
    (h : 3 * evalRat true g (fun t => ((W t).toNat : ℚ)) ≤ 1) :
    evalRat true (repeatShape (2 * k) g) (fun w => ((majority g k W w).toNat : ℚ)) ≤
      (8 / 9) ^ k / 2 := by
  set v := evalRat true g (fun t => ((W t).toNat : ℚ))
  have hv : 0 ≤ v := evalRat_nonneg _ _ fun t => by positivity
  calc _ ≤ _ := evalRat_mono _ _ (majority_toNat_le g k W)
    _ = 1 / 2 ^ (k + 1) * (1 + v) ^ (2 * k) + 0 := by
      rw [evalRat_affine _ _ _ (by positivity), evalRat_repeatShape_prod _ _ _
        (fun _ t => 1 + ((W t).toNat : ℚ)) (fun _ t => by positivity), prod_const, card_univ,
        Fintype.card_fin, evalRat_const_add]
    _ ≤ 1 / 2 ^ (k + 1) * (4 / 3) ^ (2 * k) + 0 := by
      gcongr
      linarith
    _ = (8 / 9) ^ k / 2 := by
      rw [pow_mul, pow_succ]
      field_simp
      rw [← mul_pow]; norm_num

private theorem toNat_not_cast (b : Bool) : (((!b).toNat : ℕ) : ℚ) = 1 - (b.toNat : ℚ) := by
  cases b <;> norm_num

/-- **Completeness of majority repetition.** -/
theorem value_majority_ge (g : GameShape) (k : ℕ) (W : List Bool → Bool)
    (h : 2 ≤ 3 * evalRat true g (fun t => ((W t).toNat : ℚ))) :
    1 - (8 / 9) ^ k ≤
      evalRat true (repeatShape (2 * k) g) (fun w => ((majority g k W w).toNat : ℚ)) := by
  have hcast (b : Bool) : (b.toNat : ℚ) = 1 - ((!b).toNat : ℚ) := by simpa using toNat_not_cast (!b)
  rw [funext fun w => hcast (majority g k W w), evalRat_one_sub, Bool.not_true]
  set v := evalRat true g (fun t => ((W t).toNat : ℚ))
  have hdual : evalRat false g (fun t => ((!W t).toNat : ℚ)) = 1 - v := by
    simp only [toNat_not_cast, evalRat_one_sub, Bool.not_false, v]
  have hu : 0 ≤ evalRat false g (fun t => ((!W t).toNat : ℚ)) :=
    evalRat_nonneg _ _ fun t => by positivity
  have key : evalRat false (repeatShape (2 * k) g) (fun w => ((!majority g k W w).toNat : ℚ)) ≤
      (8 / 9) ^ k := by
    calc _ ≤ _ := evalRat_mono _ _ (not_majority_toNat_le g k W)
      _ = 1 / 2 ^ k * (1 + (1 - v)) ^ (2 * k) + 0 := by
        rw [evalRat_affine _ _ _ (by positivity), evalRat_repeatShape_prod _ _ _
          (fun _ t => 1 + ((!W t).toNat : ℚ)) (fun _ t => by positivity), prod_const, card_univ,
          Fintype.card_fin, evalRat_const_add, hdual]
      _ ≤ 1 / 2 ^ k * (4 / 3) ^ (2 * k) + 0 := by gcongr <;> linarith
      _ = (8 / 9) ^ k := by rw [← one_div_pow, pow_mul, ← mul_pow]; norm_num
  linarith

theorem computableInPolyTime_majority {γ : Type} {encIn : γ ↪ List Bool}
    (G : List (GamePlayer × Polynomial ℕ)) {len k : γ → ℕ} {W : γ → List Bool → Bool}
    {w : γ → List Bool}
    (hlen : ComputableInPolyTime len encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary)
    (hW : ComputableInPolyTime (fun p : γ × List Bool => W p.1 p.2) (encPair encIn encBits)
      encBool)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => majority (evalShape G (len x)) (k x) (W x) (w x))
      encIn encBool := by
  have h2k : ComputableInPolyTime (fun x => 2 * k x) encIn encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hk)
  have hg : ComputableInPolyTime (fun x => evalShape G (len x)) encIn encGameShape :=
    (computableInPolyTime_evalShape G).comp hlen
  exact ComputableInPolyTime.unary_lt' hk (ComputableInPolyTime.countPWithInput
    (ComputableInPolyTime.range.comp h2k)
    (hW.comp ((ComputableInPolyTime.fst _ _).prod (computableInPolyTime_copyTranscript
      (h2k.comp (.fst _ _)) (.snd _ _) (hg.comp (.fst _ _)) (hw.comp (.fst _ _))))))

/-- The majority of `2 k` parallel runs of a game verifier. -/
def amplifiedVerifier (enc : α ↪ List Bool) (G : List (GamePlayer × Polynomial ℕ))
    (k : Polynomial ℕ) (V : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  majority (evalShape G (enc x.1).length) (k.eval (enc x.1).length) (fun t => V (x.1, t)) x.2

theorem computableInPolyTime_amplifiedVerifier {enc : α ↪ List Bool}
    (G : List (GamePlayer × Polynomial ℕ)) (k : Polynomial ℕ) {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool) :
    ComputableInPolyTime (amplifiedVerifier enc G k V) (encPair enc encBits) encBool := by
  have hlen := (ComputableInPolyTime.encoding_length enc).comp (.fst enc encBits)
  exact computableInPolyTime_majority G hlen ((ComputableInPolyTime.unary_eval k).comp hlen)
    (hV.comp ((ComputableInPolyTime.fst _ _).fst'.prod (.snd _ _))) (.snd _ _)

theorem eight_ninths_pow_le (e : ℕ) : (8 / 9 : ℚ) ^ (6 * e) ≤ (1 / 2) ^ e := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) e

end AMGame

open AMGame

/-- A game verifier with error at most `2 ^ (-e(n))`: on a member Merlin's optimal acceptance
probability is at least `1 - 2 ^ (-e(n))`, on a non-member at most `2 ^ (-e(n))`. -/
def IsAMGameVerifierWithErrorExponent (enc : α ↪ List Bool) (e : Polynomial ℕ)
    (G : List (GamePlayer × Polynomial ℕ)) (V : α × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a, (a ∈ A → 2 ^ e.eval (enc a).length * (2 ^ verifierBits (evalShape G (enc a).length) -
      evalNat (evalShape G (enc a).length) fun t => (V (a, t)).toNat) ≤
      2 ^ verifierBits (evalShape G (enc a).length)) ∧
    (a ∉ A → 2 ^ e.eval (enc a).length * evalNat (evalShape G (enc a).length)
      (fun t => (V (a, t)).toNat) ≤ 2 ^ verifierBits (evalShape G (enc a).length))

theorem isAMGameVerifierWithErrorExponent_iff_value {enc : α ↪ List Bool} {e : Polynomial ℕ}
    {G : List (GamePlayer × Polynomial ℕ)} {V : α × List Bool → Bool} {A : Set α} :
    IsAMGameVerifierWithErrorExponent enc e G V A ↔ ∀ a,
      (a ∈ A → 2 ^ e.eval (enc a).length * (1 - evalRat true (evalShape G (enc a).length)
        (fun t => ((V (a, t)).toNat : ℚ))) ≤ 1) ∧
      (a ∉ A → 2 ^ e.eval (enc a).length * evalRat true (evalShape G (enc a).length)
        (fun t => ((V (a, t)).toNat : ℚ)) ≤ 1) := by
  refine forall_congr' fun a => ?_
  have hp : (0 : ℚ) < 2 ^ verifierBits (evalShape G (enc a).length) := by positivity
  refine and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_) <;>
  · rw [← Nat.cast_le (α := ℚ)]
    push_cast [evalNat_le_two_pow (evalShape G (enc a).length) (fun t => (V (a, t)).toNat)
      (fun _ => Bool.toNat_le _)]
    rw [evalNat_eq_two_pow_mul_evalRat]
    constructor <;> intro <;> nlinarith

theorem IsAMGameVerifierWithErrorExponent.isAMGameVerifier {enc : α ↪ List Bool}
    {e : Polynomial ℕ} {G : List (GamePlayer × Polynomial ℕ)} {V : α × List Bool → Bool} {A : Set α}
    (h : IsAMGameVerifierWithErrorExponent enc e G V A) (he : ∀ n, 2 ≤ e.eval n) :
    IsAMGameVerifier enc G V A := by
  rw [isAMGameVerifierWithErrorExponent_iff_value] at h
  refine isAMGameVerifier_iff_value.2 fun a => ?_
  set v := evalRat true (evalShape G (enc a).length) fun t => ((V (a, t)).toNat : ℚ)
  have h4 : (4 : ℚ) ≤ 2 ^ e.eval (enc a).length :=
    calc (4 : ℚ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ e.eval (enc a).length := pow_le_pow_right₀ (by norm_num) (he _)
  have hv0 : 0 ≤ v := evalRat_nonneg _ _ fun _ => by positivity
  have hv1 : v ≤ 1 := evalRat_le_one _ _ fun t => by cases V (a, t) <;> norm_num
  exact ⟨fun ha => by nlinarith [(h a).1 ha],
    fun ha => by nlinarith [(h a).2 ha]⟩

/-- **Error reduction for public-coin games**: parallel repetition with a majority vote. A problem
has a game verifier of pattern `π` exactly when it has one with error at most `2 ^ (-e(n))` for
every polynomial `e`. -/
theorem mem_AMGameClass_iff_forall_errorExponent {enc : α ↪ List Bool} {π : List GamePlayer}
    {A : Set α} :
    A ∈ AMGameClass enc π ↔ ∀ e : Polynomial ℕ, ∃ (G : List (GamePlayer × Polynomial ℕ))
      (V : α × List Bool → Bool), G.map Prod.fst = π ∧
        ComputableInPolyTime V (encPair enc encBits) encBool ∧
          IsAMGameVerifierWithErrorExponent enc e G V A := by
  refine ⟨?_, fun h =>
    have ⟨G, V, hG, hV, hA⟩ := h 2
    ⟨G, V, hG, hV, hA.isAMGameVerifier fun _ => by simp⟩⟩
  rintro ⟨G, V, hG, hV, hA⟩ e
  refine ⟨repeatShapePoly (2 * (6 * e)) G, amplifiedVerifier enc G (6 * e) V,
    by rw [map_fst_repeatShapePoly, hG], computableInPolyTime_amplifiedVerifier _ _ hV, ?_⟩
  rw [isAMGameVerifier_iff_value] at hA
  refine isAMGameVerifierWithErrorExponent_iff_value.2 fun a => ?_
  simp only [evalShape_repeatShapePoly, amplifiedVerifier, Polynomial.eval_mul,
    Polynomial.eval_ofNat]
  have hpow := eight_ninths_pow_le (e.eval (enc a).length)
  have h2 : (2 : ℚ) ^ e.eval (enc a).length * (1 / 2) ^ e.eval (enc a).length = 1 := by
    rw [← mul_pow]; norm_num
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have := value_majority_ge _ (6 * e.eval (enc a).length) (fun t => V (a, t)) ((hA a).1 ha)
    calc _ ≤ (2 : ℚ) ^ e.eval (enc a).length * (1 / 2) ^ e.eval (enc a).length := by
          gcongr; linarith
      _ = 1 := h2
  · have := value_majority_le _ (6 * e.eval (enc a).length) (fun t => V (a, t)) ((hA a).2 ha)
    have hp0 : (0 : ℚ) ≤ (8 / 9) ^ (6 * e.eval (enc a).length) := by positivity
    calc _ ≤ (2 : ℚ) ^ e.eval (enc a).length * (1 / 2) ^ e.eval (enc a).length := by
          gcongr; linarith
      _ = 1 := h2

end Cslib.Complexity
